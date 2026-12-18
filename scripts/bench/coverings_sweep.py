#!/usr/bin/env python3
"""Coverage sweep of the `nra` tactic over small QF_NRA instances.

Instances are the smallest files (by size) of chosen families of the SMT-LIB
2026 non-incremental QF_NRA release (Zenodo record 24841428, CC BY 4.0;
contributors are named in each file's `:source`), plus the HexCoverings search
corpus. The SMT-LIB files are not vendored: `--smtlib` points at an extracted
copy, and the selection (paths, sizes, SHA-256) is recorded with the results.

Each instance with assertions `A₁ … A_k` over real variables `x` becomes the
Lean goal `∀ x, ¬ (A₁ ∧ … ∧ A_k)`: `nra` proving it means unsat, and a
counterexample means sat. Boolean variables, an artifact of the SMT-LIB
encoding, are case-split here rather than in the tactic: every assignment is
substituted and the Boolean constants folded; assignments that fold to `False`
need no goal (`folded` when all do), and the instance is proved when every
remaining case is and refuted when any case has a counterexample. All cases of
an instance are elaborated by one `hexcoverings_sweep` process under one
wall-clock timeout, pinned to one automatically selected CPU per job (host
activity at the start of each job is recorded as context), and Z3 runs on the same
SMT-LIB input as the oracle.

Usage:
  coverings_sweep.py run --smtlib DIR --work DIR --out results.jsonl
      [--timeout 60] [--jobs 8] [--names FILE] [--mem-gb 20] [--max-chars 40000]
  coverings_sweep.py summarize results.jsonl
  coverings_sweep.py pairs --smtlib DIR --work DIR --out pairs.jsonl
      --base TREE --cand TREE --names FILE [--trials 3] [--jobs 8] [--mem-gb 20]
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
CORPUS = ROOT / 'conformance-fixtures/HexCoverings/search.jsonl'
RECORD = 'zenodo.org/records/24841428 QF_NRA.tar.zst md5:72a7266a5f28e4873baff369161295b9'
# Family directory and number of smallest instances taken from it.
FAMILIES = [('meti-tarski', 160), ('hycomp', 50), ('zankl', 50), ('kissing', 15)]
# Goals longer than this are recorded as a translation gap.
MAX_CHARS = 40000
# Address-space limit of each nra process, in GiB (0: none). The build's
# .olean files are mapped into the address space, so the limit must leave
# room for them; a run that exceeds it ends as `memory` instead of driving the
# shared host into reclaim (per process only: eight jobs can together hold
# more). Importing the library takes about 5 GiB of address space, and
# sphere-product, which `nra` proves, peaks at 17.3 GiB with 8.5 GiB
# resident, so a 16 GiB limit would end it as `memory`.
MEM_GB = 20
# Instances with more Boolean variables are not case-split.
MAX_BOOLS = 10
# Size of the hycomp slice whose Boolean cases leave real arithmetic.
ARITH_HYCOMP = 15

# ---------------------------------------------------------------- s-expressions


def tokens(text: str):
    text = re.sub(r';[^\n]*', ' ', text)
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif c in '()':
            yield c
            i += 1
        elif c == '|':
            j = text.index('|', i + 1)
            yield text[i:j + 1]
            i = j + 1
        elif c == '"':
            j = text.index('"', i + 1)
            yield text[i:j + 1]
            i = j + 1
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in '()':
                j += 1
            yield text[i:j]
            i = j


def parse(text: str):
    stack, top = [], []
    for t in tokens(text):
        if t == '(':
            stack.append(top)
            top = []
        elif t == ')':
            done = top
            top = stack.pop()
            top.append(done)
        else:
            top.append(t)
    return top


class Gap(Exception):
    """The instance uses a construct the translation does not render."""


# ---------------------------------------------------------------- translation
#
# Formulas are `True`, `False`, ('atom', text), ('bvar', name), ('not', f),
# ('and', [f]), ('or', [f]) and ('iff', f, g); real terms are ('real', text).
# Constructors fold the Boolean constants, so substituting an assignment of
# the Boolean variables leaves a formula over real atoms only.


def rat(tok: str) -> str | None:
    if re.fullmatch(r'\d+', tok):
        return tok
    m = re.fullmatch(r'(\d+)\.(\d+)', tok)
    if m:
        num = int(m.group(1) + m.group(2))
        den = 10 ** len(m.group(2))
        return f'{num} / {den}'
    return None


def mk_not(f):
    if isinstance(f, bool):
        return not f
    return ('not', f)


def mk_nary(op, fs):
    unit, zero = (True, False) if op == 'and' else (False, True)
    out = []
    for f in fs:
        if f is zero:
            return zero
        if f is not unit:
            out.append(f)
    if not out:
        return unit
    return out[0] if len(out) == 1 else (op, out)


def mk_iff(f, g):
    if isinstance(f, bool):
        return g if f else mk_not(g)
    if isinstance(g, bool):
        return f if g else mk_not(f)
    return ('iff', f, g)


def mk_ite(c, a, b):
    if isinstance(c, bool):
        return a if c else b
    return mk_nary('or', [mk_nary('and', [c, a]), mk_nary('and', [mk_not(c), b])])


def render(f) -> str:
    if f is True:
        return 'True'
    if f is False:
        return 'False'
    tag = f[0]
    if tag in ('atom', 'real'):
        return f[1]
    if tag == 'bvar':
        return f[1]
    if tag == 'not':
        return f'(¬ {render(f[1])})'
    if tag == 'iff':
        return f'({render(f[1])} ↔ {render(f[2])})'
    sym = ' ∧ ' if tag == 'and' else ' ∨ '
    return '(' + sym.join(render(g) for g in f[1]) + ')'


def is_real(x) -> bool:
    return isinstance(x, tuple) and x[0] == 'real'


class Translator:
    """Translate an SMT-LIB script under an assignment of (some of) its Boolean
    variables; the others stay `Prop` variables."""

    def __init__(self, script):
        self.script = script
        self.reals: dict[str, str] = {}
        self.bools: dict[str, str] = {}
        self.asserts = []
        for cmd in script:
            if not isinstance(cmd, list) or not cmd:
                continue
            if cmd[0] == 'declare-fun':
                name, params, sort = cmd[1], cmd[2], cmd[3]
                if params:
                    raise Gap('uninterpreted function')
                if sort == 'Real':
                    self.reals[name] = f'x{len(self.reals)}'
                elif sort == 'Bool':
                    self.bools[name] = f'b{len(self.bools)}'
                else:
                    raise Gap(f'sort {sort}')
            elif cmd[0] == 'define-fun':
                raise Gap('define-fun')
            elif cmd[0] == 'assert':
                self.asserts.append(cmd[1])
            elif cmd[0] not in ('set-info', 'set-logic', 'set-option', 'check-sat', 'exit'):
                raise Gap(f'command {cmd[0]}')

    def term(self, e, env, assign):
        if isinstance(e, str):
            if e in env:
                return env[e]
            if e in self.reals:
                return ('real', self.reals[e])
            if e in self.bools:
                return assign.get(e, ('bvar', self.bools[e]))
            if e == 'true':
                return True
            if e == 'false':
                return False
            r = rat(e)
            if r is not None:
                return ('real', f'({r} : ℝ)')
            raise Gap(f'unknown symbol {e}')
        head, args = e[0], e[1:]
        if head == 'let':
            inner = dict(env)
            for name, val in args[0]:
                inner[name] = self.term(val, env, assign)
            return self.term(args[1], inner, assign)
        xs = [self.term(a, env, assign) for a in args]
        if head in ('and', 'or'):
            return mk_nary(head, xs)
        if head == 'not':
            return mk_not(xs[0])
        if head == '=>':
            f = xs[-1]
            for a in reversed(xs[:-1]):
                f = mk_nary('or', [mk_not(a), f])
            return f
        if head == 'xor':
            f = xs[0]
            for g in xs[1:]:
                f = mk_not(mk_iff(f, g))
            return f
        if head == 'ite':
            c, a, b = xs
            if is_real(a):
                if isinstance(c, bool):
                    return a if c else b
                return ('real', f'(if {render(c)} then {a[1]} else {b[1]})')
            return mk_ite(c, a, b)
        rs = [x[1] if is_real(x) else None for x in xs]
        if head in ('=', 'distinct') and not all(is_real(x) for x in xs):
            if head == 'distinct' and len(xs) == 2:
                return mk_not(mk_iff(xs[0], xs[1]))
            if head == '=':
                return mk_nary('and', [mk_iff(a, b) for a, b in zip(xs, xs[1:])])
            raise Gap('Boolean distinct')
        if None in rs:
            raise Gap(f'Boolean argument to {head}')
        if head in ('+', '*'):
            return ('real', '(' + f' {head} '.join(rs) + ')')
        if head == '-':
            return ('real', f'(-{rs[0]})' if len(rs) == 1 else '(' + ' - '.join(rs) + ')')
        if head == '/':
            return ('real', '(' + ' / '.join(rs) + ')')
        if head in ('<', '<=', '>', '>=', '=', 'distinct'):
            if head == 'distinct':
                return mk_nary('and', [('atom', f'{a} ≠ {b}')
                                       for i, a in enumerate(rs) for b in rs[i + 1:]])
            op = {'<': '<', '<=': '≤', '>': '>', '>=': '≥', '=': '='}[head]
            return mk_nary('and', [('atom', f'{a} {op} {b}') for a, b in zip(rs, rs[1:])])
        raise Gap(f'operator {head}')

    def body(self, assign):
        return mk_nary('and', [self.term(a, {}, assign) for a in self.asserts])

    def goal(self, body, with_bools: bool) -> str:
        binders = ''
        if self.reals:
            binders += ' (' + ' '.join(self.reals.values()) + ' : ℝ)'
        if with_bools and self.bools:
            binders += ' (' + ' '.join(self.bools.values()) + ' : Prop)'
        prop = f'¬ {render(body)}' if isinstance(body, tuple) and body[0] in ('and', 'or') \
            else f'¬ ({render(body)})'
        return f'∀{binders}, {prop}' if binders else prop

    def cases(self, max_bools: int):
        """The goals of the instance: one per assignment of its Boolean
        variables whose body does not fold to `False`, and the number of
        assignments that fold to `False`."""
        names = list(self.bools)
        if len(names) > max_bools:
            raise Gap(f'{len(names)} Boolean variables')
        goals, folded = [], 0
        for bits in range(2 ** len(names)):
            assign = {n: bool(bits >> i & 1) for i, n in enumerate(names)}
            b = self.body(assign)
            if b is False:
                folded += 1
            else:
                goals.append(self.goal(b, False))
        return goals, folded


# ---------------------------------------------------------------- corpus


def corpus_term(b) -> str:
    op = b['op']
    if op == 'atom':
        mons = []
        for exps, c in b['terms']:
            factors = [f'x{i}' if e == 1 else f'x{i} ^ {e}' for i, e in enumerate(exps) if e]
            mons.append(' * '.join([f'({c} : ℝ)'] + factors))
        lhs = ' + '.join(mons) if mons else '(0 : ℝ)'
        cmp = {'lt': '<', 'le': '≤', 'gt': '>', 'ge': '≥', 'eq': '=', 'ne': '≠'}[b['cmp']]
        return f'({lhs} {cmp} 0)'
    if op == 'not':
        return f'(¬ {corpus_term(b["arg"])})'
    sym = {'and': ' ∧ ', 'or': ' ∨ ', 'iff': ' ↔ '}[op]
    return f'({corpus_term(b["left"])}{sym}{corpus_term(b["right"])})'


def corpus_smt(b) -> str:
    op = b['op']
    if op == 'atom':
        mons = []
        for exps, c in b['terms']:
            fs = [f'x{i}' for i, e in enumerate(exps) for _ in range(e)]
            cs = str(c) if c >= 0 else f'(- {-c})'
            mons.append(f'(* {cs} {" ".join(fs)})' if fs else cs)
        lhs = f'(+ {" ".join(mons)} 0)' if mons else '0'
        cmp = {'lt': '<', 'le': '<=', 'gt': '>', 'ge': '>=', 'eq': '=', 'ne': 'distinct'}[b['cmp']]
        return f'({cmp} {lhs} 0)'
    if op == 'not':
        return f'(not {corpus_smt(b["arg"])})'
    head = '=' if op == 'iff' else op
    return f'({head} {corpus_smt(b["left"])} {corpus_smt(b["right"])})'


# ---------------------------------------------------------------- selection


def select(smtlib: Path):
    out = []
    for fam, count in FAMILIES:
        files = sorted((p.stat().st_size, str(p.relative_to(smtlib)), p)
                       for p in (smtlib / fam).rglob('*.smt2'))
        for size, rel, p in files[:count]:
            out.append({'family': fam, 'name': rel, 'bytes': size, 'path': str(p),
                        'sha256': hashlib.sha256(p.read_bytes()).hexdigest()})
    # The smallest hycomp instances are unsat on their Boolean structure
    # alone; this slice takes the smallest ones whose cases do not all fold.
    files = sorted((p.stat().st_size, str(p.relative_to(smtlib)), p)
                   for p in (smtlib / 'hycomp').rglob('*.smt2'))
    taken = {o['name'] for o in out}
    count = 0
    for size, rel, p in files:
        if count == ARITH_HYCOMP:
            break
        if rel in taken:
            continue
        try:
            goals, _ = Translator(parse(p.read_text())).cases(MAX_BOOLS)
        except Gap:
            continue
        if goals:
            count += 1
            out.append({'family': 'hycomp-arith', 'name': rel, 'bytes': size, 'path': str(p),
                        'sha256': hashlib.sha256(p.read_bytes()).hexdigest()})
    return out


def prepare(inst, work: Path):
    """Write the Lean proposition and SMT-LIB input; return the record."""
    stem = re.sub(r'[^A-Za-z0-9._-]', '_', inst['name'])
    rec = dict(inst)
    if inst['family'] == 'corpus':
        smt = work / f'{stem}.smt2'
        decls = ''.join(f'(declare-fun x{i} () Real)\n' for i in range(inst['arity']))
        smt.write_text(f'(set-logic QF_NRA)\n{decls}(assert {corpus_smt(inst["body"])})\n(check-sat)\n')
        binders = ' '.join(f'x{i}' for i in range(inst['arity']))
        prop = f'∀ ({binders} : ℝ), ¬ {corpus_term(inst["body"])}'
        rec['smt'] = str(smt)
        del rec['body']
    else:
        rec['smt'] = inst['path']
        text = Path(inst['path']).read_text()
        st = re.search(r':status (sat|unsat|unknown)', text)
        rec['status'] = st.group(1) if st else None
        try:
            tr = Translator(parse(text))
            goals, folded = tr.cases(MAX_BOOLS)
        except Gap as g:
            rec['translation'] = f'gap: {g}'
            return rec, None
        rec['booleans'] = len(tr.bools)
        rec['folded'] = folded
        if any(len(g) > MAX_CHARS for g in goals):
            rec['translation'] = f'gap: goal over {MAX_CHARS} characters'
            return rec, None
        if not goals:
            rec['translation'] = 'ok'
            rec['cases'] = 0
            return rec, None
        prop = '\n'.join(goals)
    rec['translation'] = 'ok'
    rec['cases'] = prop.count('\n') + 1
    lean = work / f'{stem}.prop'
    lean.write_text(prop + '\n')
    rec['prop'] = str(lean)
    return rec, lean


# ---------------------------------------------------------------- running


def bounded(cmd, timeout, cwd=ROOT):
    """Run `cmd` in its own session; on timeout kill that session's process
    group (its recorded id), which holds the measured process and any
    descendant that stays in the group. Returns `(stdout, stderr, timed_out)`,
    with the output produced before the kill."""
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                         cwd=cwd, start_new_session=True)
    try:
        out, err = p.communicate(timeout=timeout)
        return out, err, False
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, 9)
        try:
            out, err = p.communicate(timeout=30)
        except subprocess.TimeoutExpired:
            out, err = '', 'output pipe still open after the kill'
        return out, err, True


def run_z3(smt: str, timeout: int, cpu: int):
    t0 = time.monotonic()
    stdout, _, timed_out = bounded(['taskset', '-c', str(cpu), 'z3', f'-T:{timeout}', smt],
                                   timeout + 10)
    out = 'timeout' if timed_out else (stdout.strip().splitlines() or ['error'])[0]
    if out not in ('sat', 'unsat', 'unknown'):
        out = 'timeout' if 'timeout' in out else 'error'
    return out, time.monotonic() - t0


def run_nra(prop: Path, cases: int, timeout: int, cpu: int, tree: Path = ROOT):
    """Elaborate every case of an instance in one process of the build in
    `tree`; the instance is proved when every case is, and refuted when any
    case has a counterexample. `rss_kb` is the process's peak resident set."""
    exe = tree / '.lake/build/bin/hexcoverings_sweep'
    rss = Path(f'{prop}.{cpu}.rss')
    # Soft limit only; prlimit refuses a cap above an inherited hard limit.
    limit = ['prlimit', f'--as={MEM_GB << 30}:', '--'] if MEM_GB else []
    cmd = ['/usr/bin/time', '-f', '%M', '-o', str(rss), *limit,
           'lake', 'env', 'taskset', '-c', str(cpu), str(exe), str(prop)]
    t0 = time.monotonic()
    stdout, stderr, timed_out = bounded(cmd, timeout, cwd=tree)
    wall = time.monotonic() - t0
    res = []
    for line in stdout.splitlines():
        try:
            res.append(json.loads(line))
        except json.JSONDecodeError:
            pass  # not a result, or a line cut short by the kill
    agg = {'wall_s': wall, 'cases_done': len(res), 'timed_out': timed_out, 'mem_gb': MEM_GB,
           'elab_ns': sum(r['elab_ns'] for r in res),
           'kernel_ns': sum(r['kernel_ns'] for r in res)}
    if any('laplace' in r for r in res):
        agg['laplace'] = [r.get('laplace', []) for r in res]
    try:
        agg['rss_kb'] = int(rss.read_text().split()[-1])
    except (OSError, ValueError, IndexError):
        pass
    rss.unlink(missing_ok=True)
    other = [r for r in res if r['outcome'] != 'proved']
    oom = MEM_GB and any(m in stderr.lower() for m in
                         ('cannot allocate memory', 'out of memory', 'bad_alloc'))
    if any(r['outcome'] == 'counterexample' for r in res):
        agg['outcome'] = 'counterexample'
    elif len(res) < cases and oom:
        agg.update(outcome='memory', reason=stderr[-2000:])
    elif other:
        agg.update(outcome='declined', reason=other[0]['reason'])
    elif timed_out:
        agg['outcome'] = 'timeout'
    elif len(res) < cases:
        agg.update(outcome='crash', reason=(stderr or stdout)[-2000:])
    else:
        agg['outcome'] = 'proved'
    return agg


def one(rec, lean, timeout, cpus, tree=ROOT):
    cpu = cpus.take()
    try:
        rec['cpu'], rec['host'] = cpu, context(cpu)
        rec['z3'], rec['z3_s'] = run_z3(rec['smt'], timeout, cpu)
        if rec['translation'] != 'ok':
            rec['outcome'] = 'untranslated'
        elif lean is None:
            rec['outcome'] = 'folded'
        else:
            rec.update(run_nra(lean, rec['cases'], timeout, cpu, tree))
        return rec
    finally:
        cpus.give(cpu)


class Cpus:
    """Automatically selected CPUs (`scripts/bench/idle_core.py`), one per
    concurrent job, never two jobs on one CPU."""

    def __init__(self):
        import threading
        self.lock = threading.Lock()
        self.held: set[int] = set()

    def take(self) -> int:
        from scripts.bench import idle_core
        with self.lock:
            cpu = idle_core.pick(frozenset(idle_core.AVOID | self.held))
            self.held.add(cpu)
            return cpu

    def give(self, cpu: int):
        with self.lock:
            self.held.discard(cpu)


def context(cpu: int) -> dict:
    """Host activity when a job starts, retained as context."""
    from scripts.bench import idle_core
    busy = idle_core.busy_by_cpu()
    top = subprocess.run(['ps', '-eo', 'pcpu,comm', '--sort=-pcpu', '--no-headers'],
                         capture_output=True, text=True).stdout.splitlines()[:5]
    return {'load': os.getloadavg(), 'cpu_busy': busy.get(cpu), 'top': [t.strip() for t in top]}


def instances(smtlib: Path, work: Path):
    work.mkdir(parents=True, exist_ok=True)
    insts = select(smtlib)
    for line in CORPUS.read_text().splitlines():
        c = json.loads(line)
        insts.append({'family': 'corpus', 'name': c['case'], 'arity': c['arity'],
                      'body': c['body'], 'status': c['verdict']})
    return [prepare(i, work) for i in insts]


def pairs(args):
    """Paired before/after runs: for each named instance and trial, both
    builds run back to back on one pinned CPU, `AB` on even trials and `BA` on
    odd ones. Every completed run is recorded."""
    trees = {'A': Path(args.base), 'B': Path(args.cand)}
    keep = set(Path(args.names).read_text().split())
    jobs = [(rec, lean) for rec, lean in instances(Path(args.smtlib), Path(args.work))
            if rec['name'] in keep and lean is not None]
    cpus = Cpus()

    def pair(trial, rec, lean):
        cpu = cpus.take()
        try:
            order = 'AB' if trial % 2 == 0 else 'BA'
            host = context(cpu)
            out = []
            for arm in order:
                r = run_nra(lean, rec['cases'], args.timeout, cpu, trees[arm])
                r.update(trial=trial, order=order, arm=arm, cpu=cpu, host=host,
                         family=rec['family'], name=rec['name'])
                out.append(r)
            return out
        finally:
            cpus.give(cpu)

    with Path(args.out).open('a') as fh, cf.ThreadPoolExecutor(args.jobs) as pool:
        futs = [pool.submit(pair, t, rec, lean)
                for t in range(args.trials) for rec, lean in jobs]
        for f in cf.as_completed(futs):
            for r in f.result():
                r.pop('reason', None)
                fh.write(json.dumps(r, sort_keys=True) + '\n')
            fh.flush()


def run(args):
    out = Path(args.out)
    jobs = instances(Path(args.smtlib), Path(args.work))
    done = set()
    if out.exists():
        done = {json.loads(l)['name'] for l in out.read_text().splitlines() if l.strip()}
    todo = [j for j in jobs if j[0]['name'] not in done]
    if args.names:
        keep = set(Path(args.names).read_text().split())
        todo = [j for j in todo if j[0]['name'] in keep]
    print(f'{len(jobs)} instances, {len(todo)} to run', file=sys.stderr)
    cpus = Cpus()
    with out.open('a') as fh, cf.ThreadPoolExecutor(args.jobs) as pool:
        futs = [pool.submit(one, rec, lean, args.timeout, cpus, Path(args.tree))
                for rec, lean in todo]
        for f in cf.as_completed(futs):
            rec = f.result()
            fh.write(json.dumps(rec, sort_keys=True) + '\n')
            fh.flush()
            print(rec['family'], rec['name'], rec['outcome'], rec['z3'], file=sys.stderr)


# ---------------------------------------------------------------- summary

CAUSES = [
    ('detSize budget', r'projection determinant budget'),
    ('degree budget', r'projection degree budget|limit degree ='),
    ('cell budget', r'cell budget'),
    ('sample budget', r'sample budget|limit samplesPerLevel ='),
    ('heartbeats', r'maximum number of heartbeats'),
    ('depth fuel', r'depth fuel'),
    ('undetermined at full sample', r'undetermined formula'),
    ('certificate export', r'export failed|rejected'),
    ('Boolean variables', r'neither real nor a hypothesis'),
    ('reification', r'.'),
]


def cause(r) -> str:
    o = r['outcome']
    if o == 'untranslated':
        return 'translation: ' + r['translation'].removeprefix('gap: ').split(' ')[0]
    if o == 'timeout':
        return 'timeout'
    if o == 'crash':
        return 'crash'
    if o != 'declined':
        return o
    msg = r.get('reason', '')
    for name, pat in CAUSES:
        if re.search(pat, msg):
            return name
    return 'other'


def summarize(args):
    rows = [json.loads(l) for l in Path(args.results).read_text().splitlines() if l.strip()]
    from collections import Counter, defaultdict
    by = defaultdict(Counter)
    for r in rows:
        by[r['family']][cause(r)] += 1
    total = Counter()
    for fam, c in sorted(by.items()):
        total.update(c)
        print(fam, sum(c.values()), dict(c.most_common()))
    print('all', sum(total.values()), dict(total.most_common()))
    bad = [r['name'] for r in rows
           if (r['outcome'] in ('proved', 'folded') and r['z3'] == 'sat')
           or (r['outcome'] == 'counterexample' and r['z3'] == 'unsat')]
    partial = [r['name'] for r in rows if r.get('timed_out') and r['outcome'] != 'timeout']
    print('decided or declined before the budget ran out on other cases:', partial)
    print('disagreements with z3:', bad)


def gib(text: str) -> int:
    n = int(text)
    if not 0 <= n <= 1 << 20:
        raise argparse.ArgumentTypeError('expected 0 (no limit) to 1048576 GiB')
    return n


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    r = sub.add_parser('run')
    r.add_argument('--smtlib', required=True)
    r.add_argument('--work', required=True)
    r.add_argument('--out', required=True)
    r.add_argument('--timeout', type=int, default=60)
    r.add_argument('--jobs', type=int, default=8)
    r.add_argument('--mem-gb', type=gib, default=MEM_GB,
                   help='address-space limit per nra process in GiB, 0 for none')
    r.add_argument('--names', help='file of instance names to run (default: all)')
    r.add_argument('--tree', default=str(ROOT), help='built tree whose nra is run')
    r.add_argument('--max-chars', type=int, default=MAX_CHARS,
                   help='longest goal translated (default %(default)s)')
    s = sub.add_parser('summarize')
    s.add_argument('results')
    q = sub.add_parser('pairs')
    q.add_argument('--smtlib', required=True)
    q.add_argument('--work', required=True)
    q.add_argument('--out', required=True)
    q.add_argument('--base', required=True, help='built tree of arm A')
    q.add_argument('--cand', required=True, help='built tree of arm B')
    q.add_argument('--names', required=True)
    q.add_argument('--trials', type=int, default=3)
    q.add_argument('--timeout', type=int, default=600)
    q.add_argument('--jobs', type=int, default=8)
    q.add_argument('--mem-gb', type=gib, default=MEM_GB,
                   help='address-space limit per nra process in GiB, 0 for none')
    q.add_argument('--max-chars', type=int, default=MAX_CHARS,
                   help='longest goal translated (default %(default)s)')
    a = ap.parse_args()
    globals()['MEM_GB'] = getattr(a, 'mem_gb', MEM_GB)
    globals()['MAX_CHARS'] = getattr(a, 'max_chars', MAX_CHARS)
    {'run': run, 'summarize': summarize, 'pairs': pairs}[a.cmd](a)


if __name__ == '__main__':
    main()
