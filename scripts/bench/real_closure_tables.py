#!/usr/bin/env python3
"""Collect the Phase-4 tower tables from `hexrealclosure_tables`.

Subcommands, each writing a new directory outside the checkout:

* `records DEST`: the untimed functional and size record of every case.
* `timings DEST --plan compare|stages`: lean-bench fixed runs on one leased
  CPU, trial-major. `compare` runs each case's backend arms adjacently and
  reverses their order on odd rounds (AB/BA, or ABC/CBA). `stages` runs every
  separated stage of each case, reversing the stage order on odd rounds.
* `counts DEST`: builds a counts-only executable from the same generated C
  and the response file that reproduces the ordinary executable, then runs
  one ordinary and one instrumented process per case, on the whole-line
  route of `distinct10` and for each exercise. Both must print the same
  functional record; the counters bracket one complete native root
  computation, or the exercised operation. Under the standard policy every
  kind must count in each run `EXERCISED` names for it that the capture
  includes, and every operand family in `OPERANDS_EXERCISED` likewise.
  Lake writes the response file only when it links the executable; one
  restored from the shared artifact cache has none, so a capture needs a
  fresh link or the response file kept from the gate's link.
* `kernel DEST`: fresh `lake env lean` processes elaborating `rational_root%`
  modules, with profiler totals for elaboration and kernel type checking.
* `signatures DEST`: the depth-1..3 context-signature literals and how each
  extends its parent's (`RealClosureSignatures.lean`).
* `paired DEST --before EXE --after EXE ...`: adjacent runs of two frozen
  executables on each case and stage, alternating AB/BA.
* `analyze DEST... --output FILE`: medians, ranges and within-round ratios.

Every completed or failed observation is retained; nothing is retried.
Host load is recorded as context. Counters are not timings.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import statistics
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench.cpu_lease import cpu_lease
from scripts.bench.build_nested_normalization_counts import digest, recipe
from scripts.bench import meti_counts

TARGET = 'hexrealclosure_tables'
BINARY = ROOT / '.lake/build/bin' / TARGET
PREFIX = 'Hex.RealClosure.Tables'

RATIONAL = ['realcount0', 'realcount2', 'realcount4', 'realcount6', 'realcount8',
            'nondyadic2', 'nondyadic4', 'nondyadic6', 'nondyadic8', 'distinct10', 'distinct12']
TOWER = ['algebraic1', 'algebraic2', 'algebraic3', 'algebraic4', 'depth1', 'depth2', 'depth3', 'height1000']
CASES = RATIONAL + TOWER
# Separated stages are timed on a subset whose roots exercise singleton,
# bisected and complete-fallback cells, algebraic coefficients and depth.
STAGE_CASES = ['realcount4', 'realcount8', 'nondyadic4', 'nondyadic8', 'distinct10',
               'algebraic2', 'algebraic4', 'depth1', 'depth2', 'depth3']
STAGES = ['complete', 'yun', 'isolate', 'prepare', 'queries', 'bkr', 'replay', 'dagreplay',
          'dagforward', 'dagcycle', 'serialize', 'child', 'coeffsigns']

# Declarations counted at entry (or, for loops, at each tail iteration).
# Categories nest and overlap: never add them. Rational coefficient signs
# (`Sturm.orderSign`) are inlined at every use and have no entry to count;
# root sorting compares Thom words directly rather than through
# `Descriptor.compare`. Root comparisons that fall through to the
# common-product comparison enter `Descriptor.buildComparison`, which
# re-encodes both roots on the common product through
# `Descriptor.buildReencoding`. The MetiTarski kinds of the generic, Euclidean
# and `RationalFn` gcds (`xgcd`, `pseudoGcd` and the `With` variants) are
# entered by no tower-table run and are not counted here.
UNUSED = {'Hex_DensePoly_xgcd', 'Hex_DensePoly_pseudoGcd', 'Hex_DensePoly_gcdWithImpl',
          'Hex_DensePoly_xgcdWithImpl', 'Hex_DensePoly_xgcdLeftWithImpl'}
WORKERS = {name: kind for name, kind in meti_counts.WORKERS.items() if name not in UNUSED}
WORKERS.update({
    # Yun's monic gcd and element inversion run the `Scaled` gcds, which
    # reuse the reciprocal from the last division. A tail call of the
    # extended-gcd loop re-enters at its loop label, so its entry count is
    # the number of extended-gcd runs.
    'Hex_RealClosure_Scaled_gcd': ('poly_gcd', False),
    'Hex_RealClosure_Scaled_gcdInv': ('poly_gcd', False),
    'Hex_RealClosure_Scaled_gcdAux': ('gcd_loop_tests', True),
    'Hex_RealClosure_Scaled_gcdAuxInv': ('gcd_loop_tests', True),
    'Hex_RealClosure_Scaled_xgcdLeftAux': ('poly_xgcd_left', False),
    'Hex_RealClosure_Scaled_xgcdLeftAuxInv': ('poly_xgcd_left', False),
    # `find?` tests its dyadic candidates inline; `candidate?`/`check` only
    # state the accepted condition, so a search is the observable unit.
    'Hex_RealClosure_Bounds_find_x3f': ('bound_searches', False),
    # `Frontier.advance?` splits each selected cell once through `split?`.
    'Hex_RealClosure_Bisection_Frontier_split_x3f': ('cell_bisections', False),
    'Hex_RealClosure_Isolation_Whole_prepare_x3f': ('whole_line_preparations', False),
    # Compiled completion (`Route.completeImpl`) completes every cell through
    # `completeCellWith`, which shares one moment cache across the cells of a
    # head and enumerates unresolved cells through `buildRootsWith`.
    'Hex_RealClosure_Isolation_completeCellWith': ('completed_cells', False),
    'Hex_SignDet_Descriptor_buildRoots': ('bkr_enumerations', False),
    'Hex_SignDet_Descriptor_buildRootsWith': ('bkr_enumerations', False),
    'Hex_Sturm_prepare': ('sturm_prepares', False),
    # A Tarski certificate built without the moment cache.
    'Hex_Sturm_certifyPrepared': ('tarski_certificates', False),
    # A row's reduction and chain computed for the moment cache; rows found in
    # the cache are not counted.
    'Hex_SignDet_MomentCache_Entry_make': ('moment_cache_misses', False),
    'Hex_Sturm_certifyCountPrepared': ('count_queries', False),
    'Hex_SignDet_buildNode': ('bkr_nodes', False),
    'Hex_SignDet_buildNodeWith': ('bkr_nodes', False),
    'Hex_SignDet_solveScaled': ('bkr_scaled_solves', False),
    'Hex_Matrix_inverse_x3f': ('matrix_inverses', False),
    'Hex_RealClosure_Algebraic_Element_equal': ('algebraic_zero_tests', False),
    'Hex_RealClosure_Algebraic_Element_instDecidableEq': ('algebraic_zero_tests', False),
    'Hex_RealClosure_Algebraic_Element_inv': ('algebraic_inversions', False),
    'Hex_RealClosure_Algebraic_Element_inverseFactors': ('inverse_gcd_splits', False),
    'Hex_RealClosure_Algebraic_Context_adjoin': ('child_adjoins', False),
    'Hex_SignDet_Thom_compareSigns': ('thom_comparisons', False),
    'Hex_SignDet_RawDescriptor_check': ('descriptor_replays', False),
    'Hex_SignDet_Descriptor_buildSignsFrom': ('selected_sign_builds', False),
    'Hex_SignDet_Descriptor_buildComparison': ('common_product_comparisons', False),
    'Hex_SignDet_Descriptor_buildReencoding': ('reencodings', False),
})
KINDS = tuple(dict.fromkeys(kind for kind, _ in WORKERS.values()))

# Counter runs beyond the cases: the whole-line route, and two exercises of
# paths no case reaches (`Tables.lean`, `exercise`).
EXTRA_RUNS = {
    'distinct10-whole': ['counts', 'distinct10', 'whole'],
    'exercise-comparison': ['exercise', 'comparison'],
    'exercise-split': ['exercise', 'split'],
}
# Runs known to exercise each kind's counted path. A capture fails when a kind
# reads zero in one of them, so a refactor or an inlining that stops a counter
# from counting fails the capture instead of shrinking the table.
EXERCISED = {
    'poly_gcd': ['realcount8', 'exercise-comparison'],
    'poly_xgcd_left': ['algebraic2'],
    'gcd_loop_tests': ['realcount8', 'exercise-comparison'],
    'yun_loop_tests': ['realcount8'],
    'chain_loop_tests': ['realcount8'],
    'signed_chains': ['realcount8'],
    'bisection_nodes': ['realcount8'],
    'bkr_solves': ['realcount8'],
    'algebraic_sign_reads': ['algebraic2'],
    'algebraic_sign_poly': ['realcount8', 'algebraic2'],
    'bound_searches': ['realcount8'],
    'cell_bisections': ['realcount8'],
    'whole_line_preparations': ['distinct10-whole'],
    'completed_cells': ['realcount8'],
    'bkr_enumerations': ['distinct10', 'distinct10-whole'],
    'sturm_prepares': ['realcount8'],
    'tarski_certificates': ['realcount8', 'distinct10-whole'],
    'moment_cache_misses': ['nondyadic8', 'distinct10'],
    'count_queries': ['realcount8'],
    'bkr_nodes': ['realcount8', 'distinct10'],
    'bkr_scaled_solves': ['distinct10'],
    'matrix_inverses': ['realcount8'],
    'algebraic_zero_tests': ['algebraic2'],
    'algebraic_inversions': ['algebraic2'],
    'inverse_gcd_splits': ['exercise-split'],
    'child_adjoins': ['realcount8'],
    'thom_comparisons': ['distinct10'],
    'descriptor_replays': ['realcount8'],
    'selected_sign_builds': ['distinct10-whole'],
    'common_product_comparisons': ['exercise-comparison'],
    'reencodings': ['exercise-comparison'],
}



# GMP operation families and the runs in which each must record operands.
# No tower-table run calls the three wrapped bitwise functions (`mpz_and`,
# `mpz_ior`, `mpz_xor`), so no run is required to record that family.
OPERANDS_EXERCISED = {family: ['distinct10'] for family in
                      ['add', 'mul', 'div', 'shift', 'gcd', 'pow', 'cmp']}


def unexercised(rows, runs=None):
    """Each `(kind, run)` of `EXERCISED`, and each `(family, run)` of
    `OPERANDS_EXERCISED`, whose counter is absent or zero, restricted to the
    named runs when `runs` is given."""
    counters = {row['case']: row.get('counters', {}) for row in rows}
    selected = (lambda run: True) if runs is None else (lambda run: run in runs)
    missing = [(kind, run) for kind, runs_ in EXERCISED.items() for run in runs_
               if selected(run) and not counters.get(run, {}).get('counts', {}).get(kind)]
    return missing + [(family, run) for family, runs_ in OPERANDS_EXERCISED.items()
                      for run in runs_ if selected(run) and
                      not counters.get(run, {}).get('operands', {}).get(family, {}).get('calls')]


def instrument(source: str):
    """Run `meti_counts.instrument` with this table's workers.

    The MetiTarski archive pins `meti_counts.py` byte for byte, so its
    selector tables are rebound for the call rather than parameterised."""
    saved = meti_counts.WORKERS, meti_counts.KINDS
    meti_counts.WORKERS, meti_counts.KINDS = WORKERS, KINDS
    try:
        return meti_counts.instrument(source)
    finally:
        meti_counts.WORKERS, meti_counts.KINDS = saved


def now():
    return datetime.now(timezone.utc).isoformat()


def git(*arguments):
    return subprocess.check_output(['git', *arguments], cwd=ROOT, text=True).strip()


def fresh(destination: Path) -> Path:
    destination = destination.resolve()
    if destination == ROOT or ROOT in destination.parents:
        raise SystemExit('retain evidence outside the checkout')
    destination.mkdir(parents=True, exist_ok=False)
    return destination


def provenance(dirty_ok: bool, binary: bool = True):
    """Collector source and, unless the capture runs its own frozen
    executables, the checkout's built executable."""
    if git('status', '--porcelain') and not dirty_ok:
        raise SystemExit('measured source must be committed and clean')
    record = dict(source=git('rev-parse', 'HEAD'), dirty=bool(git('status', '--porcelain')),
                  platform=platform.platform(), python=sys.version,
                  lean_toolchain=(ROOT / 'lean-toolchain').read_text().strip(),
                  started_utc=now())
    if binary:
        record['binary_sha256'] = digest(BINARY)
    return record


def finish(log: 'Log'):
    """Mark the capture failed, after retaining every run, if any run failed."""
    failed = [item['name'] for item in log.record['commands'] if item.get('exit_code') != 0]
    log.record.update(status='failed' if failed else 'completed', failed=failed, ended_utc=now())
    log.save()
    if failed:
        raise SystemExit(f'{len(failed)} run(s) failed; all are retained')


class Log:
    """A manifest rewritten after every command, so failures are retained."""

    def __init__(self, destination: Path, record: dict):
        self.destination, self.record = destination, record
        record.setdefault('commands', [])
        self.save()

    def save(self):
        pending = self.destination / 'manifest.pending'
        pending.write_text(json.dumps(self.record, indent=2) + '\n')
        pending.replace(self.destination / 'manifest.json')

    def run(self, argv, name, timeout=3600, env=None):
        argv = [str(a) for a in argv]
        item = dict(name=name, argv=argv, started_utc=now(), load_before=list(os.getloadavg()))
        self.record['commands'].append(item)
        self.save()
        with (self.destination / f'{name}.stdout').open('w') as out, \
                (self.destination / f'{name}.stderr').open('w') as err:
            try:
                result = subprocess.run(argv, cwd=ROOT, stdout=out, stderr=err, timeout=timeout,
                                        env={**os.environ, 'LEAN_ABORT_ON_PANIC': '1', **(env or {})})
                item['exit_code'] = result.returncode
            except subprocess.TimeoutExpired:
                item['exit_code'] = None
                item['timed_out'] = True
        item.update(ended_utc=now(), load_after=list(os.getloadavg()))
        self.save()
        return item


def records(args):
    destination = fresh(args.destination)
    log = Log(destination, dict(schema=1, kind='records', **provenance(args.dirty_ok)))
    item = log.run([BINARY, 'emit'], 'emit', timeout=7200)
    log.record['status'] = 'completed' if item['exit_code'] == 0 else 'failed'
    log.save()


def arms_for(case: str, plan: str):
    if plan == 'stages':
        return STAGES
    # A trivial-route call takes tens of seconds at degree 10, so the distinct
    # family's trivial arms run as their own captures (`--cases`, `--arms`).
    if case in RATIONAL and not case.startswith('distinct'):
        return ['complete', 'trivial', 'canonical']
    return ['complete', 'canonical']


def timings(args):
    destination = fresh(args.destination)
    cases = args.cases.split(',') if args.cases else (
        STAGE_CASES if args.plan == 'stages' else CASES)
    cpu, lease = cpu_lease()
    affinity = os.sched_getaffinity(0)
    try:
        os.sched_setaffinity(0, {cpu})
        log = Log(destination, dict(schema=1, kind='timings', plan=args.plan, rounds=args.rounds,
                                    cases=cases, arms=args.arms or None, cpu=cpu,
                                    min_total_seconds=args.min_total_seconds,
                                    schedule='trial-major; arm order reversed on odd rounds',
                                    **provenance(args.dirty_ok)))
        for trial in range(args.rounds):
            for case in cases:
                arms = args.arms.split(',') if args.arms else arms_for(case, args.plan)
                order = arms if trial % 2 == 0 else list(reversed(arms))
                for position, arm in enumerate(order):
                    name = f'{trial:02d}-{case}-{arm}'
                    item = log.run([BINARY, 'run', f'{PREFIX}.{case}.{arm}', '--repeats', '1',
                                    '--min-total-seconds', args.min_total_seconds,
                                    '--export-file', destination / f'{name}.json'], name,
                                   timeout=args.timeout)
                    item.update(trial=trial, case=case, arm=arm, position=position)
                    log.save()
                    print(f'{name}: exit {item["exit_code"]}', flush=True)
        finish(log)
    finally:
        os.sched_setaffinity(0, affinity)
        lease.close()


def paired(args):
    """Adjacent before/after runs of frozen executables, alternating AB/BA."""
    if args.rounds <= 0 or args.rounds % 2:
        raise SystemExit('paired runs need a positive even number of rounds')
    destination = fresh(args.destination)
    binaries = {'before': Path(args.before).resolve(), 'after': Path(args.after).resolve()}
    cases, stages = args.cases.split(','), args.stages.split(',')
    if len(set(cases)) != len(cases) or len(set(stages)) != len(stages):
        raise SystemExit('a case or stage is named twice')
    cpu, lease = cpu_lease()
    affinity = os.sched_getaffinity(0)
    try:
        os.sched_setaffinity(0, {cpu})
        log = Log(destination, dict(
            schema=1, kind='paired', rounds=args.rounds, cases=cases, stages=stages, cpu=cpu,
            min_total_seconds=args.min_total_seconds,
            binaries={k: dict(path=str(v), sha256=digest(v), source=getattr(args, f'{k}_source'))
                      for k, v in binaries.items()},
            schedule='trial-major; before/after order reversed on odd rounds',
            **provenance(args.dirty_ok, binary=False)))
        for trial in range(args.rounds):
            for case in cases:
                for stage in stages:
                    order = ['before', 'after'] if trial % 2 == 0 else ['after', 'before']
                    for position, arm in enumerate(order):
                        name = f'{trial:02d}-{case}-{stage}-{arm}'
                        item = log.run([binaries[arm], 'run', f'{PREFIX}.{case}.{stage}',
                                        '--repeats', '1',
                                        '--min-total-seconds', args.min_total_seconds,
                                        '--export-file', destination / f'{name}.json'], name,
                                       timeout=args.timeout)
                        item.update(trial=trial, case=f'{case}.{stage}', arm=arm,
                                    position=position)
                        log.save()
                        print(f'{name}: exit {item["exit_code"]}', flush=True)
        finish(log)
    finally:
        os.sched_setaffinity(0, affinity)
        lease.close()


def module_sources():
    """Generated C artifact of every module, by mangled module name.

    With Lake's artifact cache the link inputs are cache artifacts, and the
    `ir/` traces in the build tree can describe an earlier build, so the
    current generated C is read from each module's own trace."""
    lib = ROOT / '.lake/build/lib/lean'
    sources = {}
    for trace in lib.rglob('*.trace'):
        outputs = json.loads(trace.read_text()).get('outputs')
        if not isinstance(outputs, dict) or 'c' not in outputs:
            continue
        parts = trace.relative_to(lib).with_suffix('').parts
        sources['_'.join(part.replace('_', '__') for part in parts)] = (
            '/'.join(parts), outputs['c'])
    return sources


def generated_c(argument: Path, sources):
    """The module and generated C of one Hex link object, or None for other
    objects. The module comes from the object's `initialize_Hex_<module>`
    symbol."""
    symbols = subprocess.run(['nm', '--defined-only', str(argument)], check=True,
                             capture_output=True, text=True).stdout
    names = set(re.findall(r'\binitialize_Hex_(\w+)$', symbols, re.M))
    if not names:
        return None
    if len(names) != 1 or next(iter(names)) not in sources:
        raise RuntimeError(f'cannot identify the module of {argument}')
    module, artifact = sources[next(iter(names))]
    # A cached object sits beside its C artifact; a locally built one has
    # the C under `ir/`. The recompilation below checks either choice.
    source = (argument.parent / artifact if argument.parent.name == 'artifacts'
              else ROOT / '.lake/build/ir' / f'{module}.c')
    if not source.is_file():
        raise RuntimeError(f'missing generated C for {module}: {source}')
    return module, source


def source_name(argument: Path) -> str:
    """The C source file name recorded in an object's symbol table."""
    table = subprocess.run(['readelf', '-sW', str(argument)], check=True,
                           capture_output=True, text=True).stdout
    names = re.findall(r'\sFILE\s+LOCAL\s+DEFAULT\s+ABS\s+(\S+\.c)$', table, re.M)
    if len(names) != 1:
        raise RuntimeError(f'expected one source file symbol in {argument}')
    return names[0]


def build_counts(destination: Path, log: Log, ordinary: Path):
    """Recompile Lake's generated C with entry counters and relink. Relinking
    the unmodified response file must reproduce `ordinary` byte for byte, so
    the response file describes the executable whose objects are replaced."""
    executable = BINARY
    rsp = executable.with_suffix('.rsp')
    arguments = shlex.split(rsp.read_text())
    linker = recipe(executable.with_suffix('.trace'))[0]
    # The resolved targets of the regular-file object and archive arguments
    # are hashed before the control link, and the same targets are hashed
    # again after the instrumented one; a capture fails if any digest
    # changed. This does not detect a change reverted between the two checks
    # or an argument symlink retargeted after the first.
    inputs = {str(Path(a).resolve()): digest(Path(a)) for a in arguments
              if Path(a).is_file() and a.endswith(('.o.export', '.o', '.a'))}
    relinked = destination / 'relinked'
    subprocess.run([linker, '-o', relinked] + arguments, check=True)
    if digest(relinked) != digest(ordinary):
        raise RuntimeError(f'{rsp} does not reproduce the ordinary executable')
    relinked.unlink()
    template = recipe(ROOT / '.lake/build/ir/HexRealClosure/Tables.c.o.export.trace')
    sources_in = [i for i, a in enumerate(template) if a.endswith('.c')]
    if len(sources_in) != 1:
        raise RuntimeError('expected one generated C source in compiler recipe')

    def compile_c(source: Path, target: Path):
        command = list(template)
        command[command.index('-o') + 1] = str(target)
        command[sources_in[0]] = str(source)
        subprocess.run(command, check=True)

    sources = module_sources()
    objects = []
    for index, argument in enumerate(arguments):
        path = Path(argument)
        if not argument.endswith(('.o', '.o.export')) or not path.is_file():
            continue
        resolved = generated_c(path, sources)
        if resolved is None:
            continue
        module, original = resolved
        changed, functions = instrument(original.read_text())
        if not functions:
            continue
        # Both compilations use the source file name recorded in the linked
        # object. The unmodified C must reproduce that object byte for byte,
        # so the instrumented object differs only by the inserted calls.
        scratch = destination / str(index)
        scratch.mkdir()
        unmodified, copied = scratch / 'unmodified', scratch / 'instrumented'
        unmodified.mkdir()
        copied.mkdir()
        name = source_name(path)
        shutil.copyfile(original, unmodified / name)
        check, target = unmodified / 'object.o', destination / f'{index}.o'
        compile_c(unmodified / name, check)
        if digest(check) != inputs[str(path.resolve())]:
            raise RuntimeError(f'generated C of {module} does not reproduce {argument}')
        (copied / name).write_text(changed)
        compile_c(copied / name, target)
        arguments[index] = str(target)
        objects.append(dict(module=module, input_sha256=digest(original),
                            object_sha256=inputs[str(path.resolve())], functions=functions))
    found = {f['kind'] for o in objects for f in o['functions']}
    labels = destination / 'labels.h'
    labels.write_text('#define HEX_METI_KINDS ' + ','.join(map(json.dumps, KINDS)) + '\n')
    observer = ROOT / 'scripts/bench/ffi/tables_counts.c'
    observer_object = destination / 'observer.o'
    example = recipe(ROOT / '.lake/build/ir/HexRealClosure/Tables.c.o.export.trace')
    include = example[example.index('-I') + 1]
    subprocess.run([shutil.which('cc'), '-c', '-o', observer_object, observer, '-include', labels,
                    '-I', include, '-fPIC', '-O3', '-std=c11'], check=True)
    arguments.append(str(observer_object))
    for symbol in ['lean_nat_gcd', 'lean_io_prim_handle_put_str'] + GMP_WRAPPED:
        arguments.append('-Wl,--wrap=' + symbol)
    binary = destination / 'tables-counts'
    subprocess.run([linker, '-o', binary] + arguments, check=True)
    for path, checksum in inputs.items():
        if digest(Path(path)) != checksum:
            raise RuntimeError(f'link input changed: {path}')
    log.record.update(instrumented_kinds=sorted(found), missing_kinds=sorted(set(KINDS) - found),
                      objects=objects, observer_sha256=digest(observer),
                      diagnostic_sha256=digest(binary))
    log.save()
    return binary


# GMP arithmetic and comparison entry points of the Lean runtime whose integer
# operand sizes `tables_counts.c` records. The runtime calls them for natural
# numbers of 2^63 and above, integers outside -2^31 .. 2^31 - 1, and some
# smaller operands (its `Nat` gcd always does).
GMP_WRAPPED = ['__gmpz_' + name for name in [
    'add', 'sub', 'add_ui', 'sub_ui', 'mul', 'mul_si', 'mul_ui', 'divexact', 'tdiv_q',
    'tdiv_r', 'tdiv_qr', 'tdiv_q_ui', 'mul_2exp', 'tdiv_q_2exp', 'fdiv_q_2exp',
    'fdiv_r_2exp', 'pow_ui', 'powm', 'and', 'ior', 'xor', 'gcd', 'gcdext', 'cmp', 'cmp_si',
    'cmp_ui']]
OPERAND_FAMILIES = ['add', 'mul', 'div', 'shift', 'gcd', 'pow', 'bitwise', 'cmp']


def parse_counts(stderr: str):
    """The entry counters and the operand-size record of one counted run."""
    events = [line for line in stderr.splitlines() if line.startswith('METI ')]
    if (len(events) != 4 or events[:2] != ['METI BEGIN', 'METI END'] or
            not events[2].startswith('METI COUNTERS ') or
            not events[3].startswith('METI OPERANDS ')):
        raise RuntimeError('incomplete counter region')
    record = json.loads(events[2].removeprefix('METI COUNTERS '))
    if record['valid'] is not True or set(record['counts']) != set(KINDS):
        raise RuntimeError('invalid counter record')
    sizes = json.loads(events[3].removeprefix('METI OPERANDS '))
    if sizes['valid'] is not True or list(sizes['families']) != OPERAND_FAMILIES:
        raise RuntimeError('invalid operand record')
    record['operands'] = sizes['families']
    return record


def counts(args):
    destination = fresh(args.destination)
    policy = ['whole'] if args.whole else []
    log = Log(destination, dict(schema=1, kind='counts', kinds=list(KINDS),
                                policy='whole' if args.whole else 'standard',
                                **provenance(args.dirty_ok)))
    ordinary = destination / 'ordinary'
    shutil.copy2(BINARY, ordinary)
    if digest(ordinary) != log.record['binary_sha256']:
        raise SystemExit('the executable changed after provenance was recorded')
    diagnostic = build_counts(destination, log, ordinary)
    cases = args.cases.split(',') if args.cases else CASES
    runs = {case: ['counts', case, *policy] for case in cases}
    if not args.cases and not args.whole:
        runs.update(EXTRA_RUNS)
    log.record['rows'] = []
    for case, command in runs.items():
        control = log.run([ordinary, *command], f'ordinary-{case}')
        observed = log.run([diagnostic, *command], f'counted-{case}')
        row = dict(case=case, ordinary_exit=control['exit_code'], counted_exit=observed['exit_code'])
        if control['exit_code'] == 0 and observed['exit_code'] == 0:
            same = ((destination / f'ordinary-{case}.stdout').read_text() ==
                    (destination / f'counted-{case}.stdout').read_text())
            row.update(record_identical=same,
                       counters=parse_counts((destination / f'counted-{case}.stderr').read_text()))
        log.record['rows'].append(row)
        log.save()
    # `EXERCISED` describes the standard policy; any requested subset of its
    # runs must still exercise its paths.
    missing = [] if args.whole else unexercised(log.record['rows'], set(runs))
    log.record['unexercised'] = [list(pair) for pair in missing]
    valid = (not log.record['missing_kinds'] and not missing and
             all(row.get('record_identical') for row in log.record['rows']))
    log.record.update(status='completed' if valid else 'failed', ended_utc=now())
    log.save()
    if not valid:
        raise SystemExit('counts: a process failed, a record differed, a kind is missing '
                         'or a kind was not exercised')


KERNEL_DEGREES = [2, 4, 8, 16]


def kernel_module(degree: int) -> str:
    """A fresh module rebuilding the selected root 1 of `(X-1)...(X-degree)` in
    `(1/2, 3/2)` with `rational_root%`. Native production supplies only literal
    graph data; the reader's acceptance is checked by the ordinary kernel."""
    c = [1]
    for i in range(1, degree + 1):
        c = [-i * c[0]] + [c[k - 1] - i * c[k] for k in range(1, len(c))] + [c[-1]]
    coefficients = ', '.join(map(str, c))
    return '\n'.join([
        'import KernelReplay.RationalRoot',
        'open Hex Hex.SignDet Hex.RealClosure.Algebraic.KernelReplay.RationalRoot',
        '',
        'set_option profiler true',
        'set_option profiler.threshold 0',
        'set_option maxRecDepth 32768 in',
        'set_option maxHeartbeats 0 in',
        'def root : Descriptor Rat Nat Sturm.orderSign 7 :=',
        f'  rational_root% (⟨7, DensePoly.ofCoeffs #[{coefficients}], .finite (1/2),',
        '    .finite (3/2), [], []⟩ : RawDescriptor Rat Nat)', ''])


def profile_totals(text: str):
    """Sum Lean profiler lines by category, in milliseconds."""
    scale = {'s': 1000.0, 'ms': 1.0, 'µs': 1e-3, 'ns': 1e-6}
    totals = {}
    for line in text.splitlines():
        m = re.match(r'\s*(.+?) took ([0-9.]+)(ms|s|µs|ns)\s*$', line)
        if m:
            totals[m.group(1)] = totals.get(m.group(1), 0.0) + float(m.group(2)) * scale[m.group(3)]
    return totals


def kernel(args):
    """Fresh-process ordinary-kernel replay of rational selected roots."""
    destination = fresh(args.destination)
    cpu, lease = cpu_lease()
    affinity = os.sched_getaffinity(0)
    try:
        os.sched_setaffinity(0, {cpu})
        log = Log(destination, dict(schema=1, kind='kernel', degrees=KERNEL_DEGREES,
                                    rounds=args.rounds, cpu=cpu,
                                    schedule='trial-major; degree order reversed on odd rounds',
                                    **provenance(args.dirty_ok)))
        for degree in KERNEL_DEGREES:
            (destination / f'Replay{degree}.lean').write_text(kernel_module(degree))
        for trial in range(args.rounds):
            order = KERNEL_DEGREES if trial % 2 == 0 else list(reversed(KERNEL_DEGREES))
            for position, degree in enumerate(order):
                name = f'{trial:02d}-kernel{degree}'
                item = log.run(['lake', 'env', 'lean', destination / f'Replay{degree}.lean'], name,
                               timeout=args.timeout)
                totals = profile_totals((destination / f'{name}.stdout').read_text())
                item.update(trial=trial, case=f'kernel{degree}', arm='kernel', position=position,
                            elaboration_ms=totals.get('elaboration'),
                            type_checking_ms=totals.get('type checking'))
                log.save()
                print(f'{name}: exit {item["exit_code"]}', flush=True)
        finish(log)
    finally:
        os.sched_setaffinity(0, affinity)
        lease.close()


def serialized(value) -> str:
    """The `Codec.Json` writer's layout, for sizing parsed literal parts."""
    if isinstance(value, list):
        return '[ ' + ' , '.join(map(serialized, value)) + ' ]' if value else '[ ]'
    return json.dumps(value)


def signatures(args):
    """Check that each depth's signature literal is its parent's plus one level."""
    destination = fresh(args.destination)
    log = Log(destination, dict(schema=1, kind='signatures', **provenance(args.dirty_ok)))
    item = log.run(['lake', 'env', 'lean', '--run',
                    ROOT / 'scripts/bench/RealClosureSignatures.lean'], 'signatures',
                   timeout=args.timeout)
    if item['exit_code'] != 0:
        log.record['status'] = 'failed'
        log.save()
        return
    lines = (destination / 'signatures.stdout').read_text().splitlines()
    literals = [json.loads(line) for line in lines]
    levels = []
    for depth, literal in enumerate(literals, 1):
        header, entries = literal[:2], literal[2]
        parent = literals[depth - 2] if depth > 1 else None
        levels.append(dict(
            depth=depth, bytes=len(lines[depth - 1].encode()),
            serialized_bytes=len(serialized(literal)), levels=len(entries),
            local_bytes=len(serialized(entries[-1])),
            parent_prefix=(header == parent[:2] and entries[:-1] == parent[2])
            if parent else None))
    log.record.update(levels=levels, status='completed', ended_utc=now())
    log.save()


def per_call(export: Path):
    data = json.loads(export.read_text())
    (result,) = data['results']
    (point,) = result['points']
    if (point['status'] != 'ok' or result['expected_hash_check']['status'] != 'match' or
            not result['hashes_agree']):
        raise RuntimeError(f'invalid point in {export}')
    return point['total_nanos'] / point['inner_repeats'], point['inner_repeats']


def export_status(export: Path):
    """The lean-bench status of a failed run, such as `killed_at_cap`."""
    if not export.exists():
        return 'no export'
    (result,) = json.loads(export.read_text())['results']
    return [point['status'] for point in result['points']]


def analyze(args):
    rows = []
    if len({d.resolve() for d in args.directories}) != len(args.directories):
        raise SystemExit('a capture directory is named twice')
    manifests = [json.loads((d / 'manifest.json').read_text()) for d in args.directories]
    pairs = {json.dumps({k: v['sha256'] for k, v in m['binaries'].items()}, sort_keys=True)
             for m in manifests if m['kind'] == 'paired'}
    if pairs and (len(pairs) > 1 or any(m['kind'] != 'paired' for m in manifests)):
        raise SystemExit('paired captures combine only with captures of the same executables')
    baseline = args.baseline or ('before' if pairs else 'canonical')
    for index, (directory, manifest) in enumerate(zip(args.directories, manifests)):
        for item in manifest['commands']:
            if 'trial' not in item:
                continue
            # Captures are paired by their position in the argument list, so
            # two directories with the same name stay distinct.
            row = dict(capture=directory.name, capture_index=index,
                       plan=manifest.get('plan', manifest['kind']),
                       trial=item['trial'], case=item['case'], arm=item['arm'],
                       position=item['position'], exit_code=item['exit_code'],
                       load=item['load_before'][0])
            if manifest['kind'] == 'kernel':
                row.update(elaboration_ms=item['elaboration_ms'],
                           type_checking_ms=item['type_checking_ms'])
                if item['exit_code'] == 0:
                    row['ns'] = (item['elaboration_ms'] + item['type_checking_ms']) * 1e6
            elif item['exit_code'] == 0:
                row['ns'], row['inner'] = per_call(directory / f'{item["name"]}.json')
            else:
                row['status'] = export_status(directory / f'{item["name"]}.json')
            rows.append(row)
    summary = {}
    for (case, arm) in dict.fromkeys((r['case'], r['arm']) for r in rows):
        values = [r['ns'] for r in rows if r['case'] == case and r['arm'] == arm and 'ns' in r]
        failed = [r for r in rows if r['case'] == case and r['arm'] == arm and 'ns' not in r]
        if values:
            summary.setdefault(case, {})[arm] = dict(
                median_ms=statistics.median(values) / 1e6, min_ms=min(values) / 1e6,
                max_ms=max(values) / 1e6, n=len(values), failed=len(failed))
        else:
            summary.setdefault(case, {})[arm] = dict(n=0, failed=len(failed))
    # Ratios pair arms run adjacently: the same capture, case and round.
    rounds = {}
    for r in rows:
        if 'ns' in r:
            key = (r['capture_index'], r['case'], r['trial'])
            if r['arm'] in rounds.setdefault(key, {}):
                raise RuntimeError(f'duplicate arm {r["arm"]} in {key}')
            rounds[key][r['arm']] = r['ns']
    ratios = {}
    for case, arms in summary.items():
        for arm in [a for a in arms if a != baseline]:
            pairs = [group[arm] / group[baseline] for (_, c, _), group in rounds.items()
                     if c == case and arm in group and baseline in group]
            if pairs:
                ratios.setdefault(case, {})[f'{arm}/{baseline}'] = dict(
                    median=statistics.median(pairs), min=min(pairs), max=max(pairs), n=len(pairs))
    output = dict(rows=rows, summary=summary, paired_ratios=ratios)
    args.output.write_text(json.dumps(output, indent=1) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    for name in ['records', 'timings', 'counts', 'kernel', 'signatures']:
        p = sub.add_parser(name)
        p.add_argument('destination', type=Path)
        p.add_argument('--dirty-ok', action='store_true',
                       help='development only: allow an uncommitted tree')
        p.add_argument('--cases', default='')
        if name == 'kernel':
            p.add_argument('--rounds', type=int, default=6)
        if name == 'counts':
            p.add_argument('--whole', action='store_true',
                           help='count the whole-line policy instead of the standard route')
        if name in ['kernel', 'signatures']:
            p.add_argument('--timeout', type=int, default=3600)
        if name == 'timings':
            p.add_argument('--plan', choices=['compare', 'stages'], required=True)
            p.add_argument('--arms', default='', help="override the plan's arms")
            p.add_argument('--rounds', type=int, default=6)
            p.add_argument('--min-total-seconds', default='0.2')
            p.add_argument('--timeout', type=int, default=3600)
    p = sub.add_parser('paired')
    p.add_argument('destination', type=Path)
    p.add_argument('--dirty-ok', action='store_true',
                   help='development only: allow an uncommitted tree')
    p.add_argument('--before', required=True, help='frozen executable')
    p.add_argument('--after', required=True, help='frozen executable')
    p.add_argument('--before-source', required=True, help='commit the executable was built at')
    p.add_argument('--after-source', required=True, help='commit the executable was built at')
    p.add_argument('--cases', required=True)
    p.add_argument('--stages', default='child,complete')
    p.add_argument('--rounds', type=int, default=6)
    p.add_argument('--min-total-seconds', default='0.2')
    p.add_argument('--timeout', type=int, default=3600)
    p = sub.add_parser('analyze')
    p.add_argument('directories', type=Path, nargs='+')
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--baseline', help='arm in each ratio denominator '
                   "(default: `before` for paired captures, else `canonical`)")
    args = parser.parse_args()
    {'records': records, 'timings': timings, 'counts': counts, 'kernel': kernel,
     'signatures': signatures, 'paired': paired, 'analyze': analyze}[args.command](args)


if __name__ == '__main__':
    main()
