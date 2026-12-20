"""Write the kernel capture producer for the current source tree.

The producer imports every tracked Hex production module that transitively
reaches either SignDet root, every non-entry-point module in the selected
evidence folders and HexManual, then records the constants of the 58 core
modules with their direct users. The capture body is the retained producer's.
"""
import json
from pathlib import Path
import re
import subprocess
import sys

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'reports/sturm-declaration-review'))
from audit_tools import SourceIndex  # noqa: E402
from scripts.ci.check_benches_mathlib_free import _parse_imports  # noqa: E402

ENTRY = re.compile(r'^(?:public\s+)?def\s+main\b', re.MULTILINE)


def core_modules():
    return sorted('.'.join(path.relative_to(ROOT).with_suffix('').parts)
                  for path in (ROOT / 'HexSignDet').rglob('*.lean'))


def production(index):
    found = {}
    for file in subprocess.check_output(['git', 'ls-files', '*.lean'], cwd=ROOT,
                                        text=True).splitlines():
        path = ROOT / file
        for source in index.project:
            if path.is_relative_to(source):
                name = '.'.join(path.relative_to(source).with_suffix('').parts)
                if not name.startswith('Hex'):
                    continue
                role = index.resolve(name)
                if role['path'] == file and role['category'] in {
                        'Sturm production', 'other Hex production',
                        'other root-package production'}:
                    found[name] = file
    cache = {}

    def reaches(name, visiting=frozenset()):
        if name.split('.')[0] in {'HexSignDet', 'HexSignDetTheory'}:
            return True
        if name in cache:
            return cache[name]
        if name in visiting:
            return False
        role = index.resolve(name)
        cache[name] = role['path'] is not None and any(
            reaches(parent, visiting | {name}) for parent in _parse_imports(ROOT / role['path']))
        return cache[name]

    return sorted(name for name in found if reaches(name))


def evidence(scope):
    required, excluded = {}, {}
    for folder in scope['folders']:
        for path in sorted((ROOT / folder).rglob('*.lean')):
            module = '.'.join(path.relative_to(ROOT / folder.split('/')[0]).with_suffix('').parts)
            relative = str(path.relative_to(ROOT))
            if ENTRY.search(path.read_text()):
                old = scope['excluded_entry_points'].get(module)
                excluded[module] = {'path': relative, 'reason': old['reason'] if old else
                                    'Standalone entry point with a root main; other executable entry points cannot share its declaration name in one import environment.'}
            else:
                required[module] = relative
    return required, excluded


def main():
    scope_path = BASE / 'evidence-scope.json'
    scope = json.loads(scope_path.read_text())
    required, excluded = evidence(scope)
    for module, row in scope['excluded_entry_points'].items():
        if module in required and 'Standalone executable root' in row['reason']:
            required.pop(module)
            excluded[module] = row
    scope['required_modules'], scope['excluded_entry_points'] = required, excluded
    scope_path.write_text(json.dumps(scope, indent=2, sort_keys=True) + '\n')
    index = SourceIndex()
    imports = sorted(set(production(index)) | set(required) | {'HexManual'})
    producer = (BASE / 'audit.lean.txt').read_text()
    body = producer[producer.index('import Lean.Util.FoldConsts'):]
    header = producer[:producer.index('import ')]
    modules = core_modules()
    body = re.sub(r'let modules := \[[^\n]+\]', 'let modules := ' + json.dumps(modules, separators=(', ', ':')), body)
    (BASE / 'audit.lean.txt').write_text(
        header + ''.join(f'import {name}\n' for name in imports) + body)
    print(f'{len(imports)} imports, {len(modules)} core modules, {len(required)} evidence modules, '
          f'{len(excluded)} excluded entry points')


if __name__ == '__main__' and len(sys.argv) == 1:
    main()


def bind(directory):
    """Write the capture's input bindings and its additional-constant inventory."""
    import hashlib
    import importlib.util
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    tracked = subprocess.check_output(['git', 'ls-files'], cwd=ROOT, text=True).splitlines()
    names = sorted({name for name in tracked if name.endswith('.lean')}
                   | {'lakefile.lean', 'lake-manifest.json', 'lean-toolchain'})
    inputs = {'source_revision': revision, 'modules': core_modules(),
              'producer_sha256': hashlib.sha256((BASE / 'audit.lean.txt').read_bytes()).hexdigest(),
              'inputs': {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in names}}
    (directory / 'inputs.json').write_text(json.dumps(inputs, indent=2, sort_keys=True) + '\n')
    spec = importlib.util.spec_from_file_location(
        'core_use_helpers', BASE.parent / 'current/normalize.py')
    helpers = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helpers)
    rows = json.loads((directory / 'declaration-use.json').read_text())
    fields = json.loads((directory / 'structure-fields.json').read_text())
    handwritten = set()
    for path in sorted((ROOT / 'HexSignDet').rglob('*.lean')):
        module = '.'.join(path.relative_to(ROOT).with_suffix('').parts)
        for full in helpers.source_names(path).values():
            handwritten |= {row['name'] for row in rows
                            if row['module'] == module and row['user_name'] == full}
    projections = {field['projection'] for field in fields}
    additional = sorted(
        ({key: row[key] for key in ('name', 'module', 'kind', 'base_declaration', 'base_module')}
         for row in rows if row['name'] not in handwritten | projections),
        key=lambda row: row['name'])
    (directory / 'additional-constants.json').write_text(
        json.dumps(additional, indent=2, sort_keys=True) + '\n')


if __name__ == '__main__' and len(sys.argv) == 3 and sys.argv[1] == '--bind':
    bind(Path(sys.argv[2]))
