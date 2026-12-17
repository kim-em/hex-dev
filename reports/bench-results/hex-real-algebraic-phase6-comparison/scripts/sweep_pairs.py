#!/usr/bin/env python3
"""Run coverings_sweep.py `pairs` with CPUs drawn only from $HEXR_CPUS (leased cores)."""
import os, sys, threading
from pathlib import Path
root = Path(sys.argv[1]).resolve()   # tree whose scripts/ to use
sys.path.insert(0, str(root)); sys.path.insert(0, str(root / 'scripts/bench'))
import coverings_sweep as cs
cpus = []
for part in os.environ['HEXR_CPUS'].split(','):
    if '-' in part:
        a, b = map(int, part.split('-')); cpus += list(range(a, b + 1))
    else:
        cpus.append(int(part))
class Leased:
    def __init__(self):
        self.lock = threading.Lock(); self.free = list(cpus)
    def take(self):
        with self.lock: return self.free.pop()
    def give(self, c):
        with self.lock: self.free.append(c)
cs.Cpus = Leased
sys.argv = ['coverings_sweep.py'] + sys.argv[2:] + ['--jobs', str(len(cpus))]
sys.exit(cs.main())
