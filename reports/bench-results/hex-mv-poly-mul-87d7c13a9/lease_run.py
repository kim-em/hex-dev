import subprocess, sys
sys.path.insert(0, sys.argv[1])
from cpu_lease import cpu_lease
cpu, lease = cpu_lease()
print(f"leased cpu {cpu}", flush=True)
sys.exit(subprocess.call([sys.argv[3] if len(sys.argv) > 3 else "/tmp/mvpbench/run.sh", sys.argv[2], str(cpu)]))
