produceWitness attribution at e0da2a4a13 (bench `once produceWitness d count`, one leased CPU each).
perfstat: `perf stat -x, -e instructions:u,task-clock:u hexcoverings_bench once produceWitness d count`
  for (d, count) = (4, 0) [startup baseline], (4, 8000), (8, 400), (16, 25), (32, 2).
profile-dN: top 30 symbols of `perf record -e cpu-clock:u -F 999` of the same calls (flat, user space).
shares: summed share of GMP symbols (__gmp*, lean_int_big*, lean_nat_big*) and glibc malloc/free/realloc
  (Lean objects use mimalloc; the glibc symbols appear only together with GMP), from the same profiles.
