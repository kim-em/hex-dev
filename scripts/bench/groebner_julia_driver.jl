# Groebner.jl arm of `scripts/bench/groebner_cli_measure.py --comparator groebnerjl`.
#
# Usage: julia --project=<env> groebner_julia_driver.jl INPUT OUTPUT TASKS LINALG
#
# INPUT is the plain-text rendering written by the measurement harness:
#   p n
#   <terms of generator 1>
#   c e0 ... e(n-1)      (one line per term)
#   ...
# where each generator starts with a line holding its term count. OUTPUT
# receives the complete reduced basis in the same format. Groebner.jl's
# low-level `groebner(ring, monoms, coeffs)` entry point is used so no
# AbstractAlgebra parsing or printing enters either timing boundary.
#
# Timing boundaries. The harness times the whole process (Julia startup,
# package loading, JIT, parse, compute, output), as for every arm. This
# driver additionally reports `comparator_nanos`: the in-process time of one
# `groebner` call on the real input after a warm-up call on cyclic-min(n,4) embedded
# system over the same field and number of variables, so that method
# compilation for the selected coefficient/monomial representation is
# excluded. This is the boundary closest to Hex's `candidateNanos`.
using Groebner

function read_system(path)
    lines = readlines(path)
    header = split(lines[1])
    p = parse(UInt64, header[1]); n = parse(Int, header[2])
    monoms = Vector{Vector{Vector{Int32}}}(); coeffs = Vector{Vector{UInt64}}()
    i = 2
    while i <= length(lines)
        isempty(strip(lines[i])) && (i += 1; continue)
        count = parse(Int, lines[i]); i += 1
        ms = Vector{Vector{Int32}}(); cs = Vector{UInt64}()
        for _ in 1:count
            fields = split(lines[i]); i += 1
            length(fields) == n + 1 || error("term arity")
            push!(cs, parse(UInt64, fields[1]) % p)
            push!(ms, [parse(Int32, e) for e in fields[2:end]])
        end
        push!(monoms, ms); push!(coeffs, cs)
    end
    p, n, monoms, coeffs
end

function write_system(path, p, n, monoms, coeffs)
    open(path, "w") do io
        println(io, p, " ", n)
        length(monoms) == length(coeffs) || error("basis monomial/coefficient count")
        for (ms, cs) in zip(monoms, coeffs)
            length(ms) == length(cs) || error("polynomial monomial/coefficient count")
            println(io, length(ms))
            for (m, c) in zip(ms, cs)
                println(io, c, " ", join(m, " "))
            end
        end
    end
end

length(ARGS) == 4 || error("input, output, tasks and linear-algebra mode required")
tasks = parse(Int, ARGS[3])
linalg = Symbol(ARGS[4])
linalg in (:deterministic, :randomized, :las_vegas) || error("unknown linear algebra mode")
p, n, monoms, coeffs = read_system(ARGS[1])
ring = Groebner.PolyRing(n, Groebner.DegRevLex(), Int(p))
options = (reduced=true, linalg=linalg, tasks=tasks, seed=42)
# Warm-up: cyclic-k, k = min(n, 4), embedded in the same n variables and field.
function cyclic_warmup(n, p)
    k = min(n, 4)
    ms = Vector{Vector{Vector{Int32}}}(); cs = Vector{Vector{UInt64}}()
    for d in 1:k-1
        push!(ms, [Int32[(j - s + k) % k < d && j <= k ? 1 : 0 for j in 1:n] for s in 1:k])
        push!(cs, ones(UInt64, k))
    end
    push!(ms, [Int32[j <= k ? 1 : 0 for j in 1:n], zeros(Int32, n)])
    push!(cs, UInt64[1, p - 1])
    ms, cs
end
warm = cyclic_warmup(n, p)
Groebner.groebner(ring, warm[1], warm[2]; options...)
start = time_ns()
gb_monoms, gb_coeffs = Groebner.groebner(ring, monoms, coeffs; options...)
elapsed = time_ns() - start
write_system(ARGS[2], p, n, gb_monoms, gb_coeffs)
println("comparator_nanos=", elapsed)
println("basis_size=", length(gb_monoms))
println("julia_threads=", Threads.nthreads())
println("groebner_version=", pkgversion(Groebner))
