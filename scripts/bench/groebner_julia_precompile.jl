# PackageCompiler workload for the optional Groebner.jl sysimage built by
# `groebner_comparators_install.sh`. It runs `groebner_julia_driver.jl` on
# cyclic-5 and cyclic-6 (not corpus inputs) over each corpus prime so the
# sysimage carries the compiled driver paths; it selects no algorithm policy.
driver = joinpath(@__DIR__, "groebner_julia_driver.jl")
dir = mktempdir()
for p in (2, 32003, 2147483647), n in (5, 6)
    path = joinpath(dir, "cyclic$n-$p.gjl")
    open(path, "w") do io
        println(io, p, " ", n)
        for d in 1:n-1
            println(io, n)
            for s in 0:n-1
                println(io, 1, " ", join([((j - s + n) % n) < d ? 1 : 0 for j in 0:n-1], " "))
            end
        end
        println(io, 2)
        println(io, 1, " ", join(fill(1, n), " "))
        println(io, p - 1, " ", join(fill(0, n), " "))
    end
    empty!(ARGS)
    append!(ARGS, [path, path * ".out", "1", "deterministic"])
    Base.include(Module(), driver)
end
