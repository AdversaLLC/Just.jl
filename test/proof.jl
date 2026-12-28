# The one-rule proof: who can be reached from where, in a network with 300 places.
using Just, Random; import Julog
Random.seed!(1); n = 300
links = unique([(a, a + rand(1:4)) for a in 1:n for _ in 1:2 if a < n - 4])
c(name, args...) = Julog.Compound(name, Julog.Term[a isa Julog.Term ? a : Julog.Const(a) for a in args])
rules = [[Julog.Clause(c(:link, a, b), []) for (a, b) in links]; @julog [reach(A, B) <<= link(A, B), reach(A, B) <<= link(A, M) & reach(M, B)]]
micro(f, k) = (f(); minimum((@elapsed f()) for _ in 1:k) * 1e6)
from(a) = c(:reach, a, Julog.Var(:B))
start = n - 22     # few enough steps for every contestant
q = from(start)
kbs = Dict(e => Logic(rules; engine = e, memory = nothing, seconds = 20) for e in (:swi, :scryer))
t = Dict{Any,Float64}(e => micro(() -> ask(k, q), 5) for (e, k) in kbs)
t[:julog] = micro(() -> Julog.resolve(q, rules), 1)
const NEXT = Dict{Int,Vector{Int}}(); foreach(((a, b),) -> push!(get!(NEXT, a, Int[]), b), links)
function reach(a)
    seen, todo = Set{Int}(), copy(get(NEXT, a, Int[]))
    while !isempty(todo)
        x = pop!(todo); x in seen && continue
        push!(seen, x); append!(todo, get(NEXT, x, Int[]))
    end
    seen
end
kb = kbs[:swi]
faster!(kb, "reach(+,-)", reach; tests = [from(a) for a in n-25:n])
t[:adapter] = micro(() -> ask(kb, q), 200)
println("answers: ", length(ask(kb, q)))
for (e, µs) in sort!(collect(t); by = last); println(rpad(e, 9), round(µs; digits = 1), " µs"); end
simple = @julog(link(1, X)); kb2 = kbs[:scryer]
println("smallest question: swi ", round(micro(() -> Just.by_rules(kb, [simple], false), 200); digits = 1), " µs, scryer ", round(micro(() -> ask(kb2, simple), 200); digits = 1),
    " µs, julog ", round(micro(() -> Julog.resolve(simple, rules), 50); digits = 1), " µs")
