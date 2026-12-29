"""
Just: write rules in Julia, let a Prolog engine do the thinking.

    family = Logic(@julog [parent(tom, bob) <<= true,
                           parent(bob, ann) <<= true,
                           grand(X, Z) <<= parent(X, Y) & parent(Y, Z)])
    ask(family, @julog(grand(tom, Who)))      # [(Who = :ann,)]
    why(family, @julog(grand(tom, ann)))      # the reasons, or what was missing
"""
module Just

using Julog, TOML
export Logic, ask, holds, why, add!, learned, forget!, slowest, brief, faster!, versions, failures, LogicError, @julog, @just

struct LogicError <: Exception
    text::String
end
Base.showerror(io::IO, e::LogicError) = print(io, "Just: ", e.text)

"A sum the Prolog engines refuse, such as one with infinity in it."
struct SumError <: Exception
    text::String
end
Base.showerror(io::IO, e::SumError) = print(io, "Just: ", e.text)

"`@just` is `@julog` under this package's own name."
macro just(rules)
    esc(Expr(:macrocall, GlobalRef(Julog, Symbol("@julog")), __source__, rules))
end

include("translate.jl")
include("engine.jl")
include("learn.jl")
include("explain.jl")
include("adapter.jl")

"""
    Logic(rules; engine = :auto, seconds = 5)

A set of rules. `engine` is `:auto` (learns which one is faster), `:scryer` or `:swi`.
"""
mutable struct Logic
    rules::Vector{Clause}
    engine::Symbol
    seconds::Float64
    running::Dict{Symbol,Engine}
    lessons::Lessons
    checked::Bool
    spent::Dict{String,Spent}
    fast::Dict{String,Fast}
    failed::Vector{Failure}
    unchecked::Dict{String,Int}    # fast answers since the last one that was compared with the rules
end

function Logic(rules::AbstractVector; engine::Symbol = :auto, seconds::Real = 5, memory = lessons_file())
    engine in (:auto, :scryer, :swi) || throw(LogicError("there is no engine called $engine; use :auto, :scryer or :swi"))
    clauses = Clause[convert(Clause, r) for r in rules]
    Logic(clauses, engine, seconds, Dict(), Lessons(memory, clauses), false, Dict(), Dict(), Failure[], Dict())
end

"Add rules or facts. The engines pick them up at the next question."
function add!(kb::Logic, rules::AbstractVector)
    append!(kb.rules, Clause[convert(Clause, r) for r in rules])
    close(kb)
    kb.lessons = Lessons(kb.lessons.file, kb.rules)
    kb.checked = false
    empty!(kb.spent)
    empty!(kb.fast)    # they were proven against the old rules
    kb
end
add!(kb::Logic, rule) = add!(kb, [rule])

function Base.close(kb::Logic)
    foreach(stop, values(kb.running))
    empty!(kb.running)
    nothing
end

Base.show(io::IO, kb::Logic) = print(io, "Logic with ", length(kb.rules), " rules (engine ", kb.engine, ")")

function engine!(kb::Logic, name::Symbol)
    e = get(kb.running, name, nothing)
    e !== nothing && alive(e) && return e
    kb.running[name] = start(name, kb.rules)
end

function check!(kb::Logic, goals)
    kb.checked || check(kb.rules, kb.rules)
    kb.checked = true
    check([Clause(Const(:question), goals)], kb.rules)
end

goals_of(q::Term) = Term[q]
goals_of(q::AbstractVector) = Vector{Term}(q)

"""
    ask(kb, question; first = false)

Every answer, as a list of named values. A question without names in it gives `[(;)]` for yes and `[]` for no.
"""
function ask(kb::Logic, question; first::Bool = false)
    goals = goals_of(question)
    kind = shape(goals, first)
    quick = isempty(kb.fast) ? nothing : quick_answer(kb, goals, kind)
    quick === nothing || return quick
    start = time_ns()
    answers = by_rules(kb, goals, first, kind)
    note!(kb, kind, goals, time_ns() - start)
    answers
end

function by_rules(kb::Logic, goals, first, kind = shape(goals, first))
    check!(kb, goals)
    names = unique(v for g in goals for v in variables(g))
    shown = filter(v -> !startswith(string(v.name), "##"), names)
    try
        by_engine(kb, goals, shown, first, kind)
    catch err
        err isa SumError && julog_can(kb, goals) || rethrow()
        by_julog(kb, goals, shown, first, err)
    end
end

function by_engine(kb, goals, shown, first, kind)
    text = Writer()
    goal, list = body(text, goals), "[" * join((term(text, v) for v in shown), ",") * "]"
    message = string(first ? "one(" : "all(", goal, ",", list, ").")
    keys = Tuple(Symbol(string(v.name)) for v in shown)
    rows = choose(kb, kind) do e
        reply(e, message, kb.seconds)
    end
    unique(exact, [NamedTuple{keys}(Tuple(julia(x) for x in elements(row))) for row in elements(rows)])
end

"Julog has no list helpers; it would quietly say no."
julog_can(kb, goals) = !any(k in LISTS && k ∉ defined(kb.rules) for g in goals for u in used(g) for k in needed(kb.rules, u))

"Julog calculates as Julia does, with infinity and NaN. Slower, so only used where the engines give up."
function by_julog(kb, goals, shown, first, reason)
    found = try
        Julog.resolve(goals, kb.rules; mode = first ? :any : :all)[2]
    catch
        throw(reason)
    end
    keys = Tuple(Symbol(string(v.name)) for v in shown)
    unique(exact, [NamedTuple{keys}(Tuple(julia(Julog.substitute(v, s)) for v in shown)) for s in found])
end

"Is it true?"
holds(kb::Logic, question) = !isempty(ask(kb, question; first = true))

"Explain the answer in words: the reasons when it is true, the missing step when it is false."
function why(kb::Logic, question)
    goals = goals_of(question)
    check!(kb, goals)
    any(uses_cut, kb.rules) && throw(LogicError("why does not work yet with rules that use cut"))
    e = engine!(kb, kb.engine == :auto ? :swi : kb.engine)
    lines = String[]
    for g in goals
        goal = body(Writer(), [g])
        proof = elements(reply(e, "why($goal).", kb.seconds))
        if isempty(proof)
            because_not!(lines, only(elements(reply(e, "whynot($goal).", kb.seconds))), kb.rules, 0)
        else
            because!(lines, only(proof), kb.rules, 0)
        end
    end
    Explanation(join(lines, "\n"))
end

end
