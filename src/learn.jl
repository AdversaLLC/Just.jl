# Learns, for each kind of question, which engine answers it faster. Remembered between runs.

const TRIALS = 3        # times each engine is tried on a new kind of question
const LOOK_AGAIN = 200  # after so many questions of one kind, the other engine gets a new try

const Trouble = Union{TooLong,LogicError,SumError}

mutable struct Lesson
    times::Dict{Symbol,Vector{Float64}}
    asked::Int
    disputed::Bool    # the engines once gave different answers, so both are asked every time
end
Lesson() = Lesson(Dict(:scryer => Float64[], :swi => Float64[]), 0, false)

mutable struct Lessons
    file::Union{String,Nothing}
    rules::String
    seen::Dict{String,Lesson}
end

lessons_file() = joinpath(get(ENV, "XDG_DATA_HOME", joinpath(homedir(), ".local/share")), "just.jl", "learned.toml")
fingerprint(rules) = string(hash(join((sprint(show, r) for r in rules), "\n")), base = 16)

function Lessons(file, rules)
    l = Lessons(file, fingerprint(rules), Dict())
    file !== nothing && isfile(file) || return l
    saved = get(something(TOML.tryparsefile(file) isa Dict ? TOML.tryparsefile(file) : nothing, Dict()), l.rules, Dict())
    for (kind, times) in saved
        times isa Dict || continue
        l.seen[kind] = Lesson(Dict(e => Float64.(get(times, string(e), Float64[])) for e in (:scryer, :swi)), 0, get(times, "disputed", false) === true)
    end
    l
end

function save(l::Lessons)
    l.file === nothing && return
    try
        mkpath(dirname(l.file); mode = 0o700)
        old = isfile(l.file) ? TOML.tryparsefile(l.file) : Dict{String,Any}()
        all = old isa Dict ? old : Dict{String,Any}()
        all[l.rules] = Dict(k => merge!(Dict{String,Any}(string(e) => t for (e, t) in s.times), s.disputed ? Dict("disputed" => true) : Dict()) for (k, s) in l.seen)
        temporary = l.file * ".$(getpid())"
        open(io -> TOML.print(io, all; sorted = true), temporary, "w")
        mv(temporary, l.file; force = true)
    catch err
        err isa Union{SystemError,Base.IOError} || rethrow()
        @warn "Just could not save what it learned" file = l.file
    end
end

"The kind of question: its names, and which values are already known (+) or wanted (-)."
function shape(goals, first)
    one(t::Term) = t isa Compound && !isempty(t.args) ? string(t.name, "(", join((Julog.is_ground(a) ? "+" : "-" for a in t.args), ","), ")") : string(t)
    join((one(g) for g in goals), " & ") * (first ? " (first)" : "")
end

middle(x) = sort(x)[(end+1)÷2]
other(e) = e == :swi ? :scryer : :swi
best(s::Lesson) = middle(s.times[:swi]) <= middle(s.times[:scryer]) ? :swi : :scryer

function measured(work, kb, name)
    e = engine!(kb, name)
    start = time_ns()
    result = work(e)
    result, (time_ns() - start) / 1e3
end

same(a, b) = Set(exact(x) for x in elements(a)) == Set(exact(x) for x in elements(b))

"Asks the engine that learned best; tries both while still learning, and then also compares their answers."
function choose(work, kb, kind)
    kb.engine == :auto || return work(engine!(kb, kb.engine))
    s = get!(Lesson, kb.lessons.seen, kind)
    s.asked += 1
    learning = s.disputed || any(length(t) < TRIALS for t in values(s.times)) || s.asked % LOOK_AGAIN == 0
    if !learning
        name = best(s)
        try
            return work(engine!(kb, name))
        catch err
            err isa Trouble || rethrow()
            return try work(engine!(kb, other(name))) catch; throw(err) end
        end
    end
    results, failure = Dict{Symbol,Term}(), nothing
    for name in (:swi, :scryer)
        try
            results[name], t = measured(work, kb, name)
            push!(s.times[name], round(t; digits = 1))
            length(s.times[name]) > TRIALS && popfirst!(s.times[name])
        catch err
            err isa Trouble || rethrow()
            failure === nothing && (failure = err)
        end
    end
    isempty(results) && throw(failure)
    if failure !== nothing
        failed = only(setdiff((:swi, :scryer), keys(results)))
        @warn "Just: $failed could not answer `$kind`, so $(other(failed)) did" reason = sprint(showerror, failure) maxlog = 1 _id = Symbol(kb.lessons.rules, kind)
        return only(values(results))
    end
    if !same(results[:swi], results[:scryer])
        s.disputed = true
        save(kb.lessons)
        throw(LogicError("the two engines give different answers to `$kind`. " *
            "Look at it with engine = :swi and engine = :scryer; do not trust either one yet."))
    end
    save(kb.lessons)
    results[best(s)]
end

"What was learned so far, in words."
function learned(kb)
    lines = String[]
    for (kind, s) in sort!(collect(kb.lessons.seen); by = first)
        ready = all(length(t) >= TRIALS for t in values(s.times))
        times = join(("$e $(middle(t)) µs" for (e, t) in sort!(collect(s.times); by = first) if !isempty(t)), ", ")
        push!(lines, "$kind: " * (s.disputed ? "asks both, because they once disagreed" : ready ? "uses $(best(s))" : "still learning") * (isempty(times) ? "" : " ($times)"))
    end
    Explanation(isempty(lines) ? "Nothing learned yet." : join(lines, "\n"))
end

"Start learning again."
forget!(kb) = (empty!(kb.lessons.seen); save(kb.lessons); kb)
