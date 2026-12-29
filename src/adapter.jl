# The adapter: shows where the time goes, and swaps in a faster version of a rule while the program runs.
# The rule stays the truth: a version gets in only with the same answers, is looked at again now and then,
# and is thrown out at the first difference.

mutable struct Spent
    times::Int
    nanoseconds::Float64
    examples::Vector{Term}
end

mutable struct Fast
    work::Any
    asked::Int
end

"A version that went wrong: on which question, and how."
struct Failure
    kind::String
    question::Term
    reason::String
    when::String
    is_test::Bool    # false when the rules could not answer either, so there is nothing to compare with
end

"Writes a failure down, also in a file beside what was learned, so it can be read later."
function failed!(kb, kind, question, reason; is_test = true)
    f = Failure(kind, question, reason, Libc.strftime("%Y-%m-%d %H:%M", time()), is_test)
    push!(kb.failed, f)
    kb.lessons.file === nothing && return
    try
        mkpath(dirname(kb.lessons.file); mode = 0o700)
        open(io -> println(io, in_words(f)), joinpath(dirname(kb.lessons.file), "failures.txt"), "a")
    catch err
        err isa Union{SystemError,Base.IOError} || rethrow()
        @warn "Just could not write the failure down" reason = sprint(showerror, err)
    end
end
in_words(f::Failure) = "$(f.when)  $(f.kind): on $(pretty(f.question)) $(replace(f.reason, '\n' => ' '))"

"Every fast version that went wrong, and where."
failures(kb) = Explanation(isempty(kb.failed) ? "No failures so far." : join((in_words(f) for f in kb.failed), "\n"))
past_mistakes(kb, kind) = Term[f.question for f in kb.failed if f.kind == kind && f.is_test]

const SECOND_LOOK = 100   # one in so many fast answers is compared with the rules
const FEWEST_TESTS = 3

function note!(kb, kind, goals, ns)
    s = get!(() -> Spent(0, 0.0, Term[]), kb.spent, kind)
    s.times += 1
    s.nanoseconds += ns
    length(goals) == 1 && length(s.examples) < 5 && goals[1] ∉ s.examples && push!(s.examples, goals[1])
end

"Which kinds of questions took the most time."
function slowest(kb)
    rows = sort!(collect(kb.spent); by = r -> -r[2].nanoseconds)
    isempty(rows) && return Explanation("Nothing asked yet.")
    Explanation(join(("$kind: $(s.times) times, $(round(s.nanoseconds / 1e6; digits = 1)) ms in all" for (kind, s) in rows), "\n"))
end

"The rules a question needs, and the rules those need."
function needed(rules, k, found = Set{Any}())
    k in found && return found
    push!(found, k)
    for r in rules, g in r.body
        key(r.head) == k && foreach(u -> needed(rules, u, found), used(g))
    end
    found
end

"Everything a person or an AI needs to write a faster version of one kind of question."
function brief(kb, kind::String)
    s = get(kb.spent, kind, nothing)
    s === nothing || isempty(s.examples) && (s = nothing)
    s === nothing && throw(LogicError("`$kind` has not been asked yet; slowest(kb) lists what has"))
    wanted = needed(kb.rules, key(s.examples[1]))
    mine = [r for r in kb.rules if key(r.head) in wanted]
    shown = mine[1:min(end, 60)]
    examples = ["$(pretty(q)) has the answers $(repr([values(r) for r in by_rules(kb, [q], false)][1:min(end, 10)]))" for q in s.examples]
    Explanation("""
        Write a faster version of `$kind`. It gets the values marked + and returns all values marked -:
        a list (of tuples when there are more than one), or true/false when there are none.
        Names are Symbols, text is String. The order of the answers does not matter. The rules:

        $(join((sentence(r) for r in shown), "\n"))$(length(mine) > 60 ? "\n... and $(length(mine) - 60) more" : "")

        Examples:
        $(join(examples, "\n"))

$(isempty(past_mistakes(kb, kind)) ? "" : "        Earlier versions went wrong here, so take care:\n" * join(("        " * in_words(f) for f in kb.failed if f.kind == kind), "\n") * "\n\n")        Swap it in with faster!(kb, "$kind", your_function; tests = [questions]).""")
end

"The known values and the unknown names of a question, or nothing when it is more than a plain question."
function split_question(goals)
    length(goals) == 1 && goals[1] isa Compound || return nothing
    known, unknown = Any[], Symbol[]
    for a in goals[1].args
        if a isa Var
            name = Symbol(string(a.name))
            (name in unknown || startswith(string(name), "##")) && return nothing
            push!(unknown, name)
        elseif Julog.is_ground(a)
            push!(known, julia(a))
        else
            return nothing
        end
    end
    known, unknown
end

function run_fast(work, known, unknown)
    out = work(known...)
    names = Tuple(unknown)
    isempty(names) && return out ? [(;)] : NamedTuple{(),Tuple{}}[]
    length(names) == 1 && return unique(exact, [NamedTuple{names}((x,)) for x in out])
    unique(exact, [NamedTuple{names}(Tuple(x)) for x in out])
end
same_rows(a, b) = Set(exact(r) for r in a) == Set(exact(r) for r in b)

"""
    faster!(kb, "path(+,-)", f; tests = questions)

Use `f` for this kind of question, if it gives the same answers as the rules on every test,
and on every question an earlier version got wrong. Repeated questions count once.
`f` can be plain Julia, or a call into Rust.
"""
function faster!(kb, kind::String, f; tests)
    tests = Term[t for t in tests]
    different = unique(exact, tests)
    # Without known values, like `parent(-,-)`, there is only one question to ask.
    only_one = !isempty(tests) && isempty(something(split_question(tests[1:1]), ((1,),))[1])
    length(different) >= FEWEST_TESTS || only_one || throw(LogicError("give at least $FEWEST_TESTS different test questions; these are $(length(different))"))
    for q in unique(exact, [tests; past_mistakes(kb, kind)])
        parts = split_question([q])
        parts !== nothing && shape([q], false) == kind || throw(LogicError("$(pretty(q)) is not a question like `$kind`"))
        right = by_rules(kb, [q], false)
        got = try Base.invokelatest(run_fast, f, parts...) catch err; err end
        wrong = got isa Exception ? "it failed with: $(sprint(showerror, got))" :
                same_rows(got, right) ? nothing : "the rules say $(repr(values.(right))), it says $(repr(values.(got)))"
        wrong === nothing && continue
        failed!(kb, kind, q, wrong)
        throw(LogicError("not swapped in: on $(pretty(q)) $wrong"))
    end
    kb.fast[kind] = Fast(f, 0)
    kb
end

function quick_answer(kb, goals, kind)
    parts = split_question(goals)
    parts === nothing && return nothing
    if isempty(parts[2])
        kind = chopsuffix(kind, " (first)")   # yes/no: the first answer is the whole answer
    end
    v = get(kb.fast, kind, nothing)
    v === nothing && return nothing
    v.asked += 1
    unchecked = kb.unchecked[kind] = get(kb.unchecked, kind, 0) + 1    # counted across versions, so a new one gets no fresh start
    got = try
        Base.invokelatest(run_fast, v.work, parts...)
    catch err
        delete!(kb.fast, kind)
        failed!(kb, kind, goals[1], "it failed with: $(sprint(showerror, err))")
        @warn "Just: the fast version of `$kind` failed and was swapped out; the rules answer again" reason = sprint(showerror, err)
        return nothing
    end
    unchecked >= SECOND_LOOK || return got
    right = try
        by_rules(kb, goals, false)
    catch err
        err isa Trouble || rethrow()
        # An answer nobody could check is not a right answer.
        delete!(kb.fast, kind)
        failed!(kb, kind, goals[1], "the rules could not check it: $(sprint(showerror, err))"; is_test = false)
        @warn "Just: an answer of the fast version of `$kind` could not be checked, so it was swapped out. If the rules only need longer, use Logic(rules; seconds = 60)." question = pretty(goals[1])
        rethrow()
    end
    if same_rows(got, right)
        kb.unchecked[kind] = 0
        return got
    end
    delete!(kb.fast, kind)
    failed!(kb, kind, goals[1], "the rules say $(repr(values.(right))), it says $(repr(values.(got)))")
    @warn "Just: the fast version of `$kind` gave a wrong answer and was swapped out; the rules answer again. Up to $(SECOND_LOOK - 1) answers before this one were not checked." question = pretty(goals[1])
    right
end

"The fast versions in use now."
function versions(kb)
    isempty(kb.fast) && return Explanation("No fast versions in use.")
    Explanation(join(("$kind: a fast version, used $(v.asked) times" for (kind, v) in sort!(collect(kb.fast); by = first)), "\n"))
end
