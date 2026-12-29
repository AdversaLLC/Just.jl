# One running Prolog program that answers question after question.

mutable struct Engine
    name::Symbol
    process::Base.Process
    folder::String
    stopped::Bool
end
alive(e::Engine) = !e.stopped && process_running(e.process)

const HELPER = read(joinpath(@__DIR__, "engine.pl"), String)
Base.include_dependency(joinpath(@__DIR__, "engine.pl"))
const MEMORY = 2 * 1024^3    # bytes an engine may use, so a runaway rule cannot fill the computer

function command(name::Symbol, file)
    program = name == :scryer ? `scryer-prolog -f $file` : `swipl -f none -q --stack-limit=1g $file`
    Sys.which(program.exec[1]) === nothing && throw(LogicError("$(program.exec[1]) is not installed"))
    `prlimit --data=$MEMORY $program`
end

function program_text(name::Symbol, rules)
    out = IOBuffer()
    have = defined(rules)
    wanted = Set{Tuple{Any,Int}}(k for k in LISTS if k ∉ have)
    if name == :scryer
        lists = [string(n, "/", a) for (n, a) in wanted if n != :between]
        println(out, ":- use_module(library(lists), [", join(sort!(lists), ","), "]).")
        (:between, 3) in wanted && println(out, ":- use_module(library(between), [between/3]).")
    else
        # Text is UTF-8 whatever language the computer is set to.
        println(out, ":- encoding(utf8).\n:- set_stream(user_input, encoding(utf8)), set_stream(user_output, encoding(utf8)).")
        println(out, ":- use_module(library(lists)).\n:- set_prolog_flag(verbose, silent).\n:- style_check(-singleton).")
        for (n, a) in have
            println(out, ":- redefine_system_predicate(", a == 0 ? atom(n) : call(atom(n), fill("_", a)), ").")
        end
    end
    print(out, HELPER)
    # The list helpers a goal that is only known while running may use.
    for (n, a) in sort!(collect(wanted); by = string)
        println(out, "'\$list'(", call(atom(n), fill("_", a)), ").")
    end
    isempty(wanted) && println(out, "'\$list'(_) :- fail.")
    texts = Tuple{Any,String,String}[]
    for r in rules
        w = Writer()
        push!(texts, (key(r.head), term(w, r.head), body(w, r.body)))
    end
    # Prolog wants all rules of one name together.
    for k in unique(first.(texts))
        println(out, "'\$user'(", k[2] == 0 ? atom(k[1]) : call(atom(k[1]), fill("_", k[2])), ").")
    end
    isempty(texts) && println(out, "'\$user'(_) :- fail.\n'\$rule'(_,_,_) :- fail.")
    for (i, (_, head, text)) in enumerate(texts)
        println(out, "'\$rule'(", i, ",", head, ",", text, ").")
    end
    for k in unique(first.(texts)), (own, head, text) in texts
        own == k && println(out, head, " :- ", text, ".")
    end
    println(out, ":- initialization((write(ready), nl, flush_output, '\$loop')).")
    String(take!(out))
end

function start(name::Symbol, rules)
    folder = mktempdir(; prefix = "justjl-")
    file, errors = joinpath(folder, "rules.pl"), joinpath(folder, "errors")
    write(file, program_text(name, rules))
    e = Engine(name, open(pipeline(command(name, file); stderr = errors), "r+"), folder, false)
    finalizer(x -> kill(x.process, Base.SIGKILL), e)
    said = String[]
    timed(e, 20) do
        while !eof(e.process)
            line = readline(e.process)
            line == "ready" && return
            push!(said, line)
        end
        throw(LogicError("$name could not load the rules:\n" * join([said; readlines(errors)], "\n")))
    end
    isempty(said) || (stop(e); throw(LogicError("$name complained about the rules:\n" * join(said, "\n"))))
    e
end

function stop(e::Engine)
    e.stopped = true
    kill(e.process, Base.SIGKILL)
    rm(e.folder; recursive = true, force = true)
end

"Runs `work`, and stops the engine when it takes too long."
function timed(work, e::Engine, seconds)
    late = Ref(false)
    clock = Timer(_ -> (late[] = true; kill(e.process, Base.SIGKILL)), seconds)
    try
        work()
    catch err
        late[] || rethrow()
        wait(e.process)    # so that nobody asks it anything more
        throw(TooLong(seconds))
    finally
        close(clock)
    end
end

struct TooLong <: Exception
    seconds::Float64
end
Base.showerror(io::IO, e::TooLong) = print(io, "Just: no answer within ", e.seconds, " seconds. ",
    "Often a rule that calls itself before it gets any smaller. Give more time with Logic(rules; seconds = 60).")

function reply(e::Engine, message::String, seconds)
    complete = false
    answer = try
        found = timed(e, seconds) do
            println(e.process, message)
            flush(e.process)
            try
                t = receive(e.process)
                readline(e.process) == "done" || error("unexpected answer")
                t
            catch err
                err isa InterruptException && rethrow()
                throw(LogicError("$(e.name) stopped while answering, most likely out of memory"))
            end
        end
        complete = true
        found
    finally
        # Half an answer would be read as the answer to the next question.
        complete || stop(e)
    end
    answer.name == :ok && return answer.args[1]
    throw(trouble(answer.args[1]))
end

function receive(io)
    line = readline(io)
    isempty(line) && throw(EOFError())
    kind, rest = line[1], line[3:end]
    kind == 'v' && return Var(Symbol(rest))
    kind == 'i' && return Const(something(tryparse(Int, rest), parse(BigInt, rest)))
    kind == 'f' && return Const(parse(Float64, rest))
    kind == 'n' && return Compound(:cend, Term[])
    kind == 'a' && return Const(named(piece(io, parse(Int, rest))))
    if kind == 'c'
        arity, n = parse.(Int, split(rest))
        name = piece(io, n)
        args = Term[receive(io) for _ in 1:arity]
        return name == "\$s" && arity == 1 ? Const(string(args[1].name)) : Compound(Symbol(name), args)
    end
    kind == 'l' || error("unexpected answer: $line")
    # Lists can be long: read them in a loop, not by recursion.
    items = Term[receive(io)]
    while true
        mark(io)
        next = readline(io)
        if next == "l"
            unmark(io)
            push!(items, receive(io))
        else
            reset(io)
            return foldr((x, tail) -> Compound(:cons, Term[x, tail]), items; init = receive(io))
        end
    end
end
piece(io, n) = (s = String([read(io, Char) for _ in 1:n]); readline(io); s)
named(s) = s == "true" ? true : s == "false" ? false : Symbol(s)

"A Prolog error in plain words."
function trouble(e::Term)
    text = sprint(show, e)
    inside = e isa Compound && e.name == :error ? e.args[1] : e
    while inside isa Compound && inside.name == :error
        inside = inside.args[1]
    end
    what = inside isa Term && !(inside isa Var) ? inside.name : nothing
    what == :instantiation_error && return LogicError("a value was needed before it was known. Put the step that finds the value earlier in the rule.")
    what == :not_a_rule && return LogicError("there is no rule or fact called `$(pretty(inside.args[1]))` with $(pretty(inside.args[2])) values, so it cannot be called. Only rules, facts and built-in steps can.")
    what == :type_error && return LogicError("the wrong kind of value: expected $(inside.args[1]), got $(pretty(inside.args[2]))")
    what == :evaluation_error && return SumError("this sum has no answer: $(pretty(inside.args[1]))")
    what == :resource_error && return LogicError("it ran out of memory. Often a rule that calls itself without end.")
    LogicError("the engine reported: $text")
end
