# Julog terms to Prolog text and back.

"Gives every Julia variable a plain Prolog name, the same one within a rule."
struct Writer
    names::Dict{Any,String}
end
Writer() = Writer(Dict())

variables(t::Var) = [t]
variables(::Const) = Var[]
variables(t::Compound) = reduce(vcat, (variables(a) for a in t.args); init = Var[])

function atom(name)
    out = IOBuffer()
    print(out, '\'')
    for c in string(name)
        if c == '\'' || c == '\\'
            print(out, '\\', c)
        elseif iscntrl(c)
            c == '\0' && throw(LogicError("text with a zero character cannot be used in rules"))
            print(out, "\\x", string(UInt32(c), base = 16), "\\")
        else
            print(out, c)
        end
    end
    String(take!(push_quote(out)))
end
push_quote(out) = (print(out, '\''); out)

number(x::Bool) = string(x)
number(x::Integer) = string(x)
number(x::AbstractFloat) = isfinite(x) ? string(Float64(x)) : throw(SumError("the engines cannot calculate with $x"))

term(w::Writer, v::Var) = get!(() -> "_V$(length(w.names))", w.names, v.name)
function term(::Writer, c::Const)
    x = c.name
    x isa Union{Integer,AbstractFloat} && return number(x)
    x isa Symbol && return atom(x)
    x isa AbstractString && return "'\$s'(" * atom(x) * ")"
    throw(LogicError("a $(typeof(x)) cannot be used in rules; use names, text, numbers or lists"))
end
function term(w::Writer, t::Compound)
    t.name == :cend && return "[]"
    if t.name == :cons && length(t.args) == 2
        # Flat, not nested: engines read long lists only this way.
        items = String[]
        while t isa Compound && t.name == :cons
            push!(items, term(w, t.args[1]))
            t = t.args[2]
        end
        tail = t isa Compound && t.name == :cend ? "" : "|" * term(w, t)
        return "[" * join(items, ",") * tail * "]"
    end
    isempty(t.args) ? atom(t.name) : call(atom(t.name), (term(w, a) for a in t.args))
end
call(name, args) = string(name, "(", join(args, ","), ")")

"A sum. Division gives a decimal number, as in Julia, on every engine."
function sum_text(w::Writer, t::Term)
    t isa Compound && t.name in (:+, :-, :*, :/, :mod) || return term(w, t)
    parts = [sum_text(w, a) for a in t.args]
    t.name == :/ && (parts[1] = "float($(parts[1]))")
    call(atom(t.name), parts)
end

const COMPARE = Dict(:<= => "=<", :>= => ">=", :< => "<", :> => ">", :(==) => "\$eq", :(!=) => "\$ne")
key(t::Compound) = (t.name, length(t.args))
key(t::Const) = (t.name, 0)

"What rules can use besides the rules themselves."
const BUILT_IN = Set{Tuple{Any,Int}}([
    (true, 0), (false, 0), (:true, 0), (:false, 0), (:fail, 0), (:cut, 0), (:not, 1), (:!, 1), (:exists, 2), (:forall, 2),
    (:imply, 2), (:(=>), 2), (:unifies, 2), (:≐, 2), (:is, 2), (:findall, 3), (:countall, 2),
    ((c, 2) for c in keys(COMPARE))...])
"List helpers: they are only taken from the engine when the rules do not define their own."
const LISTS = Set{Tuple{Any,Int}}([(:append, 3), (:member, 2), (:length, 2), (:reverse, 2), (:select, 3), (:nth0, 3), (:nth1, 3), (:between, 3)])
connective(t) = t isa Compound && t.name in (:and, :or, :call)

"The goals inside a goal, for the ones that hold others."
function inner(t::Term)
    t isa Compound || return Term[]
    t.name in (:and, :or, :not, :!, :exists, :forall, :imply, :(=>)) && return t.args
    key(t) == (:findall, 3) && return [t.args[2]]
    key(t) == (:countall, 2) && return [t.args[1]]
    Term[]
end

function goal(w::Writer, t::Term)
    t isa Var && return "call($(term(w, t)))"
    g(i) = goal(w, t.args[i])
    n = t.name
    t isa Const && return n in (true, :true) ? "true" : n in (false, :false, :fail) ? "fail" : n == :cut ? "!" : term(w, t)
    n == :and && return body(w, t.args)
    n == :or && return isempty(t.args) ? "fail" : "(" * join((goal(w, a) for a in t.args), ";") * ")"
    k = key(t)
    k in ((:not, 1), (:!, 1)) && return "\\+($(g(1)))"
    k == (:exists, 2) && return "once(($(g(1)),$(g(2))))"
    k == (:forall, 2) && return "\\+(($(g(1)),\\+($(g(2)))))"
    k in ((:imply, 2), (:(=>), 2)) && return "(\\+($(g(1)));$(g(1)),$(g(2)))"
    k in ((:unifies, 2), (:≐, 2)) && return call("=", (term(w, a) for a in t.args))
    k == (:is, 2) && return call("is", (term(w, t.args[1]), sum_text(w, t.args[2])))
    k == (:findall, 3) && return call("findall", (term(w, t.args[1]), g(2), term(w, t.args[3])))
    k == (:countall, 2) && return "(findall(x,$(g(1)),_L$(length(w.names))),'\$len'(_L$(length(w.names)),$(term(w, t.args[2]))))"
    length(t.args) == 2 && haskey(COMPARE, n) && return call(atom(COMPARE[n]), (sum_text(w, a) for a in t.args))
    term(w, t)
end
body(w::Writer, goals) = isempty(goals) ? "true" : "(" * join((goal(w, g) for g in goals), ",") * ")"

uses_cut(c::Clause) = any(uses_cut, c.body)
uses_cut(t::Term) = (t isa Union{Const,Compound} && t.name == :cut) || any(uses_cut, inner(t))

defined(rules) = Set{Tuple{Any,Int}}(key(r.head) for r in rules)

function used(t::Term, found = Set{Tuple{Any,Int}}())
    t isa Var && return found
    connective(t) || push!(found, key(t))
    foreach(a -> used(a, found), inner(t))
    found
end

"Names that belong to Prolog itself; both engines refuse new rules for them."
const RESERVED = Set{Any}([:call, :and, :or, :write, :writeq, :print, :nl, :read, :halt, :atom, :number, :integer, :float, :var, :nonvar,
    :compound, :functor, :arg, :copy_term, :assertz, :asserta, :retract, :abolish, :clause, :catch, :throw, :once, :op, :atom_length, :atom_chars,
    :atom_codes, :char_code, :number_codes, :number_chars, :sub_atom, :atom_concat, :open, :close, :setof, :bagof, :repeat, :consult])

"In Julia `a & N > 1` means `(a & N) > 1`; nobody means that in a rule."
missing_brackets(t::Term) = t isa Compound && (haskey(COMPARE, t.name) && any(a -> a isa Compound && a.name == :&, t.args) || any(missing_brackets, t.args))

"Finds misspelled or missing rules before anything runs."
function check(asked, rules)
    have = defined(rules)
    for (i, r) in enumerate(asked)
        r.head isa Var && throw(LogicError("rule $i has no name: $(sentence(r))"))
        (key(r.head) in BUILT_IN || r.head.name in RESERVED) &&
            throw(LogicError("rule $i gives a new meaning to `$(r.head.name)`, which is built in: $(sentence(r))"))
        any(missing_brackets, r.body) &&
            throw(LogicError("put brackets around the comparison, like `age(X, N) & (N >= 18)`.\n  in " * (asked === rules ? "rule $i" : "your question")))
        for k in sort!(collect(reduce(union!, (used(g) for g in r.body); init = Set{Tuple{Any,Int}}())); by = string)
            (k in have || k in BUILT_IN || k in LISTS) && continue
            throw(LogicError(unknown(k, have, asked === rules ? "rule $i: $(sentence(r))" : "your question")))
        end
    end
end

function unknown((name, n), have, place)
    same = sort!([m for (x, m) in have if x == name])
    isempty(same) || return "`$name` is used with $n values, but its rules have $(join(same, " or ")).\n  in $place"
    near = sort!([(distance(string(name), string(x)), string(x)) for (x, _) in have])
    hint = !isempty(near) && near[1][1] <= max(1, length(string(name)) ÷ 3) ? " Did you mean `$(near[1][2])`?" : ""
    "there is no rule or fact called `$name`.$hint\n  in $place"
end

function distance(a, b)
    a, b = collect(a), collect(b)
    row = collect(0:length(b))
    for i in eachindex(a)
        last, row[1] = row[1], i
        for j in eachindex(b)
            last, row[j+1] = row[j+1], min(row[j+1] + 1, row[j] + 1, last + (a[i] != b[j]))
        end
    end
    row[end]
end

"The Prolog list as a Julia vector of terms."
function elements(t::Term)
    out = Term[]
    while t isa Compound && t.name == :cons
        push!(out, t.args[1])
        t = t.args[2]
    end
    out
end

function proper_list(t::Term)
    while t isa Compound && t.name == :cons
        t = t.args[2]
    end
    t isa Compound && t.name == :cend
end

"An answer as an ordinary Julia value. What stays open is a Var; other structures stay Julog terms."
julia(t::Const) = t.name
julia(t::Var) = Var(:_)
julia(t::Compound) = proper_list(t) ? [julia(x) for x in elements(t)] : Compound(t.name, Term[opened(a) for a in t.args])
opened(t::Term) = t isa Var ? Var(:_) : t isa Compound ? Compound(t.name, Term[opened(a) for a in t.args]) : t
