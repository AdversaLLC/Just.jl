# Answers in words.

struct Explanation
    text::String
end
Base.show(io::IO, e::Explanation) = print(io, e.text)
Base.string(e::Explanation) = e.text

const WORDS = Dict("\\+" => "not", "=<" => "<=", "\$eq" => "==", "\$ne" => "!=", "\$count" => "countall", "=" => "unifies")
const BETWEEN = Set([:<=, :>=, :<, :>, :(==), :(!=), :+, :-, :*, :/])

function pretty(t::Term)
    t isa Var && return startswith(string(t.name), r"_|#") ? "_" : string(t.name)
    t isa Const && return t.name isa AbstractString ? repr(t.name) : string(t.name)
    if t.name in (:cons, :cend)
        proper_list(t) && return "[" * join((pretty(x) for x in elements(t)), ", ") * "]"
        return "[" * pretty(t.args[1]) * " | " * pretty(t.args[2]) * "]"
    end
    name = Symbol(get(WORDS, string(t.name), string(t.name)))
    name == Symbol(",") && return pretty(t.args[1]) * " & " * pretty(t.args[2])
    name == Symbol("\$goal") && t.args[2].name == :cend && return pretty(t.args[1])
    name == Symbol("\$goal") && return "call(" * join((pretty(a) for a in [t.args[1]; elements(t.args[2])]), ", ") * ")"
    name == :float && return pretty(t.args[1])
    name in BETWEEN && length(t.args) == 2 && return pretty(t.args[1]) * " $name " * pretty(t.args[2])
    isempty(t.args) ? string(name) : string(name, "(", join((pretty(a) for a in t.args), ", "), ")")
end
sentence(r::Clause) = pretty(r.head) * (isempty(r.body) ? "" : " <<= " * join((pretty(g) for g in r.body), " & "))

note!(lines, depth, text) = push!(lines, "  "^depth * text)
from(i, rules) = isempty(rules[i].body) ? "fact $i" : "rule $i: $(sentence(rules[i]))"

function because!(lines, p::Term, rules, depth)
    p isa Compound || return
    if p.name == :and
        foreach(a -> because!(lines, a, rules, depth), p.args)
    elseif p.name == :b
        t = p.args[1]
        t isa Const && t.name == true || note!(lines, depth, "$(pretty(t)): yes")
    else
        note!(lines, depth, "$(pretty(p.args[2])): yes, by $(from(p.args[1].name, rules))")
        because!(lines, p.args[3], rules, depth + 1)
    end
end

function because_not!(lines, p::Term, rules, depth)
    goal = pretty(p.args[1])
    p.name == :stop && return note!(lines, depth, "$goal: no")
    tried = elements(p.args[2])
    isempty(tried) && return note!(lines, depth, "$goal: no, nothing in the rules fits it")
    note!(lines, depth, "$goal: no")
    for r in tried
        note!(lines, depth + 1, "$(from(r.args[1].name, rules)) got stuck at")
        because_not!(lines, r.args[2], rules, depth + 2)
    end
end
