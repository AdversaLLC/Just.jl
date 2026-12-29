using Just, Test
import Julog
const FAMILY = @julog [
    parent(tom, bob) <<= true, parent(bob, ann) <<= true, parent(bob, joe) <<= true, age(ann, 12) <<= true, age(joe, 30) <<= true,
    grand(X, Z) <<= parent(X, Y) & parent(Y, Z),
    adult(X) <<= age(X, N) & (N >= 18),
    child(X) <<= age(X, N) & not(adult(X))]
error_text(f) = try f(); "no error" catch e; sprint(showerror, e) end
# Run one part with: julia --project=. test/runtests.jl swi (or scryer, learning)
const PARTS = isempty(ARGS) ? ["swi", "scryer", "learning", "adapter"] : ARGS
new(rules; kw...) = Logic(rules; memory = nothing, kw...)

@testset "engine $e" for e in filter(in(Symbol.(PARTS)), [:swi, :scryer])
    kb = new(FAMILY; engine = e)
    @testset "answers" begin
        @test ask(kb, @julog(grand(tom, Who))) == [(Who = :ann,), (Who = :joe,)]
        @test holds(kb, @julog(adult(joe))) && !holds(kb, @julog(adult(ann)))
        @test ask(kb, @julog(child(X))) == [(X = :ann,)]
        @test ask(kb, @julog(parent(tom, bob))) == [(;)] && isempty(ask(kb, @julog(parent(ann, tom))))
        @test ask(kb, @julog([parent(tom, X), age(Y, A), parent(X, Y)])) == [(X = :bob, Y = :ann, A = 12), (X = :bob, Y = :joe, A = 30)]
        @test ask(kb, @julog(parent(_, X)))[1] == (X = :bob,)
    end
    @testset "same as Julog: $q" for q in [@julog(grand(A, B)), @julog(adult(A)), @julog(or(adult(A), child(A))), @julog(forall(age(X, N), N > 3)),
            @julog(exists(age(A, N), N > 20)), @julog(imply(adult(tom), child(joe))), @julog(countall(parent(X, Y), C)), @julog(unifies(A, f(b)))]
        yes, all = Julog.resolve(q, FAMILY)
        @test holds(kb, q) == yes
        q.name in (:grand, :adult, :or) && @test Set(r.A for r in ask(kb, q)) == Set(s[Julog.Var(:A)].name for s in all)
    end
    @testset "values survive the trip" begin
        odd = ["it's", "a\\b", "line\nbreak", "é 漢 🙂", "", "').halt.", "done", "true"]
        k = new([Julog.Clause(Julog.Compound(:v, Julog.Term[Julog.Const(x)]), []) for x in [odd; 1; -3; 2.5; 1e30; 1e-9; 2^62; big(2)^80; Symbol("A b"); true]]; engine = e)
        @test [r.X for r in ask(k, @julog(v(X)))] == [odd; 1; -3; 2.5; 1e30; 1e-9; 2^62; big(2)^80; Symbol("A b"); true]
        @test all(holds(k, Julog.Compound(:v, Julog.Term[Julog.Const(x)])) for x in odd)
        l = new(@julog([l([1, [a, "b"], []]) <<= true, o([a | T]) <<= true, s(f(X, g(2))) <<= true]); engine = e)
        @test ask(l, @julog(l(X))) == [(X = [1, [:a, "b"], []],)]
        @test string(ask(l, @julog(s(X)))[1].X) == "f(_, g(2))"
        long = foldr((x, t) -> Julog.Compound(:cons, Julog.Term[Julog.Const(x), t]), 1:20_000; init = @julog(list[]))
        @test ask(new([Julog.Clause(Julog.Compound(:big, Julog.Term[long]), [])]; engine = e), @julog(big(X)))[1].X == 1:20_000
    end
    @testset "sums" begin
        k = new(@julog([half(X, Y) <<= is(Y, X / 2), next(X, Y) <<= is(Y, X + 1), same(X, Y) <<= (X + 1 == Y), rest(X, Y) <<= is(Y, mod(X, 3))]); engine = e)
        @test ask(k, @julog(half(4, Y)))[1].Y === 2.0 && ask(k, @julog(half(5, Y)))[1].Y === 2.5
        @test ask(k, @julog(next(4, Y)))[1].Y === 5 && ask(k, @julog(rest(-1, Y)))[1].Y === mod(-1, 3)
        @test holds(k, @julog(same(1, 2))) && !holds(k, @julog(same(1, 3)))
    end
    @testset "sums as in Julia, also where the engines give up" begin
        k = new(@just([c(X, Y) <<= is(Y, X * 9 / 5 + 32), over(X) <<= is(X, 1 / 0), m(X, Y) <<= member(X, [1]) & is(Y, X / 0)]); engine = e)
        for x in (0.0, -0.0, 100, 1e308, Inf, -Inf, NaN, 2.5, -40, 5e-324)
            @test isequal(ask(k, @just(c($x, Y)))[1].Y, x * 9 / 5 + 32)
        end
        @test ask(k, @just(over(X)))[1].X === Inf
        @test occursin("no answer", error_text(() -> ask(k, @just(m(X, Y)))))     # Julog has no member: an error, not a wrong no
    end
    @testset "own rule with an engine's name" begin
        k = new(@julog([length(plank, long) <<= true, append(a, b, c) <<= true, two(X) <<= member(X, [1, 2])]); engine = e)
        @test ask(k, @julog(length(plank, X))) == [(X = :long,)] && ask(k, @julog(append(a, b, X))) == [(X = :c,)]
        @test ask(k, @julog(two(X))) == [(X = 1,), (X = 2,)]
        @test length(ask(new(@julog([z(1) <<= true]); engine = e), @julog(append(X, Y, [1, 2])))) == 3
    end
    @testset "rules may come in any order" begin
        @test length(ask(new(@julog([a(1) <<= true, b(1) <<= true, a(2) <<= true]); engine = e), @julog(a(X)))) == 2
    end
    @testset "problems in plain words" begin
        @test occursin("Did you mean `parent`", error_text(() -> ask(kb, @julog(parnt(tom, X)))))
        @test occursin("rule 1: a(X) <<= bb(X)", error_text(() -> ask(new(@julog([a(X) <<= bb(X), b(1) <<= true]); engine = e), @julog(a(1)))))
        @test occursin("used with 1 values, but its rules have 2", error_text(() -> ask(kb, @julog(parent(tom)))))
        @test occursin("built in", error_text(() -> ask(new(@julog([write(X) <<= true]); engine = e), @julog(write(1)))))
        @test occursin("needed before it was known", error_text(() -> ask(new(@julog([f(X) <<= X > 1]); engine = e), @julog(f(X)))))
        @test occursin("no answer", error_text(() -> ask(new(@julog([d(X) <<= is(X, mod(1, 0))]); engine = e), @julog(d(X)))))
        @test occursin("brackets", error_text(() -> ask(new(@julog([n(1) <<= true, a(X) <<= n(X) & X >= 1]); engine = e), @julog(a(1)))))
        @test occursin("halt", error_text(() -> ask(kb, @julog(halt()))))
        loop = new(@julog([up(N) <<= is(M, N + 1) & up(M) & true, ok(1) <<= true]); engine = e, seconds = 1)
        @test occursin("Just", error_text(() -> ask(loop, @julog(up(1)))))
        @test holds(loop, @julog(ok(1)))   # carries on afterwards
    end
    @testset "why" begin
        yes = string(why(kb, @julog(grand(tom, ann))))
        @test occursin("grand(tom, ann): yes, by rule 6: grand(X, Z) <<= parent(X, Y) & parent(Y, Z)", yes) && occursin("  parent(tom, bob): yes, by fact 1", yes)
        no = string(why(kb, @julog(adult(ann))))
        @test occursin("adult(ann): no", no) && occursin("12 >= 18: no", no)
        @test occursin("nothing in the rules fits", string(why(kb, @julog(age(tom, X)))))
    end
    @testset "an interrupted question leaves nothing behind" begin
        k = new(@julog([color(car, red) <<= true, size(car, 7) <<= true, slow(X) <<= between(1, 400000000, X) & (X > 399999999)]); engine = e, seconds = 30)
        @test ask(k, @julog(color(car, X))) == [(X = :red,)]
        t = @async try ask(k, @julog(slow(X))) catch err; err end
        sleep(0.5); schedule(t, InterruptException(); error = true)
        @test fetch(t) isa InterruptException
        @test ask(k, @julog(color(car, X))) == [(X = :red,)] && ask(k, @julog(size(car, X))) == [(X = 7,)]
    end
    @testset "text without a UTF-8 language setting" begin
        withenv("LC_ALL" => "C", "LANG" => "C") do
            k = new(@julog([who(p1, "Zoë") <<= true]); engine = e)
            @test holds(k, @julog(who(p1, "Zoë"))) && !holds(k, @julog(who(p1, "Zoé"))) && ask(k, @julog(who(p1, X))) == [(X = "Zoë",)]
        end
    end
    @testset "two counts in one rule" begin
        k = new(@julog([plays(al, red) <<= true, plays(bo, red) <<= true, plays(cy, blue) <<= true, captain(al, red) <<= true,
            full(T) <<= countall(plays(X, T), 2) & countall(captain(X, T), 1), sizes(A, B) <<= countall(plays(X, red), A) & countall(plays(X, blue), B)]); engine = e)
        @test holds(k, @julog(full(red))) && !holds(k, @julog(full(blue)))
        @test ask(k, @julog(sizes(A, B))) == [(A = 2, B = 1)]
        @test occursin("countall", string(why(k, @julog(full(red)))))
    end
    @testset "== works out functions" begin
        k = new(@julog([at(a, 1) <<= true, at(b, 2) <<= true, at(c, 5) <<= true, tag(max(old, new)) <<= true,
            beside(X, Y) <<= at(X, A) & at(Y, B) & (abs(A - B) == 1), apart(X, Y) <<= at(X, A) & at(Y, B) & (abs(A - B) != 1)]); engine = e)
        @test ask(k, @julog(beside(b, Y))) == [(Y = :a,)] && ask(k, @julog(apart(b, Y))) == [(Y = :b,), (Y = :c,)]
        @test all(holds(k, q) for q in @julog([max(2, 3) == 3, min(2, 3) == 2, sqrt(16) == 4, abs(-7 / 2) == 3.5, 2^3 == 8, round(2.6) == 3, floor(2.6) == 2]))
        @test holds(k, @julog([tag(T), T == max(old, new)])) && !holds(k, @julog([tag(T), T == max(old, old)]))    # names stay data
        @test holds(k, @julog(2^(-1) == 0.5)) && !holds(k, @julog(2^(-1) != 0.5))                                  # the same on every engine
        @test occursin("wrong kind of value", error_text(() -> holds(k, @julog(rem(7, 2.0) == 1))))                # a fault is an error, not a no
    end
    @testset "sums of more than two" begin
        k = new(@julog([add(X, Y, Z, T) <<= is(T, X + Y + Z), mul(X, Y, Z, T) <<= is(T, X * Y * Z / 2), four(X) <<= (X + X + X + X == 8)]); engine = e)
        @test ask(k, @julog(add(1, 2, 3, T))) == [(T = 6,)] && ask(k, @julog(mul(2, 3, 5, T))) == [(T = 15.0,)]
        @test holds(k, @julog(four(2))) && !holds(k, @julog(four(3)))
        # also when the sum arrives as a value, in a question or in a fact
        k = new(@julog([calc(E, T) <<= is(T, E), price(pen, 1 + 2 + 3) <<= true, total(I, T) <<= price(I, E) & is(T, E), same(E, V) <<= (E == V)]); engine = e)
        @test ask(k, @julog(calc(1 + 2 + 3, T))) == [(T = 6,)] && ask(k, @julog(total(pen, T))) == [(T = 6,)] && holds(k, @julog(same(2 * 3 * 4, 24)))
    end
    @testset "answers that print alike stay apart" begin
        c(n, a...) = Julog.Compound(n, Julog.Term[x isa Julog.Term ? x : Julog.Const(x) for x in a])
        k = new([Julog.Clause(c(:has, x), []) for x in (c(:tag, "7"), c(:tag, 7), c(:tag, Symbol("7")), c(:tag, 7.0))]; engine = e)
        @test length(ask(k, @julog(has(T)))) == 4
    end
    @testset "a question can only call rules" begin
        c(n, a...) = Julog.Compound(n, Julog.Term[x isa Julog.Term ? x : Julog.Const(x) for x in a])
        file = tempname(); X = Julog.Var(:X)
        run = c(:shell, Symbol("touch $file"))
        k = new(@julog([p(a) <<= true, p(b) <<= true, sum3(A, B, C) <<= is(C, A + B), run(G) <<= call(G), do_it(G) <<= G]); engine = e)
        for q in Any[c(:call, run), c(:call, :shell, Symbol("touch $file")), c(:call, c(:call, run)), c(:not, c(:call, run)), c(:run, run), c(:do_it, run),
                c(:do_it, c(:not, run)), c(:do_it, c(Symbol(","), run, run)), c(:do_it, c(:(:), :system, run)), c(:do_it, c(:findall, X, run, X)),
                c(:findall, X, c(:call, run), X), Julog.Term[c(:unifies, X, run), X], Julog.Term[c(:unifies, X, run), c(:call, X)],
                Julog.Term[c(:unifies, X, :shell), c(:call, X, Symbol("touch $file"))]]
            @test occursin("no rule or fact called `shell`", error_text(() -> ask(k, q))) || occursin("cannot be called", error_text(() -> ask(k, q)))
        end
        @test !isfile(file)
        @test ask(k, @julog(call(p(X)))) == [(X = :a,), (X = :b,)] && ask(k, @julog(call(sum3, 1, 2, X))) == [(X = 3,)]
        @test ask(k, @julog(run(p(X)))) == [(X = :a,), (X = :b,)] && holds(k, @julog(do_it(member(2, [1, 2])))) && holds(k, @julog(do_it(2 > 1)))
        @test ask(k, @julog([unifies(F, sum3(1)), call(F, 4, X)]))[1].X == 5 && holds(k, @julog(do_it(not(p(c)))))
        @test occursin("p(a): yes", string(why(k, @julog(do_it(p(a))))))
        # the harmless steps still work in a goal that is only known while running
        @test all(holds(k, q) for q in @julog([do_it(2 >= 1), do_it(1 <= 2), do_it(1 + 1 == 2), do_it(1 != 2), do_it(call(p(a))), do_it(forall(p(X), p(X)))]))
        @test ask(k, @julog(do_it(findall(X, p(X), L))))[1].L == [:a, :b] && holds(k, @julog([unifies(G, >=(3)), call(G, 2)])) && !holds(k, @julog([unifies(G, >=(3)), call(G, 4)]))
        @test occursin("needs a rule's name", error_text(() -> ask(k, c(:call, 1, :x))))
        # facts cannot carry commands either: these names are acted on while the engine loads the rules
        fact(h) = [Julog.Clause(h, [])]
        for h in Any[c(:term_expansion, c(Symbol(":-"), :marker, true), c(Symbol(":-"), run)), c(:goal_expansion, c(:q, :a), run), c(Symbol(":-"), run),
                c(Symbol("\$allowed"), X), c(Symbol("\$user"), X), c(Symbol("\$list"), X), c(:initialization, run)]
            @test occursin("built in", error_text(() -> holds(new(fact(h); engine = e), @julog(member(1, [1])))))
            @test occursin("built in", error_text(() -> (k2 = new(@julog([p(a) <<= true]); engine = e); add!(k2, fact(h)); holds(k2, @julog(p(a))))))
        end
        @test !isfile(file)
    end
    @testset "adding facts" begin
        k = new(FAMILY; engine = e); ask(k, @julog(grand(tom, X)))
        add!(k, @julog([parent(ann, eve) <<= true]))
        @test holds(k, @julog(grand(bob, eve)))
    end
end

"learning" in PARTS && @testset "learning" begin
    file = tempname()
    kb = Logic(FAMILY; memory = file)
    q = @julog(grand(tom, X))
    first3 = [ask(kb, q) for _ in 1:3]
    @test all(==([(X = :ann,), (X = :joe,)]), first3)
    @test occursin(r"grand\(\+,-\): uses (swi|scryer)", string(learned(kb)))
    @test occursin("grand(+,-): uses", string(learned(Logic(FAMILY; memory = file))))          # remembered
    @test string(learned(Logic(FAMILY[1:3]; memory = file))) == "Nothing learned yet."          # other rules
    # Told that one engine is much faster, it switches to it.
    for (fast, slow) in ((:swi, :scryer), (:scryer, :swi))
        s = kb.lessons.seen["grand(+,-)"]; s.times[fast] .= 1; s.times[slow] .= 1e6
        used = Just.choose(e -> (Julog.Const(e.name)), kb, "grand(+,-)")
        @test used.name == fast
    end
    # When the preferred engine dies, the other one answers.
    s = kb.lessons.seen["grand(+,-)"]; s.times[:swi] .= 1; s.times[:scryer] .= 1e6
    result = Just.choose(e -> e.name == :swi ? throw(Just.TooLong(1)) : Julog.Const(:rescued), kb, "grand(+,-)")
    @test result.name == :rescued
    list(x) = Julog.Compound(:cons, Julog.Term[Julog.Const(x), Julog.Compound(:cend, Julog.Term[])])
    @test occursin("different answers", error_text(() -> Just.choose(e -> list(e.name), kb, "new kind")))
    # Once the engines disagree, both are asked every time, also after a restart, so it cannot pass unnoticed.
    split(k) = error_text(() -> Just.choose(e -> list(e.name), k, "split"))
    agree(k) = Just.choose(e -> list(:same), k, "split")
    foreach(_ -> agree(kb), 1:5)
    kb.lessons.seen["split"].asked = Just.LOOK_AGAIN - 1
    @test occursin("different answers", split(kb))
    foreach(_ -> agree(kb), 1:5)
    @test all(occursin("different answers", split(kb)) for _ in 1:5)
    @test occursin("once disagreed", string(learned(kb))) && occursin("different answers", split(Logic(FAMILY; memory = file)))
    seven(x) = Julog.Compound(:cons, Julog.Term[Julog.Compound(:tag, Julog.Term[Julog.Const(x)]), Julog.Compound(:cend, Julog.Term[])])
    @test occursin("different answers", error_text(() -> Just.choose(e -> seven(e.name == :swi ? 7 : "7"), kb, "print alike")))
    write(file, "not [ toml"); @test ask(Logic(FAMILY; memory = file), q) == first3[1]           # damaged notes do no harm
end

"adapter" in PARTS && @testset "adapter" begin
    kb = new(FAMILY)
    foreach(_ -> ask(kb, @julog(grand(tom, X))), 1:2); ask(kb, @julog(adult(joe)))
    @test occursin("grand(+,-): 2 times", string(slowest(kb)))
    text = string(brief(kb, "grand(+,-)"))
    @test occursin("grand(X, Z) <<= parent(X, Y) & parent(Y, Z)", text) && occursin("ann", text) && !occursin("adult", text)
    good(x) = get(Dict(:tom => [:ann, :joe]), x, Symbol[])
    q = @julog([grand(tom, X), grand(bob, X), grand(nobody, X)])
    faster!(kb, "grand(+,-)", good; tests = q)
    @test ask(kb, @julog(grand(tom, Who))) == [(Who = :ann,), (Who = :joe,)]
    @test occursin("grand(+,-)", string(versions(kb)))
    # A wrong one never gets in, and the reason is shown.
    e = error_text(() -> faster!(kb, "grand(+,-)", x -> [:ann]; tests = q))
    @test occursin("not swapped in", e) && occursin("grand(tom, X)", e)
    @test occursin("not swapped in", error_text(() -> faster!(kb, "grand(+,-)", x -> error("oops"); tests = q)))
    @test occursin("at least", error_text(() -> faster!(kb, "grand(+,-)", good; tests = q[1:1])))
    # One that goes wrong later is caught by the regular second look, and the rules take over.
    broken = Ref(false)
    faster!(kb, "grand(+,-)", x -> broken[] ? [:wrong] : good(x); tests = q)
    broken[] = true
    seen = @test_logs (:warn, r"swapped out") match_mode = :any [ask(kb, @julog(grand(tom, X))) for _ in 1:Just.SECOND_LOOK]
    @test seen[end] == [(X = :ann,), (X = :joe,)] && string(versions(kb)) == "No fast versions in use."
    # One that crashes is never the user's problem.
    faster!(kb, "grand(+,-)", x -> broken[] ? good(x) : error("oops"); tests = q); broken[] = false
    @test (@test_logs (:warn, r"swapped out") match_mode = :any ask(kb, @julog(grand(tom, X)))) == [(X = :ann,), (X = :joe,)]
    # Yes/no questions, two unknowns, the same unknown twice, new rules.
    faster!(kb, "adult(+)", x -> x == :joe; tests = @julog([adult(joe), adult(ann), adult(tom)]))
    @test holds(kb, @julog(adult(joe))) && !holds(kb, @julog(adult(ann)))
    faster!(kb, "parent(-,-)", () -> [(:tom, :bob), (:bob, :ann), (:bob, :joe)]; tests = @julog([parent(X, Y), parent(A, B), parent(P, Q)]))
    @test length(ask(kb, @julog(parent(X, Y)))) == 3 && isempty(ask(kb, @julog(parent(X, X))))
    add!(kb, @julog([parent(ann, eve) <<= true]))
    @test string(versions(kb)) == "No fast versions in use." && length(ask(kb, @julog(parent(X, Y)))) == 4
end

"adapter" in PARTS && @testset "failures teach" begin
    dir = mktempdir()
    kb = Logic(FAMILY; memory = joinpath(dir, "learned.toml"))
    @test string(failures(kb)) == "No failures so far."
    q = @just([grand(tom, X), grand(bob, X), grand(nobody, X)])
    # Right on the three tests, wrong on a question nobody tested: found by the second look.
    sly(x) = x == :tom ? [:ann, :joe] : x == :ann ? [:made_up] : Symbol[]
    faster!(kb, "grand(+,-)", sly; tests = q)
    @test_logs (:warn, r"swapped out") match_mode = :any for _ in 1:Just.SECOND_LOOK; ask(kb, @just(grand(ann, X))); end
    @test occursin("on grand(ann, X) the rules say", string(failures(kb)))
    # The same mistake can never come back, even when the tests given do not look for it.
    @test occursin("grand(ann, X)", error_text(() -> faster!(kb, "grand(+,-)", sly; tests = q)))
    @test string(versions(kb)) == "No fast versions in use."
    ask(kb, @just(grand(tom, X)))
    @test occursin("Earlier versions went wrong here", string(brief(kb, "grand(+,-)")))
    faster!(kb, "grand(+,-)", x -> x == :tom ? [:ann, :joe] : Symbol[]; tests = q)      # a right one is welcome
    @test occursin("grand(+,-)", string(versions(kb)))
    @test count(==('\n'), read(joinpath(dir, "failures.txt"), String)) == 2
end

"adapter" in PARTS && @testset "no wrong version slips through" begin
    # The same question three times is one test.
    kb = new(FAMILY)
    @test occursin("different", error_text(() -> faster!(kb, "grand(+,-)", x -> [:ann, :joe]; tests = @just([grand(tom, X), grand(tom, Y), grand(tom, Z)]))))
    # An answer the rules cannot check in time does not count as right.
    road = new(@just([road(a, b) <<= true, road(b, a) <<= true, road(c, d) <<= true, get(X, Y) <<= road(X, Y), get(X, Y) <<= road(X, M) & get(M, Y)]);
        engine = :swi, seconds = 1)
    faster!(road, "get(+,+)", (x, y) -> x == :c && y == :d; tests = @just([get(c, d), get(d, c), get(c, a)]))
    answers = @test_logs (:warn, r"could not be checked") match_mode = :any [try holds(road, @just(get(b, b))) catch err; err end for _ in 1:Just.SECOND_LOOK]
    @test count(==(false), answers) == Just.SECOND_LOOK - 1 && answers[end] isa Exception
    @test string(versions(road)) == "No fast versions in use." && occursin("could not check", string(failures(road)))
    faster!(road, "get(+,+)", (x, y) -> x == :c && y == :d; tests = @just([get(c, d), get(d, c), get(c, a)]))    # not a known mistake, so not a test
    @test occursin("get(+,+)", string(versions(road)))
    # Putting a version in again does not start the count again.
    sly(x) = x == :tom ? [:ann, :joe] : x == :bob ? [:made_up] : Symbol[]
    wrong, tests = 0, @just([grand(tom, X), grand(ann, X), grand(nobody, X)])
    for _ in 1:5
        try faster!(kb, "grand(+,-)", sly; tests) catch err; err isa LogicError || rethrow() end
        wrong += count(!isempty(ask(kb, @just(grand(bob, X)))) for _ in 1:Just.SECOND_LOOK-1)
    end
    @test wrong < Just.SECOND_LOOK
    # A fast version that mixes up text and numbers is not the same as the rules.
    c(n, a...) = Julog.Compound(n, Julog.Term[x isa Julog.Term ? x : Julog.Const(x) for x in a])
    tags = new([Julog.Clause(c(:has, x, c(:tag, 7)), []) for x in (:a, :b, :c)])
    @test occursin("not swapped in", error_text(() -> faster!(tags, "has(+,-)", x -> [c(:tag, "7")]; tests = @just([has(a, T), has(b, T), has(c, T)]))))
end
