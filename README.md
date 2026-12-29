# Just.jl

**The code that codes to code better.**

Created by Joshua Just.

No code can promise 100%. We promise to show every failure, learn from it, and keep gunning for 100%.

I want a language that gets better at running its own code. It should be easy for people and AI to read, tell you what went wrong in plain words, and rewrite its slow parts while it runs. Just.jl is my first step toward that.

You write rules in Julia, and a Prolog engine works out the answers. Prolog is the Rosetta Stone here: the rule says what is true, and every faster version is a translation of that rule. If a translation disagrees with the rule, the rule wins.

```julia
using Just

family = Logic(@just [
    parent(tom, bob) <<= true,
    parent(bob, ann) <<= true,
    grand(X, Z) <<= parent(X, Y) & parent(Y, Z)])

ask(family, @just(grand(tom, Who)))    # who is Tom's grandchild? ann
holds(family, @just(grand(tom, ann)))  # true
why(family, @just(grand(tom, ann)))
```

`why` prints the reasons:

```
grand(tom, ann): yes, by rule 3: grand(X, Z) <<= parent(X, Y) & parent(Y, Z)
  parent(tom, bob): yes, by fact 1
  parent(bob, ann): yes, by fact 2
```

If the answer is no, it shows the step that failed. If you misspell a rule, it asks whether you meant the right one.

## How it adapts

Just.jl runs each new kind of question on both SWI-Prolog and Scryer Prolog, checks that they agree, and remembers which was faster.

You can also give it a faster version of a rule while the program is running:

```julia
slowest(family)                 # where the time goes
brief(family, "grand(+,-)")     # what a person or an AI needs to write a faster version
faster!(family, "grand(+,-)", my_function; tests = my_questions)
```

The new version only goes in if it matches the rule on every test question. After that, one answer in 100 is checked against the rule. If one is wrong, the fast version is thrown out and the rule takes over. The same happens when the rule can't finish a check in time: an answer nobody could check doesn't count as right. Putting in a new version doesn't restart the count of 100, and the same test question given twice counts once.

## How it learns from failures

Every time a fast version gets something wrong, Just.jl writes down the question and what went wrong. `failures(family)` shows the list. That question becomes a test every later version has to pass, and `brief` tells the next person or AI about it.

The written list is kept when you close the program. The tests made from it aren't yet.

## One test so far

Which places can you reach in a network of 300? Times are for one question on my laptop, in microseconds:

| | Time |
|---|---|
| Just.jl with a fast Julia version swapped in | 15 |
| SWI-Prolog, through Just.jl | 3,074 |
| Scryer Prolog, through Just.jl | 5,647 |
| Julog | 8,867 |

This is one problem, and it suits the trick well. Don't expect the same gain everywhere. You can run it yourself with `test/proof.jl`.

## Install

You need Linux, Julia 1.10 or newer, and both `swipl` and `scryer-prolog` on your path. I've tested it with Julia 1.13.5, SWI-Prolog 9.2.9 and Scryer 0.10.0.

```julia
using Pkg
Pkg.add(url = "https://github.com/AdversaLLC/Just.jl")
```

## What to watch out for

- This is version 0.1. Things will change.
- Passing the tests doesn't prove a fast version is always right. Up to 99 answers can go unchecked before a mistake is caught.
- Put brackets around comparisons in rules: `age(X, N) & (N >= 18)`. Words starting with a capital letter are unknowns.
- Every question to an engine costs roughly 0.1 to 0.2 milliseconds. Tiny jobs are better in plain Julia.
- The engines can't calculate with infinity or NaN. Julog steps in for those questions, which is slower.
- `why` doesn't work yet with rules that use `cut`.
- `==` and `!=` work out sums first, including `abs`, `min`, `max`, `sqrt`, `^`, `round`, `floor`, `ceiling`, `truncate`, `sign`, `exp`, `log`, `sin`, `cos`, `tan` and `rem`.
- A question or a rule can call rules, facts and the built-in steps, and nothing else. `call(shell(...))` is an error, not a command.
- If the two engines ever disagree on a kind of question, both are asked every time from then on, so you keep seeing it.
- Only load rules you trust. They run as programs on your computer.

## What's next

It can't write its own faster versions yet. A person or an AI still has to. That's what I want to build next: it finds its slowest rule, gets a new version written in the background, tests it, and swaps it in. After that come versions in Rust, and fast parts inside other fast parts.

## Thanks

Just.jl is built on [Julog.jl](https://github.com/ztangent/Julog.jl), [Scryer Prolog](https://github.com/mthom/scryer-prolog) and [SWI-Prolog](https://www.swi-prolog.org).

## Tests

```
for p in swi scryer learning adapter; do julia --project=. test/runtests.jl $p & done; wait
```
