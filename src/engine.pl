% The part that runs inside Scryer or SWI-Prolog. Only standard Prolog, so both run the same text.
'$loop' :- read(Q), '$serve'(Q).
'$serve'(end_of_file) :- !, halt.
'$serve'(Q) :- catch('$do'(Q, A), E, A = error(E)), '$put'(A), write(done), nl, flush_output, '$loop'.

'$do'(all(G,V), ok(L)) :- findall(V, G, L).
'$do'(one(G,V), ok(L)) :- ( call(G) -> L = [V] ; L = [] ).
'$do'(why(G), ok(L)) :- ( '$why'(G, P) -> L = [P] ; L = [] ).
'$do'(whynot(G), ok([P])) :- '$whynot'(G, 8, P).

% Answers go out one piece per line, with lengths, so no text can be mistaken for something else.
'$put'(T) :- var(T), !, write('v '), write(T), nl.
'$put'(T) :- integer(T), !, write('i '), write(T), nl.
'$put'(T) :- number(T), !, write('f '), write(T), nl.
'$put'(T) :- T == [], !, write(n), nl.
'$put'(T) :- atom(T), !, atom_length(T, N), write('a '), write(N), nl, write(T), nl.
'$put'([H|T]) :- !, write(l), nl, '$put'(H), '$put'(T).
'$put'(T) :- functor(T, F, A), atom_length(F, N), write('c '), write(A), write(' '), write(N), nl, write(F), nl, '$args'(1, A, T).
'$args'(I, N, _) :- I > N, !.
'$args'(I, N, T) :- arg(I, T, X), '$put'(X), J is I + 1, '$args'(J, N, T).

% Julog's == and != work out sums first.
'$eq'(A, B) :- '$val'(A, X), '$val'(B, Y), ( number(X), number(Y) -> X =:= Y ; X == Y ).
'$ne'(A, B) :- \+ '$eq'(A, B).
'$val'(A, _) :- var(A), !, throw(error(instantiation_error, compare)).
'$val'(A, X) :- '$sum'(A), !, X is A.
% A whole number to a negative power is a decimal number, as in Julia, on every engine.
'$val'(B ^ E, X) :- '$val'(B, B1), '$val'(E, E1), integer(B1), integer(E1), E1 < 0, !, X is float(B1) ** E1.
% Given something that is not a number at all, like max(old, new), it is data. Any other fault is an error, not a silent no.
'$val'(A, X) :- '$function'(A), catch(X is A, error(type_error(evaluable, _), _), fail), !.
'$val'(A, A).
'$sum'(A) :- compound(A), functor(A, F, N), '$op'(F, N).
'$op'(+,2). '$op'(-,2). '$op'(*,2). '$op'(/,2). '$op'(mod,2). '$op'(-,1).
% These are sums only when their values are numbers; otherwise they are data, like any other structure.
'$function'(A) :- compound(A), functor(A, F, N), '$name'(F, N).
'$name'(abs,1). '$name'(sign,1). '$name'(min,2). '$name'(max,2). '$name'(sqrt,1). '$name'(exp,1). '$name'(log,1). '$name'(^,2).
'$name'(sin,1). '$name'(cos,1). '$name'(tan,1). '$name'(round,1). '$name'(truncate,1). '$name'(floor,1). '$name'(ceiling,1). '$name'(rem,2).
'$count'(G, N) :- findall(x, G, L), '$len'(L, N).
'$len'(L, N) :- '$len'(L, 0, N).
'$len'([], N, N).
'$len'([_|T], M, N) :- K is M + 1, '$len'(T, K, N).

% A goal that is only known while running may be a rule, a fact or a harmless step, never a command of the engine itself.
'$goal'(G, _) :- var(G), !, throw(error(instantiation_error, call)).
'$goal'(F, More) :- '$more'(F, More, G), '$run'(G).
% The steps that hold other goals check those goals the same way.
'$run'(not(G)) :- !, \+ '$goal'(G, []).
'$run'('!'(G)) :- !, \+ '$goal'(G, []).
'$run'(C) :- C =.. [call, F|More], !, '$goal'(F, More).
'$run'(findall(T, G, L)) :- !, findall(T, '$goal'(G, []), L).
'$run'(forall(A, B)) :- !, \+ ( '$goal'(A, []), \+ '$goal'(B, []) ).
'$run'('<='(A, B)) :- !, A =< B.
'$run'('=='(A, B)) :- !, '$eq'(A, B).
'$run'('!='(A, B)) :- !, '$ne'(A, B).
'$run'(G) :- '$allowed'(G), !, call(G).
'$run'(G) :- functor(G, Name, N), throw(error(not_a_rule(Name, N), call)).
'$more'(G, [], G) :- !.
'$more'(F, More, G) :- F =.. A, '$join'(A, More, B), G =.. B.
'$join'([], L, L).
'$join'([H|T], L, [H|M]) :- '$join'(T, L, M).
'$allowed'(G) :- '$user'(G), !.
'$allowed'(G) :- '$list'(G), !.
'$allowed'(true). '$allowed'(false). '$allowed'(fail). '$allowed'(_ > _). '$allowed'(_ < _). '$allowed'(_ >= _). '$allowed'(_ =< _). '$allowed'(_ is _).

% Why something is true: p(Rule, Goal, Reasons), or b(Goal) for a built-in step.
'$why'(G, _) :- var(G), !, throw(error(instantiation_error, why)).
'$why'((A,B), and(P,Q)) :- !, '$why'(A, P), '$why'(B, Q).
'$why'((A;B), P) :- !, ( '$why'(A, P) ; '$why'(B, P) ).
'$why'(G, p(I,G,P)) :- '$user'(G), !, '$rule'(I, G, B), '$why'(B, P).
'$why'(G, b(G)) :- call(G).

% Why something is false: for each rule that fits, the furthest step it reached.
'$whynot'(G, D, n(G,L)) :- D > 0, '$user'(G), !, E is D - 1, findall(R, '$stuck'(G, E, R), L).
'$whynot'(G, _, stop(G)).
'$stuck'(G, D, r(I,P)) :- '$rule'(I, G, B), '$steps'(B, S, []), '$furthest'(S, Bad), '$whynot'(Bad, D, P).
'$steps'(G, [G|T], T) :- var(G), !.
'$steps'((A,B), S, T) :- !, '$steps'(A, S, M), '$steps'(B, M, T).
'$steps'(G, [G|T], T).
'$furthest'(S, Bad) :- '$cut'(S, Before, Bad), '$all'(Before), !.
'$cut'([H|T], [H|B], Bad) :- '$cut'(T, B, Bad).
'$cut'([H|_], [], H).
'$all'([]).
'$all'([G|T]) :- call(G), '$all'(T).
