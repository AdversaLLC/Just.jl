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
'$val'(A, A).
'$sum'(A) :- compound(A), functor(A, F, N), '$op'(F, N).
'$op'(+,2). '$op'(-,2). '$op'(*,2). '$op'(/,2). '$op'(mod,2). '$op'(-,1).
'$len'(L, N) :- '$len'(L, 0, N).
'$len'([], N, N).
'$len'([_|T], M, N) :- K is M + 1, '$len'(T, K, N).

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
