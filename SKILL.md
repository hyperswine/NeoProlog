---
name: infera
description: >-
  Write, run, check, debug and extend Infera, the Prolog-inspired logic language
  implemented in Haskell (files `.infera`, formerly `.nprolog`,
  binary `infera`). Use when the user mentions Infera or NeoProlog, when a
  `.infera` file is present, or when changing
  the Infera parser, analyses, engine, JIT, CLP(Z) solver, standard modules or
  language server in this repository. Do NOT use for ISO Prolog, SWI-Prolog or
  Scryer programs (`.pl`, `:-` syntax), for Datalog engines other than Infera, or
  for the sibling languages FP-RISC (`.fpr`) and Sol (`.sol`).
---

# Infera

Infera (repo `hyperswine/infera`, formerly `NeoProlog`; release 2.7.0) is a logic language with declared or inferred sorts, modes and determinism, indexing
and tabling by default, CLP(Z), DCGs, effect grammars for IO, and hash-addressed modules.

Full reference: [README.md](README.md), [docs/README.md](docs/README.md) (index; dated pages, later wins),
[docs/website/index.html](docs/website/index.html), [general-purpose
runtime](docs/2026-11-15-GENERAL-PURPOSE-IMPLEMENTATION.md) (IO, handles, std), [total
recursion](docs/2026-11-16-TOTAL-RECURSION.md), [current engine](docs/2026-10-17-ENGINE.md). Programs to copy from:
[examples/](examples).

Check `infera --version` first. An installed binary may be older than the source (2.5.0 lacks `std/verify`). Build from the
checkout when in doubt. Binaries up to 2.7.0 have the older command line (`infera FILE` loads a file and opens the REPL;
`--trace`; `+RTS -M`); `infera help` exists only after it.

## Commands
```sh
infera query FILE [GOAL]         # run the file's inline queries, or GOAL ("path a X", ? optional)
infera query --limit 5 FILE GOAL # stop after 5 answers; --json prints one JSON object
infera check FILES...            # diagnostics only, runs nothing; --json for {diagnostics, predicates}
infera run FILE ARGS...          # call `main Args`; every argument after FILE goes to the program
infera trace FILE [GOAL]         # like query, with Call/Exit/Redo/Fail events on stderr
infera repl [FILE]               # the prompt
infera help [COMMAND]            # usage
infera query --memory 4G --max-depth 100000 FILE   # caps; default memory is 3/4 of physical RAM
```

- Always run `check` before running. Answers go to stdout, everything else (errors, diagnostics, trace events) to stderr.
- Exit status, the same for every command: 0 success (an answer, `main` succeeded, no errors found); 1 a negative result
  (`false.`, only undefined answers, `main` failed, `check` found errors); 2 no result (usage, unreadable file, load error,
  fault, depth or memory limit); N for `halt N`. `query FILE` without a goal exits 0 when every query ran.
- REPL: clauses end in `.`, queries in `?`; `:load F`, `:reload`, `:sig PRED`, `:preds`, `:trace QUERY?`, `:quit`. `:sig`
  shows signature and `tabled: yes/no`.
- There is no separate unit-test runner. Put expected facts in inline queries or a `main` that calls `halt 1`, and drive them
  from a script; `std/verify` checks finite domains.

## Syntax (not ISO Prolog)
```prolog
# comment                                  (not %; % is modulo)
append2 [] L L.                          # facts/clauses: juxtaposition, no f(x,y)
append2 [H | T] L [H | R] <- append2 T L R.   # <- instead of :-
greeting N -> "hello, ", wr N, nl.       # DCG; { Goal } embeds a goal
> append2 X Y [1, 2]?                    # inline query, run on load
<- import "std/dcg".                     # directive
<- notable.                              # file-wide directive
```

Terms: `atom`, `Var`, `_`, `42`, `1.5`, `'c'` (a char, **not** a quoted atom), `"str"` (a string, not a char list: use
`str_chars`), `f X (g Y)`, `[1, 2 | T]`. Nested compounds need parentheses. Operators: `=` unify, `==` identity, `!=` delayed
disequality, `is`, `< > <= >=` (note `<=`, not `=<`), `+ - * / % ^`; control `,` `;` `->` `!`, `not`, `once`, `call`,
`forall`, `findall`.

Arithmetic: integers are unbounded; integer `/` and `%` floor (`-7 / 2` is `-4`, `7.0 / 2` is `3.5`). `1 = 1.0` fails. `X = 1
+ 2` keeps the structure; `is`, comparisons, `#` operators and arguments of *numeric sort* evaluate it, so `fib (10 - 2) F`
works.

Declarations: `name : DET (SORT: MODE)... .`

| part | values |
| --- | --- |
| determinism | `det`, `semidet`, `multi`, `nondet` |
| sort | `int float num str char atom any`, `list SORT` |
| mode | `<=` ground at call, `=>` ground after, `<=>` none |
| flags | `table notable index noindex unsafe dynamic io` (`name : table.` covers all arities) |

Declared signatures are contracts **enforced at run time**; inferred ones never raise. Unground input gives `mode error`,
wrong sort gives `sort error`, a failing `det` gives `determinism error`.

## How it differs from Prolog
1. **Tabling is on by default** for recursive pure predicates without a proven termination measure. Left recursion over
   finite facts terminates. But a table computes *every* answer before returning the first (and drops duplicates): an
   infinite generator hangs under `once`, and searches slow down. Use `name : notable.` or `<- notable.`; force memoisation
   with `name : table.`
   Negation through tabled recursion has the well-founded semantics: `r <- not r.` answers `undefined.`, and such
   answers print as `X = a (undefined)`. These programs run on the slower reference engine.
2. **No exceptions.** No `catch`/`throw`. A goal succeeds, fails, or faults. Bugs (division by zero, unknown predicate,
   unbound arithmetic) are faults and cannot be caught: `(X is 1 / 0 -> a ; b)` is still an error. Expected problems are
   values: `ok H`, `err enoent`, `eof`.
3. **Pure by default, and queries are pure.** Output and file reads exist only in `io` predicates (run by `infera run` or
   `:do` in the REPL). `assert`, `retract`, cut, and calls to such predicates need `name : unsafe.` (error `unsafe-call`).
   Recursion that cannot be proved total is acknowledged with `name : partial.` (`partial-recursion` is only a warning).
4. **Undefined predicates and arities are errors**, reported by `check`. `not (p 1)` with no `p/1` faults. Predicates need `p
   : dynamic.` to have no clauses.
5. **Effects never backtrack.** An `io` predicate runs its effects in order; failing after one is a fault. `note T` (stderr)
   is the only output from pure code and prints on every branch it runs.
6. Dynamic facts are solver state: undone on backtracking, reset for each query.

## Verified programs
Tabled search, memoisation, a contract (`infera FILE </dev/null`):

```prolog
edge a b.
edge b c.
edge c a.
path X Y <- edge X Y.
path X Y <- path X Z, edge Z Y.      # left recursive and cyclic: tabled

fib : table.
fib 0 0.
fib 1 1.
fib N F <- N > 1, A is N - 1, B is N - 2, fib A FA, fib B FB, F is FA + FB.

safe_div : semidet (int: <=) (int: <=) (int: =>).
safe_div X Y Q <- Y != 0, Q is X / Y.

> path a X?            # b, c, a
> fib 100 F?           # F = 354224848179261915075
> safe_div 7 2 Q?      # Q = 3
```

CLP(Z): post constraints, then `label`:

```prolog
queens N Qs <- length Qs N, Qs in 1..N, safe Qs, label Qs.
safe [].
safe [Q | Qs] <- apart Q Qs 1, safe Qs.
apart _ [] _.
apart Q [R | Rs] D <- Q #!= R, Q #!= R + D, R #!= Q + D, E is D + 1, apart Q Rs E.

> once (queens 6 Qs)?  # Qs = [2, 4, 6, 1, 3, 5]
> [X, Y] in 0..10, X + Y #>= 7, Cost #= 2 * X + Y, minimize Cost (label [X, Y])?   # X = 0, Y = 7
```

Parsing and reporting with grammars, effects only in `main` (`infera run total.infera scores.txt`, lines such as `ann 3`):

```prolog
<- import "std/dcg".
integer <- alias dcg.integer.
eos <- alias dcg.eos.

rows [] -> [].
rows [row Name Score | Rs] -> name Cs, " ", integer Score, "\n",
  { str_chars Name Cs }, rows Rs.
name [C | Cs] -> [C], { C != ' ', C != '\n' }, name_rest Cs.
name_rest [C | Cs] -> [C], { C != ' ', C != '\n' }, name_rest Cs.
name_rest [] -> [].
whole Rows -> rows Rows, eos.

score (row _ S) S.
report Rows -> lines Rows, { maplist score Rows Ss, sum_list Ss Total }, "total ", wr Total, nl.
lines [] -> [].
lines [row N S | Rs] -> { str_chars N Cs }, seq Cs, padl S 5, nl, lines Rs.

main : io.
main [Path] -> open (file Path) read R,
  ({ R = ok H } -> phrase_from H (whole Rows), close H, say (report Rows)
  ; { R = err Why } -> say_to stderr (fmt "~s: ~w\n" [Path, Why]), halt 1).

> phrase (rows Rs) "ann 3\nbob 12\n", text (report Rs) S?
```

It passes `check` with `partial-recursion` warnings on `rows`, `report`, `whole`.

## IO: effect grammars over a linear world
- `name : io.` plus DCG arrows `->`. The world is hidden and consumed exactly once per effect; pure goals go in `{ }`. Every
  predicate that does IO needs `: io`.
- Branch with `{ Cond } -> effects ; effects`. A plain `;` around effects is rejected (`world values must form one linear
  chain`). Effects inside `not` or `findall` are rejected; **failing after an effect is a fault** (exit 2), never
  backtracking.
- Loops are recursion: `each [] -> []. each [X | Xs] -> say (wr X), each Xs.` (`each : io.`)
- Operations: `open Addr Mode R`, `read_line H R`, `read_chars H N R`, `read_bytes H N R`, `write H Str R`, `say G`, `say_to
  H G`, `phrase_from H G`, `phrase_from_file G Path`, `close H`, `accept L R`, `wait Hs Ms Ready`, `getenv N R`, `now T`,
  `sleep Ms`, `list_dir P R`, `stat P R`, `remove P R`, `rename A B R`, `make_dir P R`, `halt N`.
- Addresses: `file P`, `string S`, `tcp Host Port`, `listen Port`, `unix P`, `udp Port`, and handles `stdin stdout stderr`.
  Modes: `read write append update`, `binary M`.
- DCG text helpers: `"lit"`, `wr T`, `nl`, `sp`, `seq Cs`, `fmt "~w ~d ~s ~a ~n" Args`, `padl T W`, `padr T W`. `~w` quotes
  strings; `~s` does not.
- Queries are pure (`effect-in-query` error otherwise): `text G S` gives the string a grammar describes and `phrase G
  "text"` parses. Print with `say G` in an `io` predicate under `infera run`, or `:do say G` in the REPL. `note T` writes
  to stderr for debugging in pure code. `write`/`print`/`writeln`/`nl`/`emit`/`read_file` were removed in 3.0.

Sockets/stdin examples: [wc](examples/wc.infera), [http_hello](examples/http_hello.infera), [chat](examples/chat.infera)
(only `wc` was run while writing this file).

## Standard modules
`std/list`, `std/order`, `std/aggregate` load implicitly (the prelude) and their names are bare; `<- noprelude.` disables
them for that file. Import the rest: `std/assoc str dcg io net os coroutine verify clpz bdd clpb clpq delimited`. An import makes a namespace, so call
`str.split`, `assoc.get_assoc`, `coroutine.freeze`, or write `freeze <- alias coroutine.freeze.` once and then `freeze`. Your own
`append` replaces the name in your file only; the library keeps calling its own, and `list.append` still reaches it.

Argument orders that surprise: `foldl F List Acc Result` calls `F X Acc New`; `sort 0 gt List Sorted` (field 0 = whole term,
`lt lte gt gte`); `split Text Sep Parts`; `put_assoc Key Map Value New`; pairs are `pair K V`; `aggregate_all count G N`,
`aggregate_all (max X) G M`; `compare O X Y` gives `lt`/`eq`/`gt`. `maplist (plus 1) ...` is an error: `plus` is a functor,
so name a predicate. Coroutines (`std/coroutine`): `freeze`, `when`; with it loaded, `A != B` suspends like them. `std/verify`: `verify_all Domain Check R` gives `proved`, `refuted
X Why`, `empty_domain`.

## Modules
`<- import "./lib/shapes".` imports `lib/shapes.infera` relative to the importing file; call `shapes.area X Y`. `as NAME`
renames (`<- import "./other/shapes" as other.`); two imports with one name are an error. Everything is public, imports are
not transitive, and there is no configuration file or registration. `name <- alias ns.name.` is per file, resolved at load,
for every arity. A bare name resolves in the file where it is written, also as data (`maplist double Xs`). Qualified names
use a full stop with no spaces (`dcg.number`); the 2.x `mod:name` is an error. Defining a builtin is an error. Attribute hooks
are qualified heads: `boolean.attr_unify_hook`.

## CLP(Z) notes
`X in 1..9` (`inf`/`sup`), `#= #!= #< #> #<= #>=`, `all_different`, `reify (A #< B) T`, `label`, `minimize Cost (label Vars)`
(branch and bound), `minimize Cost Goal` (any goal, no pruning). Residuals print in answers. Gotchas:

- Unlabelled answers are constraints, not numbers: `X in 1..5, X #> 3` stays a domain.
- Propagation is bounds-only except `Y #= X + c` / `Y #= c - X`, which move holes. `Z #= 2 * X` keeps `Z in 2..6`; non-linear
  `X * X #= 49` waits until ground.
- Labeling picks the smallest domain first, so listing derived small-domain variables can thrash: label the decision
  variables only. Answer order follows this choice.
- Post constraints before `label` (`perf-labeling-before-constraints`). `findall` copies each answer, every unbound variable fresh: do not thread
  constraint variables through it. Constrained calls are never tabled.
- Other solvers are modules: `std/clpz` (`sum`, `element`, `cumulative`), `std/clpb` (`sat`, `taut`, `sat_count`,
  `bool_label`), `std/clpq` (`lin`, `lin_min`, `lin_max`; values are integers or `rat N D`), `std/bdd`, `std/delimited`
  (`reset`, `shift`, `resume`). Call them qualified: `clpz.sum Xs 12`, `clpq.lin (X + Y = 3)`.
- `get_attr X clpz D` reads a CLP(Z) domain; `put_attr`/`del_attr` on `clpz` are refused.

## Other gotchas
- Defining a builtin (`is/2`, `findall/3`, `nl` as a DCG rule, ...) is an error (`builtin-redefined`). Rename the predicate.
  Operator names (`gt`, `plus`, `unify`, ...) are builtins too, because `X > Y` is `gt X Y`.
- Inline queries print **every** answer. Wrap with `once`, and hide long bindings in a helper.
- `information [...]` diagnostics (`perf-*`, `nonterminating-mode`) are advice, not errors.
- Variables used once in clauses warn (`singleton-variable`); in queries they are answers.
- Ambiguous left-recursive grammars are tabled; under `once` they still compute all parses.

## Performance
Pure queries run on the Core engine with a JIT for eligible det/semidet predicates; attributed variables run there
too; tracing and negation through tabled recursion use the slower reference engine. What helps: tail recursion with accumulators, exclusive first arguments or guards
(so clauses infer `semidet`; check with `:sig`), `notable` for searches, `table` for overlapping subproblems. Environment
switches read by the source: `INFERA_JIT=0`, `INFERA_JIT_DEBUG=1`, `INFERA_JIT_XCHECK=DIR`, `INFERA_CORE_STREAM=0`,
and the `--max-depth N` option (only `INFERA_JIT=0` run here). Reports: [docs/2026-10-15-PERFORMANCE.md](docs/2026-10-15-PERFORMANCE.md).

## Editor
VS Code extension and language server in [lsp/](lsp): all diagnostics come from `infera check --json --stdin`. Install
(unverified here): `cd lsp && npm install && npm run install-extension`. Settings: `infera.executable`, `checkOnChange`,
`checkOnSave`, `performanceHints`.

## Development
GHC 9.8.2 and cabal. Layout: `src/Infera/Syntax.hs` (parser), `Infer.hs`, `Termination.hs`, `Purity.hs`, `Diagnostic.hs`,
`Core/` (engine, `Core/Jit*`), `Engine/Reference.hs` (reference engine, tracing), `CLP*.hs`, `Effects.hs`/`Runtime.hs` (IO), `std/*.infera`
(embedded at build time).

```sh
cabal build exe:infera
BIN="$(cabal list-bin exe:infera)"
python3 test/example_programs.py "$BIN"          # quick independent check of examples
GHCRTS=-M16g cabal test infera-test          # over 9 min on a busy Mac; cap memory
python3 test/cli.py "$BIN"                       # CLI acceptance, 20 s limits per example
```

`npm ci --prefix lsp && INFERA_BIN="$BIN" npm test --prefix lsp` tests the server (unverified here). CI also runs
`general_purpose.py`, `jit_depth.py`, `autotable.py` and a `INFERA_CORE_STREAM=0` leg: see
[.github/workflows/ci.yml](.github/workflows/ci.yml). On macOS `tapi error: malformed file` means building with
`DEVELOPER_DIR=/Library/Developer/CommandLineTools`. New docs go in `docs/YYYY-MM-DD-NAME.md` with a line in
`docs/README.md`; never rename old ones.
