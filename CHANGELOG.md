# Changelog for Infera

Releases before 3.0 are described on
[GitHub](https://github.com/hyperswine/infera/releases).

## 3.0.0 - unreleased

3.0 freezes the language and the command line. The whole plan is in
[docs/2026-12-17-V3-PLAN.md](docs/2026-12-17-V3-PLAN.md).

### Migrating from 2.x

| 2.x | 3.0 |
| --- | --- |
| `foo.nprolog` | `foo.infera`; 3.x still reads the old name, with a warning |
| `infera FILE` (queries, then the prompt) | `infera query FILE` for the queries, `infera repl FILE` for the prompt |
| `infera` (the prompt) | `infera repl` |
| `infera --trace FILE "goal?"` | `infera trace FILE "goal"` |
| `infera FILE +RTS -M4g -RTS` | `infera query --memory 4G FILE`; `GHCRTS=-M4g` still works |
| `INFERA_MAX_DEPTH=N infera ...` | `infera query --max-depth N ...` |
| `run FILE a +RTS -s` gave `-s` to the runtime | the program receives `+RTS` and `-s` like any other argument |
| a query that failed or faulted in a file exited 0 | exit 1 (no answer) or 2 (no result) when a goal is given; see the table below |
| errors, `false.` and depth messages mixed on stdout | answers and `false.` on stdout, everything else on stderr |
| `.infera_history` in the current folder | `$XDG_STATE_HOME/infera/history` (`~/.local/state/infera/history`) |

### Changed

- **The command line** is `run`, `query`, `check`, `trace`, `repl` and `help`,
  with one option parser: options may follow the file (except for `run`), and
  an unknown option or command is an error with status 2. `query` takes
  `--json` and `--limit N`; every command takes `--memory SIZE` and
  `--max-depth N`. `--version` prints the version.
- **Exit statuses** are the same for every command: 0 success, 1 a negative
  result (no answer, only undefined answers, `main` failed, `check` found
  errors), 2 no result (wrong usage, an unreadable file, a load error, a fault,
  or a search stopped by the depth or memory limit), N for `halt N`. Running
  out of memory now exits 2 with one `Error:` line, where the runtime used to
  exit 251 and suggest `+RTS -M`.
- **The banner** appears only in `repl`.

- **The repository is `hyperswine/infera`**, was `hyperswine/NeoProlog`. GitHub
  redirects links, clones and downloads. The documentation site does not
  redirect: it is now at <https://hyperswine.github.io/infera/>.
- **Licence: MIT**, was GPL-3.0-only.
- **Source files end in `.infera`.** `infera check` reports `old-extension` once
  for each `.nprolog` file, and commands that run a file warn on stderr.

### Fixed

- With attributed variables in the program, which importing `std/coroutine` is
  enough for:
  - `call true` and `call fail` work; they reported an unknown predicate.
  - `!` as data stays `!`; it became an internal term such as `$cut -1`.
  - A goal held in a variable keeps its own cuts and conditions, as it already
    did in other programs.

### Removed

- The older of the two fast engines, which only tracing still used. Traces now
  come from the reference engine. No program changes meaning.

- The Homebrew formula in this repository. The maintained one is in
  [hyperswine/homebrew-tap](https://github.com/hyperswine/homebrew-tap).
