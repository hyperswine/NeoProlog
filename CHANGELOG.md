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

### Changed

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
