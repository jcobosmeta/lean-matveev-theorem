# Contributing

Contributions are welcome. The most useful are:

* **Checking statements.** Lean checks the proofs, but not that a statement says what the paper
  says. If a statement in [`Matveev/Statement.lean`](Matveev/Statement.lean) or in
  [`Matveev/Cited/`](Matveev/Cited/) does not match its source, please open an issue.
  [`docs/blueprint/release-review.md`](docs/blueprint/release-review.md) lists what to check first.
* **Proving the cited results.** Each `sorry` in `Matveev/Cited/` is a result from the literature,
  with its source in the docstring. A PR that proves one is very welcome.
  [`docs/blueprint/cited-audit.md`](docs/blueprint/cited-audit.md) notes what each one needs (for
  example successive minima).
* **Prior work we missed**, or results here that would fit in Mathlib.

## Rules for PRs

* Do not change the statements in `Matveev/Statement.lean` or weaken a cited statement to make a
  proof go through. If a statement is wrong, open an issue.
* `lake build` must pass. It includes `MatveevAudit.lean`: when you prove a cited result, move it there
  from `citedResults` to `standardOnly`, and update the counts in the README. No new `sorry`s, except a clearly marked cited result with its source.
* Import specific Mathlib modules, not `import Mathlib`.
* Mathlib is pinned to `v4.36.0` (see `lakefile.toml`).
* AI-assisted contributions are fine. Please say so in the PR, as this repository does.

## Building

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

CI runs the same build on every push to `main` and on every pull request.

## Credit

Contributors who want to be named are added to the authors in [`CITATION.cff`](CITATION.cff),
in alphabetical order of family name, so nobody is listed above anyone else. Say so in your PR.

By contributing you agree that your contribution is licensed under the
[Apache License 2.0](LICENSE).
