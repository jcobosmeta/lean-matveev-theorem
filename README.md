# Matveev's theorem in Lean 4

A formalization, in Lean 4 with Mathlib, of **Matveev's explicit lower bound for linear forms
in logarithms of algebraic numbers** (E. M. Matveev, *Izv. Math.* 64 (2000)):

> If `α₁, …, αₙ` are nonzero algebraic numbers in a number field of degree `D`,
> `b₁, …, bₙ ∈ ℤ` with `|bᵢ| ≤ B`, and `Λ = α₁^b₁ ⋯ αₙ^bₙ − 1 ≠ 0`, then
> `log |Λ| > −C(n) · D² · (1 + log D) · (1 + log nB) · A₁ ⋯ Aₙ`,
> where `Aᵢ ≥ max {D h(αᵢ), |log αᵢ|, 0.16}` and `C(n) = 3 · 30ⁿ⁺⁴ · (n+1)^5.5`.

This is the workhorse of effective Diophantine analysis (Baker's method), used to solve
equations like perfect powers in the Fibonacci sequence.

## At a glance

* **Matveev's theorem** (`Matveev.matveev`, `Matveev.matveev_real` in
  [`Matveev/Statement.lean`](Matveev/Statement.lean), and `Matveev.matveev_real_signed` for real
  inputs of either sign in [`Matveev/StatementSigned.lean`](Matveev/StatementSigned.lean)) is proved **completely** since 2026-12-01.
  There is no `sorry` in the library, and `#print axioms Matveev.matveev` shows only `propext`, `Classical.choice` and `Quot.sound`.
  Until then the proof used results cited from the literature, as `sorry`-ed theorems in
  [`Matveev/Cited/`](Matveev/Cited/). All of them are
  proved now. [`cited-audit.md`](docs/blueprint/cited-audit.md) has their list and sources.
* **Baker's theorem** (`Matveev.Baker.baker`: `1, log α₁, …, log αₙ` are linearly independent over
  the algebraic numbers when the logarithms are over `ℚ`) and a **fixed-field form of Baker's
  Theorem 3.1** (`Matveev.Baker.baker_effective`: `|Λ| > B^{−C}` unless `Λ = 0`) are proved
  **completely**. The second is weaker than Baker's Theorem 3.1. `C` exists for each fixed number
  field and fixed `αᵢ`, but it is not uniform over coefficients of bounded degree, and it is not
  computed explicitly.
  `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.
* The formerly cited results: the two height base changes, Blichfeldt's theorem in
  counting form, [M] Lemma 16.1 (16.3) (proved in [1], Matveev's part I; our proof is different), the independence
  of square roots in distinct classes (Kummer theory), the interpolation bound from (16.1), by a
  residue theorem for an entire function over a product of linear factors, [M] Lemma 8.1 (8.2),
  the volume bound of [M] §10 ([1] Lemma 5.1; by integrating out one coordinate of the box at
  a time, without Brunn–Minkowski), the discriminant bound [M] Lemma 14.1 (proved in [1];
  ours, found without seeing it, is essentially the same), the lower bound for one logarithm (5.3)
  (by the method of Dobrowolski and Cantor–Straus, following another paper of Matveev), the lower bound (5.1) for a
  product of heights of independent logarithms (following a paper of Matveev of 1999, by an interpolation
  determinant in the manner of Laurent), the small integer relations among dependent logarithms (21.5) (not by [M]'s
  proof: a packing form of Minkowski's second theorem, and Chebyshev's inequality), the zero estimate [M] Prop. 19.2 (Wüstholz; by the method of Masser–Wüstholz and Philippon, worked
  out for this case without their papers: [`zero-estimate.md`](docs/blueprint/zero-estimate.md)), and the Siegel lemma with weights [M] Lemma 13.1 (of Bombieri–Vaaler
  type; our own proof, from Minkowski's theorem on linear forms). The proof of Lemma 8.1 includes a proof of the Rosser–Schoenfeld bound `ψ(n) ≤ 1.03883 n` by kernel
  computation, with weights from teorth/IEANTN, where the bound was already proved.
* Formalizing turned up a missing case in a reduction step of [M] §3, for real fields with
  negative `α_j`. It does not affect Corollary 2.3 or the BMS form, and the Lean proof avoids it.
  See [`docs/blueprint/release-review.md`](docs/blueprint/release-review.md) §4.
* Many of these can be used on their own: [`docs/RESULTS.md`](docs/RESULTS.md) lists them, with how
  to depend on this repository.
* The statements were reviewed against the sources; see
  [`docs/blueprint/release-review.md`](docs/blueprint/release-review.md). Independent review is
  very welcome: [`statement-review.md`](docs/blueprint/statement-review.md) is a short guide for it.

**How this was made.** The Lean code and the notes in `docs/` were written by an AI model
(Anthropic's Claude) working under the direction of the repository owner, session by session.
Lean checks every proof. What a human reader should check is the *statements*: the contract in
`Matveev/Statement.lean`.

## Status

| | |
|---|---|
| Main statements (`Matveev/Statement.lean`) | ✅ **proved** (standard axioms only); the irreducible case of Theorem 2.1 (`matveev_irreducible`, M6c2–M6c7) has no `sorry`; [M]'s Theorems 2.1, 2.2 and Corollary 2.3 are proved in the forms the contract needs (slightly weaker than printed: see `docs/blueprint/release-review.md` §5): Theorem 2.1 by induction in `Matveev/Thm21.lean`, Theorem 2.2 in `Matveev/Thm22.lean` and `Matveev/Thm22Mid.lean`, Corollary 2.3 in `Matveev/Cor23.lean`, the contract in `Matveev/ContractReduction.lean` |
| Liouville inequality, trivial lower bound (`Matveev/Liouville.lean`) | ✅ proved |
| Height of polynomial values, Liouville for them (`Matveev/PolynomialHeight.lean`) | ✅ proved |
| Size bounds `\|σ x\| ≤ H(x)`, `house x ≤ H(x)` (`Matveev/Size.lean`) | ✅ proved |
| Baker's Lemma 6 with explicit constant (`Matveev/IndependentLogs.lean`) | ✅ proved |
| Schwarz lemma with multiplicities (`Matveev/Schwarz.lean`) | ✅ proved |
| Exponential polynomials, Cauchy estimates (`Matveev/ExpPoly.lean`) | ✅ proved |
| Order of vanishing via derivatives (`Matveev/OrderOfVanishing.lean`) | ✅ proved |
| Siegel's lemma, `ℤ` unknowns, `𝓞 K` coefficients (`Matveev/Siegel.lean`) | ✅ proved |
| Baker's auxiliary function, diagonal chain rule (`Matveev/Baker/AuxFunction.lean`) | ✅ proved |
| Baker's Lemma 3: values at integers, height bounds, Liouville (`Matveev/Baker/Values*.lean`) | ✅ proved (explicit form) |
| Baker's Lemma 3: size of `f` on discs (`Matveev/Baker/UpperBound.lean`); sharp place-wise height of the values (`Matveev/Baker/ValuesPlaces.lean`) | ✅ proved (explicit form) |
| Baker's Lemma 4: extrapolation with Baker's parameters (`Matveev/Baker/Extrapolation.lean`, `SizeBox`, `LiouvilleBox`, `Lemma4`) | ✅ proved |
| Baker's Lemma 2: the auxiliary function via Siegel (`Matveev/Baker/IntegralTerms.lean`, `Lemma2`), chained with Lemma 4 (`lemma2_lemma4`) | ✅ proved |
| Baker's Lemma 5: tiny derivatives of `φ` at 0 (`Matveev/Baker/Lemma5.lean`), chained with Lemmas 2 and 4 (`lemma2_to_lemma5`) | ✅ proved |
| Baker's Lemma 7, replaced by coefficient extraction (`Matveev/Baker/Extraction.lean`) | ✅ proved |
| Baker's final contradiction (§5) under explicit hypotheses (`Matveev/Baker/Lemma8.lean`) | ✅ proved |
| **Baker's theorem** (*Transcendental Number Theory*, Thm 2.1): `1, log α₁, …, log αₙ` are linearly independent over `ℚ̄` when the logs are over `ℚ` (`Matveev/Baker/Theorem21.lean`, `Matveev.Baker.baker`) | ✅ **proved** (standard axioms only) |
| Baker Ch. 3 (M5b), C1: binomial polynomials `Δ(x;k,l,m)`, integrality with a small denominator (`Matveev/BinomialPoly.lean`, `BinomialLcm.lean`) | ✅ proved |
| Baker Ch. 3 (M5b), C7: Schwarz lemma with approximate zeros, via a Hermite interpolant (`Matveev/ApproxSchwarz.lean`) | ✅ proved |
| Baker Ch. 3 (M5b), C4: auxiliary function with polynomial factors, chain rule, small-values derivative bound (`Matveev/Baker/AuxGen.lean`) | ✅ proved |
| Baker Ch. 3 (M5b), C5: proxies and their error, Baker's factors `Δ(X+λ₋₁;h)^{λ₀+1}`, heights and Liouville, Siegel (`ValuesGen`, `ValuesBaker`, `ValuesBakerPlaces`, `SiegelCh3`) | ✅ proved |
| Baker Ch. 3 (M5b), C6: size of the Chapter 3 auxiliary function on discs (`Matveev/Baker/SizeBox3.lean`) | ✅ proved |
| Baker Ch. 3 (M5b), C8: Lemma 6, extrapolation with Baker's parameters (`Matveev/Baker/ExtrapCh3.lean`, `Lemma6Ch3`, `Lemma6Step`, `Lemma6Logs`, `Lemma6Numerics`, `Lemma6`; `Matveev.Baker.AlgData.lemma6`) | ✅ proved (standard axioms only) |
| Baker Ch. 3 (M5b), C9a: number field of `k`-th roots, degree bound, houses, house Liouville (`Matveev/KummerField.lean`) | ✅ proved |
| Baker Ch. 3 (M5b), C9b: cleared binomial values at `l/k` without `h log h` (odd part of `h!`) (`Matveev/BinomialDenom.lean`) | ✅ proved |
| Baker Ch. 3 (M5b), C9c: proxies at the points `l/k` and their error (`Matveev/Baker/ValuesFrac.lean`) | ✅ proved |
| Baker Ch. 3 (M5b), C9d: smallness of the auxiliary function off the integers, e.g. at `l/k` (`Matveev/Baker/SmallFrac.lean`) | ✅ proved |
| Baker Ch. 3 (M5b), C9e: **Lemma 7**, the proxies vanish at the points `l/k` (Liouville in the field of `k`-th roots, numerics; `LiouvilleFrac`, `Lemma7`, `Lemma7Numerics`, `Lemma7Main`; `Matveev.Baker.AlgData.lemma7`) | ✅ proved (standard axioms only) |
| Baker Ch. 3 (M5b), C10a/b: discrete exponential polynomials (replacing the generalized Vandermonde), independence of `Δ(X+a;h)^{b+1}` (Baker's Lemma 2) (`Matveev/ShiftVandermonde.lean`, `Matveev/BinomialIndep.lean`) | ✅ proved |
| Baker Ch. 3 (M5b), C10c: the integer relation `Σ b_r ℓ_r + bₙ ℓₙ = 0`, `\|b\| ≤ L`, from the vanishing at `l/k` (`Matveev/Baker/Relation.lean`, `exists_int_relation`) | ✅ proved |
| Baker Ch. 3 (M5b), C11a: sized algebraic numbers (common denominator + house bound): conjugate and height bounds, closure under `+`, `·`, inverses (`Matveev/Sized.lean`) | ✅ proved |
| Baker Ch. 3 (M5b), C11b: the parameters `m = 4D+5`, `J = a(m−1)`, `Y_c = (L+1)^{N+1}(L+2)` satisfy the numerical conditions of Lemma 7 and of the integer relation for all large `a` (`Matveev/Baker/Params.lean`, `params_ok`) | ✅ proved |
| Baker Ch. 3 (M5b), C11c: the main step: if `\|Λ'\| ≤ B^{−C₁}` for `Λ' = σβ₀ + Σ σβ_r ℓ_r − ℓₙ` with sized `β`'s, the logarithms satisfy an integer relation with bounded coefficients (`Matveev/Baker/MainStep.lean`, `main_step`) | ✅ proved |
| Baker Ch. 3 (M5b), C11d: normalization (divide by a nonzero coefficient), Liouville for sized numbers, and elimination of one logarithm via an integer relation (`Matveev/Baker/Elimination.lean`) | ✅ proved |
| **Baker's Theorem 3.1 (M5b), fixed-field form**: `Λ = σβ₀ + Σ σβᵢ ℓᵢ` is `0` or `\|Λ\| > B^{−C}` for coefficients in a fixed number field `K` with a common denominator `δ ≤ B` and houses `≤ B`; `C` exists for each `K, α, ℓ` (not uniform over coefficients of bounded degree, not explicit) (`Matveev/Baker/Theorem31.lean`, `Matveev.Baker.baker_effective`) | ✅ proved (standard axioms only) |

See [`docs/ROADMAP.md`](docs/ROADMAP.md) for the proof strategy, milestones, and what Mathlib
already provides, and [`docs/README.md`](docs/README.md) for a map of all the notes.

## Building

Requires [elan](https://github.com/leanprover/elan).

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

The build also runs [`MatveevAudit.lean`](MatveevAudit.lean), which fails if any declaration contains
`sorry` or if the axioms are not the ones claimed above. The proofs were also rechecked on 2026-12-01 with
other proof checkers; see [`recheck.md`](docs/blueprint/recheck.md). To look for `sorry`s yourself (there are none):

```sh
grep -rnE "^ *sorry" Matveev/
```

## Sources and credits

The mathematics is from the literature below. The Lean proofs follow these sources, except where
a file says the argument is our own. Apart from one list of numbers (the weights below), no code was
copied from other projects.

* E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms
  of algebraic numbers. II*, Izv. Math. **64**:6 (2000), 1217–1269 ([M]), and part I, Izv. Math.
  **62** (1998), 723–772.
* Y. Bugeaud, M. Mignotte, S. Siksek, *Classical and modular approaches to exponential Diophantine
  equations I*, Ann. of Math. **163** (2006), Theorem 9.4: the multiplicative form used in
  `Matveev/Statement.lean`.
* A. Baker, *Transcendental Number Theory*, Cambridge University Press (1975), Chapters 2–3.
* G. Wüstholz, *A new approach to Baker's theorem on linear forms in logarithms III* (1988): the
  zero estimate behind [M] Prop. 19.2. We did not have this paper. Our proof of Prop. 19.2 follows the general method of
  D. Masser and G. Wüstholz and of P. Philippon (the component that stalls, its stabilizer, the multiplicity count).
* The results in `Matveev/Cited/` name their own sources: part I (Lemmas 5.1, 6.2 and 9.1 there; [M]
  says that the second is stated by Yu with reference to a letter of Masser),
  Matveev's earlier papers, Rosser–Schoenfeld (the constant in [M] (8.2)), Cassels and Blichfeldt,
  Lang's *Algebra* (Kummer theory).
* T. W. Anderson, *The integral of a symmetric unimodal function over a symmetric convex set and
  some probability inequalities*, Proc. Amer. Math. Soc. **6** (1955), 170–176: the inequality of
  which `volume_mono_ray` in `Matveev/SectionVolume.lean` is a case.
* The weights in `Matveev/RS12Weights.lean` (for the Rosser–Schoenfeld bound) are taken from
  [teorth/IEANTN](https://github.com/teorth/IEANTN) (Akula and PNT+ contributors, Apache-2.0); the file
  has the notice. The strategy of that proof is theirs too (`docs/blueprint/rosser-schoenfeld.md`).
* E. Bombieri, J. Vaaler, *On Siegel's lemma*, Invent. Math. **73** (1983): the type of result that
  [M] Lemma 13.1 is. Our proof (`docs/blueprint/siegel-131.md`) was written without consulting it.
* H. Robbins, *A remark on Stirling's formula*, Amer. Math. Monthly **62** (1955): the bound used
  in `Matveev/SmallCircleIneq.lean`.
* Related work: M. Karatarakis and F. Wiedijk, *A formalization of the Gelfond–Schneider theorem*,
  arXiv:2603.24823 (2026). We read the paper and the
  declaration headers of three of its files (see `docs/ROADMAP.md` §4); no code was taken.
* Built on [Mathlib](https://github.com/leanprover-community/mathlib4), whose height, number field,
  lattice and complex-analysis libraries do much of the work.

## Citing

Citation data is in [CITATION.cff](CITATION.cff). The theorem is Matveev's, so cite the paper too.

## Contact and contributing

Corrections to the statements and pointers to related formalizations
are welcome, through [issues](https://github.com/jcobosmeta/lean-matveev-theorem/issues) or pull
requests. The rules are in [CONTRIBUTING.md](CONTRIBUTING.md).

## License

Released under the [Apache License 2.0](LICENSE), the same license as
Mathlib: you may use, modify and redistribute this work, including commercially, provided you
keep the copyright and license notice and mark the files you changed.
