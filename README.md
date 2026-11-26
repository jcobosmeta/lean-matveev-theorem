# Matveev's theorem in Lean 4

A formalization, in Lean 4 with Mathlib, of **Matveev's explicit lower bound for linear forms
in logarithms of algebraic numbers** (E. M. Matveev, *Izv. Math.* 64 (2000)):

> If `α₁, …, αₙ` are nonzero algebraic numbers in a number field of degree `D`,
> `b₁, …, bₙ ∈ ℤ` with `|bᵢ| ≤ B`, and `Λ = α₁^b₁ ⋯ αₙ^bₙ − 1 ≠ 0`, then
> `log |Λ| > −C(n) · D² · (1 + log D) · (1 + log nB) · A₁ ⋯ Aₙ`,
> where `Aᵢ ≥ max {D h(αᵢ), |log αᵢ|, 0.16}` and `C(n) = 3 · 30ⁿ⁺⁴ · (n+1)^5.5`.

This is the workhorse of effective Diophantine analysis (Baker's method), used to solve
equations like perfect powers in the Fibonacci sequence.

## Status

| | |
|---|---|
| Main statements (`Matveev/Statement.lean`) | ✅ proved from the planned irreducible case of Theorem 2.1 (`matveev_irreducible`, `sorry`, M6c2–M6c7) and two cited results of Matveev 2000 (📌 `sorry`): (5.2) (`Matveev/Cited/MatveevProp51.lean`) and the small relations (21.5) (`Matveev/Cited/MatveevRelations.lean`); Theorem 2.1 by induction in `Matveev/Thm21.lean`, Theorem 2.2 in `Matveev/Thm22.lean` and `Matveev/Thm22Mid.lean`, Corollary 2.3 in `Matveev/Cor23.lean`, the contract in `Matveev/ContractReduction.lean` |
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
| **Baker's Theorem 3.1 (M5b)**: `Λ = σβ₀ + Σ σβᵢ ℓᵢ` is `0` or `\|Λ\| > B^{−C}` for coefficients with a common denominator `δ ≤ B` and houses `≤ B` (`Matveev/Baker/Theorem31.lean`, `Matveev.Baker.baker_effective`) | ✅ proved (standard axioms only) |

See [`docs/ROADMAP.md`](docs/ROADMAP.md) for the proof strategy, milestones, and what Mathlib
already provides.

## Building

Requires [elan](https://github.com/leanprover/elan).

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

Count remaining sorries:

```sh
grep -rn "sorry" Matveev/
```
