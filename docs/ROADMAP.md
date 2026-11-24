# Roadmap: formalizing Matveev's theorem

## 1. The target

**Matveev's theorem** (E. M. Matveev, *An explicit lower bound for a homogeneous rational
linear form in the logarithms of algebraic numbers. II*, Izv. Math. **64** (2000) 1217–1269;
the multiplicative form below is as stated in Bugeaud–Mignotte–Siksek, *Ann. of Math.* **163**
(2006), Theorem 9.4).

Let `K` be a number field of degree `D`, embedded in `ℂ`. Let `α₁, …, αₙ ∈ K` be nonzero,
`b₁, …, bₙ ∈ ℤ`, and put

```
Λ = α₁^b₁ ⋯ αₙ^bₙ − 1,      B ≥ max |bᵢ|,      Aᵢ ≥ max { D·h(αᵢ), |log αᵢ|, 0.16 }.
```

If `Λ ≠ 0` then

```
log |Λ| > −3 · 30^(n+4) · (n+1)^5.5 · D² · (1 + log D) · (1 + log (n·B)) · A₁ ⋯ Aₙ.
```

If moreover `K ⊂ ℝ` (real case) one has the sharper

```
log |Λ| > −1.4 · 30^(n+3) · n^4.5 · D² · (1 + log D) · (1 + log B) · A₁ ⋯ Aₙ.
```

Matveev's own Corollary 2.3 is the additive (homogeneous) version for
`Λ = b₁ log α₁ + ⋯ + bₙ log αₙ` with arbitrary branches of the logarithms.

> ✅ **Statements verified (2026-11-23)** against the text of BMS Theorem 9.4
> (arXiv `math/0403046`, §9.1). The differences, which all make our statements consequences
> of BMS, are listed in the docstring of `Matveev/Statement.lean`.
>
> ⏳ **Still to do before milestone M7:** obtain the exact statement of Matveev's
> Corollary 2.3 (Izv. Math. 64 (2000), `mathnet.ru/eng/im314`), from which BMS derive
> Theorem 9.4 via the reduction `|Λ| < 1/3 ⇒ |b₀ log(−1) + Σ bⱼ log αⱼ| ≤ 2|Λ|` with
> `|b₀| ≤ nB`. Later papers quote a simplified form of it with constant `2^(6n+20)`;
> do not rely on that without checking.

In Lean, `D·h(α)` is exactly Mathlib's `Height.logHeight₁ α` (the *relative* logarithmic
Weil height on `K`, a sum over places with multiplicities, not divided by `D`).

## 2. What Mathlib already gives us (as of Mathlib `v4.36.0`)

| Ingredient | Mathlib |
|---|---|
| Weil height on a number field, `D·h(α)` | `Height.logHeight₁` (`Mathlib/NumberTheory/Height/`) |
| Absolute height `h(α)` on `ℚ̄`-elements | `NumberField.absLogHeight₁` |
| `h(xy) ≤ h(x)+h(y)`, `h(x+y) ≤ …+D log 2`, `h(xⁿ)`, `h(x⁻¹)` | `Height.logHeight₁_mul_le`, `logHeight₁_add_le`, `logHeight₁_zpow`, `logHeight₁_inv` |
| Northcott property | `NumberField.finite_setOfPred_logHeight₁_le` |
| Product formula | `NumberField.prod_abs_eq_one` |
| Siegel's lemma over `ℤ` | `Int.Matrix.exists_ne_zero_int_vec_norm_le` |
| Siegel's lemma over `𝓞 K` (house version) | `NumberField.exists_ne_zero_int_vec_house_le` |
| Infinite places / embeddings | `NumberField.InfinitePlace` |
| Complex analysis (maximum modulus, Cauchy estimates, Schwarz lemma) | `Mathlib/Analysis/Complex/…` |
| Multivariate polynomials, Hilbert polynomials (partial) | `MvPolynomial`, `Polynomial.hilbertPoly` |

**Not in Mathlib** (we must build): Gelfond–Schneider, Baker's theorem, any linear-forms-in-logs
bound, zero/multiplicity estimates on commutative algebraic groups, Kummer-theoretic degree
bounds for radical extensions in the form Baker's method needs.

## 3. Shape of the proof (Baker's method, Baker–Wüstholz / Matveev style)

Assume `Λ` is tiny and derive a contradiction.

1. **Reductions.** WLOG `α₁,…,αₙ` multiplicatively independent (induction on `n`);
   pass to the additive form `L = b₁ log α₁ + ⋯ + bₙ log αₙ` (with `|Λ|` small ⇒ `|L − 2πik|`
   small); arrange a *Kummer condition* (`[K(α₁^{1/p},…,αₙ^{1/p}) : K] = pⁿ` for suitable
   primes `p`), which is where Matveev's treatment differs most from Baker–Wüstholz.
2. **Auxiliary function.** Use Siegel's lemma to construct a nonzero polynomial `P` with
   algebraic integer coefficients of controlled house such that
   `Φ(z) = P(z, α₁^z, …, α_{n-1}^z)` (with `αₙ` eliminated via `L`) vanishes to high order
   at many integer points. This is a function on the group `𝔾ₐ × 𝔾ₘⁿ`.
3. **Extrapolation.** Schwarz lemma / maximum modulus + Liouville's inequality
   (`log|σx| ≥ −h(x)` for nonzero algebraic `x`) show `Φ` vanishes at even more points/orders.
4. **Zero (multiplicity) estimate.** A Philippon / Masser–Wüstholz multiplicity estimate on
   `𝔾ₐ × 𝔾ₘⁿ` says a nonzero `P` of the given degrees cannot vanish that much unless the
   points lie in a proper algebraic subgroup — excluded by independence + the Kummer condition.
   **This is the single largest risk in the project.**
5. **Bookkeeping.** Choose the parameters optimally and track every constant to reach
   `30^(n+4)(n+1)^5.5`.

Primary sources to work from:
* E. M. Matveev, Izv. Math. **62** (1998) 723–772 (part I) and **64** (2000) 1217–1269 (part II).
* A. Baker, G. Wüstholz, *Logarithmic Forms and Diophantine Geometry*, CUP 2007 (full proof
  of the Baker–Wüstholz bound; best textbook model).
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer 2000
  (zero estimates on linear groups; explicit Baker-type bounds; interpolation determinants).
* Y. Bugeaud, *Linear Forms in Logarithms and Applications*, EMS 2018.
* M. Laurent, *Linear forms in two logarithms and interpolation determinants II*, Acta Arith.
  **133** (2008) — a self-contained `n = 2` case, good as a pilot.

## 4. Prior art (surveyed 2026-11-24)

**Gelfond–Schneider in Lean 4** — Karatarakis & Wiedijk, *A formalization of the
Gelfond–Schneider theorem*, arXiv:2603.24823 (2026). Code: fork
`github.com/mkaratarakis/mathlib4`, directory `Mathlib/NumberTheory/Transcendental/GelfondSchneider/`
(about 470 KB of Lean, toolchain `v4.29.0-rc2`). It uses Gelfond's method: an auxiliary function
`R(x) = Σ ηₖ e^{ρₖ x}`, Siegel's lemma over `𝓞 K` (house version, now in Mathlib), order of
vanishing via `analyticOrderAt`, a hand-built analytic step (dividing out zeros and patching
removable singularities), and the norm inequality.
* **Reusable:** the generic lemmas in `AnalyticPart.lean` (`analyticOrderAt` versus iterated
  derivatives) and the overall proof architecture.
* **Not reusable as is:** everything else is specific to one proof (a setup structure `h7` and
  constants `c₁ … c₁₅`), and it is 7 Lean versions behind us. Port ideas, not files.

**Mathlib `v4.36.0` analytic tools that make our analytic step much easier than theirs:**
* `AnalyticOnNhd.sum_divisor_le` (Jensen's inequality): if `f` is analytic on `closedBall c R`
  and `|f| ≤ M` on the sphere, then (number of zeros in `closedBall c r`, with multiplicity)
  `≤ log(M/|f c|) / log(R/r)`. Rearranged, this is the **Schwarz lemma with multiplicities**
  `|f c| ≤ M (r/R)^N`, which is *the* analytic input to Baker's extrapolation.
* `MeromorphicOn.circleAverage_log_norm` (Jensen's formula) and
  `MeromorphicOn.extract_zeros_poles` (factor out zeros: `f = ∏(z − u)^{ord} · g`).
* `Complex.norm_le_of_forall_mem_frontier_norm_le` (maximum modulus).

No formalization of Baker's theorem or of any linear-forms-in-logs bound was found.
(The Lean evaluation-problem list includes Baker–Wüstholz as an open target.)

## 5. Milestones

Each milestone ends with sorry-free Lean code merged on `main`.

- **M0 — Contract & scaffolding.** ✅ Main statements compile (with `sorry`). Liouville
  inequality and the trivial lower bound `log|Λ| ≥ −D log 2 − Σ |bᵢ| D h(αᵢ)` proved.
- **M1 — Height & size toolkit.** *(in progress)*
  1. ⏳ `D h(P(x)) ≤ D log L(P) + Σ deg_{Xᵢ}(P) · D h(xᵢ)` (`Matveev/PolynomialHeight.lean`).
  2. ⏳ Liouville for polynomial values (same file).
  3. ⏳ `|σ x| ≤ H(x)`, `house x ≤ H(x)` (`Matveev/Size.lean`).
  4. Conversions to Matveev's parameters `Aᵢ`, `B`. Postponed until the shape of the
     auxiliary function (M4) fixes which forms are needed.
- **M2 — Analytic toolkit.**
  1. Schwarz lemma with multiplicities, derived from `AnalyticOnNhd.sum_divisor_le`:
     `f` analytic on `closedBall c R`, `|f| ≤ M` on the sphere, at least `N` zeros (with
     multiplicity) in `closedBall c r` ⇒ `|f z| ≤ M (2r/(R − r))^N` for `|z − c| ≤ r`
     (recenter at `z`).
  2. Exponential polynomials `F(z) = Σ_λ p(λ) z^{λ₀} exp(z Σⱼ λⱼ log αⱼ)`: analyticity,
     trivial upper bounds on discs, formula for the derivatives `F^{(t)}(s)` at integers.
  3. Port the `analyticOrderAt` / iterated-derivative lemmas from `AnalyticPart.lean`.
- **M3 — Arithmetic toolkit.** Siegel's lemma in our language: a wrapper around
  `NumberField.exists_ne_zero_int_vec_house_le` with heights instead of houses, plus
  denominators (`natDenominator_le_mulHeight₁`) and Liouville for the values `F^{(t)}(s)`.
- **M4 — Pilot: two logarithms, effective.** Gelfond's method gives
  `log|b₁ log α₁ + b₂ log α₂| ≥ −C(D, A₁, A₂) · (log B)^κ`. It is close to the
  Gelfond–Schneider architecture, exercises M1–M3 end to end, and is the first genuine
  linear-forms-in-logs theorem.
- **M5 — Baker's theorem, effective, all `n`.** Follow Baker, *Transcendental Number Theory*
  (CUP 1975), Ch. 2–3, giving `log|Λ| > −C(n, D, A) log B`, the same shape as Matveev with a
  worse constant. As far as we remember, Baker's original argument replaces a multiplicity
  estimate by an elementary non-vanishing lemma at the end. **This must be confirmed by
  reading the source**; if so, it postpones the hardest algebraic geometry (zero estimates) to
  M6.
- **M6 — Matveev's refinements.** Requires Matveev's papers (1998, 2000). Expected: Kummer
  descent / Kummer condition, a multiplicity (zero) estimate on `𝔾ₐ × 𝔾ₘⁿ`, Matveev's choice of
  parameters. Close `matveev` and `matveev_real` in `Matveev/Statement.lean`.
- **M7 — Applications.** For example, effective bounds for perfect powers in linear
  recurrences, as a check that the statement is usable.

**Reading needed** (texts the project should get hold of): Baker 1975 Ch. 2–3 (for M5);
Matveev 1998 and 2000 (for M6, at mathnet.ru: `im` 314 and its part I); Waldschmidt 2000,
Ch. 7–10 (an alternative route for M5 and M6).

## 6. Working method

* **Top-down with `sorry`.** The theorem statements in `Matveev/Statement.lean` are fixed.
  Each proof step is first stated as a `sorry`-ed lemma with its exact hypotheses, then
  filled in. `lake build` must always succeed.
* **Track progress** by counting sorries: `grep -rn "sorry" Matveev/`.
* **Upstream** generally useful lemmas (heights, Liouville inequality, Kummer theory) to
  Mathlib when they stabilize.
* Consider adopting `leanblueprint` once the dependency graph has more than ~30 nodes.
