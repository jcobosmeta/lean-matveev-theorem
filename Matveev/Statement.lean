import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Matveev's theorem — the statements

This file is the *contract* of the project: the statements below are what we are proving.
Do not change them without updating `docs/ROADMAP.md` and recording why.

We follow the multiplicative formulation of Bugeaud–Mignotte–Siksek
(*Ann. of Math.* 163 (2006), Theorem 9.4), derived from
E. M. Matveev, *Izv. Math.* 64 (2000), Corollary 2.3.

## Conventions

* `K` is a number field of degree `D = [K : ℚ]`, and `σ : K →+* ℂ` a complex embedding.
* `Height.logHeight₁ x` is the *relative* logarithmic Weil height of `x ∈ K`,
  i.e. `D · h(x)` where `h` is the absolute logarithmic height. This is exactly the
  quantity appearing in Matveev's parameters `Aᵢ ≥ max {D h(αᵢ), |log αᵢ|, 0.16}`.
* `|log αᵢ|` uses the principal branch. Since `αᵢ^bᵢ` does not depend on the branch and the
  principal branch minimizes `|log αᵢ|`, this is the strongest form of the hypothesis.

TODO(M0): check the constants against Matveev's paper and BMS Theorem 9.4 directly.
-/

open NumberField Height Real

namespace Matveev

/-- Matveev's constant in the general (complex) case, in the form of BMS, Theorem 9.4. -/
noncomputable def C (n : ℕ) : ℝ := 3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ)

/-- Matveev's constant in the real case. -/
noncomputable def CReal (n : ℕ) : ℝ := 1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ)

/-- **Matveev's theorem** (general case).

Let `α₁, …, αₙ` be nonzero elements of a number field `K` of degree `D`, embedded into `ℂ`
by `σ`, and `b₁, …, bₙ` integers with `|bᵢ| ≤ B`. If `Λ = α₁^b₁ ⋯ αₙ^bₙ − 1 ≠ 0` then
`log |Λ| > −C(n) D² (1 + log D) (1 + log (n B)) A₁ ⋯ Aₙ`. -/
theorem matveev {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {n : ℕ} (hn : 0 < n) (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ)
    (A : Fin n → ℝ)
    (hA : ∀ i, logHeight₁ (α i) ≤ A i ∧ ‖Complex.log (σ (α i))‖ ≤ A i ∧ 0.16 ≤ A i)
    (B : ℝ) (hB : ∀ i, (|b i| : ℝ) ≤ B)
    (hΛ : ∏ i, α i ^ b i ≠ 1) :
    let D : ℝ := Module.finrank ℚ K;
    -(C n * D ^ 2 * (1 + log D) * (1 + log (n * B)) * ∏ i, A i)
      < log ‖σ (∏ i, α i ^ b i) - 1‖ := by
  sorry

/-- **Matveev's theorem** (real case).

Same as `matveev`, for a real embedding `σ : K →+* ℝ` and `σ αᵢ > 0`, with the sharper
constant `CReal n` and `1 + log B` in place of `1 + log (n B)`. -/
theorem matveev_real {K : Type*} [Field K] [NumberField K] (σ : K →+* ℝ)
    {n : ℕ} (hn : 0 < n) (α : Fin n → K) (hα : ∀ i, 0 < σ (α i)) (b : Fin n → ℤ)
    (A : Fin n → ℝ)
    (hA : ∀ i, logHeight₁ (α i) ≤ A i ∧ |log (σ (α i))| ≤ A i ∧ 0.16 ≤ A i)
    (B : ℝ) (hB : ∀ i, (|b i| : ℝ) ≤ B)
    (hΛ : ∏ i, α i ^ b i ≠ 1) :
    let D : ℝ := Module.finrank ℚ K;
    -(CReal n * D ^ 2 * (1 + log D) * (1 + log B) * ∏ i, A i)
      < log |σ (∏ i, α i ^ b i) - 1| := by
  sorry

end Matveev
