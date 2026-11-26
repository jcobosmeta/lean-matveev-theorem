import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cited: Matveev's Corollary 2.3 (additive form, dependent logarithms allowed)

📌 **Cited, not proved.** E. M. Matveev, *An explicit lower bound for a homogeneous rational
linear form in the logarithms of algebraic numbers. II*, Izv. Math. 64:6 (2000), 1217–1269,
Corollary 2.3 (p. 1219), with Theorem 2.2's hypotheses specialized as in the corollary.
Blueprint: `docs/blueprint/matveev.md`, phase M6a. Proving it is phases M6b–M6c.

Statement in [M]: `K ⊂ ℂ` of degree `D`, `χ = 1` if `K ⊂ ℝ` and `χ = 2` otherwise;
`α_j ∈ K` with fixed nonzero logarithms `ln α_j`, `b_j ∈ ℤ`,
`A_j ≥ max {D h(α_j), |ln α_j|, 0.16}` (2.4), `B = max |b_j|` (1.4). If
`Λ = b₁ ln α₁ + ⋯ + bₙ ln αₙ ≠ 0`, then `ln |Λ| > −C₁(n, χ) D² ln(eD) ln(eB) A₁ ⋯ Aₙ`, with

`C₁(n, χ) = min { (1/χ) (e n / 2)^χ 30^{n+3} n^{3.5}, 2^{6n+20} }` (2.6).

Transcription notes.
* We cite only the first branch of the `min` (`C1` below): a larger constant, so a weaker
  statement than [M]'s.
* `K ⊂ ℂ` is modelled by an embedding `σ : K →+* ℂ` (`χ = 1` iff `σ(K) ⊂ ℝ`); `D h = logHeight₁`.
* Any `B ≥ max |b_j|` is allowed (the bound weakens as `B` grows); the family is indexed by any
  finite type (the order of the terms is irrelevant in [M]).
* ⚠️ **To verify against the PDF (p. 1219, formula (2.6)).** The extracted text of (2.6) is
  garbled. The reading above is supported by [BMS] Theorem 9.4, whose constants come out of it
  almost exactly: `(e/2)·30^{n+3} n^{4.5} ≈ 1.36·30^{n+3} n^{4.5}` (real case, against `1.4`)
  and `π (e²/8)·30^{n+4}(n+1)^{5.5} ≈ 2.90·30^{n+4}(n+1)^{5.5}` (complex case, against `3`).
-/

open NumberField Height Real

namespace Matveev

/-- `χ = 1` if `σ(K) ⊂ ℝ`, otherwise `2` ([M], §2). -/
noncomputable def chi {K : Type*} [Field K] (σ : K →+* ℂ) : ℕ := by
  classical exact if ∀ x, (σ x).im = 0 then 1 else 2

/-- Matveev's constant `C₁(n, χ)` of Corollary 2.3 (first branch of the `min` in (2.6)). -/
noncomputable def C1 (m χ : ℕ) : ℝ :=
  (1 / (χ : ℝ)) * (exp 1 * m / 2) ^ χ * 30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ)

lemma chi_eq_one_or_two {K : Type*} [Field K] (σ : K →+* ℂ) : chi σ = 1 ∨ chi σ = 2 := by
  unfold chi
  split_ifs <;> simp

lemma chi_eq_one {K : Type*} [Field K] {σ : K →+* ℂ} (h : ∀ x, (σ x).im = 0) : chi σ = 1 := by
  unfold chi
  simp [h]

/-- 📌 **Matveev 2000, Corollary 2.3** (cited; see the module docstring). -/
theorem matveev_cor23 {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hℓ0 : ∀ j, ℓ j ≠ 0)
    (b : ι → ℤ) (A : ι → ℝ)
    (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j ∧ 0.16 ≤ A j)
    (B : ℝ) (hB : ∀ j, (|b j| : ℝ) ≤ B) (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) :
    -(C1 (Fintype.card ι) (chi σ) * (Module.finrank ℚ K : ℝ) ^ 2 *
        log (exp 1 * Module.finrank ℚ K) * log (exp 1 * B) * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  sorry

end Matveev
