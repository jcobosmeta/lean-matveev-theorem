import Matveev.MatveevConstants
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Cited: a lower bound for products of heights of independent logarithms ([M] (5.2))

📌 **Cited, not proved.** E. M. Matveev, Izv. Math. 64:6 (2000) ([M]), §5, inequality (5.2)
(p. 1228). It is [M]'s consequence of Proposition 5.1 (= [5]: Matveev 1999, Theorem 6.2, a
lower bound for products of extended heights of independent vectors `v₁, …, vₙ` in the
logarithmic space `M_κ(K)`):

`A₁ ⋯ A_ν ξ₀(ν) D ln(e^{4+ν} D) > 1`,

for `ν` logarithms `ln α₁, …, ln α_ν` that are linearly independent over `ℤ`, with
`A_j ≥ max{D h(α_j), |ln α_j|}`. Here `ξ₀(0) = 1`, `ξ₀(1) = 1.5`, and
`ξ₀(ν) = 3.1^ν ν^κ/κ` for `ν ≥ 2` (`xi0`). The stronger form (5.1) has a factor `1/N`,
`N = [M̄ₙ : Mₙ] ≥ 1`, and is not needed yet.

Transcription notes.
* `K ⊂ ℂ` is modelled by `σ : K →+* ℂ`, `κ = chi σ`, and `D h = logHeight₁`.
* ✅ Verified against the page image, p. 1228 (2026-11-26): (5.2) is stated for `1 ≤ ν ≤ n`
  logarithms that are linearly independent over `ℤ`. The derivation from Prop. 5.1 is [M]'s.
-/

open NumberField Height Real

namespace Matveev

/-- 📌 **[M] (5.2)** (cited; see the module docstring). -/
theorem matveev_prop51 {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j) :
    1 < (∏ j, A j) * xi0 (Fintype.card ι) (chi σ) * (Module.finrank ℚ K : ℝ) *
      log (exp (4 + Fintype.card ι) * (Module.finrank ℚ K : ℝ)) := by
  sorry

end Matveev
