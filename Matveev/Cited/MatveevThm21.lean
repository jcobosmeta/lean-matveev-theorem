import Matveev.MatveevConstants
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Cited: Matveev's Theorem 2.1 (the main theorem)

📌 **Cited, not proved.** E. M. Matveev, *An explicit lower bound for a homogeneous rational
linear form in the logarithms of algebraic numbers. II*, Izv. Math. 64:6 (2000), 1217–1269,
Theorem 2.1 (p. 1219). Blueprint: `docs/blueprint/matveev.md`, step M6b2a. Proving it is
phase M6c (§§6–20 of [M]).

Statement in [M]: `K ⊂ ℂ` of degree `D`, `α_j ∈ K` with fixed nonzero logarithms `ln α_j`,
`A_j ≥ max{D h(α_j), |ln α_j|}` (2.1), `b_j ∈ ℤ`, `B = max{1, max_j |b_j| A_j / A_n}` (1.3),
`Ω = A₁ ⋯ Aₙ`. If `ln α₁, …, ln αₙ` are linearly independent over `ℤ` and `b_n ≠ 0`, then
`ln |Λ| > −C(n) C₀ W₀ D² Ω` for `Λ = b₁ ln α₁ + ⋯ + bₙ ln αₙ` (constants (2.2) in
`Matveev/MatveevConstants.lean`).

Transcription notes (each makes our statement a consequence of [M]'s).
* The distinguished index `n` of (1.3) is `j₀` (the order of the other terms is irrelevant;
  [M] §3 sorts `A₁ ≤ ⋯ ≤ A_{n−1}` without loss of generality); any `B ≥ 1` with
  `|b_j| A_j ≤ B A_{j₀}` is allowed, since `W₀` increases with `B`.
* Linear independence over `ℤ` implies that the logarithms are nonzero.
* `K ⊂ ℂ` is modelled by `σ : K →+* ℂ` (`χ = 1` iff `σ(K) ⊂ ℝ`); `D h = logHeight₁`.
* ⚠️ The constants (2.2) are pinned for verification against the PDF (see `MatveevConstants`).
-/

open NumberField Height Real

namespace Matveev

/-- 📌 **Matveev 2000, Theorem 2.1** (cited; see the module docstring). -/
theorem matveev_thm21 {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (b : ι → ℤ) (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j)
    (j₀ : ι) (hbj₀ : b j₀ ≠ 0) (B : ℝ) (hB1 : 1 ≤ B) (hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀) :
    -(Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) (Module.finrank ℚ K) *
        W0 B (Module.finrank ℚ K) * (Module.finrank ℚ K : ℝ) ^ 2 * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  sorry

end Matveev
