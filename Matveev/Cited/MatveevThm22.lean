import Matveev.MatveevConstants

/-!
# Cited: Matveev's Theorem 2.2 (the case where every `A_j ≥ 0.16`)

📌 **Cited, not proved.** E. M. Matveev, *An explicit lower bound for a homogeneous rational
linear form in the logarithms of algebraic numbers. II*, Izv. Math. 64:6 (2000), 1217–1269,
Theorem 2.2 (p. 1219). Blueprint: `docs/blueprint/matveev.md`, phase M6b. Proving it from
Theorem 2.1 is step M6b2 (§21 of [M]); Theorem 2.1 is phase M6c.

Statement in [M]: `K ⊂ ℂ` of degree `D`, `α_j ∈ K` with fixed nonzero logarithms `ln α_j`,
`b_j ∈ ℤ`; `ln α₁, …, ln α_r` linearly independent over `ℤ` for some `1 ≤ r ≤ n`;
`A_j ≥ max{D h(α_j), |ln α_j|}` for `j ≤ r` (2.1) and `A_j ≥ max{D h(α_j), |ln α_j|, 0.16}`
for `j > r` (2.4), also for `j = n` when `b_n = 0` (2.5); `B = max{1, max_j |b_j| A_j / A_n}`
(1.3), `Ω = A₁ ⋯ Aₙ`. If `Λ = b₁ ln α₁ + ⋯ + bₙ ln αₙ ≠ 0`, then
`ln |Λ| > −C(n) max{1, n/6} C₀ W₀ D² Ω` (constants in `Matveev/MatveevConstants.lean`).

Transcription notes (each makes our statement a consequence of [M]'s).
* We assume (2.4) for **every** `j`. Then the independence hypothesis holds with `r = 1` and
  any index with `ln α_j ≠ 0` placed first, since all logarithms are nonzero.
* The distinguished index `n` of (1.3) is `j₀`; any `B ≥ 1` with `|b_j| A_j ≤ B A_{j₀}` is allowed
  (`W₀` increases with `B`); the order of the other terms is irrelevant.
* `K ⊂ ℂ` is modelled by `σ : K →+* ℂ` (`χ = 1` iff `σ(K) ⊂ ℝ`); `D h = logHeight₁`.
* ⚠️ The constants (2.2) are pinned for verification against the PDF (see `MatveevConstants`).
-/

open NumberField Height Real

namespace Matveev

/-- 📌 **Matveev 2000, Theorem 2.2**, in the case `A_j ≥ max {D h(α_j), |ln α_j|, 0.16}` for
all `j` (cited; see the module docstring). -/
theorem matveev_thm22 {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hℓ0 : ∀ j, ℓ j ≠ 0)
    (b : ι → ℤ) (A : ι → ℝ)
    (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j ∧ 0.16 ≤ A j)
    (j₀ : ι) (B : ℝ) (hB1 : 1 ≤ B) (hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀)
    (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) :
    -(Cn (Fintype.card ι) (chi σ) * max 1 ((Fintype.card ι : ℝ) / 6) *
        C0 (Fintype.card ι) (Module.finrank ℚ K) * W0 B (Module.finrank ℚ K) *
        (Module.finrank ℚ K : ℝ) ^ 2 * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  sorry

end Matveev
