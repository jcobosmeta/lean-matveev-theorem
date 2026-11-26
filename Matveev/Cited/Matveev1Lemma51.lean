import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Cited: the volume of the truncated box `𝒲₀` ([M] §10, from [1] Lemma 5.1)

📌 **Cited, not proved.** E. M. Matveev, Izv. Math. 64:6 (2000) ([M]), §10 (p. 1239), quoting
[1] (Matveev, Izv. Math. 62 (1998), part I), Lemma 5.1. Take weights `A_j ≥ |ln α_j|`, `L > 0`,
and `η ≥ η₀ = 2/n`. Let `𝒲` be the box `|w_j| ≤ L/(2A_j)` (10.2), and
`𝒲₀ = 𝒲 ∩ {|w · ln α| ≤ L/η}` (10.3). Then

`Vol 𝒲₀ ≥ (η/η₀)^{−κ} Vol 𝒲 = (½nη)^{−κ} Lⁿ/Ω`.

The proof in [1] uses the Brunn–Minkowski theorem ([M] Prop. 22.1, Lemma 22.2: the volumes of
the sections of `𝒲` by translates of a subspace are `1/d`-concave). The exponent is
`ρ = rank_ℂ{ln α_j} ≤ κ`, the real dimension of the span of the `ln α_j` in `ℂ`.

Transcription notes.
* For `κ = 1`, [M] assumes the logarithms real (§3), so `ρ = 1`. We state this as the hypothesis
  `hreal`. For `κ = 2`, `ρ ≤ 2` always holds.
* `𝒲₀` is `solidW0` below. `sup{|w · ln α| : w ∈ 𝒲} ≤ L/η₀` holds by `|ln α_j| ≤ A_j`.
* ✅ Statement checked against the page image, p. 1239 (2026-11-26).
-/

open MeasureTheory

namespace Matveev

/-- [M] (10.2)–(10.3): `𝒲₀ = {w : |w_j| ≤ L/(2A_j), |Σ w_j ℓ_j| ≤ L/η}`. -/
def solidW0 {ι : Type*} [Fintype ι] (ℓ : ι → ℂ) (A : ι → ℝ) (L η : ℝ) : Set (ι → ℝ) :=
  {w | (∀ j, |w j| ≤ L / (2 * A j)) ∧ ‖∑ j, (w j : ℂ) * ℓ j‖ ≤ L / η}

/-- 📌 **[1] Lemma 5.1** (cited; see the module docstring):
`Vol 𝒲₀ ≥ (½nη)^{−κ} Lⁿ/Ω`. -/
theorem matveev1_lemma51 {ι : Type*} [Fintype ι] (ℓ : ι → ℂ) (A : ι → ℝ)
    (hA : ∀ j, 0 < A j) (hℓA : ∀ j, ‖ℓ j‖ ≤ A j) (χ : ℕ) (hχ : χ = 1 ∨ χ = 2)
    (hreal : χ = 1 → ∀ j, (ℓ j).im = 0) {L η : ℝ} (hL : 0 < L)
    (hη : 2 / (Fintype.card ι : ℝ) ≤ η) :
    ENNReal.ofReal (((Fintype.card ι : ℝ) / 2 * η)⁻¹ ^ χ * (L ^ Fintype.card ι / ∏ j, A j)) ≤
      volume (solidW0 ℓ A L η) := by
  sorry

end Matveev
