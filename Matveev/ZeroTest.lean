import Matveev.PlaceSum

/-!
# The zero test (17.2)

Blueprint M6c4d. [M] (17.2): `Φ_s(z, m̃') ∈ K`, so if `∏_σ |Φ_s(z, m̃')|_σ < 1` (over all
places, with the normalisation of the product formula), then `Φ_s(z, m̃') = 0`. In logarithmic
form: if `ln v(γ) ≤ b(v)` at every place and `Σ_v b(v) < 0`, then `γ = 0` (`eq_zero_of_le`).
-/

open Height AdmissibleAbsValues Real

namespace Matveev

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-- `Σ_v ln v(γ) < 0` forces `γ = 0` (for `γ ≠ 0` the sum is `0`). -/
lemma eq_zero_of_placeSum_log_neg {γ : K} (h : placeSum (fun v ↦ log (v γ)) < 0) : γ = 0 := by
  by_contra h0
  rw [placeSum_log h0] at h
  exact lt_irrefl _ h

/-- **The zero test (17.2)**: if `ln v(γ) ≤ b(v)` at every place, `b` vanishes at almost all
finite places, and `Σ_v b(v) < 0`, then `γ = 0`. -/
theorem eq_zero_of_le {γ : K} {b : AbsoluteValue K ℝ → ℝ} (hb : FinNA b)
    (hγb : ∀ v, log (v γ) ≤ b v) (hneg : placeSum b < 0) : γ = 0 := by
  by_contra h0
  have hF : FinNA fun v : AbsoluteValue K ℝ ↦ log (v γ) := FinNA.comp h0 log_one
  have := placeSum_mono hF hb hγb
  rw [placeSum_log h0] at this
  linarith

end Matveev
