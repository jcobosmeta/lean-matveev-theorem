import Matveev.Induction17

/-!
# Division of the argument ([M] §18): parameters

Blueprint M6c5. In (18.1) we extrapolate from the nodes `𝒳_{s,n}` to the half-integers `x/2`
(`x ∈ 𝒳_{s+1,0}`). We use the radius `R' = R_{s,n}/2` (see `m6c.md`: with [M]'s `R_{s,n}` the
polynomial bound of Lemma 15.1 can fail narrowly). Since `|𝒳_{s,n}|/2 ≤ |𝒳_{s,n−1}|`, we get
`R' ≤ R_{s,n−1}`, so `R'` satisfies the radius condition (`Valid.polyOK_half`).
-/

open Real Finset

namespace Matveev

namespace MData

variable {P : MData}

/-- `R_{s,n}/2 ≤ R_{s,n−1}`. -/
lemma Valid.R_half_le (hP : P.Valid) (s : ℕ) : P.R s P.n / 2 ≤ P.R s (P.n - 1) := by
  have hn := hP.hn
  have hc1 := card_Xset_nat (P := P) s P.n
  have hc2 := card_Xset_nat (P := P) s (P.n - 1)
  have h1 : P.n ≠ 0 := by omega
  have h2 : P.n - 1 ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte] at hc1 hc2
  rw [show P.n - 1 + 1 = P.n by omega] at hc2
  have hcard : ((P.Xset s P.n).card : ℝ) / 2 ≤ (P.Xset s (P.n - 1)).card := by
    rw [hc1, hc2]; push_cast
    rw [show P.n + 1 = P.n + 1 from rfl, pow_succ]
    have : (0 : ℝ) ≤ 2 ^ P.n * P.X s := by positivity
    linarith
  have hL : 0 < P.L := by
    have : 1 ≤ P.L := by unfold L; rw [le_div_iff₀ hP.c1_pos]; linarith [hP.c1_le_mu]
    linarith
  have hη : 0 < P.eta := by unfold eta etaP; positivity
  unfold R
  have hk : 0 ≤ 2 ^ s * P.eta * ((P.T s : ℝ) + 1) / P.L := by positivity
  calc 2 ^ s * P.eta * ((P.Xset s P.n).card) * ((P.T s : ℝ) + 1) / P.L / 2
      = ((P.Xset s P.n).card / 2) * (2 ^ s * P.eta * ((P.T s : ℝ) + 1) / P.L) := by ring
    _ ≤ (P.Xset s (P.n - 1)).card * (2 ^ s * P.eta * ((P.T s : ℝ) + 1) / P.L) :=
        mul_le_mul_of_nonneg_right hcard hk
    _ = 2 ^ s * P.eta * ((P.Xset s (P.n - 1)).card) * ((P.T s : ℝ) + 1) / P.L := by ring

/-- **The radius `R_{s,n}/2` satisfies the condition of Lemma 15.1.** -/
lemma Valid.polyOK_half (hP : P.Valid) {s : ℕ} (hs : s ≤ P.S) : P.PolyOK s (P.R s P.n / 2) :=
  (hP.polyOK_R hs (by have := hP.hn; omega)).mono (hP.R_half_le s) hP.one_le_H

end MData

end Matveev
