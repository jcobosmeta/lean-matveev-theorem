import Matveev.Transfer20
import Matveev.Num191
import Mathlib.Data.Nat.Choose.Bounds

/-!
# (19.1) for the data of §20

Blueprint M6c7e2. The parameters of Prop. 19.2 in §20: `X' = 2t₀ = 2^{n+1}X_S`,
`M' = M_{S,n}`, `X'_ν = ⌊X'/(n+1)⌋`, `M'_ν = ⌊M'/(n+1)⌋`, the box `L'` (`AuxSetup.Lp`). With
`u = C₀ω/c₁` (`C₀ = C₀(N)`):
* `L'_j ≤ 3e³u/n²` (`Hyp.Lp_some_le`), `L'₀ ≤ W₀ξω`, and `3e³u/n² ≤ W₀ξω`;
* `X'(T_S + 1) ≥ 2^{n+2}DG`, `M'_ν + 1 ≥ 6n³u`;
* `2^{−S}Nξ ≤ 2e³/(n²D ln(eD))`, `T_S ≤ 2^{−S}ξu`.
Then (19.1) follows from the numerical cores of `Num191.lean` (`Hyp.h191`).
-/

open Real Finset

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- `u = C₀ω/c₁`. -/
noncomputable def uS (A : AuxSetup K ι) : ℝ := A.P.C0N * A.P.om / A.P.c1

lemma uS_pos (A : AuxSetup K ι) : 0 < A.uS := by
  unfold uS; have := A.hP.C0N_pos; have := A.hP.om_pos; have := A.hP.c1_pos; positivity

/-- `L = ξu`. -/
lemma L_eq_xi_uS (A : AuxSetup K ι) : A.P.L = A.P.xi * A.uS := by
  unfold uS MData.L MData.mu; ring

/-- `2^{−S}Nξ ≤ 2e³/(n²D ln(eD))`. -/
lemma Nxi_le (A : AuxSetup K ι) :
    (A.P.N : ℝ) * A.P.xi / 2 ^ A.P.S ≤
      2 * exp 3 / ((A.P.n : ℝ) ^ 2 * A.P.D * log (exp 1 * A.P.D)) := by
  have hP := A.hP
  have hS := MData.le_two_pow_S hP
  have hSa : 0 < A.P.Sarg := lt_of_lt_of_le one_pos hP.Sarg_ge
  have hN := hP.N_ge
  have hxi := hP.xi_pos
  have hD := hP.hD
  have hl := hP.logeD
  have hn := hP.n_ge
  calc (A.P.N : ℝ) * A.P.xi / 2 ^ A.P.S ≤ (A.P.N : ℝ) * A.P.xi / A.P.Sarg :=
        div_le_div_of_nonneg_left (by positivity) hSa hS
    _ = 2 * exp 3 / ((A.P.n : ℝ) ^ 2 * A.P.D * log (exp 1 * A.P.D)) := by
        unfold MData.Sarg
        rw [show exp (-3) = (exp 3)⁻¹ by rw [exp_neg]]
        have : exp 3 ≠ 0 := (exp_pos 3).ne'
        field_simp
        ring

/-- `L'_j ≤ 2^{−S}NL/a_j ≤ 3e³u/n²`. -/
lemma Hyp.Lp_some_le (hA : A.Hyp a) (j : ι) :
    (A.Lp a (some j) : ℝ) ≤ 3 * exp 3 * A.uS / (A.P.n : ℝ) ^ 2 := by
  have hP := A.hP
  have ha := hA.ha j
  have h53 := hA.ha53 j
  have hD := hP.hD
  have hl := hP.logeD
  have hn := hP.n_ge
  have hxi := hP.xi_pos
  have hu := A.uS_pos
  have hNxi := A.Nxi_le
  unfold Lp
  simp only [Option.elim]
  rw [← hA.hNdef]
  have hLpos : 0 < A.P.L := div_pos hP.mu_pos hP.c1_pos
  have hfl := Nat.floor_le (a := (A.P.N : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j)))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (div_nonneg hLpos.le ha.le)))
  refine hfl.trans ?_
  have e : (A.P.N : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j)) =
      ((A.P.N : ℝ) * A.P.xi / 2 ^ A.P.S) * A.uS * (1 / a j) := by
    rw [L_eq_xi_uS]; field_simp
  rw [e]
  have h1 : ((A.P.N : ℝ) * A.P.xi / 2 ^ A.P.S) * A.uS * (1 / a j) ≤
      (2 * exp 3 / ((A.P.n : ℝ) ^ 2 * A.P.D * log (exp 1 * A.P.D))) * A.uS *
        (1.5 * A.P.D * log (exp 1 * A.P.D)) := by
    gcongr
  refine h1.trans (le_of_eq ?_)
  have hD0 : A.P.D ≠ 0 := by linarith
  have hl0 : log (exp 1 * A.P.D) ≠ 0 := by linarith
  have hl0' : log (A.P.D * exp 1) ≠ 0 := by rw [mul_comm]; exact hl0
  have hn0 : (A.P.n : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- `L'₀ ≤ W₀ξω`. -/
lemma Lp_none_le (A : AuxSetup K ι) (a : ι → ℝ) :
    (A.Lp a none : ℝ) ≤ A.P.W0N * A.P.xi * A.P.om := by
  unfold Lp
  simp only [Option.elim]
  unfold MData.L0
  have := A.hP.W0N_pos; have := A.hP.xi_pos; have := A.hP.om_pos
  exact Nat.floor_le (by positivity)

/-- `3e³u/n² ≤ W₀ξω`. -/
lemma ell_le_Q (A : AuxSetup K ι) :
    3 * exp 3 * A.uS / (A.P.n : ℝ) ^ 2 ≤ A.P.W0N * A.P.xi * A.P.om := by
  have hP := A.hP
  have he := exp_three_lt
  have hxi := xiP_ge_1e5 A.P.n A.P.κ hP.hn hP.hκ
  have hW := hP.half_C0N_lt
  have hC := hP.C0N_pos
  have hom := hP.om_pos
  have hn := hP.n_ge
  have hc1 : 2 * ((A.P.n : ℝ) + 1) ≤ A.P.c1 := by
    unfold MData.c1; have := hP.e0_pos; nlinarith
  unfold uS
  have hn2 : (4 : ℝ) ≤ (A.P.n : ℝ) ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have hxi' : (100000 : ℝ) ≤ A.P.xi := hxi
  have hc1' : (6 : ℝ) ≤ A.P.c1 := by linarith
  have h1 : 3 * exp 3 * (A.P.C0N * A.P.om / A.P.c1) ≤ 3 * 20.1 * (A.P.C0N * A.P.om / 6) := by
    gcongr
  have h2 : 3 * 20.1 * (A.P.C0N * A.P.om / 6) ≤ A.P.W0N * A.P.xi * A.P.om * 4 := by
    have e1 : A.P.C0N * A.P.om ≤ 2 * A.P.W0N * A.P.om := by nlinarith
    have e2 : 20.1 * A.P.W0N * A.P.om ≤ A.P.W0N * A.P.xi * A.P.om * 4 := by
      have hWo : 0 < A.P.W0N * A.P.om := by have := hP.W0N_pos; positivity
      nlinarith
    nlinarith
  have h3 : A.P.W0N * A.P.xi * A.P.om * 4 ≤ A.P.W0N * A.P.xi * A.P.om * (A.P.n : ℝ) ^ 2 := by
    have : 0 < A.P.W0N * A.P.xi * A.P.om := by
      have := hP.W0N_pos; have := hP.xi_pos; positivity
    exact mul_le_mul_of_nonneg_left hn2 this.le
  linarith

end AuxSetup

end Matveev
