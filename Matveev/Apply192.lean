import Matveev.Hyp194

/-!
# Applying Prop. 19.2 in §20

Blueprint M6c7e4. The remaining hypotheses of `matveev_prop192` for the data of §20:
the constant sequences `X'_ν = ⌊X'/(n+1)⌋`, `M'_ν = ⌊M'/(n+1)⌋` and their sums, (19.2) in the
form of `matveev_prop192` (`Hyp.h192`), and the independence of `θ_j = ℓ_j/N`.
-/

open Real Finset

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- `Σ_{ν ≤ n} ⌊x/(n+1)⌋ ≤ x`. -/
lemma sum_const_div_le (x n : ℕ) : ∑ _i ∈ range (n + 1), x / (n + 1) ≤ x := by
  rw [sum_const, card_range, smul_eq_mul, mul_comm]
  exact Nat.div_mul_le_self x (n + 1)

/-- `M' = M_{S,n}` as an integer. -/
lemma Mp_cast (A : AuxSetup K ι) : (A.Mp : ℤ) = A.P.Mnu A.P.S A.P.n := by
  have hP := A.hP
  have h := hP.Mnu_ge A.P.S
  have he0 := hP.e0_pos
  have hmu := hP.mu_pos
  have hn := hP.n_ge
  have hM0 : (0 : ℤ) ≤ A.P.Mnu A.P.S A.P.n := by
    have : (0 : ℝ) < A.P.e0 * A.P.mu / (1 + A.P.e0) + A.P.n := by positivity
    exact_mod_cast (this.trans_le h).le
  unfold Mp; exact Int.toNat_of_nonneg hM0

/-- **(19.2)** in the form of `matveev_prop192`, from `Van S n` (`Hyp.zeroVal_vanish`). -/
theorem Hyp.h192 (hA : A.Hyp a) (hS : A.Van A.P.S A.P.n) :
    ∀ x ≤ A.Xp, ∀ (μ₀ : ℕ) (μ : ι → ℕ), μ A.j₀ = 0 → μ₀ + ∑ j, μ j ≤ A.Mp →
      zeroVal A.b A.j₀ A.vth (A.Lp a) (famCoeff (A.ES a) (A.Qsh a)) μ₀ μ x = 0 := by
  intro x hx μ₀ μ hμ hM
  refine hA.zeroVal_vanish hS x hx μ₀ μ hμ ?_
  rw [← A.Mp_cast]; exact_mod_cast hM

/-- `θ_j = ℓ_j/N` are linearly independent over `ℤ`. -/
lemma theta_linInd (A : AuxSetup K ι) (hind : LinearIndependent ℤ A.ℓ) :
    LinearIndependent ℤ A.theta := by
  have hN : ((intLattice ι).relIndex A.lat : ℂ) ≠ 0 := by exact_mod_cast A.hN
  have e : A.theta = fun j ↦ ((intLattice ι).relIndex A.lat : ℂ)⁻¹ • A.ℓ j := by
    funext j; unfold theta; rw [smul_eq_mul, div_eq_inv_mul]
  rw [e]
  rw [linearIndependent_iff'] at hind ⊢
  intro s g hg i hi
  refine hind s g ?_ i hi
  have h := congrArg (fun z ↦ ((intLattice ι).relIndex A.lat : ℂ) * z) hg
  simp only [mul_zero, Finset.mul_sum] at h
  rw [← h]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [zsmul_eq_mul, zsmul_eq_mul, smul_eq_mul]
  field_simp

end AuxSetup

end Matveev
