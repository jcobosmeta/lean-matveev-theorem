import Matveev.Chain20
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.HasseDeriv

/-!
# The small-`ω` case ([M] §20, (20.1))

Blueprint M6c7d. If `C₀(N)ω < e^{−3}n²c₁/3`, then at level `S` only `l = v₀` survives:
`λ = 2^{−S}(l − v₀)` has `Nλ ∈ ℤⁿ` and `|λ_j| ≤ 2^{−S}L/A_j ≤ 3e³C₀ω/(n²c₁N) < 1/N`. So for
`m = m₀e_{j₀}`, `Φ_S(x, m) = d₀(m₀)·(hasse_{m₀}F)(x)` with `F = Σ_{l₀} p(l₀, v₀)Δ(z, l₀, H)`, a
nonzero polynomial of degree `≤ L₀`. (17.1) at `(S, n)` gives it zeros of order `> T_S` at the
`|𝒳_{S,n}|` points of `𝒳_{S,n}`, and `|𝒳_{S,n}|(T_S + 1) ≥ 2^{n+2}DG > L₀` (11.5): a
contradiction.

This file: the polynomial facts (`natDegree_genBinom`, `sum_genBinom_ne_zero`,
`card_mul_le_of_hasse`).
-/

open Polynomial Finset

namespace Matveev

section Poly

variable {R : Type*} [Field R] [CharZero R]

lemma natDegree_mBinom' (m : ℕ) : (mBinom R m).natDegree = m := by
  unfold mBinom
  have hf : ((m.factorial : R)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (Nat.factorial_pos m).ne')
  rw [natDegree_C_mul hf, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_add_C _]
  have : ∀ i ∈ range m, (X + C (i : R)).natDegree = 1 := fun i _ ↦ natDegree_X_add_C _
  rw [sum_congr rfl this]
  simp

lemma mBinom_ne_zero (m : ℕ) : mBinom R m ≠ 0 := by
  unfold mBinom
  have hf : ((m.factorial : R)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (Nat.factorial_pos m).ne')
  exact mul_ne_zero (C_ne_zero.mpr hf)
    (Monic.ne_zero (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _))

/-- `deg Δ(z, l, H) = l`. -/
lemma natDegree_genBinom (H l : ℕ) : (genBinom R H l).natDegree = l := by
  unfold genBinom
  rw [natDegree_mul (pow_ne_zero _ (mBinom_ne_zero H)) (mBinom_ne_zero _), natDegree_pow,
    natDegree_mBinom', natDegree_mBinom', mul_comm]
  exact Nat.div_add_mod l H

lemma genBinom_ne_zero (H l : ℕ) : genBinom R H l ≠ 0 := by
  unfold genBinom
  exact mul_ne_zero (pow_ne_zero _ (mBinom_ne_zero H)) (mBinom_ne_zero _)

end Poly

/-- `Σ_{l₀ ≤ L} c(l₀) Δ(z, l₀, H) ≠ 0` if some `c(l₀) ≠ 0` (the degrees are distinct). -/
lemma sum_genBinom_ne_zero {K : Type*} [Field K] [CharZero K] (H L : ℕ) (c : Fin (L + 1) → K)
    (hc : ∃ i, c i ≠ 0) :
    ∑ i : Fin (L + 1), C (c i) * (genBinom ℚ H i).map (algebraMap ℚ K) ≠ 0 := by
  classical
  set s := univ.filter fun i : Fin (L + 1) ↦ c i ≠ 0 with hs
  have hne : s.Nonempty := by
    obtain ⟨i, hi⟩ := hc; exact ⟨i, by simp [hs, hi]⟩
  set i₀ := s.max' hne with hi₀
  have hi₀s : i₀ ∈ s := s.max'_mem hne
  have hci₀ : c i₀ ≠ 0 := by simpa [hs] using hi₀s
  intro h
  have hcoeff := congrArg (fun F : K[X] ↦ F.coeff (i₀ : ℕ)) h
  simp only [finsetSum_coeff, coeff_C_mul, coeff_map, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i₀] at hcoeff
  · have hlc : (genBinom ℚ H (i₀ : ℕ)).coeff (i₀ : ℕ) ≠ 0 := by
      have := leadingCoeff_ne_zero.mpr (genBinom_ne_zero (R := ℚ) H (i₀ : ℕ))
      rwa [leadingCoeff, natDegree_genBinom] at this
    exact mul_ne_zero hci₀ ((map_ne_zero (algebraMap ℚ K)).mpr hlc) hcoeff
  · intro i _ hi
    by_cases hci : c i = 0
    · rw [hci, zero_mul]
    · have his : i ∈ s := by simp [hs, hci]
      have hle : i ≤ i₀ := s.le_max' i his
      have hlt : (i : ℕ) < i₀ := lt_of_le_of_ne hle (fun h ↦ hi (Fin.ext h))
      rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_genBinom]; exact hlt), map_zero,
        mul_zero]
  · intro h; exact absurd (mem_univ _) h

/-- **Counting zeros with multiplicity**: a nonzero polynomial of degree `≤ d` whose Hasse
derivatives of order `≤ M` vanish on `X` has `|X|(M + 1) ≤ d`. -/
lemma card_mul_le_of_hasse {K : Type*} [Field K] [CharZero K] [DecidableEq K] {F : K[X]}
    (hF : F ≠ 0) {d : ℕ} (hd : F.natDegree ≤ d) (X : Finset K) (M : ℕ)
    (h : ∀ x ∈ X, ∀ k ≤ M, (hasseDeriv k F).eval x = 0) : X.card * (M + 1) ≤ d := by
  have hmult : ∀ x ∈ X, M + 1 ≤ F.rootMultiplicity x := by
    intro x hx
    refine lt_rootMultiplicity_of_isRoot_iterate_derivative hF fun k hk ↦ ?_
    have e := congrFun (factorial_smul_hasseDeriv (R := K) (k := k)) F
    rw [IsRoot, ← e]
    simp [h x hx k hk]
  calc X.card * (M + 1) = ∑ _x ∈ X, (M + 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ X, F.roots.count x := sum_le_sum fun x hx ↦ by
        rw [count_roots]; exact hmult x hx
    _ ≤ ∑ x ∈ X ∪ F.roots.toFinset, F.roots.count x :=
        sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ ↦ Nat.zero_le _
    _ = Multiset.card F.roots :=
        Multiset.sum_count_eq_card fun a ha ↦ mem_union_right _ (Multiset.mem_toFinset.mpr ha)
    _ ≤ F.natDegree := card_roots' F
    _ ≤ d := hd

/-- `ᾱ^0 = 1`. -/
lemma expPart_eq_one {K : Type*} [Field K] {σ : K →+* ℂ} {ι : Type*} [Fintype ι] {α : ι → K}
    {ℓ : ι → ℂ} {μ : ι → ℝ} (hμ : μ ∈ fracMult σ α ℓ) (h0 : μ = 0) : expPart σ α ℓ hμ = 1 := by
  apply σ.injective
  rw [← expPart_exp hμ, h0, map_one]
  simp

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- **Small `ω`: only `v₀` survives at level `S`.** -/
lemma Hyp.eq_v0_of_small (hA : A.Hyp a)
    (hsmall : A.P.C0N * A.P.om < Real.exp (-3) * (A.P.n : ℝ) ^ 2 * A.P.c1 / 3)
    (u : {l // l ∈ A.L₀}) (h : A.inLs A.P.S u) : u.1 = A.v₀ := by
  have hP := A.hP
  have hD1 := hP.hD
  have hLD : 1 ≤ Real.log (Real.exp 1 * A.P.D) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
    have := Real.log_nonneg hD1; linarith
  have hN1 := hP.N_ge
  have hxi := hP.xi_pos
  have hc1 := hP.c1_pos
  have hS := MData.le_two_pow_S hP
  have h2S : (0 : ℝ) < 2 ^ A.P.S := by positivity
  have hlam : A.lam A.P.S u = 0 := by
    funext j
    have ha0 := hA.ha j
    obtain ⟨k, hk⟩ := nsmul_mem_intLattice h j
    simp only [Pi.smul_apply, nsmul_eq_mul] at hk
    rw [← hA.hNdef] at hk
    -- `|λ_j| ≤ 2^{−S}L/a_j`
    have hb1 := hA.hbox u.1 u.2 j
    have hb2 := hA.hbox A.v₀ hA.hv₀ j
    have hl : |A.lam A.P.S u j| ≤ ((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j) := by
      unfold lam
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr h2S)]
      gcongr
      calc |(u.1 j) - A.v₀ j| ≤ |u.1 j| + |A.v₀ j| := abs_sub _ _
        _ ≤ A.P.L / (2 * a j) + A.P.L / (2 * a j) := add_le_add hb1 hb2
        _ = A.P.L / a j := by field_simp; ring
    -- `N 2^{−S} L/a_j < 1`
    have h53 := hA.ha53 j
    have hkey : (A.P.N : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j)) < 1 := by
      have hLpos : 0 < A.P.L := div_pos hP.mu_pos hc1
      have e1 : (A.P.N : ℝ) * (A.P.L / a j) = A.P.N * A.P.L * (1 / a j) := by ring
      have hNL : 0 < (A.P.N : ℝ) * A.P.L := by positivity
      have h1 : (A.P.N : ℝ) * (A.P.L / a j) ≤
          A.P.N * A.P.L * (1.5 * A.P.D * Real.log (Real.exp 1 * A.P.D)) := by
        rw [e1]; exact mul_le_mul_of_nonneg_left h53 hNL.le
      have h2 : (A.P.N : ℝ) * A.P.L * (1.5 * A.P.D * Real.log (Real.exp 1 * A.P.D)) <
          A.P.Sarg := by
        unfold MData.Sarg MData.L MData.mu
        have hpos : 0 < (A.P.N : ℝ) * A.P.D * Real.log (Real.exp 1 * A.P.D) * A.P.xi := by
          positivity
        have : 3 * (A.P.C0N * A.P.om) < Real.exp (-3) * (A.P.n : ℝ) ^ 2 * A.P.c1 := by linarith
        have e : (A.P.N : ℝ) * (A.P.C0N * A.P.xi * A.P.om / A.P.c1) *
            (1.5 * A.P.D * Real.log (Real.exp 1 * A.P.D)) =
            ((A.P.N : ℝ) * A.P.D * Real.log (Real.exp 1 * A.P.D) * A.P.xi) *
              (3 * (A.P.C0N * A.P.om)) / (2 * A.P.c1) := by field_simp; ring
        have e' : 0.5 * Real.exp (-3) * (A.P.n : ℝ) ^ 2 * A.P.xi * A.P.N * A.P.D *
            Real.log (Real.exp 1 * A.P.D) =
            ((A.P.N : ℝ) * A.P.D * Real.log (Real.exp 1 * A.P.D) * A.P.xi) *
              (Real.exp (-3) * (A.P.n : ℝ) ^ 2 * A.P.c1) / (2 * A.P.c1) := by field_simp; ring
        rw [e, e']
        gcongr
      have : (A.P.N : ℝ) * (A.P.L / a j) < 2 ^ A.P.S := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hS)
      calc (A.P.N : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j))
          = (A.P.N * (A.P.L / a j)) / 2 ^ A.P.S := by ring
        _ < 1 := by rw [div_lt_one h2S]; exact this
    have hk1 : |(k : ℝ)| < 1 := by
      rw [← hk, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < A.P.N)]
      calc (A.P.N : ℝ) * |A.lam A.P.S u j| ≤
            A.P.N * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j)) :=
            mul_le_mul_of_nonneg_left hl (by linarith)
        _ < 1 := hkey
    have hk0 : k = 0 := by
      have : |k| < 1 := by exact_mod_cast hk1
      exact Int.abs_lt_one_iff.mp this
    rw [hk0, Int.cast_zero] at hk
    simp only [Pi.zero_apply]
    rcases mul_eq_zero.mp hk with h | h
    · exact absurd h (by positivity)
    · exact h
  have e := congrArg (fun t ↦ (2 : ℝ) ^ A.P.S • t) hlam
  simp only [lam, smul_sub, smul_smul, mul_inv_cancel₀ h2S.ne', one_smul, smul_zero] at e
  exact sub_eq_zero.mp e

end AuxSetup

end Matveev
