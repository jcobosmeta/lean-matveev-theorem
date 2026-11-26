import Matveev.Cited.MatveevThm22
import Matveev.Cor23Numerics
import Matveev.Liouville
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Matveev's Corollary 2.3 from Theorem 2.2 ([M], §21)

Blueprint M6b1. `matveev_cor23` (the additive form with dependent logarithms, all
`A_j ≥ max{D h(α_j), |ln α_j|, 0.16}`, `B ≥ max |b_j|`) is deduced from the cited
`matveev_thm22`:

* `n = 1`: `|Λ| ≥ |ln α|` and Liouville (`liouville_form`);
* `B < 1.5 D ln(eD)`: Liouville, `|Λ| ≥ 2^{−D−1} e^{−Σ|b_j| A_j}`, with `Σ A_j ≤ n 6.25^n Ω`;
* otherwise: Theorem 2.2 with `j₀` the index of the largest `A_j` (so the weighted `B` of (1.3)
  is at most `B`), `W₀ ≤ 2 ln(eB)` (`W0_le`), `C₀(n, D) ≤ C₀(n, 1) ln(eD)` (`C0_le`) and (21.7)
  (`two_Cn_le_C1`).
-/

open NumberField Height Real Finset

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

lemma pow_card_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ s, c ≤ f x) : c ^ s.card ≤ ∏ x ∈ s, f x := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ hc) h

lemma log_exp_one_mul {x : ℝ} (hx : 0 < x) : log (exp 1 * x) = 1 + log x := by
  rw [log_mul (exp_pos 1).ne' hx.ne', log_exp]

/-- **Liouville for a linear form in logarithms**: `ln |Λ| ≥ −(D + 1) ln 2 − Σ |b_j| A_j`. -/
theorem liouville_form (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (b : ι → ℤ) (A : ι → ℝ)
    (hA : ∀ j, logHeight₁ (α j) ≤ A j) (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) :
    -(((Module.finrank ℚ K : ℝ) + 1) * log 2 + ∑ j, |(b j : ℝ)| * A j)
      ≤ log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  set Λ := ∑ j, (b j : ℂ) * ℓ j with hΛdef
  have hA0 : ∀ j, 0 ≤ A j := fun j ↦ (zero_le_logHeight₁ _).trans (hA j)
  have hS0 : 0 ≤ ∑ j, |(b j : ℝ)| * A j := sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hA0 j)
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hD0 : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have hDl : 0 ≤ (Module.finrank ℚ K : ℝ) * log 2 := mul_nonneg hD0 hl2.le
  by_cases hbig : 1 / 2 ≤ ‖Λ‖
  · have h := log_le_log (by norm_num) hbig
    rw [one_div, log_inv] at h
    nlinarith
  push Not at hbig
  have hexp : Complex.exp Λ = σ (∏ j, α j ^ b j) := by
    rw [hΛdef, Complex.exp_sum, map_prod]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [Complex.exp_int_mul, hℓ j, map_zpow₀]
  have hne : Complex.exp Λ ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    have hk0 : k ≠ 0 := by rintro rfl; apply hΛ; rw [hk]; simp
    have : 2 * π ≤ ‖Λ‖ := by
      rw [hk, norm_mul, Complex.norm_intCast]
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h2 : ‖2 * (π : ℂ) * Complex.I‖ = 2 * π := by
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos pi_pos, Complex.norm_ofNat, mul_one]
      rw [h2]; nlinarith [pi_pos]
    have := pi_gt_three
    linarith
  have hle : ‖Complex.exp Λ - 1‖ ≤ 2 * ‖Λ‖ := Complex.norm_exp_sub_one_le (by linarith)
  have hpos : 0 < ‖Complex.exp Λ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have htriv := trivial_lower_bound σ (univ : Finset ι) α b
  rw [← hexp] at htriv
  have hsum : ∑ j, ((b j).natAbs : ℝ) * logHeight₁ (α j) ≤ ∑ j, |(b j : ℝ)| * A j :=
    sum_le_sum fun j _ ↦ by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (hA j) (abs_nonneg _)
  have hlog : log ‖Complex.exp Λ - 1‖ ≤ log 2 + log ‖Λ‖ := by
    rw [← log_mul (by norm_num) (norm_pos_iff.mpr hΛ).ne']
    exact log_le_log hpos hle
  linarith

/-- `A_j · 0.16^{n−1} ≤ Ω` when all `A ≥ 0.16`. -/
lemma A_mul_le_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → ℝ) (hA : ∀ j, 0.16 ≤ A j)
    (j : ι) : A j * 0.16 ^ (Fintype.card ι - 1) ≤ ∏ i, A i := by
  rw [← mul_prod_erase univ A (mem_univ j)]
  have hA0 : 0 ≤ A j := (by norm_num : (0 : ℝ) ≤ 0.16).trans (hA j)
  refine mul_le_mul_of_nonneg_left ?_ hA0
  have := pow_card_le_prod_real (univ.erase j) A (by norm_num) (fun i _ ↦ hA i)
  rwa [card_erase_of_mem (mem_univ j), card_univ] at this

/-- `Σ A_j ≤ n 6.25^n Ω` when all `A ≥ 0.16`. -/
lemma sum_le_prod {ι : Type*} [Fintype ι] (A : ι → ℝ) (hA : ∀ j, 0.16 ≤ A j) :
    ∑ j, A j ≤ Fintype.card ι * 6.25 ^ Fintype.card ι * ∏ i, A i := by
  classical
  have hP0 : 0 ≤ ∏ i, A i := prod_nonneg fun i _ ↦ (by norm_num : (0 : ℝ) ≤ 0.16).trans (hA i)
  have h1 : ∀ j, A j ≤ 6.25 ^ Fintype.card ι * ∏ i, A i := by
    intro j
    have h := A_mul_le_prod A hA j
    have hc : (0.16 : ℝ) ^ (Fintype.card ι - 1) * 6.25 ^ (Fintype.card ι - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have h625 : (6.25 : ℝ) ^ (Fintype.card ι - 1) ≤ 6.25 ^ Fintype.card ι :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    calc A j = A j * 0.16 ^ (Fintype.card ι - 1) * 6.25 ^ (Fintype.card ι - 1) := by
          rw [mul_assoc, hc, mul_one]
      _ ≤ (∏ i, A i) * 6.25 ^ (Fintype.card ι - 1) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ (∏ i, A i) * 6.25 ^ Fintype.card ι := mul_le_mul_of_nonneg_left h625 hP0
      _ = _ := by ring
  calc ∑ j, A j ≤ ∑ _j : ι, 6.25 ^ Fintype.card ι * ∏ i, A i := sum_le_sum fun j _ ↦ h1 j
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

set_option maxHeartbeats 1000000 in
-- one assembly of explicit facts
/-- **Matveev 2000, Corollary 2.3**, from Theorem 2.2 (`matveev_thm22`). -/
theorem matveev_cor23 (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hℓ0 : ∀ j, ℓ j ≠ 0)
    (b : ι → ℤ) (A : ι → ℝ)
    (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j ∧ 0.16 ≤ A j)
    (B : ℝ) (hB : ∀ j, (|b j| : ℝ) ≤ B) (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) :
    -(C1 (Fintype.card ι) (chi σ) * (Module.finrank ℚ K : ℝ) ^ 2 *
        log (exp 1 * Module.finrank ℚ K) * log (exp 1 * B) * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  set D : ℝ := (Module.finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast Module.finrank_pos
  have hD0 : (0 : ℝ) < D := by linarith
  set m := Fintype.card ι with hm
  set Ω := ∏ j, A j with hΩ
  have hA16 : ∀ j, 0.16 ≤ A j := fun j ↦ (hA j).2.2
  have hA0 : ∀ j, 0 < A j := fun j ↦ (by norm_num : (0 : ℝ) < 0.16).trans_le (hA16 j)
  have hΩ0 : 0 < Ω := prod_pos fun j _ ↦ hA0 j
  have hΩm : (0.16 : ℝ) ^ m ≤ Ω := by
    have := pow_card_le_prod_real (univ : Finset ι) A (by norm_num) (fun j _ ↦ hA16 j)
    rwa [card_univ] at this
  have h6Ω : 1 ≤ 6.25 ^ m * Ω := by
    have : (6.25 : ℝ) ^ m * 0.16 ^ m = 1 := by rw [← mul_pow]; norm_num
    calc (1 : ℝ) = 6.25 ^ m * 0.16 ^ m := this.symm
      _ ≤ 6.25 ^ m * Ω := mul_le_mul_of_nonneg_left hΩm (by positivity)
  -- `n ≥ 1` and `B ≥ 1`
  obtain ⟨j₁, hj₁⟩ : ∃ j, b j ≠ 0 := by
    by_contra h
    push Not at h
    exact hΛ (by simp [h])
  have hm1 : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨j₁⟩
  have hB1 : (1 : ℝ) ≤ B :=
    (by exact_mod_cast Int.one_le_abs hj₁ : (1 : ℝ) ≤ |(b j₁ : ℝ)|).trans (hB j₁)
  have hB0 : (0 : ℝ) < B := by linarith
  set LD := log (exp 1 * D) with hLD
  set LB := log (exp 1 * B) with hLB
  have hLD1 : 1 ≤ LD := by
    rw [hLD, log_exp_one_mul hD0]; have := log_nonneg hD1; linarith
  have hLB1 : 1 ≤ LB := by
    rw [hLB, log_exp_one_mul hB0]; have := log_nonneg hB1; linarith
  have hχ := chi_eq_one_or_two σ
  have hC1 := C1_ge hm1 hχ
  have hl2 := log_two_lt_d9
  have hl20 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hD2 : D ≤ D ^ 2 := by nlinarith
  -- the right-hand side is at least `24300 · 30^n · D Ω`
  have hR : 24300 * 30 ^ m * (D * Ω) ≤ C1 m (chi σ) * D ^ 2 * LD * LB * Ω := by
    have h1 : D * Ω ≤ D ^ 2 * LD * LB * Ω := by
      have : D ≤ D ^ 2 * LD * LB := by
        have : 1 ≤ LD * LB := one_le_mul_of_one_le_of_one_le hLD1 hLB1
        nlinarith
      exact mul_le_mul_of_nonneg_right this hΩ0.le
    calc 24300 * 30 ^ m * (D * Ω) ≤ C1 m (chi σ) * (D ^ 2 * LD * LB * Ω) :=
          mul_le_mul hC1 h1 (by positivity) (C1_nonneg _ _)
      _ = _ := by ring
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · -- `n = 1`: `|Λ| ≥ |ln α|`
    have hm1' : m = 1 := by omega
    obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.mp hm1'
    have hsum : ∀ f : ι → ℂ, ∑ i, f i = f j := fun f ↦ by
      rw [Fintype.sum_eq_single j (fun i hi ↦ absurd (hj i) hi)]
    have hbj : b j ≠ 0 := by rwa [← hj j₁]
    have hΩj : Ω = A j := by
      rw [hΩ, Fintype.prod_eq_single j (fun i hi ↦ absurd (hj i) hi)]
    have hlv := liouville_form σ α ℓ hℓ (fun _ ↦ 1) A (fun i ↦ (hA i).1)
      (by rw [hsum]; simpa using hℓ0 j)
    have hsumR : ∑ i, A i = A j := Fintype.sum_eq_single j (fun i hi ↦ absurd (hj i) hi)
    simp only [Int.cast_one, abs_one, one_mul] at hlv
    rw [hsumR, hsum] at hlv
    rw [hsum]
    rw [← hD] at hlv
    have hge : log ‖ℓ j‖ ≤ log ‖(b j : ℂ) * ℓ j‖ := by
      rw [norm_mul, Complex.norm_intCast]
      refine log_le_log (norm_pos_iff.mpr (hℓ0 j)) ?_
      have : (1 : ℝ) ≤ |(b j : ℝ)| := by exact_mod_cast Int.one_le_abs hbj
      nlinarith [norm_nonneg (ℓ j)]
    have hfin : (D + 1) * log 2 + A j < 24300 * 30 ^ m * (D * Ω) := by
      rw [hΩj, hm1', pow_one]
      have := hA0 j
      have := hA16 j
      nlinarith
    linarith
  · -- `n ≥ 2`
    by_cases hsmall : B < 1.5 * D * LD
    · -- Liouville
      have hlv := liouville_form σ α ℓ hℓ b A (fun i ↦ (hA i).1) hΛ
      rw [← hD] at hlv
      have hsumA := sum_le_prod A hA16
      rw [← hm, ← hΩ] at hsumA
      have hbA : ∑ j, |(b j : ℝ)| * A j ≤ B * (m * 6.25 ^ m * Ω) := by
        calc ∑ j, |(b j : ℝ)| * A j ≤ ∑ j, B * A j :=
              sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hB j) (hA0 j).le
          _ = B * ∑ j, A j := by rw [mul_sum]
          _ ≤ B * (m * 6.25 ^ m * Ω) := mul_le_mul_of_nonneg_left hsumA hB0.le
      -- `6.25^n (1.4 + 1.5 n) ≤ 1.4 · 30^n`
      have hbern : (1.4 : ℝ) + 1.5 * m ≤ 1.4 * 4.8 ^ m := by
        have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 3.8) m
        norm_num at this
        nlinarith
      have h30 : (6.25 : ℝ) ^ m * 4.8 ^ m = 30 ^ m := by rw [← mul_pow]; norm_num
      have hX : ((D + 1) * log 2 + ∑ j, |(b j : ℝ)| * A j) ≤
          1.4 * 30 ^ m * (LD * (D * Ω)) := by
        have e1 : (D + 1) * log 2 ≤ 1.4 * D * (6.25 ^ m * Ω) := by nlinarith
        have e2 : B * (m * 6.25 ^ m * Ω) ≤ 1.5 * D * LD * m * (6.25 ^ m * Ω) := by
          have := mul_le_mul_of_nonneg_right hsmall.le
            (by positivity : (0 : ℝ) ≤ m * 6.25 ^ m * Ω)
          nlinarith
        have e3 : 1.4 * D * (6.25 ^ m * Ω) + 1.5 * D * LD * m * (6.25 ^ m * Ω) ≤
            LD * D * Ω * (6.25 ^ m * (1.4 + 1.5 * m)) := by
          have : 1.4 * D * (6.25 ^ m * Ω) ≤ 1.4 * LD * D * (6.25 ^ m * Ω) := by
            have : 0 ≤ 1.4 * D * (6.25 ^ m * Ω) := by positivity
            nlinarith
          nlinarith
        have e4 : LD * D * Ω * (6.25 ^ m * (1.4 + 1.5 * m)) ≤
            LD * D * Ω * (1.4 * 30 ^ m) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← h30]
          calc (6.25 : ℝ) ^ m * (1.4 + 1.5 * m) ≤ 6.25 ^ m * (1.4 * 4.8 ^ m) :=
                mul_le_mul_of_nonneg_left hbern (by positivity)
            _ = 1.4 * (6.25 ^ m * 4.8 ^ m) := by ring
        nlinarith
      have hY : 1.4 * 30 ^ m * (LD * (D * Ω)) < C1 m (chi σ) * D ^ 2 * LD * LB * Ω := by
        have hLD0 : 0 < LD := by linarith
        have hpos : 0 < 30 ^ m * (LD * (D * Ω)) := by positivity
        have h1 : LD * (D * Ω) ≤ D ^ 2 * LD * LB * Ω := by
          have hDL : D ≤ D ^ 2 * LB := hD2.trans (le_mul_of_one_le_right (by positivity) hLB1)
          calc LD * (D * Ω) ≤ LD * (D ^ 2 * LB * Ω) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDL hΩ0.le) hLD0.le
            _ = D ^ 2 * LD * LB * Ω := by ring
        calc 1.4 * 30 ^ m * (LD * (D * Ω)) < 24300 * 30 ^ m * (LD * (D * Ω)) := by
              nlinarith
          _ ≤ C1 m (chi σ) * (D ^ 2 * LD * LB * Ω) :=
              mul_le_mul hC1 h1 (by positivity) (C1_nonneg _ _)
          _ = C1 m (chi σ) * D ^ 2 * LD * LB * Ω := by ring
      linarith
    · -- Theorem 2.2
      push Not at hsmall
      have : Nonempty ι := ⟨j₁⟩
      obtain ⟨j₀, -, hj₀⟩ := exists_max_image univ A univ_nonempty
      have hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀ := fun j ↦
        mul_le_mul (hB j) (hj₀ j (mem_univ j)) (hA0 j).le hB0.le
      have h22 := matveev_thm22 σ α ℓ hℓ hℓ0 b A hA j₀ B hB1 hBw hΛ
      rw [← hD, ← hm, ← hΩ] at h22
      have hW := W0_le hB1 hD1 hsmall
      rw [← hLB] at hW
      have hW0 := W0_nonneg hB1 hD1 (D := D)
      have hC0 := C0_le m hm1 hD1
      rw [← hLD] at hC0
      have hC00 := C0_nonneg m hm1 hD1
      have h217 := two_Cn_le_C1 hm2 hχ
      have hCn0 := Cn_nonneg m (chi σ)
      have hM0 : (0 : ℝ) ≤ max 1 ((m : ℝ) / 6) := le_trans zero_le_one (le_max_left _ _)
      have hT0 : 0 ≤ D ^ 2 * Ω := by positivity
      have hcmp : Cn m (chi σ) * max 1 ((m : ℝ) / 6) * C0 m D * W0 B D * D ^ 2 * Ω ≤
          C1 m (chi σ) * D ^ 2 * LD * LB * Ω := by
        calc Cn m (chi σ) * max 1 ((m : ℝ) / 6) * C0 m D * W0 B D * D ^ 2 * Ω
            = (Cn m (chi σ) * max 1 ((m : ℝ) / 6)) * C0 m D * W0 B D * (D ^ 2 * Ω) := by ring
          _ ≤ (Cn m (chi σ) * max 1 ((m : ℝ) / 6)) * (C0 m 1 * LD) * (2 * LB) * (D ^ 2 * Ω) := by
              have hX0 : 0 ≤ Cn m (chi σ) * max 1 ((m : ℝ) / 6) := mul_nonneg hCn0 hM0
              have hside : 0 ≤ Cn m (chi σ) * max 1 ((m : ℝ) / 6) * (C0 m 1 * LD) :=
                mul_nonneg hX0 (mul_nonneg (by linarith [C0_one_ge m hm1]) (by linarith))
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hC0 hX0) hW hW0 hside) hT0
          _ = (2 * Cn m (chi σ) * max 1 ((m : ℝ) / 6) * C0 m 1) * (D ^ 2 * LD * LB * Ω) := by
              ring
          _ ≤ C1 m (chi σ) * (D ^ 2 * LD * LB * Ω) :=
              mul_le_mul_of_nonneg_right h217 (by positivity)
          _ = _ := by ring
      linarith

end Matveev
