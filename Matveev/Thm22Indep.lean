import Matveev.Cited.MatveevThm21
import Matveev.Cor23Numerics

/-!
# Theorem 2.2 for independent logarithms, from Theorem 2.1 ([M], §21, case `r = n`)

Blueprint M6b2b. All `A_j ≥ max{D h(α_j), |ln α_j|, 0.16}` and `ln α_j` linearly independent:

* `b_{j₀} ≠ 0`: Theorem 2.1 (`matveev_thm21`) directly (`max{1, n/6} ≥ 1`);
* `b_{j₀} = 0`: Theorem 2.1 for the other `n − 1` terms, at an index `j₁` with `b_{j₁} ≠ 0` and
  with `B' = max{1, B A_{j₀}/A_{j₁}} ≤ 6.25 B A_{j₀}`; then
  `W₀(B') ≤ W₀(B) + ln(6.25 A_{j₀}) ≤ 6.25 A_{j₀} W₀(B)` (`W₀ ≥ 1`), `C₀(n−1) ≤ C₀(n)` and
  `6.25 C(n−1) ≤ 4e C(n−1) ≤ C(n)` (`four_e_Cn_le`). This replaces [M]'s use of (5.3) by
  `1/A_j ≤ 6.25`.
-/

open NumberField Height Real Finset

namespace Matveev

/-- `4e C(k, χ) ≤ C(k + 1, χ)`. -/
lemma four_e_Cn_le (k χ : ℕ) (hχ : 0 < χ) : 4 * exp 1 * Cn k χ ≤ Cn (k + 1) χ := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hfac0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hχ0 : (0 : ℝ) < χ := by exact_mod_cast hχ
  have he : 0 < exp 1 := exp_pos 1
  set P : ℝ := 16 / ((k.factorial : ℝ) * χ) * exp 1 ^ k with hP
  have hP0 : 0 ≤ P := by positivity
  have e1 : Cn (k + 1) χ = P * (4 * exp 1 * ((k + 2) / (k + 1)) * (2 * k + 3 + 2 * χ) *
      (k + 3) * (4 * ((k : ℝ) + 2)) ^ (k + 1) * (exp 1 * (k + 1) / 2) ^ χ) := by
    rw [Cn, hP, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have e2 : 4 * exp 1 * Cn k χ = P * (4 * exp 1 * 1 * (2 * k + 1 + 2 * χ) * (k + 2) *
      (4 * ((k : ℝ) + 1)) ^ (k + 1) * (exp 1 * k / 2) ^ χ) := by
    rw [Cn, hP]; ring
  rw [e1, e2]
  have h1 : (1 : ℝ) ≤ (k + 2) / (k + 1) := by rw [le_div_iff₀ hk1]; linarith
  gcongr <;> linarith

lemma C0_le_succ (k : ℕ) (hk : 1 ≤ k) {D : ℝ} (hD : 1 ≤ D) : C0 k D ≤ C0 (k + 1) D := by
  rw [C0_eq k hk hD, C0_eq (k + 1) (by omega) hD]
  have : log (k : ℝ) ≤ log ((k + 1 : ℕ) : ℝ) :=
    log_le_log (by exact_mod_cast hk) (by exact_mod_cast Nat.le_succ k)
  push_cast at this ⊢
  linarith

lemma W0_inner_pos {B D : ℝ} (hB : 0 < B) (hD : 1 ≤ D) :
    0 < 1.5 * exp 1 * B * D * log (exp 1 * D) := by
  have hL : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' (by linarith), log_exp]; have := log_nonneg hD; linarith
  have := exp_pos 1
  have : 0 < D := by linarith
  positivity

lemma W0_mul_left {c B D : ℝ} (hc : 0 < c) (hB : 0 < B) (hD : 1 ≤ D) :
    W0 (c * B) D = log c + W0 B D := by
  rw [W0, W0, ← log_mul hc.ne' (W0_inner_pos hB hD).ne']
  ring_nf

lemma W0_mono {B B' D : ℝ} (hB : 0 < B) (hBB : B ≤ B') (hD : 1 ≤ D) : W0 B D ≤ W0 B' D := by
  rw [W0, W0]
  refine log_le_log (W0_inner_pos hB hD) ?_
  have hL : 0 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' (by linarith), log_exp]; have := log_nonneg hD; linarith
  have := exp_pos 1
  have : 0 ≤ D := by linarith
  gcongr

lemma W0_ge_one {B D : ℝ} (hB : 1 ≤ B) (hD : 1 ≤ D) : 1 ≤ W0 B D := by
  rw [W0]
  calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
    _ ≤ _ := log_le_log (exp_pos 1) ?_
  have hL : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' (by linarith), log_exp]; have := log_nonneg hD; linarith
  have he := exp_pos 1
  have h1 : exp 1 ≤ 1.5 * exp 1 := by linarith
  have h2 : 1.5 * exp 1 ≤ 1.5 * exp 1 * B := le_mul_of_one_le_right (by positivity) hB
  have h3 : 1.5 * exp 1 * B ≤ 1.5 * exp 1 * B * D :=
    le_mul_of_one_le_right (by positivity) hD
  have h4 : 1.5 * exp 1 * B * D ≤ 1.5 * exp 1 * B * D * log (exp 1 * D) :=
    le_mul_of_one_le_right (by positivity) hL
  linarith

set_option maxHeartbeats 1000000 in
-- one assembly of explicit facts
/-- **Theorem 2.2 for independent logarithms** (all `A_j ≥ 0.16`), from Theorem 2.1. -/
theorem matveev_thm22_of_indep {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (b : ι → ℤ) (A : ι → ℝ)
    (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j ∧ 0.16 ≤ A j)
    (j₀ : ι) (B : ℝ) (hB1 : 1 ≤ B) (hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀)
    (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) :
    -(Cn (Fintype.card ι) (chi σ) * max 1 ((Fintype.card ι : ℝ) / 6) *
        C0 (Fintype.card ι) (Module.finrank ℚ K) * W0 B (Module.finrank ℚ K) *
        (Module.finrank ℚ K : ℝ) ^ 2 * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  set D : ℝ := (Module.finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast Module.finrank_pos
  set m := Fintype.card ι with hm
  have hm1 : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨j₀⟩
  have hA16 : ∀ j, 0.16 ≤ A j := fun j ↦ (hA j).2.2
  have hA0 : ∀ j, 0 < A j := fun j ↦ (by norm_num : (0 : ℝ) < 0.16).trans_le (hA16 j)
  have hχ := chi_eq_one_or_two σ
  have hχ0 : 0 < chi σ := by rcases hχ with h | h <;> rw [h] <;> norm_num
  have hCn0 := Cn_nonneg m (chi σ)
  have hM1 : (1 : ℝ) ≤ max 1 ((m : ℝ) / 6) := le_max_left _ _
  have hC00 := C0_nonneg m hm1 hD1
  have hW1 := W0_ge_one hB1 hD1
  have hΩ0 : 0 ≤ ∏ j, A j := prod_nonneg fun j _ ↦ (hA0 j).le
  have hT0 : 0 ≤ D ^ 2 * ∏ j, A j := by positivity
  -- inserting the factor `max{1, n/6} ≥ 1`
  have hmax : Cn m (chi σ) * C0 m D * W0 B D * D ^ 2 * ∏ j, A j ≤
      Cn m (chi σ) * max 1 ((m : ℝ) / 6) * C0 m D * W0 B D * D ^ 2 * ∏ j, A j := by
    have h0 : 0 ≤ Cn m (chi σ) * C0 m D * W0 B D * (D ^ 2 * ∏ j, A j) := by positivity
    calc Cn m (chi σ) * C0 m D * W0 B D * D ^ 2 * ∏ j, A j
        = 1 * (Cn m (chi σ) * C0 m D * W0 B D * (D ^ 2 * ∏ j, A j)) := by ring
      _ ≤ max 1 ((m : ℝ) / 6) * (Cn m (chi σ) * C0 m D * W0 B D * (D ^ 2 * ∏ j, A j)) :=
          mul_le_mul_of_nonneg_right hM1 h0
      _ = _ := by ring
  rcases ne_or_eq (b j₀) 0 with hb | hb
  · -- `b_{j₀} ≠ 0`: Theorem 2.1
    have h21 := matveev_thm21 σ α ℓ hℓ hind b A (fun j ↦ ⟨(hA j).1, (hA j).2.1⟩) j₀ hb B hB1 hBw
    rw [← hD, ← hm] at h21
    linarith
  · -- `b_{j₀} = 0`: drop the term `j₀`
    obtain ⟨j₁, hj₁⟩ : ∃ j, b j ≠ 0 := by
      by_contra h
      push Not at h
      exact hΛ (by simp [h])
    have hj₁₀ : j₁ ≠ j₀ := fun h ↦ hj₁ (h ▸ hb)
    set ι' := {j // j ≠ j₀}
    have hind' : LinearIndependent ℤ (fun j : ι' ↦ ℓ j) := hind.comp _ Subtype.val_injective
    set B' := max 1 (B * A j₀ / A j₁) with hB'
    have hBw' : ∀ j : ι', (|b j| : ℝ) * A j ≤ B' * A (⟨j₁, hj₁₀⟩ : ι') := by
      intro j
      calc (|b j| : ℝ) * A j ≤ B * A j₀ := hBw j
        _ = B * A j₀ / A j₁ * A j₁ := by field_simp [(hA0 j₁).ne']
        _ ≤ B' * A j₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hA0 j₁).le
    have h21 := matveev_thm21 σ (ι := ι') (fun j ↦ α j) (fun j ↦ ℓ j) (fun j ↦ hℓ j) hind'
      (fun j ↦ b j) (fun j ↦ A j) (fun j ↦ ⟨(hA j).1, (hA j).2.1⟩) ⟨j₁, hj₁₀⟩ hj₁ B'
      (le_max_left _ _) hBw'
    rw [← hD] at h21
    -- the sums and products over `ι'`
    have hsum : ∑ j : ι', (b j : ℂ) * ℓ j = ∑ j, (b j : ℂ) * ℓ j := by
      rw [Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ (b j : ℂ) * ℓ j) j₀, hb]
      simp only [Int.cast_zero, zero_mul, zero_add]
      exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl
    have hprod : ∏ j, A j = A j₀ * ∏ j : ι', A j := Fintype.prod_eq_mul_prod_subtype_ne A j₀
    have hcard : Fintype.card ι' + 1 = m := by
      have h1 := Fintype.card_subtype_compl (fun j : ι ↦ j = j₀)
      have h2 := Fintype.card_subtype_eq j₀
      have h3 : Fintype.card ι' = Fintype.card {j // ¬ j = j₀} := Fintype.card_congr (Equiv.refl _)
      omega
    rw [hsum] at h21
    set k := Fintype.card ι' with hk
    have hk1 : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨⟨j₁, hj₁₀⟩⟩
    set Ω' := ∏ j : ι', A j with hΩ'
    have hΩ'0 : 0 ≤ Ω' := prod_nonneg fun j _ ↦ (hA0 j).le
    -- `W₀(B') ≤ 6.25 A_{j₀} W₀(B)`
    have hB0 : 0 < B := by linarith
    have hcB : 1 ≤ 6.25 * A j₀ := by have := hA16 j₀; linarith
    have hB'le : B' ≤ 6.25 * A j₀ * B := by
      refine max_le ?_ ?_
      · nlinarith
      · rw [div_le_iff₀ (hA0 j₁)]
        have := hA16 j₁
        have : 0 ≤ B * A j₀ := mul_nonneg hB0.le (hA0 j₀).le
        nlinarith
    have hW' : W0 B' D ≤ 6.25 * A j₀ * W0 B D := by
      have h1 := W0_mono (by positivity : (0 : ℝ) < 1) (le_max_left 1 (B * A j₀ / A j₁)) hD1
      rw [← hB'] at h1
      have h2 : W0 B' D ≤ W0 (6.25 * A j₀ * B) D :=
        W0_mono (lt_of_lt_of_le one_pos (le_max_left _ _)) hB'le hD1
      rw [W0_mul_left (by positivity) hB0 hD1] at h2
      have h3 : log (6.25 * A j₀) ≤ 6.25 * A j₀ - 1 :=
        log_le_sub_one_of_pos (by positivity)
      nlinarith
    -- the constants
    have hCk := four_e_Cn_le k (chi σ) hχ0
    rw [show k + 1 = m from hcard] at hCk
    have he := exp_one_gt_d9
    have hCk0 := Cn_nonneg k (chi σ)
    have hC6 : 6.25 * Cn k (chi σ) ≤ Cn m (chi σ) := by nlinarith
    have hC0k := C0_le_succ k hk1 hD1
    rw [show k + 1 = m from hcard] at hC0k
    have hC0k0 := C0_nonneg k hk1 hD1
    have hW'0 := W0_nonneg (le_max_left 1 (B * A j₀ / A j₁)) hD1
    rw [← hB'] at hW'0
    have hcmp : Cn k (chi σ) * C0 k D * W0 B' D * D ^ 2 * Ω' ≤
        Cn m (chi σ) * C0 m D * W0 B D * D ^ 2 * ∏ j, A j := by
      rw [hprod]
      have hD2 : 0 ≤ D ^ 2 * Ω' := by positivity
      calc Cn k (chi σ) * C0 k D * W0 B' D * D ^ 2 * Ω'
          = Cn k (chi σ) * C0 k D * W0 B' D * (D ^ 2 * Ω') := by ring
        _ ≤ Cn k (chi σ) * C0 m D * (6.25 * A j₀ * W0 B D) * (D ^ 2 * Ω') := by
            have hx : 0 ≤ Cn k (chi σ) * C0 m D := mul_nonneg hCk0 hC00
            exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hC0k hCk0)
              hW' hW'0 hx) hD2
        _ = (6.25 * Cn k (chi σ)) * C0 m D * W0 B D * D ^ 2 * (A j₀ * Ω') := by ring
        _ ≤ Cn m (chi σ) * C0 m D * W0 B D * D ^ 2 * (A j₀ * Ω') := by
            have : 0 ≤ C0 m D * W0 B D * D ^ 2 * (A j₀ * Ω') := by
              have := (hA0 j₀).le; positivity
            nlinarith
    linarith

end Matveev
