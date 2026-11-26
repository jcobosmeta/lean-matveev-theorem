import Matveev.ContractNumerics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The contract from Matveev's Corollary 2.3

Blueprint M6a ([BMS], proof of Theorem 9.4). For `Λ = α₁^{b₁} ⋯ αₙ^{bₙ} − 1 ≠ 0`:

* if `|Λ| ≥ 1/3`, the contract is trivial (`big_complex`, `big_real`);
* otherwise `z = Σ b_j Log α_j` has `e^z = 1 + Λ`, so `Λ' = Log(1 + Λ) = z + b₀ πi` with
  `b₀ = −2k ∈ ℤ`, `|b₀| ≤ Σ|b_j| ≤ nB` (imaginary parts) and `|Λ'| ≤ (3/2)|Λ|`;
* Corollary 2.3 (`matveev_cor23`) is applied to the terms with nonzero logarithm, among
  `ln(−1) = πi` (`A₀ = π`) and the `Log α_j`; each dropped term costs `1/0.16 = 6.25`;
* `num_complex` / `num_real` compare the constants.
-/

open NumberField Height Real Finset

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

lemma pow_card_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ s, c ≤ f x) : c ^ s.card ≤ ∏ x ∈ s, f x := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ hc) h

/-- Dropping the terms with `ℓ_j = 0` does not change `Σ c_j ℓ_j`. -/
lemma sum_subtype_ne_zero {ι : Type*} [Fintype ι] (ℓ c : ι → ℂ)
    [DecidablePred fun j ↦ ℓ j ≠ 0] :
    ∑ j : {j // ℓ j ≠ 0}, c j * ℓ j = ∑ j, c j * ℓ j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j ↦ ℓ j ≠ 0) (fun j ↦ c j * ℓ j)]
  have : ∑ j : {j // ¬ ℓ j ≠ 0}, c j * ℓ j = 0 :=
    sum_eq_zero fun j _ ↦ by rw [not_not.mp j.2, mul_zero]
  rw [this, add_zero]

/-- `∏_{kept} A ≤ (∏ A) · 6.25^{#dropped}` when all `A ≥ 0.16`. -/
lemma prod_subtype_le {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] (A : ι → ℝ)
    (hA : ∀ j, 0.16 ≤ A j) :
    ∏ j : {j // p j}, A j ≤ (∏ j, A j) * 6.25 ^ Fintype.card {j // ¬ p j} := by
  have hA0 : ∀ j, 0 ≤ A j := fun j ↦ (by norm_num : (0 : ℝ) ≤ 0.16).trans (hA j)
  rw [← Fintype.prod_subtype_mul_prod_subtype p A]
  have h1 : (0.16 : ℝ) ^ Fintype.card {j // ¬ p j} ≤ ∏ j : {j // ¬ p j}, A j := by
    have := pow_card_le_prod_real (univ : Finset {j // ¬ p j}) (fun j ↦ A j) (by norm_num)
      (fun j _ ↦ hA j)
    simpa using this
  have h2 : (0.16 : ℝ) ^ Fintype.card {j // ¬ p j} * 6.25 ^ Fintype.card {j // ¬ p j} = 1 := by
    rw [← mul_pow]; norm_num
  have hQ : 0 ≤ ∏ j : {j // p j}, A j := prod_nonneg fun j _ ↦ hA0 j
  calc ∏ j : {j // p j}, A j
      = (∏ j : {j // p j}, A j) * (0.16 ^ Fintype.card {j // ¬ p j} *
          6.25 ^ Fintype.card {j // ¬ p j}) := by rw [h2, mul_one]
    _ ≤ (∏ j : {j // p j}, A j) * ((∏ j : {j // ¬ p j}, A j) *
          6.25 ^ Fintype.card {j // ¬ p j}) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) hQ
    _ = _ := by ring

lemma log_exp_one_mul {x : ℝ} (hx : 0 < x) : log (exp 1 * x) = 1 + log x := by
  rw [log_mul (exp_pos 1).ne' hx.ne', log_exp]

lemma C1_nonneg (m χ : ℕ) : 0 ≤ C1 m χ := by unfold C1; positivity

/-- `|log y| ≤ (3/2)|y − 1|` for `|y − 1| < 1/3`. -/
lemma abs_log_le_of_near_one {y : ℝ} (hy : |y - 1| < 1 / 3) : |log y| ≤ 3 / 2 * |y - 1| := by
  have hy0 : 2 / 3 < y := by have := neg_abs_le (y - 1); linarith
  have hpos : 0 < y := by linarith
  have h1 : log y ≤ y - 1 := log_le_sub_one_of_pos hpos
  have h2 : log y⁻¹ ≤ y⁻¹ - 1 := log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [log_inv] at h2
  have h3 : y⁻¹ - 1 ≤ 3 / 2 * |y - 1| := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    have := neg_abs_le (y - 1)
    have : 0 ≤ |y - 1| := abs_nonneg _
    nlinarith
  rw [abs_le]
  constructor
  · linarith
  · have := le_abs_self (y - 1); linarith

/-- The common final step: from Corollary 2.3's bound for `Λ'` with `|Λ'| ≤ (3/2) X`, and the
numerical comparison, the contract's bound for `X`. -/
lemma final_step {X Λ' C1v T Q Cn P : ℝ} {n d : ℕ} (hX : 0 < X) (hΛ' : 0 < Λ')
    (hΛX : Λ' ≤ 3 / 2 * X) (hcor : -(C1v * T * Q) < log Λ') (hC1 : 0 ≤ C1v) (hT : 1 ≤ T)
    (hQ : Q ≤ P * 6.25 ^ d) (hP : 0.16 ^ n ≤ P) (hnum : C1v * 6.25 ^ d + log 2 * 6.25 ^ n ≤ Cn) :
    -(Cn * T * P) < log X := by
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hP0 : 0 ≤ P := (by positivity : (0 : ℝ) ≤ 0.16 ^ n).trans hP
  have hlog : log Λ' ≤ log 2 + log X := by
    rw [← log_mul (by norm_num) hX.ne']
    exact log_le_log hΛ' (by linarith)
  have h6P : 1 ≤ 6.25 ^ n * P := by
    have : (6.25 : ℝ) ^ n * 0.16 ^ n = 1 := by rw [← mul_pow]; norm_num
    calc (1 : ℝ) = 6.25 ^ n * 0.16 ^ n := this.symm
      _ ≤ 6.25 ^ n * P := mul_le_mul_of_nonneg_left hP (by positivity)
  have hT0 : 0 ≤ T := by linarith
  have e1 : C1v * T * Q ≤ C1v * 6.25 ^ d * (T * P) := by
    calc C1v * T * Q ≤ C1v * T * (P * 6.25 ^ d) :=
          mul_le_mul_of_nonneg_left hQ (mul_nonneg hC1 hT0)
      _ = _ := by ring
  have e2 : log 2 ≤ log 2 * 6.25 ^ n * (T * P) := by
    have : 1 ≤ T * (6.25 ^ n * P) := one_le_mul_of_one_le_of_one_le hT h6P
    calc log 2 = log 2 * 1 := (mul_one _).symm
      _ ≤ log 2 * (T * (6.25 ^ n * P)) := mul_le_mul_of_nonneg_left this hl2.le
      _ = _ := by ring
  have e3 : (C1v * 6.25 ^ d + log 2 * 6.25 ^ n) * (T * P) ≤ Cn * (T * P) :=
    mul_le_mul_of_nonneg_right hnum (mul_nonneg hT0 hP0)
  have : Cn * T * P = Cn * (T * P) := by ring
  rw [this]
  nlinarith

set_option maxHeartbeats 1000000 in
-- one assembly of explicit facts
/-- **The contract, complex case, from Corollary 2.3** ([BMS], Theorem 9.4). -/
theorem matveev_of_cor23 (σ : K →+* ℂ)
    {n : ℕ} (hn : 0 < n) (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ)
    (A : Fin n → ℝ)
    (hA : ∀ i, logHeight₁ (α i) ≤ A i ∧ ‖Complex.log (σ (α i))‖ ≤ A i ∧ 0.16 ≤ A i)
    (B : ℝ) (hB : ∀ i, (|b i| : ℝ) ≤ B)
    (hΛ : ∏ i, α i ^ b i ≠ 1) :
    -(3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ) * (Module.finrank ℚ K : ℝ) ^ 2 *
        (1 + log (Module.finrank ℚ K : ℝ)) * (1 + log (n * B)) * ∏ i, A i)
      < log ‖σ (∏ i, α i ^ b i) - 1‖ := by
  classical
  set D : ℝ := (Module.finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast Module.finrank_pos
  set P := ∏ i, A i with hPdef
  have hP : (0.16 : ℝ) ^ n ≤ P := by
    have := pow_card_le_prod_real (univ : Finset (Fin n)) A (by norm_num) (fun i _ ↦ (hA i).2.2)
    simpa using this
  -- some exponent is nonzero, so `B ≥ 1`
  obtain ⟨i₀, hi₀⟩ : ∃ i, b i ≠ 0 := by
    by_contra h
    push Not at h
    exact hΛ (by simp [h])
  have hB1 : (1 : ℝ) ≤ B := (by exact_mod_cast Int.one_le_abs hi₀ : (1 : ℝ) ≤ |(b i₀ : ℝ)|).trans
    (hB i₀)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnB : (1 : ℝ) ≤ n * B := one_le_mul_of_one_le_of_one_le hn1 hB1
  have hLD : 1 ≤ 1 + log D := by have := log_nonneg hD1; linarith
  have hLB : 1 ≤ 1 + log (n * B) := by have := log_nonneg hnB; linarith
  have hT : 1 ≤ D ^ 2 * (1 + log D) * (1 + log (n * B)) := by
    have : 1 ≤ D ^ 2 := one_le_pow₀ hD1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hLD) hLB
  set u := σ (∏ i, α i ^ b i) with hu
  have hu1 : u ≠ 1 := fun h ↦ hΛ (σ.injective (by rw [← hu, h, map_one]))
  set X := ‖u - 1‖ with hX
  have hX0 : 0 < X := norm_pos_iff.mpr (sub_ne_zero.mpr hu1)
  have hgoal : 3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ) * D ^ 2 * (1 + log D) *
      (1 + log (n * B)) * P =
      3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ) * (D ^ 2 * (1 + log D) * (1 + log (n * B))) *
        P := by ring
  rw [hgoal]
  by_cases hbig : 1 / 3 ≤ X
  · -- trivial case
    have hl3 : -2 < log (1 / 3 : ℝ) := by
      rw [one_div, log_inv, neg_lt_neg_iff, log_lt_iff_lt_exp (by norm_num)]
      have := add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0); linarith
    have h1 : log (1 / 3 : ℝ) ≤ log X := log_le_log (by norm_num) hbig
    have h2 := big_complex n
    have hC0 : 0 ≤ 3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ) := by positivity
    have h3 : 3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ) * 0.16 ^ n ≤
        3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ) *
          (D ^ 2 * (1 + log D) * (1 + log (n * B))) * P := by
      calc 3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ) * 0.16 ^ n
          ≤ 3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ) * P := mul_le_mul_of_nonneg_left hP hC0
        _ ≤ 3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ) * (D ^ 2 * (1 + log D) *
              (1 + log (n * B))) * P := by
            have hP0 : 0 ≤ P := (by positivity : (0 : ℝ) ≤ 0.16 ^ n).trans hP
            have := mul_le_mul_of_nonneg_left hT (mul_nonneg hC0 hP0)
            nlinarith
    linarith
  push Not at hbig
  -- the logarithmic form `z = Σ b_j Log σ(α_j)`
  set ℓ : Fin n → ℂ := fun i ↦ Complex.log (σ (α i)) with hℓdef
  set z : ℂ := ∑ i, (b i : ℂ) * ℓ i with hz
  have hσα : ∀ i, σ (α i) ≠ 0 := fun i ↦ (map_ne_zero σ).mpr (hα i)
  have hez : Complex.exp z = u := by
    rw [hz, Complex.exp_sum, hu, map_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [Complex.exp_int_mul, Complex.exp_log (hσα i), map_zpow₀]
  have hu0 : u ≠ 0 := by rw [← hez]; exact Complex.exp_ne_zero _
  -- `Log u` is small
  have hlogu : ‖Complex.log u‖ ≤ 3 / 2 * X := by
    have := Complex.norm_log_one_add_half_le_self (z := u - 1) (by rw [← hX]; linarith)
    rwa [add_sub_cancel] at this
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hez.trans (Complex.exp_log hu0).symm)
  -- the bound `|2k| ≤ Σ |b_j| ≤ n B`
  set S : ℤ := ∑ i, |b i| with hS
  have hzim : |z.im| ≤ S * π := by
    rw [hz, Complex.im_sum]
    calc |∑ i, ((b i : ℂ) * ℓ i).im| ≤ ∑ i, |((b i : ℂ) * ℓ i).im| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (|(b i : ℝ)| * π) := by
          refine sum_le_sum fun i _ ↦ ?_
          rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_le]
          exact ⟨(Complex.neg_pi_lt_log_im _).le, Complex.log_im_le_pi _⟩
      _ = S * π := by rw [hS, ← sum_mul]; push_cast; rfl
  have hk2 : 2 * |k| ≤ S := by
    have him : z.im = (Complex.log u).im + 2 * π * k := by
      rw [hk]; simp; ring
    have hlu : |(Complex.log u).im| ≤ 1 / 2 := by
      have := Complex.abs_im_le_norm (Complex.log u); linarith
    have hpi := pi_gt_three
    have hlt : 2 * |(k : ℝ)| < S + 1 := by
      have h1 : |2 * π * (k : ℝ)| ≤ S * π + 1 / 2 := by
        have : 2 * π * (k : ℝ) = z.im - (Complex.log u).im := by linarith
        rw [this]
        calc |z.im - (Complex.log u).im| ≤ |z.im| + |(Complex.log u).im| := abs_sub _ _
          _ ≤ _ := add_le_add hzim hlu
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h1
      nlinarith [abs_nonneg (k : ℝ)]
    have : ((2 * |k| : ℤ) : ℝ) < ((S + 1 : ℤ) : ℝ) := by push_cast; exact hlt
    have := Int.cast_lt.mp this
    omega
  have hSB : (S : ℝ) ≤ n * B := by
    rw [hS]; push_cast
    calc ∑ i, |(b i : ℝ)| ≤ ∑ _i : Fin n, B := sum_le_sum fun i _ ↦ hB i
      _ = n * B := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the extended family on `Option (Fin n)`: `ln(−1) = πi` with coefficient `b₀ = −2k`
  set ℓ' : Option (Fin n) → ℂ := fun j ↦ j.elim ((π : ℂ) * Complex.I) ℓ with hℓ'
  set α' : Option (Fin n) → K := fun j ↦ j.elim (-1) α with hα'
  set b' : Option (Fin n) → ℤ := fun j ↦ j.elim (-2 * k) b with hb'
  set A' : Option (Fin n) → ℝ := fun j ↦ j.elim π A with hA'
  have hsum : ∑ j, (b' j : ℂ) * ℓ' j = Complex.log u := by
    rw [Fintype.sum_option]
    simp only [hb', hℓ', Option.elim]
    rw [← hz]
    have : z = Complex.log u + k * (2 * π * Complex.I) := hk
    rw [this]; push_cast; ring
  have hlogu0 : Complex.log u ≠ 0 := by
    intro h
    apply hu1
    rw [← Complex.exp_log hu0, h, Complex.exp_zero]
  -- the terms with nonzero logarithm
  set κ := {j // ℓ' j ≠ 0}
  have hsumκ : ∑ j : κ, (b' j : ℂ) * ℓ' j = Complex.log u := by
    rw [sum_subtype_ne_zero ℓ' (fun j ↦ (b' j : ℂ)), hsum]
  have hexp : ∀ j : κ, Complex.exp (ℓ' j) = σ (α' j) := by
    rintro ⟨j, -⟩
    cases j with
    | none =>
      simp only [hℓ', hα', Option.elim, map_neg, map_one]
      exact Complex.exp_pi_mul_I
    | some i => exact Complex.exp_log (hσα i)
  have hAκ : ∀ j : κ, logHeight₁ (α' j) ≤ A' j ∧ ‖ℓ' j‖ ≤ A' j ∧ 0.16 ≤ A' j := by
    rintro ⟨j, -⟩
    cases j with
    | none =>
      simp only [hℓ', hα', hA', Option.elim]
      refine ⟨?_, ?_, ?_⟩
      · rw [logHeight₁_neg, logHeight₁_one]; exact pi_pos.le
      · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos pi_pos]
      · have := pi_gt_three; linarith
    | some i => exact hA i
  have hBκ : ∀ j : κ, (|b' j| : ℝ) ≤ n * B := by
    rintro ⟨j, -⟩
    cases j with
    | none =>
      simp only [hb', Option.elim]
      have : (|(-2 * k : ℤ)| : ℝ) ≤ S := by
        have : |(-2 * k : ℤ)| ≤ S := by rw [abs_mul]; simpa using hk2
        exact_mod_cast this
      linarith
    | some i =>
      have hB0 : 0 ≤ B := by linarith
      exact (hB i).trans (le_mul_of_one_le_left hB0 hn1)
  have hcor := matveev_cor23 σ (ι := κ) (fun j ↦ α' j) (fun j ↦ ℓ' j) hexp (fun j ↦ j.2)
    (fun j ↦ b' j) (fun j ↦ A' j) hAκ (n * B) hBκ (by rw [hsumκ]; exact hlogu0)
  rw [hsumκ, log_exp_one_mul (by linarith), log_exp_one_mul (by linarith)] at hcor
  -- cardinalities
  have hcardι : Fintype.card (Option (Fin n)) = n + 1 := by simp
  have hcompl := Fintype.card_subtype_compl (fun j : Option (Fin n) ↦ ℓ' j ≠ 0)
  have hle := Fintype.card_subtype_le (fun j : Option (Fin n) ↦ ℓ' j ≠ 0)
  have hκ : Fintype.card κ = Fintype.card {j : Option (Fin n) // ℓ' j ≠ 0} :=
    Fintype.card_congr (Equiv.refl _)
  rw [hcardι] at hcompl hle
  have hm1 : 1 ≤ Fintype.card κ := by
    by_contra h
    have h0 : Fintype.card κ = 0 := by omega
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp h0
    apply hlogu0
    rw [← hsumκ, Fintype.sum_empty]
  have hQ := prod_subtype_le (fun j : Option (Fin n) ↦ ℓ' j ≠ 0) A' (fun j ↦ by
    cases j with
    | none => simp only [hA', Option.elim]; have := pi_gt_three; linarith
    | some i => exact (hA i).2.2)
  rw [Fintype.prod_option] at hQ
  simp only [hA', Option.elim] at hQ
  have hnum := num_complex (n := n) (m := Fintype.card κ)
    (d := Fintype.card {j : Option (Fin n) // ¬ ℓ' j ≠ 0}) hn (by omega) hm1
    (chi_eq_one_or_two σ)
  have hP0 : 0 ≤ P := (by positivity : (0 : ℝ) ≤ 0.16 ^ n).trans hP
  refine final_step hX0 (norm_pos_iff.mpr hlogu0) hlogu
    (C1v := C1 (Fintype.card κ) (chi σ) * π) (Q := (∏ j : κ, A' j) / π)
    (d := Fintype.card {j : Option (Fin n) // ¬ ℓ' j ≠ 0}) ?_
    (mul_nonneg (C1_nonneg _ _) pi_pos.le) hT ?_ hP ?_
  · have e : C1 (Fintype.card κ) (chi σ) * π * (D ^ 2 * (1 + log D) * (1 + log (n * B))) *
        ((∏ j : κ, A' j) / π) = C1 (Fintype.card κ) (chi σ) * D ^ 2 * (1 + log D) *
          (1 + log (n * B)) * ∏ j : κ, A' j := by
      field_simp
    rw [e]; exact hcor
  · rw [div_le_iff₀ pi_pos]
    calc ∏ j : κ, A' j ≤ π * P * 6.25 ^ Fintype.card {j : Option (Fin n) // ¬ ℓ' j ≠ 0} := hQ
      _ = _ := by ring
  · exact hnum

set_option maxHeartbeats 1000000 in
-- one assembly of explicit facts
/-- **The contract, real case, from Corollary 2.3** ([BMS], Theorem 9.4, `b₀ = 0`). -/
theorem matveev_real_of_cor23 (σ : K →+* ℝ)
    {n : ℕ} (hn : 0 < n) (α : Fin n → K) (hα : ∀ i, 0 < σ (α i)) (b : Fin n → ℤ)
    (A : Fin n → ℝ)
    (hA : ∀ i, logHeight₁ (α i) ≤ A i ∧ |log (σ (α i))| ≤ A i ∧ 0.16 ≤ A i)
    (B : ℝ) (hB : ∀ i, (|b i| : ℝ) ≤ B)
    (hΛ : ∏ i, α i ^ b i ≠ 1) :
    -(1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * (Module.finrank ℚ K : ℝ) ^ 2 *
        (1 + log (Module.finrank ℚ K : ℝ)) * (1 + log B) * ∏ i, A i)
      < log |σ (∏ i, α i ^ b i) - 1| := by
  classical
  set D : ℝ := (Module.finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast Module.finrank_pos
  set P := ∏ i, A i with hPdef
  have hP : (0.16 : ℝ) ^ n ≤ P := by
    have := pow_card_le_prod_real (univ : Finset (Fin n)) A (by norm_num) (fun i _ ↦ (hA i).2.2)
    simpa using this
  obtain ⟨i₀, hi₀⟩ : ∃ i, b i ≠ 0 := by
    by_contra h
    push Not at h
    exact hΛ (by simp [h])
  have hB1 : (1 : ℝ) ≤ B := (by exact_mod_cast Int.one_le_abs hi₀ : (1 : ℝ) ≤ |(b i₀ : ℝ)|).trans
    (hB i₀)
  have hLD : 1 ≤ 1 + log D := by have := log_nonneg hD1; linarith
  have hLB : 1 ≤ 1 + log B := by have := log_nonneg hB1; linarith
  have hT : 1 ≤ D ^ 2 * (1 + log D) * (1 + log B) := by
    have : 1 ≤ D ^ 2 := one_le_pow₀ hD1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hLD) hLB
  set y := σ (∏ i, α i ^ b i) with hy
  have hy1 : y ≠ 1 := fun h ↦ hΛ (σ.injective (by rw [← hy, h, map_one]))
  set X := |y - 1| with hX
  have hX0 : 0 < X := abs_pos.mpr (sub_ne_zero.mpr hy1)
  have hgoal : 1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * D ^ 2 * (1 + log D) *
      (1 + log B) * P =
      1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * (D ^ 2 * (1 + log D) * (1 + log B)) * P := by
    ring
  rw [hgoal]
  by_cases hbig : 1 / 3 ≤ X
  · have hl3 : -2 < log (1 / 3 : ℝ) := by
      rw [one_div, log_inv, neg_lt_neg_iff, log_lt_iff_lt_exp (by norm_num)]
      have := add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0); linarith
    have h1 : log (1 / 3 : ℝ) ≤ log X := log_le_log (by norm_num) hbig
    have h2 := big_real (Nat.one_le_iff_ne_zero.mpr hn.ne')
    have hC0 : 0 ≤ 1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) := by positivity
    have hP0 : 0 ≤ P := (by positivity : (0 : ℝ) ≤ 0.16 ^ n).trans hP
    have h3 : 1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * 0.16 ^ n ≤
        1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * (D ^ 2 * (1 + log D) * (1 + log B)) * P := by
      calc 1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * 0.16 ^ n
          ≤ 1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * P := mul_le_mul_of_nonneg_left hP hC0
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hT (mul_nonneg hC0 hP0)
            nlinarith
    linarith
  push Not at hbig
  -- the real logarithmic form
  set z : ℝ := ∑ i, (b i : ℝ) * log (σ (α i)) with hz
  have hez : exp z = y := by
    rw [hz, exp_sum, hy, map_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [map_zpow₀, ← Real.rpow_intCast, Real.rpow_def_of_pos (hα i), mul_comm]
  have hzX : |z| ≤ 3 / 2 * X := by
    have := abs_log_le_of_near_one (y := y) (by rw [← hX]; exact hbig)
    rw [← hez, log_exp, hez] at this
    exact this
  have hz0 : z ≠ 0 := by
    intro h; apply hy1; rw [← hez, h, exp_zero]
  -- the complex data
  set σc : K →+* ℂ := Complex.ofRealHom.comp σ with hσc
  have hchi : chi σc = 1 := chi_eq_one fun x ↦ Complex.ofReal_im _
  set ℓ : Fin n → ℂ := fun i ↦ ((log (σ (α i)) : ℝ) : ℂ) with hℓdef
  set κ := {j // ℓ j ≠ 0}
  have hsumκ : ∑ j : κ, (b j : ℂ) * ℓ j = (z : ℂ) := by
    rw [sum_subtype_ne_zero ℓ (fun j ↦ (b j : ℂ)), hz]; push_cast; rfl
  have hexp : ∀ j : κ, Complex.exp (ℓ j) = σc (α j) := by
    intro j
    simp only [hℓdef, hσc, RingHom.coe_comp, Function.comp_apply, Complex.ofRealHom_eq_coe]
    rw [← Complex.ofReal_exp, exp_log (hα j)]
  have hAκ : ∀ j : κ, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j ∧ 0.16 ≤ A j := by
    intro j
    refine ⟨(hA j).1, ?_, (hA j).2.2⟩
    simp only [hℓdef, Complex.norm_real, Real.norm_eq_abs]
    exact (hA j).2.1
  have hcor := matveev_cor23 σc (ι := κ) (fun j ↦ α j) (fun j ↦ ℓ j) hexp (fun j ↦ j.2)
    (fun j ↦ b j) (fun j ↦ A j) hAκ B (fun j ↦ hB j)
    (by rw [hsumκ]; exact_mod_cast hz0)
  rw [hsumκ, hchi, log_exp_one_mul (by linarith), log_exp_one_mul (by linarith),
    Complex.norm_real, Real.norm_eq_abs] at hcor
  have hcompl := Fintype.card_subtype_compl (fun j : Fin n ↦ ℓ j ≠ 0)
  have hle := Fintype.card_subtype_le (fun j : Fin n ↦ ℓ j ≠ 0)
  have hκ : Fintype.card κ = Fintype.card {j : Fin n // ℓ j ≠ 0} :=
    Fintype.card_congr (Equiv.refl _)
  have hm1 : 1 ≤ Fintype.card κ := by
    by_contra h
    have h0 : Fintype.card κ = 0 := by omega
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp h0
    apply hz0
    have := hsumκ
    rw [Fintype.sum_empty] at this
    exact_mod_cast this.symm
  have hQ := prod_subtype_le (fun j : Fin n ↦ ℓ j ≠ 0) A (fun j ↦ (hA j).2.2)
  rw [Fintype.card_fin] at hcompl
  have hnum := num_real (n := n) (m := Fintype.card κ)
    (d := Fintype.card {j : Fin n // ¬ ℓ j ≠ 0}) (Nat.one_le_iff_ne_zero.mpr hn.ne')
    (by rw [Fintype.card_fin] at hle; omega) hm1
  have hcor' : -(C1 (Fintype.card κ) 1 * (D ^ 2 * (1 + log D) * (1 + log B)) *
      ∏ j : κ, A j) < log |z| := by
    have e : C1 (Fintype.card κ) 1 * (D ^ 2 * (1 + log D) * (1 + log B)) * ∏ j : κ, A j =
        C1 (Fintype.card κ) 1 * D ^ 2 * (1 + log D) * (1 + log B) * ∏ j : κ, A j := by ring
    rw [e]; exact hcor
  exact final_step hX0 (abs_pos.mpr hz0) hzX hcor' (C1_nonneg _ _) hT hQ hP hnum

end Matveev
