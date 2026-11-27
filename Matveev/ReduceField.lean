import Matveev.Thm21Irreducible
import Matveev.Cited.HeightBaseChange
import Matveev.ConstBounds

/-!
# Reduction to `K = ℚ(α)` ([M] §12: "WLOG `K = ℚ(α₁, …, αₙ)`")

Blueprint M6c7b3. Let `E = ℚ(α) ⊆ K`, `D' = [E:ℚ] ≤ D`. Over `E`:
* the heights decrease: `logHeight₁^E(α_j) = (D'/D) logHeight₁^K(α_j)` (cited base change,
  `logHeight₁_ringHom`);
* `χ` can only decrease (a real embedding of `K` restricts to a real one of `E`), and
  `C(n, 1) ≤ C(n, 2)` (`Cn_one_le_two`);
* `C₀`, `W₀` and `D²` increase with `D`.
So the target constant over `E` is at most the one over `K`, the hypothesis (6.1) passes to `E`,
and `matveev_irreducible` follows from `matveev_irreducible_core` over `E`.
-/

open NumberField Height Real

namespace Matveev

lemma Cn_one_le_two (n : ℕ) (hn : 2 ≤ n) : Cn n 1 ≤ Cn n 2 := by
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he := exp_one_gt_d9
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  set P := 16 / (n.factorial : ℝ) * exp 1 ^ n * ((n : ℝ) + 2) * (4 * ((n : ℝ) + 1)) ^ (n + 1)
    with hP
  have hP0 : 0 ≤ P := by positivity
  have e1 : Cn n 1 = P * ((2 * n + 3) * (exp 1 * n / 2)) := by
    unfold Cn; rw [hP]; push_cast; ring
  have e2 : Cn n 2 = P * ((1 / 2) * (2 * n + 5) * (exp 1 * n / 2) ^ 2) := by
    unfold Cn; rw [hP]; push_cast; ring
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ hP0
  set y := exp 1 * n / 2 with hy
  have hy2 : 2 ≤ y := by rw [hy]; nlinarith
  have h3 : 0 ≤ (1 / 2) * (2 * (n : ℝ) + 5) * y - (2 * n + 3) := by nlinarith
  have h4 := mul_nonneg (show (0 : ℝ) ≤ y by linarith) h3
  nlinarith

lemma Cn_chi_mono {n χ χ' : ℕ} (hn : 2 ≤ n) (hχ : χ = 1 ∨ χ = 2) (hχ' : χ' = 1 ∨ χ' = 2)
    (h : χ' ≤ χ) : Cn n χ' ≤ Cn n χ := by
  rcases hχ with rfl | rfl <;> rcases hχ' with rfl | rfl
  · exact le_rfl
  · omega
  · exact Cn_one_le_two n hn
  · exact le_rfl

lemma chi_comp_le {K : Type*} [Field K] (σ : K →+* ℂ) {E : Type*} [Field E] (f : E →+* K) :
    chi (σ.comp f) ≤ chi σ := by
  unfold chi
  by_cases h2 : ∀ x, (σ x).im = 0
  · have h1 : ∀ x, ((σ.comp f) x).im = 0 := fun x ↦ h2 (f x)
    simp only [h1, h2, implies_true, ↓reduceIte, le_refl]
  · simp only [h2, ↓reduceIte]
    split_ifs <;> omega

lemma C0_mono_D {n : ℕ} (hn : 1 ≤ n) {D D' : ℝ} (hD : 1 ≤ D) (hDD : D ≤ D') :
    C0 n D ≤ C0 n D' := by
  unfold C0
  have hD0 : 0 < D := by linarith
  have hl : 0 < log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  apply log_le_log (by positivity)
  have hl' : log (exp 1 * D) ≤ log (exp 1 * D') :=
    log_le_log (by positivity) (by nlinarith [exp_pos 1])
  gcongr

lemma W0_mono_D {B D D' : ℝ} (hB : 0 < B) (hD : 1 ≤ D) (hDD : D ≤ D') : W0 B D ≤ W0 B D' := by
  unfold W0
  have hD0 : 0 < D := by linarith
  have hl : 0 < log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  apply log_le_log (by positivity)
  have hl' : log (exp 1 * D) ≤ log (exp 1 * D') :=
    log_le_log (by positivity) (by nlinarith [exp_pos 1])
  have : 0 < D' := by linarith
  gcongr

lemma C0_pos' {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD : 1 ≤ D) : 0 < C0 n D := by
  unfold C0
  have hD0 : 0 < D := by linarith
  have hl : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply log_pos
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (5.5 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have h2 : (1 : ℝ) ≤ D ^ 2 := one_le_pow₀ hD
  have h3 : (1 : ℝ) < exp (4.4 * n + 7) := one_lt_exp_iff.mpr (by positivity)
  calc (1 : ℝ) < exp (4.4 * n + 7) * 1 * 1 * 1 := by linarith
    _ ≤ _ := by gcongr

/-- **Theorem 2.1 in the irreducible case** (see the module docstring), from
`matveev_irreducible_core` over `ℚ(α)`. -/
theorem matveev_irreducible {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (b : ι → ℤ) (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j)
    (j₀ : ι) (hbj₀ : b j₀ ≠ 0) (B : ℝ) (hB1 : 1 ≤ B) (hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀)
    (hn : 2 ≤ Fintype.card ι)
    (hL : 0.99 * (Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) (Module.finrank ℚ K) *
        W0 B (Module.finrank ℚ K) * (Module.finrank ℚ K : ℝ) ^ 2 * ∏ j, A j) ≤
        Fintype.card ι * (B * A j₀))
    (hirr : ¬ Reducible b A) :
    -(Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) (Module.finrank ℚ K) *
        W0 B (Module.finrank ℚ K) * (Module.finrank ℚ K : ℝ) ^ 2 * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  set E := IntermediateField.adjoin ℚ (Set.range α) with hE
  set α' : ι → E := fun j ↦ ⟨α j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩ with hα'
  set f : E →+* K := algebraMap E K with hf
  set σ' : E →+* ℂ := σ.comp f with hσ'
  have hfα : ∀ j, f (α' j) = α j := fun j ↦ rfl
  have hℓ' : ∀ j, Complex.exp (ℓ j) = σ' (α' j) := fun j ↦ by rw [hℓ j]; rfl
  have hK' : IntermediateField.adjoin ℚ (Set.range α') = ⊤ := by
    apply IntermediateField.lift_injective E
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    congr 1
    ext y
    simp [hα']
  -- degrees
  set D := (Module.finrank ℚ K : ℝ) with hD
  set D' := (Module.finrank ℚ E : ℝ) with hD'
  have hD1 : (1 : ℝ) ≤ D' := by rw [hD']; exact_mod_cast Module.finrank_pos
  have hDD : D' ≤ D := by
    rw [hD', hD]
    have h0 := Module.finrank_mul_finrank ℚ E K
    have h1 : 1 ≤ Module.finrank E K := Module.finrank_pos
    have : Module.finrank ℚ E ≤ Module.finrank ℚ K := by
      calc Module.finrank ℚ E = Module.finrank ℚ E * 1 := (mul_one _).symm
        _ ≤ Module.finrank ℚ E * Module.finrank E K := Nat.mul_le_mul_left _ h1
        _ = Module.finrank ℚ K := h0
    exact_mod_cast this
  have hD0 : (0 : ℝ) < D := by linarith
  -- heights over `E`
  have hA' : ∀ j, logHeight₁ (α' j) ≤ A j ∧ ‖ℓ j‖ ≤ A j := by
    intro j
    refine ⟨?_, (hA j).2⟩
    have hbc := logHeight₁_ringHom f (α' j)
    rw [hfα] at hbc
    have h0 := zero_le_logHeight₁ (α j)
    have h0' := zero_le_logHeight₁ (α' j)
    have : D * logHeight₁ (α' j) ≤ D * logHeight₁ (α j) := by
      rw [← hD, ← hD'] at hbc
      rw [← hbc]; exact mul_le_mul_of_nonneg_right hDD h0
    exact (le_of_mul_le_mul_left this hD0).trans (hA j).1
  -- the constants over `E` are at most those over `K`
  have hA0 : ∀ j, 0 < A j := fun j ↦
    lt_of_lt_of_le (norm_pos_iff.mpr (hind.ne_zero j)) (hA j).2
  have hΩ : 0 ≤ ∏ j, A j := Finset.prod_nonneg fun j _ ↦ (hA0 j).le
  have hn1 : 1 ≤ Fintype.card ι := by omega
  have hT : Cn (Fintype.card ι) (chi σ') * C0 (Fintype.card ι) D' * W0 B D' * D' ^ 2 * ∏ j, A j ≤
      Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) D * W0 B D * D ^ 2 * ∏ j, A j := by
    have h1 := Cn_chi_mono hn (chi_eq_one_or_two σ) (chi_eq_one_or_two σ') (chi_comp_le σ f)
    have h2 := C0_mono_D hn1 hD1 hDD
    have h3 := W0_mono_D (B := B) (by linarith) hD1 hDD
    have h4 : D' ^ 2 ≤ D ^ 2 := by gcongr
    have hc0 := C0_pos' hn1 hD1
    have hw0 := (W0_ge_one hB1 hD1)
    have hcn : 0 ≤ Cn (Fintype.card ι) (chi σ') := Cn_nonneg _ _
    have hcK : 0 ≤ Cn (Fintype.card ι) (chi σ) := Cn_nonneg _ _
    have hc0K := C0_pos' hn1 (hD1.trans hDD)
    have hw0K := W0_ge_one hB1 (hD1.trans hDD)
    gcongr
  have hL' : 0.99 * (Cn (Fintype.card ι) (chi σ') * C0 (Fintype.card ι) D' * W0 B D' *
      D' ^ 2 * ∏ j, A j) ≤ Fintype.card ι * (B * A j₀) := by linarith
  have := matveev_irreducible_core σ' α' hK' ℓ hℓ' hind b A hA' j₀ hbj₀ B hB1 hBw hn hL' hirr
  linarith

end Matveev
