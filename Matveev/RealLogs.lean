import Matveev.Thm21Irreducible
import Matveev.ConstMono
import Matveev.Thm21Numerics

/-!
# Real logarithms when `χ = 1` ([M] §3)

Blueprint M6c7b5. [M] §3: "if `κ = 1`, WLOG `α_j > 0` with real logarithms (`|Λ| ≥ |Λ'|` for
`α'_j = |α_j|`)". Let `σ(K) ⊆ ℝ`. Then `Im ℓ_j = πk_j` with `k_j ∈ ℤ`, so `Im Λ = πΣ b_jk_j`.
* If `Im Λ ≠ 0`, then `|Λ| ≥ π` and the bound is trivial.
* If `Im Λ = 0`, then `Λ = Σ b_j Re ℓ_j` with `Re ℓ_j = ln|σα_j|` a real logarithm of
  `σ(±α_j)`. The heights do not change, `|Re ℓ_j| ≤ |ℓ_j|`, and `ℚ(±α) = ℚ(α)`. If the `Re ℓ_j` are
  `ℤ`-independent, `matveev_irreducible_core` applies (`matveev_irreducible_K`).
* 🔶 **A gap in [M]** (found in M6c2b, `m6c.md` §3 Risks): the `Re ℓ_j` can be dependent although
  the `ℓ_j` are not (`ln 2`, `ln(−2) = ln 2 + iπ`). Then the relations among them have rank `1`
  (they map injectively to `iπℤ`), and one log can be eliminated, which leaves `n − 1`
  independent real logarithms and needs Theorem 2.1 for `n − 1` (as in Lemma 7.1). This case is the
  planned `sorry` `matveev_real_dependent` (M6c7, to do).
-/

open NumberField Height Real

namespace Matveev

/-- 🔶 **The dependent real case** (planned `sorry`, M6c7; see the module docstring). -/
theorem matveev_real_dependent {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (hK : IntermediateField.adjoin ℚ (Set.range α) = ⊤)
    (ℓ : ι → ℂ) (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (b : ι → ℤ) (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j)
    (j₀ : ι) (hbj₀ : b j₀ ≠ 0) (B : ℝ) (hB1 : 1 ≤ B) (hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀)
    (hn : 2 ≤ Fintype.card ι)
    (hL : 0.99 * (Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) (Module.finrank ℚ K) *
        W0 B (Module.finrank ℚ K) * (Module.finrank ℚ K : ℝ) ^ 2 * ∏ j, A j) ≤
        Fintype.card ι * (B * A j₀))
    (hirr : ¬ Reducible b A) (hχ : chi σ = 1)
    (hIm : (∑ j, (b j : ℂ) * ℓ j).im = 0)
    (hdep : ¬ LinearIndependent ℤ (fun j ↦ ((ℓ j).re : ℂ))) :
    -(Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) (Module.finrank ℚ K) *
        W0 B (Module.finrank ℚ K) * (Module.finrank ℚ K : ℝ) ^ 2 * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  sorry

/-- The target constant is positive. -/
lemma target_pos {n χ : ℕ} (hn : 1 ≤ n) (hχ : χ = 1 ∨ χ = 2) {B D Ω : ℝ} (hB : 1 ≤ B)
    (hD : 1 ≤ D) (hΩ : 0 < Ω) : 0 < Cn n χ * C0 n D * W0 B D * D ^ 2 * Ω := by
  have h1 : 0 < Cn n χ := by
    have := Cn_ge_pow n χ hn hχ; have : (0 : ℝ) < 29.55 ^ (n - 1) := by positivity
    linarith
  have h2 := C0_pos' hn hD
  have h3 := W0_ge_one hB hD
  have h4 : 0 < D := by linarith
  positivity

/-- **Theorem 2.1 in the irreducible case for `K = ℚ(α)`**, without real logarithms. -/
theorem matveev_irreducible_K {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (hK : IntermediateField.adjoin ℚ (Set.range α) = ⊤)
    (ℓ : ι → ℂ) (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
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
  by_cases hχ : chi σ = 1
  swap
  · exact matveev_irreducible_core σ α (discBound_of_adjoin α hK) ℓ hℓ hind (fun h ↦ absurd h hχ) b A hA j₀ hbj₀ B hB1
      hBw hn hL hirr
  have hσr : ∀ x, (σ x).im = 0 := by
    unfold chi at hχ
    split_ifs at hχ with h <;> first | exact h | omega
  -- `Im ℓ_j = πk_j`
  have hk : ∀ j, ∃ k : ℤ, (k : ℝ) * π = (ℓ j).im := by
    intro j
    have h := hσr (α j)
    rw [← hℓ j, Complex.exp_im] at h
    have hs : Real.sin (ℓ j).im = 0 := by
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' (Real.exp_pos _).ne'
      · exact h'
    exact Real.sin_eq_zero_iff.mp hs
  choose k hk using hk
  set Λ := ∑ j, (b j : ℂ) * ℓ j with hΛ
  have hImΛ : Λ.im = π * ((∑ j, b j * k j : ℤ) : ℝ) := by
    rw [hΛ, Complex.im_sum]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, ← hk j]
    ring
  have hA0 : ∀ j, 0 < A j := fun j ↦
    lt_of_lt_of_le (norm_pos_iff.mpr (hind.ne_zero j)) (hA j).2
  have hD1 : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hT := target_pos (n := Fintype.card ι) (by omega) (chi_eq_one_or_two σ) hB1 hD1
    (Finset.prod_pos (s := Finset.univ) fun j _ ↦ hA0 j)
  by_cases hI : ∑ j, b j * k j = 0
  swap
  · -- `|Λ| ≥ |Im Λ| ≥ π > 1`
    have h1 : (1 : ℝ) ≤ |((∑ j, b j * k j : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hI
    have h2 : π ≤ ‖Λ‖ := by
      calc π = π * 1 := (mul_one π).symm
        _ ≤ π * |((∑ j, b j * k j : ℤ) : ℝ)| := mul_le_mul_of_nonneg_left h1 pi_pos.le
        _ = |Λ.im| := by rw [hImΛ, abs_mul, abs_of_pos pi_pos]
        _ ≤ ‖Λ‖ := Complex.abs_im_le_norm Λ
    have h3 : 0 < log ‖Λ‖ := log_pos (lt_of_lt_of_le (by linarith [pi_gt_three]) h2)
    linarith
  -- `Im Λ = 0`: real logarithms
  have hIm : Λ.im = 0 := by rw [hImΛ, hI]; simp
  by_cases hind' : LinearIndependent ℤ (fun j ↦ ((ℓ j).re : ℂ))
  swap
  · exact matveev_real_dependent σ α hK ℓ hℓ hind b A hA j₀ hbj₀ B hB1 hBw hn hL hirr hχ hIm hind'
  classical
  set ℓ' : ι → ℂ := fun j ↦ ((ℓ j).re : ℂ) with hℓ'def
  set α' : ι → K := fun j ↦ if 0 ≤ (σ (α j)).re then α j else -α j with hα'def
  have hσα : ∀ j, σ (α j) = ((σ (α j)).re : ℂ) := fun j ↦ by
    apply Complex.ext <;> simp [hσr]
  have hℓ' : ∀ j, Complex.exp (ℓ' j) = σ (α' j) := by
    intro j
    have hn1 : Real.exp (ℓ j).re = |(σ (α j)).re| := by
      rw [← Complex.norm_exp, hℓ j, hσα j, Complex.norm_real, Real.norm_eq_abs]
      simp
    rw [hℓ'def, hα'def]
    simp only
    rw [← Complex.ofReal_exp, hn1]
    split_ifs with h
    · rw [abs_of_nonneg h, hσα j]; simp
    · rw [abs_of_neg (not_le.mp h), map_neg, hσα j]; push_cast; simp
  have hA' : ∀ j, logHeight₁ (α' j) ≤ A j ∧ ‖ℓ' j‖ ≤ A j := by
    intro j
    refine ⟨?_, ?_⟩
    · rw [hα'def]; simp only
      split_ifs
      · exact (hA j).1
      · rw [logHeight₁_neg]; exact (hA j).1
    · rw [hℓ'def]; simp only
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hA j).2
  have hK' : IntermediateField.adjoin ℚ (Set.range α') = ⊤ := by
    rw [eq_top_iff, ← hK, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hm : α' j ∈ IntermediateField.adjoin ℚ (Set.range α') :=
      IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
    rw [hα'def] at hm
    simp only at hm
    split_ifs at hm
    · exact hm
    · have := neg_mem hm; rwa [neg_neg] at this
  have hΛ' : ∑ j, (b j : ℂ) * ℓ' j = Λ := by
    apply Complex.ext
    · rw [hΛ, Complex.re_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hℓ'def]; simp
    · rw [hIm, Complex.im_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hℓ'def]; simp
  have := matveev_irreducible_core σ α' (discBound_of_adjoin α' hK') ℓ' hℓ' hind' (fun _ j ↦ by rw [hℓ'def]; simp) b A hA'
    j₀ hbj₀ B hB1 hBw hn hL hirr
  rw [hΛ'] at this
  exact this

end Matveev
