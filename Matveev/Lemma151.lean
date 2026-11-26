import Matveev.AuxSystem
import Matveev.Params15

/-!
# [M] Lemma 15.1, for `s = 0`

Blueprint M6c3c3 (see `docs/blueprint/m6c.md` for the plan). Lemma 15.1 bounds the
weighted lengths of the coefficient vectors (9.8):
`‖a(x, m)‖_{𝒬'} ≤ 0.02 exp((1/D)Ln|x| + 2G + nε₁G)`        (15.5)

Piece 1 (this section): for an integer vector `k` and any vector `δ`,
`‖kδ‖_w^{1/D} ≤ H(δ)^{1/D} √J max_u |k_u|w_u` (`wLen_int_mul_le`). By Lemma 13.2,
`‖kδ‖ ≤ H(δ)‖k‖`. At the archimedean places `v(k_u) = |k_u|`, and at the finite places
`v(k_u) ≤ 1`, so `‖k‖ ≤ (√(Σ_u (|k_u|w_u)²))^D`, and `√(Σ t_u²) ≤ √J max t_u`.
-/

open Height AdmissibleAbsValues Real Finset NumberField

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

/-- At an archimedean place, `v(k) = |k|` for `k ∈ ℤ`. -/
lemma arch_intCast {v : AbsoluteValue K ℝ} (hv : v ∈ archAbsVal (K := K)) (k : ℤ) :
    v (k : K) = |(k : ℝ)| := by
  have hv' : v ∈ multisetInfinitePlace K := hv
  obtain ⟨φ, rfl⟩ := mem_multisetInfinitePlace.mp hv'
  rw [place_apply, map_intCast, Complex.norm_intCast]

/-- At a finite place, `v(k) ≤ 1` for `k ∈ ℤ`. -/
lemma nonarch_intCast_le_one {v : AbsoluteValue K ℝ} (hv : v ∈ nonarchAbsVal (K := K)) (k : ℤ) :
    v (k : K) ≤ 1 :=
  (isNonarchimedean v hv).apply_intCast_le_one (by simp) (map_one v) (fun a ↦ map_neg_eq_map v a)

/-- `‖k‖_w ≤ (√(Σ_u (|k_u| w_u)²))^D` for an integer vector `k`. -/
lemma wLen_intCast_le {U : Type*} [Fintype U] (w : U → ℝ) (k : U → ℤ) :
    wLen w (fun u ↦ (k u : K)) ≤ √(∑ u, (|(k u : ℝ)| * w u) ^ 2) ^ Module.finrank ℚ K := by
  classical
  unfold wLen
  have hA : ((archAbsVal (K := K)).map fun v ↦ wArch w v (fun u ↦ (k u : K))) =
      (archAbsVal (K := K)).map fun _ ↦ √(∑ u, (|(k u : ℝ)| * w u) ^ 2) := by
    refine Multiset.map_congr rfl fun v hv ↦ ?_
    unfold wArch
    congr 1
    refine sum_congr rfl fun u _ ↦ ?_
    rw [arch_intCast hv]
  rw [hA, Multiset.map_const', Multiset.prod_replicate]
  have hcard : Multiset.card (archAbsVal (K := K)) = Module.finrank ℚ K :=
    totalWeight_eq_finrank K
  rw [hcard]
  have hE : 0 ≤ √(∑ u, (|(k u : ℝ)| * w u) ^ 2) ^ Module.finrank ℚ K := by positivity
  -- the finite part is at most `1`
  rcases eq_or_ne (fun u ↦ (k u : K)) 0 with h0 | h0
  · -- `k = 0`: the archimedean part vanishes
    have hk : ∀ u, k u = 0 := fun u ↦ by
      have := congrFun h0 u; simpa using this
    have : √(∑ u, (|(k u : ℝ)| * w u) ^ 2) = 0 := by simp [hk]
    rw [this, zero_pow (Module.finrank_pos (R := ℚ) (M := K)).ne', zero_mul]
  · have hF : ∏ᶠ v : nonarchAbsVal, ⨆ u, v.val (k u : K) ≤ 1 := by
      have h1 : ∏ᶠ _v : (nonarchAbsVal (K := K)), (1 : ℝ) = 1 := finprod_one
      rw [← h1]
      refine finprod_le_finprod₀ (hasFiniteMulSupport_iSup h0)
        (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
        (by simp [Function.HasFiniteMulSupport]) fun v ↦ ?_
      rcases isEmpty_or_nonempty U with hU | hU
      · simp
      exact ciSup_le fun u ↦ nonarch_intCast_le_one v.prop (k u)
    calc √(∑ u, (|(k u : ℝ)| * w u) ^ 2) ^ Module.finrank ℚ K *
          ∏ᶠ v : nonarchAbsVal, ⨆ u, v.val (k u : K)
        ≤ √(∑ u, (|(k u : ℝ)| * w u) ^ 2) ^ Module.finrank ℚ K * 1 :=
          mul_le_mul_of_nonneg_left hF hE
      _ = _ := mul_one _

/-- `√(Σ_u t_u²) ≤ √J · max_u t_u` for `t ≥ 0`. -/
lemma sqrt_sum_sq_le {U : Type*} [Fintype U] [Nonempty U] (t : U → ℝ) (ht : ∀ u, 0 ≤ t u) :
    √(∑ u, t u ^ 2) ≤ √(Fintype.card U : ℝ) * ⨆ u, t u := by
  have hM : ∀ u, t u ≤ ⨆ u, t u := fun u ↦ Finite.le_ciSup_of_le u le_rfl
  have hM0 : 0 ≤ ⨆ u, t u := (ht (Classical.arbitrary U)).trans (hM _)
  rw [← sqrt_sq hM0, ← sqrt_mul (Nat.cast_nonneg _)]
  apply sqrt_le_sqrt
  calc ∑ u, t u ^ 2 ≤ ∑ _u : U, (⨆ u, t u) ^ 2 :=
        sum_le_sum fun u _ ↦ pow_le_pow_left₀ (ht u) (hM u) 2
    _ = (Fintype.card U : ℝ) * (⨆ u, t u) ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **Piece 1 of Lemma 15.1**: `‖kδ‖_w^{1/D} ≤ H(δ)^{1/D} √J max_u |k_u|w_u`. -/
theorem wLen_int_mul_le {U : Type*} [Fintype U] [Nonempty U] (w : U → ℝ) (hw : ∀ u, 0 ≤ w u)
    (k : U → ℤ) (δ : U → K) :
    wLen w (fun u ↦ (k u : K) * δ u) ^ (1 / (Module.finrank ℚ K : ℝ)) ≤
      mulHeight δ ^ (1 / (Module.finrank ℚ K : ℝ)) *
        (√(Fintype.card U : ℝ) * ⨆ u, |(k u : ℝ)| * w u) := by
  set D := Module.finrank ℚ K
  have hD : (0 : ℝ) < D := by exact_mod_cast Module.finrank_pos
  have e : (fun u ↦ (k u : K) * δ u) = δ * fun u ↦ (k u : K) := by
    funext u; simp [mul_comm]
  have h13 := wLen_mul_le w (archAbsVal_ne_zero K) δ (fun u ↦ (k u : K))
  rw [← e] at h13
  have hk := wLen_intCast_le (K := K) w k
  set E := √(∑ u, (|(k u : ℝ)| * w u) ^ 2) with hE
  have hE0 : 0 ≤ E := sqrt_nonneg _
  have hH0 : 0 ≤ mulHeight δ := (mulHeight_pos δ).le
  have h1 : wLen w (fun u ↦ (k u : K) * δ u) ≤ mulHeight δ * E ^ D :=
    h13.trans (mul_le_mul_of_nonneg_left hk hH0)
  have h2 : (mulHeight δ * E ^ D) ^ (1 / (D : ℝ)) = mulHeight δ ^ (1 / (D : ℝ)) * E := by
    rw [mul_rpow hH0 (by positivity), ← rpow_natCast, ← rpow_mul hE0]
    rw [show (D : ℝ) * (1 / D) = 1 by field_simp, rpow_one]
  have hsq : E ≤ √(Fintype.card U : ℝ) * ⨆ u, |(k u : ℝ)| * w u :=
    sqrt_sum_sq_le _ fun u ↦ mul_nonneg (abs_nonneg _) (hw u)
  calc wLen w (fun u ↦ (k u : K) * δ u) ^ (1 / (D : ℝ))
      ≤ (mulHeight δ * E ^ D) ^ (1 / (D : ℝ)) :=
        rpow_le_rpow (wLen_nonneg _ _) h1 (by positivity)
    _ = mulHeight δ ^ (1 / (D : ℝ)) * E := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

end Matveev
