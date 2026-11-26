import Matveev.AuxSystem
import Matveev.Params15
import Matveev.Lemma83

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


/-! ### Piece 2: the binomial part -/

/-- `|Δ(r, k)| ≤ (|r| + k)^k/k!` for `r ∈ ℚ`. -/
lemma abs_mBinom_le (k : ℕ) (r : ℚ) :
    |(((mBinom ℚ k).eval r : ℚ) : ℝ)| ≤ (|(r : ℝ)| + k) ^ k / k.factorial := by
  rw [mBinom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  push_cast
  rw [abs_mul, abs_inv, Nat.abs_cast, abs_prod, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ∏ i ∈ range k, |(r : ℝ) + i| ≤ ∏ _i ∈ range k, (|(r : ℝ)| + k) := by
        refine prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i hi ↦ ?_
        have hik : (i : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hi).le
        calc |(r : ℝ) + i| ≤ |(r : ℝ)| + |(i : ℝ)| := abs_add_le _ _
          _ ≤ |(r : ℝ)| + k := by rw [Nat.abs_cast]; linarith
    _ = (|(r : ℝ)| + k) ^ k := by rw [prod_const, card_range]

namespace MData

variable {P : MData}

lemma Valid.L_nonneg (hP : P.Valid) : 0 ≤ P.L := by
  unfold L; exact div_nonneg hP.mu_pos.le hP.c1_pos.le

/-- **Piece 2 of Lemma 15.1** (via Lemma 8.3 and (15.4)): `d₀(m₀)|Δ(y, m̃)| ≤ 0.01e^G` when
`m₀ + ‖m̃‖ ≤ M₀` and `Σ_j |y_j| ≤ (n − 1)BNL·1.5D ln(eD)(1 + 1/600)`. -/
theorem Valid.binom_bound (hP : P.Valid) {J : Type*} [Fintype J] [DecidableEq J] (hH : 1 ≤ P.H)
    (m₀ : ℕ) (m : J → ℕ) (hm : m₀ + ∑ j, m j ≤ P.M0) (y : J → ℤ)
    (hy : ∑ j, |(y j : ℝ)| ≤ ((P.n : ℝ) - 1) * (P.Wq * P.L * (1 + 1 / 600))) :
    (d0 P.H hH m₀ P.L0 : ℝ) * |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)| ≤
      0.01 * exp P.G := by
  set M' := ∑ j, m j with hM'
  have hmu := hP.mu_pos
  have hW1 : 1 ≤ P.Wq := by have := hP.Wq_ge; linarith
  have hW0 : 0 < P.Wq := by linarith
  -- `|Δ(y, m̃)| ≤ γ₀^{M'}/M'!`
  have hsum : ∑ j, (|(y j : ℝ)| + m j) ≤ P.gam0 := by
    have hg := hP.gam0_bound
    have hx : 0 ≤ ((P.n : ℝ) - 1) * (P.L * (1 + P.B) / 2) := by
      have := hP.n_ge; have := hP.L_nonneg; have := hP.hB
      apply mul_nonneg (by linarith); positivity
    have hm' : (M' : ℝ) ≤ P.M0 := by exact_mod_cast (Nat.le_add_left _ _).trans hm
    have hcast : (∑ j, (m j : ℝ)) = (M' : ℝ) := by rw [hM']; push_cast; rfl
    rw [sum_add_distrib, hcast]
    linarith
  have hB1 : |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)| ≤ P.gam0 ^ M' / M'.factorial := by
    rw [abs_prod]
    calc ∏ j, |(((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)|
        ≤ ∏ j, (|(y j : ℝ)| + m j) ^ m j / (m j).factorial := by
          refine prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_
          have := abs_mBinom_le (m j) (y j : ℚ)
          push_cast at this
          exact this
      _ ≤ (∑ j, (|(y j : ℝ)| + m j)) ^ M' / M'.factorial :=
          prod_pow_div_le _ (fun j ↦ by positivity) m
      _ ≤ P.gam0 ^ M' / M'.factorial := by
          gcongr
  -- `d₀(m₀) ≤ W^{m₀} ≤ W^{μ − M'}`
  have hd : (d0 P.H hH m₀ P.L0 : ℝ) ≤ P.Wq ^ (P.mu - M') := by
    have h1 := d0_le P.H hH m₀ P.L0
    have h2 : exp (1.03883 * P.H * m₀) ≤ exp (1.04 * P.H) ^ m₀ := by
      rw [← exp_nat_mul]; apply exp_le_exp.mpr
      have : (0 : ℝ) ≤ P.H * m₀ := by positivity
      nlinarith
    have h3 : exp (1.04 * P.H) ^ m₀ ≤ P.Wq ^ m₀ :=
      pow_le_pow_left₀ (exp_pos _).le hP.exp_H_le m₀
    have h4 : P.Wq ^ m₀ ≤ P.Wq ^ (P.mu - M') := by
      rw [← rpow_natCast]
      apply rpow_le_rpow_of_exponent_le hW1
      have hM0 : (P.M0 : ℝ) ≤ P.mu := Nat.floor_le hmu.le
      have : ((m₀ + M' : ℕ) : ℝ) ≤ P.M0 := by exact_mod_cast hm
      push_cast at this
      linarith
    linarith
  -- assemble
  have hfac := pow_div_factorial_le M' hmu
  have hE := hP.eq154
  have e1 : (exp 1 * P.gam0 / P.mu) ^ P.mu = exp P.mu * P.Wq ^ P.mu := by
    rw [show exp 1 * P.gam0 / P.mu = exp 1 * P.Wq by unfold gam0; field_simp,
      mul_rpow (exp_pos 1).le hW0.le, exp_one_rpow]
  have e2 : P.Wq ^ (P.mu - M') * (P.gam0 ^ M' / M'.factorial) =
      P.Wq ^ P.mu * (P.mu ^ M' / M'.factorial) := by
    unfold gam0
    rw [rpow_sub hW0, rpow_natCast, mul_pow]
    field_simp
  have hB0 : 0 ≤ |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)| := abs_nonneg _
  calc (d0 P.H hH m₀ P.L0 : ℝ) * |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)|
      ≤ P.Wq ^ (P.mu - M') * (P.gam0 ^ M' / M'.factorial) :=
        mul_le_mul hd hB1 hB0 (rpow_nonneg hW0.le _)
    _ = P.Wq ^ P.mu * (P.mu ^ M' / M'.factorial) := e2
    _ ≤ P.Wq ^ P.mu * (1.1 / √(2 * π * P.mu) * exp P.mu) :=
        mul_le_mul_of_nonneg_left hfac (rpow_nonneg hW0.le _)
    _ = 1.1 / √(2 * π * P.mu) * (exp 1 * P.gam0 / P.mu) ^ P.mu := by rw [e1]; ring
    _ ≤ 0.01 * exp P.G := hE

end MData

end Matveev
