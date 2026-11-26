import Matveev.Params15

/-!
# [M] Lemma 15.2: the initial auxiliary function

Blueprint M6c3c1. Lemma 15.2 says that the system (9.9) for `s = 0` has a solution
`p ∈ K^J ∖ 0` with `‖p‖_𝒬 ≤ e^{nε₁G}`. Here it is proved for an abstract system with the shape of
(9.9), from the bound (15.5) on its coefficient vectors (Lemma 15.1, M6c3c3).

This file: the numerical core. With `I = (2X₀ + 1)|Mi|` equations and `J = (L₀ + 1)c`
unknowns, where `c ≥ X` and `|Mi| ≤ ((1 + nε₁)C₀ξω)ⁿ/n!`, we have

`|Mi|(Ln/D)X₀(X₀ + 1) + I(2 + nε₁)G ≤ J · C₀L₀/2`        (`lemma152_numeric`).

The left side bounds `ln Π`, the logarithm of the product in (13.1). The right side is `J ln q`,
since `q = e^{C₀L₀/2}` (15.2). The proof is [M]'s:
* `X₀(X₀ + 1)/(2X₀ + 1) ≤ (X₀ + ½)/2` and `2X₀ + 1 ≤ 4c₁DW₀ + 3` give
  `ln Π ≤ IG(n + 2 + 1.5nε₂ + nε₁)`;
* `I ≤ 4c₁DW₀(1 + 1.5ε₂)((1 + nε₁)C₀ξω)ⁿ/n!` and `J ≥ W₀ξω X`, `L₀ ≥ (1 − ε₁)W₀ξω`;
* after cancelling, the ratio is the one of `pi_ratio_le`, which is `≤ 1` by (12.1b).
-/

open Real Finset

namespace Matveev

/-- `Σ_{|x| ≤ X} |x| = X(X + 1)`. -/
lemma sum_abs_Icc (X : ℕ) : ∑ x ∈ Icc (-(X : ℤ)) X, (|x| : ℤ) = X * (X + 1) := by
  induction X with
  | zero => simp
  | succ k ih =>
    have e : Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k : ℤ) + 1)) (insert ((k : ℤ) + 1) (Icc (-(k : ℤ)) k)) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih]
    push_cast
    rw [abs_of_neg (by omega), abs_of_pos (by omega)]
    ring

namespace MData

variable {P : MData}

/-- `W₀ξω · X = W₀ Z(n) γD Lⁿ`. -/
lemma Valid.W0_xi_om_Xc (hP : P.Valid) :
    P.W0N * P.xi * P.om * P.Xc = P.W0N * Zf P.n * (P.gam * P.D) * P.L ^ P.n := by
  have hn0 : (0 : ℝ) < P.n := by linarith [hP.n_ge]
  have hη0 : 0 < (P.n : ℝ) / 2 * P.eta := by
    have := etaP_pos P.n P.κ; unfold eta; positivity
  have hZ : P.xi * ((P.n : ℝ) / 2 * P.eta)⁻¹ ^ P.κ = Zf P.n := by
    change xiP P.n P.κ * ((P.n : ℝ) / 2 * etaP P.n P.κ)⁻¹ ^ P.κ = Zf P.n
    have hp := (pow_pos hη0 P.κ).ne'
    unfold eta at hp
    rw [xiP_eq_Zf, inv_pow, mul_assoc, mul_inv_cancel₀ hp, mul_one]
  have hγ : P.om * P.N / P.Ω = P.gam * P.D := by
    have : (P.N : ℝ) ≠ 0 := by linarith [hP.N_ge]
    have := hP.hΩ.ne'
    unfold om; field_simp
  calc P.W0N * P.xi * P.om * P.Xc
      = P.W0N * (P.xi * ((P.n : ℝ) / 2 * P.eta)⁻¹ ^ P.κ) * (P.om * P.N / P.Ω) * P.L ^ P.n := by
        unfold Xc; ring
    _ = _ := by rw [hZ, hγ]

/-- The numerical core of **[M] Lemma 15.2**: `ln Π ≤ J ln q` (see the module docstring). -/
theorem Valid.lemma152_numeric (hP : P.Valid) {Bm c : ℝ} (hBm0 : 0 ≤ Bm)
    (hBm : Bm ≤ ((1 + P.n * P.e1) * P.mu) ^ P.n / P.n.factorial) (hc : P.Xc ≤ c) :
    Bm * (P.L * P.n / P.D) * ((P.X 0 : ℝ) * (P.X 0 + 1)) +
        (2 * (P.X 0 : ℝ) + 1) * Bm * ((2 + P.n * P.e1) * P.G) ≤
      ((P.L0 : ℝ) + 1) * c * (P.C0N * P.L0 / 2) := by
  have hn := hP.n_ge
  have hD := hP.hD
  have hD0 : 0 < P.D := by linarith
  have hc1 := hP.c1_pos
  have hmu := hP.mu_pos
  have hG := hP.G_pos
  have hW0 := hP.W0N_pos
  have hC0 := hP.C0N_pos
  have he1 := hP.e1_pos
  have he2 := hP.e2_pos
  have hx := hP.xi_pos
  have hom := hP.om_pos
  have hLp : 0 < P.L := by unfold L; positivity
  set X0 : ℝ := (P.X 0 : ℝ) with hX0
  have hX00 : 0 ≤ X0 := Nat.cast_nonneg _
  set Y : ℝ := P.n + 2 + 1.5 * P.n * P.e2 + P.n * P.e1 with hY
  -- Step 1: `(Ln/D) X₀(X₀+1) ≤ (2X₀+1) · nG(1 + 1.5ε₂)`
  have h2X := hP.two_X0_add_one_le
  have h3 := hP.three_div_le
  have hGμ : P.G = P.mu * P.W0N := G_eq_mu_mul
  have hS1 : (P.L * P.n / P.D) * (X0 * (X0 + 1)) ≤
      (2 * X0 + 1) * (P.n * P.G * (1 + 1.5 * P.e2)) := by
    have hq : X0 * (X0 + 1) ≤ (2 * X0 + 1) * ((X0 + 1 / 2) / 2) := by nlinarith
    have hX : X0 + 1 / 2 ≤ 2 * P.c1 * P.D * P.W0N + 1.5 := by linarith
    have hk : (P.L * P.n / P.D) * ((2 * P.c1 * P.D * P.W0N + 1.5) / 2) ≤
        P.n * P.G * (1 + 1.5 * P.e2) := by
      have e : (P.L * P.n / P.D) * ((2 * P.c1 * P.D * P.W0N + 1.5) / 2) =
          P.n * P.G * (1 + 3 / (4 * P.c1 * P.D * P.W0N)) := by
        rw [hGμ]; unfold L; field_simp; ring
      rw [e]
      have : (0 : ℝ) ≤ P.n * P.G := by positivity
      gcongr
    have hLn : 0 ≤ P.L * P.n / P.D := by positivity
    calc (P.L * P.n / P.D) * (X0 * (X0 + 1)) ≤
          (P.L * P.n / P.D) * ((2 * X0 + 1) * ((X0 + 1 / 2) / 2)) :=
          mul_le_mul_of_nonneg_left hq hLn
      _ = (2 * X0 + 1) * ((P.L * P.n / P.D) * ((X0 + 1 / 2) / 2)) := by ring
      _ ≤ (2 * X0 + 1) * ((P.L * P.n / P.D) * ((2 * P.c1 * P.D * P.W0N + 1.5) / 2)) := by
          gcongr
      _ ≤ (2 * X0 + 1) * (P.n * P.G * (1 + 1.5 * P.e2)) := by gcongr
  -- so the left side is at most `I G Y`
  have hL1 : Bm * (P.L * P.n / P.D) * (X0 * (X0 + 1)) + (2 * X0 + 1) * Bm * ((2 + P.n * P.e1) * P.G)
      ≤ (2 * X0 + 1) * Bm * (P.G * Y) := by
    have : Bm * ((P.L * P.n / P.D) * (X0 * (X0 + 1))) ≤
        Bm * ((2 * X0 + 1) * (P.n * P.G * (1 + 1.5 * P.e2))) := mul_le_mul_of_nonneg_left hS1 hBm0
    have e1 : Bm * (P.L * P.n / P.D) * (X0 * (X0 + 1)) =
        Bm * ((P.L * P.n / P.D) * (X0 * (X0 + 1))) := by ring
    have e2 : (2 * X0 + 1) * Bm * (P.G * Y) = Bm * ((2 * X0 + 1) * (P.n * P.G * (1 + 1.5 * P.e2)))
        + (2 * X0 + 1) * Bm * ((2 + P.n * P.e1) * P.G) := by rw [hY]; ring
    linarith
  -- Step 2: `I ≤ 4c₁DW₀(1 + 1.5ε₂) · ((1 + nε₁)μ)ⁿ/n!`
  have hI : (2 * X0 + 1) * Bm ≤
      4 * P.c1 * P.D * P.W0N * (1 + 1.5 * P.e2) * (((1 + P.n * P.e1) * P.mu) ^ P.n / P.n.factorial) := by
    have h2X' : 2 * X0 + 1 ≤ 4 * P.c1 * P.D * P.W0N * (1 + 1.5 * P.e2) := by
      have e : 4 * P.c1 * P.D * P.W0N * (1 + 1.5 * P.e2) =
          4 * P.c1 * P.D * P.W0N + 4 * P.c1 * P.D * P.W0N * (1.5 * P.e2) := by ring
      have : 3 ≤ 4 * P.c1 * P.D * P.W0N * (1.5 * P.e2) := by
        rw [div_le_iff₀ (by positivity)] at h3; linarith
      linarith
    exact mul_le_mul h2X' hBm hBm0 (by positivity)
  -- Step 3: `J C₀L₀/2 ≥ W₀ Z γD Lⁿ · G(1 − ε₁)/2`
  have hV : 1 ≤ P.e1 * (P.W0N * P.xi * P.om) := by
    have h := hP.one_le_e1_W0N
    calc (1 : ℝ) ≤ P.e1 * P.xi * P.om * P.W0N := h
      _ = P.e1 * (P.W0N * P.xi * P.om) := by ring
  have hL0lo : (1 - P.e1) * (P.W0N * P.xi * P.om) ≤ P.L0 := by
    have := Nat.lt_floor_add_one (P.W0N * P.xi * P.om)
    unfold L0; nlinarith
  have hL0hi : P.W0N * P.xi * P.om ≤ (P.L0 : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (P.W0N * P.xi * P.om); unfold L0; linarith
  have hXc0 : 0 ≤ P.Xc := by
    unfold Xc
    have hη : 0 ≤ ((P.n : ℝ) / 2 * P.eta)⁻¹ := by
      have := etaP_pos P.n P.κ; unfold eta; positivity
    exact mul_nonneg (pow_nonneg hη _)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hLp.le _)) hP.hΩ.le)
  have hc0 : 0 ≤ c := hXc0.trans hc
  have he1s := eps1_le_1e4 P.n P.κ hP.hn hP.hκ
  have he1' : P.e1 ≤ 0.0001 := he1s
  have hJ : P.W0N * Zf P.n * (P.gam * P.D) * P.L ^ P.n * (P.G * (1 - P.e1) / 2) ≤
      ((P.L0 : ℝ) + 1) * c * (P.C0N * P.L0 / 2) := by
    rw [← hP.W0_xi_om_Xc]
    have hCL : P.G * (1 - P.e1) / 2 ≤ P.C0N * P.L0 / 2 := by
      have : P.G * (1 - P.e1) = P.C0N * ((1 - P.e1) * (P.W0N * P.xi * P.om)) := by
        unfold G; ring
      rw [this]; gcongr
    have hg0 : 0 ≤ P.G * (1 - P.e1) / 2 := by
      have : 0 ≤ 1 - P.e1 := by linarith
      positivity
    exact mul_le_mul (mul_le_mul hL0hi hc hXc0 (by positivity)) hCL hg0
      (mul_nonneg (by positivity) hc0)
  -- Step 4: compare, via `pi_ratio_le`
  have hR := hP.pi_ratio_le
  have hZ0 := Zf_pos P.n
  have hfac0 : (0 : ℝ) < P.n.factorial := by exact_mod_cast Nat.factorial_pos _
  have hc1pow : 8 * P.c1 ^ (P.n + 1) / P.n.factorial =
      Zf P.n * (1 + P.e0) ^ (P.n + 1) / ((P.n : ℝ) + 2.1) := by
    unfold Zf c1; rw [mul_pow, mul_pow]; field_simp
  set Afac : ℝ := P.W0N * P.D * P.mu ^ P.n * P.G / (2 * P.c1 ^ P.n) with hAfac
  have hA0 : 0 < Afac := by positivity
  have hlhs : 4 * P.c1 * P.D * P.W0N * (1 + 1.5 * P.e2) *
      (((1 + P.n * P.e1) * P.mu) ^ P.n / P.n.factorial) * (P.G * Y) =
      Afac * (8 * P.c1 ^ (P.n + 1) / P.n.factorial * ((1 + 1.5 * P.e2) * (1 + P.n * P.e1) ^ P.n * Y)) := by
    rw [hAfac, mul_pow]; field_simp; ring
  have hrhs : P.W0N * Zf P.n * (P.gam * P.D) * P.L ^ P.n * (P.G * (1 - P.e1) / 2) =
      Afac * (Zf P.n * P.gam * (1 - P.e1)) := by
    rw [hAfac]; unfold L; rw [div_pow]; field_simp
  have hbr : 8 * P.c1 ^ (P.n + 1) / P.n.factorial * ((1 + 1.5 * P.e2) * (1 + P.n * P.e1) ^ P.n * Y)
      ≤ Zf P.n * P.gam * (1 - P.e1) := by
    rw [hc1pow]
    have hn21 : (0 : ℝ) < (P.n : ℝ) + 2.1 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hn21]
    have e : Zf P.n * (1 + P.e0) ^ (P.n + 1) * ((1 + 1.5 * P.e2) * (1 + P.n * P.e1) ^ P.n * Y) =
        Zf P.n * ((1 + P.e0) ^ (P.n + 1) * (1 + 1.5 * P.e2) *
          (P.n + 2 + 1.5 * P.n * P.e2 + P.n * P.e1) * (1 + P.n * P.e1) ^ P.n) := by
      rw [hY]; ring
    rw [e]
    calc Zf P.n * ((1 + P.e0) ^ (P.n + 1) * (1 + 1.5 * P.e2) *
          (P.n + 2 + 1.5 * P.n * P.e2 + P.n * P.e1) * (1 + P.n * P.e1) ^ P.n)
        ≤ Zf P.n * (((P.n : ℝ) + 2.1) * P.gam * (1 - P.e1)) := mul_le_mul_of_nonneg_left hR hZ0.le
      _ = Zf P.n * P.gam * (1 - P.e1) * ((P.n : ℝ) + 2.1) := by ring
  have hGY : 0 ≤ P.G * Y := by
    have : (0 : ℝ) ≤ Y := by rw [hY]; positivity
    positivity
  calc Bm * (P.L * P.n / P.D) * ((P.X 0 : ℝ) * (P.X 0 + 1)) +
        (2 * (P.X 0 : ℝ) + 1) * Bm * ((2 + P.n * P.e1) * P.G)
      ≤ (2 * X0 + 1) * Bm * (P.G * Y) := hL1
    _ ≤ 4 * P.c1 * P.D * P.W0N * (1 + 1.5 * P.e2) *
          (((1 + P.n * P.e1) * P.mu) ^ P.n / P.n.factorial) * (P.G * Y) :=
        mul_le_mul_of_nonneg_right hI hGY
    _ = Afac * (8 * P.c1 ^ (P.n + 1) / P.n.factorial *
          ((1 + 1.5 * P.e2) * (1 + P.n * P.e1) ^ P.n * Y)) := hlhs
    _ ≤ Afac * (Zf P.n * P.gam * (1 - P.e1)) := mul_le_mul_of_nonneg_left hbr hA0.le
    _ = P.W0N * Zf P.n * (P.gam * P.D) * P.L ^ P.n * (P.G * (1 - P.e1) / 2) := hrhs.symm
    _ ≤ _ := hJ

end MData

end Matveev
