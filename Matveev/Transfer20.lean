import Matveev.SmallOmega
import Matveev.Cited.MatveevProp192

/-!
# From `Φ_S` to the hypothesis (19.2) of Prop. 19.2 ([M] §20)

Blueprint M6c7e1. (17.1) at `(S, n)` says that `Φ_S(x, m)` vanishes for `x ∈ 𝒳_{S,n}` and
`‖m‖ ≤ M_{S,n}`. Prop. 19.2 (`matveev_prop192`) wants the values `zeroVal` of the derivatives of a
polynomial `P(Y₀, Y)` at `(x, ϑ^x)`, `x = 0, …, X'`, with powers `(b_{j₀}k_j − b_jk_{j₀})^{μ_j}`
in place of binomials. The steps:
* the derivatives of `P` in `Y₀` as coefficient sums (`eval_iterate_derivative_eq_sum`), and the
  node shift `x = x' − t₀` (`iterate_derivative_comp_sub`);
* Lemma 3.1 (`lemma31_vanish_prod`) for the binomials;
* the exponents `K(l) = k(l) − c` in the box `[0, L'_j]`.
-/

open Polynomial Finset

namespace Matveev

section Poly

variable {R : Type*} [CommRing R]

/-- `(∂^μ P)(x) = Σ_{k₀ ≤ d} P_{k₀} k₀(k₀ − 1)⋯(k₀ − μ + 1) x^{k₀ − μ}` for `deg P ≤ d`. -/
lemma eval_iterate_derivative_eq_sum (P : R[X]) {d : ℕ} (hP : P.natDegree ≤ d) (μ : ℕ) (x : R) :
    (derivative^[μ] P).eval x =
      ∑ k₀ ∈ range (d + 1), P.coeff k₀ * (k₀.descFactorial μ : R) * x ^ (k₀ - μ) := by
  conv_lhs => rw [as_sum_range' P (d + 1) (Nat.lt_succ_of_le hP)]
  rw [iterate_derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun k₀ _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, iterate_derivative_C_mul, iterate_derivative_X_pow_eq_smul,
    eval_mul, eval_C, eval_smul, eval_pow, eval_X, smul_eq_mul]
  ring

/-- The derivatives commute with the shift `Y₀ ↦ Y₀ − t`. -/
lemma iterate_derivative_comp_sub (Q : R[X]) (t : R) (μ : ℕ) :
    derivative^[μ] (Q.comp (X - C t)) = (derivative^[μ] Q).comp (X - C t) := by
  induction μ generalizing Q with
  | zero => rfl
  | succ μ ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_comp,
      derivative_X_sub_C, one_mul, ih]

end Poly

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficients of `P = Σ_t Q_t(Y₀) Y^{E(t)}` (`E` injective). -/
noncomputable def famCoeff {T : Type*} (E : T → ι → ℕ) (Q : T → ℂ[X]) (k : Option ι → ℕ) : ℂ := by
  classical
  exact if h : ∃ t, E t = fun j ↦ k (some j) then (Q h.choose).coeff (k none) else 0

/-- The exponent vector `(k₀, E(t))`. -/
def joinExp {T : Type*} (E : T → ι → ℕ) (t : T) (k₀ : ℕ) : Option ι → ℕ :=
  fun o ↦ o.elim k₀ (E t)

lemma famCoeff_join {T : Type*} (E : T → ι → ℕ) (hE : Function.Injective E) (Q : T → ℂ[X])
    (t : T) (k₀ : ℕ) : famCoeff E Q (joinExp E t k₀) = (Q t).coeff k₀ := by
  classical
  have h : ∃ t', E t' = fun j ↦ joinExp E t k₀ (some j) := ⟨t, rfl⟩
  unfold famCoeff
  rw [dif_pos h]
  have : h.choose = t := hE h.choose_spec
  rw [this]; rfl

/-- **`zeroVal` for `P = Σ_t Q_t(Y₀) Y^{E(t)}`.** -/
theorem zeroVal_family {T : Type*} [Fintype T] (b : ι → ℤ) (j₀ : ι) (ϑ : ι → ℂ)
    (L : Option ι → ℕ) (E : T → ι → ℕ) (hE : Function.Injective E) (Q : T → ℂ[X])
    (hQ : ∀ t, (Q t).natDegree ≤ L none) (hEL : ∀ t j, E t j ≤ L (some j))
    (μ₀ : ℕ) (μ : ι → ℕ) (x : ℕ) :
    zeroVal b j₀ ϑ L (famCoeff E Q) μ₀ μ x = ∑ t, (derivative^[μ₀] (Q t)).eval (x : ℂ) *
      (∏ j ∈ univ.erase j₀, (((b j₀ * E t j - b j * E t j₀ : ℤ)) : ℂ) ^ μ j) *
      ∏ j, ϑ j ^ (x * E t j) := by
  classical
  set g : T × ℕ → (Option ι → ℕ) := fun p ↦ joinExp E p.1 p.2 with hg
  have hginj : Function.Injective g := by
    intro p q hpq
    have h1 : p.2 = q.2 := congrFun hpq none
    have h2 : E p.1 = E q.1 := funext fun j ↦ congrFun hpq (some j)
    exact Prod.ext (hE h2) h1
  set S' := (univ ×ˢ range (L none + 1)).image g with hS'
  have hsub : S' ⊆ expBox L := by
    intro k hk
    obtain ⟨⟨t, k₀⟩, hp, rfl⟩ := mem_image.mp hk
    rw [mem_product] at hp
    simp only [expBox, Fintype.mem_piFinset, mem_range]
    intro o
    cases o with
    | none => exact mem_range.mp hp.2
    | some j => exact Nat.lt_succ_of_le (hEL t j)
  unfold zeroVal
  rw [← sum_subset hsub]
  · rw [sum_image fun p _ q _ h ↦ hginj h, sum_product]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [eval_iterate_derivative_eq_sum (Q t) (hQ t), sum_mul, sum_mul]
    refine sum_congr rfl fun k₀ _ ↦ ?_
    simp only [hg, famCoeff_join E hE Q t k₀]
    rfl
  · intro k hk hkS
    have hc : famCoeff E Q k = 0 := by
      unfold famCoeff
      split_ifs with h
      · exfalso
        apply hkS
        obtain ⟨t, ht⟩ := h
        refine mem_image.mpr ⟨(t, k none), ?_, ?_⟩
        · rw [mem_product]
          refine ⟨mem_univ _, ?_⟩
          simp only [expBox, Fintype.mem_piFinset] at hk
          exact hk none
        · funext o
          cases o with
          | none => rfl
          | some j => exact congrFun ht j
      · rfl
    rw [hc]; ring

/-- `P ≠ 0` if some `Q_t ≠ 0`. -/
lemma famCoeff_ne_zero {T : Type*} (L : Option ι → ℕ) (E : T → ι → ℕ)
    (hE : Function.Injective E) (Q : T → ℂ[X]) (hQ : ∀ t, (Q t).natDegree ≤ L none)
    (hEL : ∀ t j, E t j ≤ L (some j)) (h : ∃ t, Q t ≠ 0) :
    ∃ k ∈ expBox L, famCoeff E Q k ≠ 0 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, (Q t).coeff k₀ ≠ 0 := by
    by_contra hc; push Not at hc; exact ht (Polynomial.ext hc)
  have hk₀L : k₀ ≤ L none := (le_natDegree_of_ne_zero hk₀).trans (hQ t)
  refine ⟨joinExp E t k₀, ?_, by rw [famCoeff_join E hE Q t k₀]; exact hk₀⟩
  simp only [expBox, Fintype.mem_piFinset, mem_range]
  intro o
  cases o with
  | none => exact Nat.lt_succ_of_le hk₀L
  | some j => exact Nat.lt_succ_of_le (hEL t j)

end Family

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : AuxSetup K ι)

/-- The `l ∈ 𝓛₀` with `2^{−S}l ∈ L_S`. -/
def Lcls : Type _ := {l : {l // l ∈ A.L₀} // A.inLs A.P.S l}

noncomputable instance : Fintype A.Lcls := by
  classical exact Subtype.fintype _

/-- `k(l) = N(2^{−S}l − w_S) ∈ ℤⁿ`. -/
noncomputable def kS (l : A.Lcls) : ι → ℤ :=
  kInt (l := ((2 : ℝ) ^ A.P.S)⁻¹ • l.1.1) (v₀ := ((2 : ℝ) ^ A.P.S)⁻¹ • A.v₀) l.2 A.hN

/-- `r = [N 2^{−S}v₀]`. -/
noncomputable def rS (j : ι) : ℤ :=
  round (((intLattice ι).relIndex A.lat : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ • A.v₀) j)

/-- `θ_j = ℓ_j/N`. -/
noncomputable def theta (j : ι) : ℂ := A.ℓ j / ((intLattice ι).relIndex A.lat : ℂ)

/-- `k(l) = Nλ + r`. -/
lemma kS_eq (l : A.Lcls) (j : ι) :
    (A.kS l j : ℝ) = (intLattice ι).relIndex A.lat * A.lam A.P.S l.1 j + A.rS j := by
  have h := kInt_spec (l := ((2 : ℝ) ^ A.P.S)⁻¹ • l.1.1) (v₀ := ((2 : ℝ) ^ A.P.S)⁻¹ • A.v₀)
    l.2 A.hN j
  have hN0 : ((intLattice ι).relIndex A.lat : ℝ) ≠ 0 := by exact_mod_cast A.hN
  unfold kS rS
  rw [← h]
  unfold shift lam
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- `λ·ℓ = Σ_j (k_j − r_j)θ_j`. -/
lemma dot_lam_eq (l : A.Lcls) :
    A.dot (A.lam A.P.S l.1) = ∑ j, ((A.kS l j - A.rS j : ℤ) : ℂ) * A.theta j := by
  have hN0 : ((intLattice ι).relIndex A.lat : ℂ) ≠ 0 := by exact_mod_cast A.hN
  unfold dot theta
  refine sum_congr rfl fun j _ ↦ ?_
  have h := A.kS_eq l j
  have : (A.lam A.P.S l.1 j : ℂ) =
      ((A.kS l j - A.rS j : ℤ) : ℂ) / ((intLattice ι).relIndex A.lat : ℂ) := by
    rw [eq_div_iff hN0]
    have : ((A.kS l j - A.rS j : ℤ) : ℝ) = (intLattice ι).relIndex A.lat * A.lam A.P.S l.1 j := by
      push_cast; linarith
    exact_mod_cast (by rw [this]; ring : ((A.lam A.P.S l.1 j : ℝ) *
      ((intLattice ι).relIndex A.lat : ℝ) : ℝ) = ((A.kS l j - A.rS j : ℤ) : ℝ))
  rw [this]
  ring

/-- `l ↦ k(l)` is injective. -/
lemma kS_injective : Function.Injective A.kS := by
  intro l l' h
  have hN0 : ((intLattice ι).relIndex A.lat : ℝ) ≠ 0 := by exact_mod_cast A.hN
  have hlam : A.lam A.P.S l.1 = A.lam A.P.S l'.1 := by
    funext j
    have h1 := A.kS_eq l j
    have h2 := A.kS_eq l' j
    rw [congrFun h j] at h1
    have := h1.symm.trans h2
    have h3 : ((intLattice ι).relIndex A.lat : ℝ) * A.lam A.P.S l.1 j =
        ((intLattice ι).relIndex A.lat : ℝ) * A.lam A.P.S l'.1 j := by linarith
    exact mul_left_cancel₀ hN0 h3
  have h2S : ((2 : ℝ) ^ A.P.S)⁻¹ ≠ 0 := by positivity
  have e : ((2 : ℝ) ^ A.P.S)⁻¹ • l.1.1 = ((2 : ℝ) ^ A.P.S)⁻¹ • l'.1.1 := by
    have := hlam; unfold lam at this; exact sub_left_injective this
  exact Subtype.ext (Subtype.ext (smul_right_injective _ h2S e))

/-- **Lemma 3.1 applied to (17.1)**: if `Φ_s(x, m') = 0` for all `‖m'‖ ≤ M`, then for polynomials
`r_j` (`j ≠ j₀`) with `m₀ + Σ deg r_j ≤ M`, `Σ_u coefT_u ∏_j r_j(χ̃_j(λ_u)) = 0`. -/
theorem power_vanish (s : ℕ) (x : ℤ) (M : ℕ)
    (hΦ : ∀ m' : ι → ℕ, ∑ j, m' j ≤ M → A.phiS s x m' = 0) (m : ι → ℕ)
    (r : A.Jdx → ℂ[X]) (d : A.Jdx → ℕ) (hr : ∀ j, (r j).natDegree ≤ d j)
    (hd : m A.j₀ + ∑ j, d j ≤ M) :
    ∑ u, A.coefT s m x u * ∏ j : A.Jdx, (r j).eval (A.yv s u j) = 0 := by
  classical
  set N : ℂ := ((intLattice ι).relIndex A.lat : ℂ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr A.hN
  have hbin : ∀ mt : A.Jdx → ℕ, ∑ j, mt j ≤ M - m A.j₀ →
      ∑ u, A.coefT s m x u * ∏ j : A.Jdx, (mBinom ℂ (mt j)).eval (N * (A.yv s u j - A.wv s j)) =
        0 := by
    intro mt hmt'
    set m' := A.joinIdx (m A.j₀) mt with hm'def
    have hj : m' A.j₀ = m A.j₀ := A.joinIdx_j₀ _ _
    have hm' : ∑ j, m' j ≤ M := by
      rw [A.sum_joinIdx]; omega
    have h0 := congrArg A.σ (hΦ m' hm')
    rw [map_zero, sigma_phiS] at h0
    rw [← h0]
    unfold strue
    refine sum_congr rfl fun u _ ↦ ?_
    have hq : A.qpol m' u = A.qpol m u := by unfold qpol; rw [hj]
    have hc : A.coefT s m' (x : ℂ) u = A.coefT s m x u := by
      unfold coefT; rw [hq, hj]
    rw [term_eq]
    have := A.Kc_mul_eq s m' (x : ℂ) u 1
    rw [hq, mul_one, mul_one, hc] at this
    rw [← mul_assoc, hq, this]
    refine congrArg _ (prod_congr rfl fun j _ ↦ ?_)
    rw [hm'def, A.joinIdx_ne]
  exact lemma31_vanish_prod hN (A.wv s) (A.coefT s m x) (A.yv s) (M - m A.j₀) hbin r d hr
    (by omega)

/-- The offset `lo_j = ⌈N(−2^{−S}L/(2a_j) − w_j)⌉`. -/
noncomputable def loS (a : ι → ℝ) (j : ι) : ℤ :=
  ⌈((intLattice ι).relIndex A.lat : ℝ) * (-(((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / (2 * a j))) -
    shift ((intLattice ι).relIndex A.lat) (((2 : ℝ) ^ A.P.S)⁻¹ • A.v₀) j)⌉

/-- The exponents `K(l) = k(l) − lo`. -/
noncomputable def KS (a : ι → ℝ) (l : A.Lcls) (j : ι) : ℤ := A.kS l j - A.loS a j

/-- The box `L'₀ = L₀`, `L'_j = ⌊2^{−S}NL/a_j⌋`. -/
noncomputable def Lp (a : ι → ℝ) : Option ι → ℕ := fun o ↦ o.elim A.P.L0 fun j ↦
  ⌊((intLattice ι).relIndex A.lat : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j))⌋₊

/-- The exponents as natural numbers. -/
noncomputable def ES (a : ι → ℝ) (l : A.Lcls) (j : ι) : ℕ := (A.KS a l j).toNat

/-- `ϑ_j = e^{θ_j}`. -/
noncomputable def vth (j : ι) : ℂ := Complex.exp (A.theta j)

/-- The node shift `t₀ = 2ⁿX_S`. -/
noncomputable def t0 : ℕ := 2 ^ A.P.n * A.P.X A.P.S

/-- `Q_l(Y₀) = Σ_{l₀} σ(p(l₀, l))Δ(Y₀, l₀, H)`. -/
noncomputable def Qp (l : A.Lcls) : ℂ[X] :=
  ∑ l₀ : Fin (A.P.L0 + 1), C (A.σ (A.p (l₀, l.1))) * genBinom ℂ A.P.H l₀

/-- The shifted polynomials `ϑ^{−t₀K} Q_l(Y₀ − t₀)` of `P`. -/
noncomputable def Qsh (a : ι → ℝ) (l : A.Lcls) : ℂ[X] :=
  C (Complex.exp (-((A.t0 : ℂ) * ∑ j, (A.KS a l j : ℂ) * A.theta j))) *
    (A.Qp l).comp (X - C (A.t0 : ℂ))

variable {A} {a : ι → ℝ}

lemma Hyp.KS_bounds (hA : A.Hyp a) (l : A.Lcls) (j : ι) :
    0 ≤ A.KS a l j ∧ (A.KS a l j : ℝ) ≤
      ((intLattice ι).relIndex A.lat : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j)) := by
  set N : ℝ := ((intLattice ι).relIndex A.lat : ℝ)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero A.hN)
  set w := shift ((intLattice ι).relIndex A.lat) (((2 : ℝ) ^ A.P.S)⁻¹ • A.v₀) j
  have hk := kInt_spec (l := ((2 : ℝ) ^ A.P.S)⁻¹ • l.1.1) (v₀ := ((2 : ℝ) ^ A.P.S)⁻¹ • A.v₀)
    l.2 A.hN j
  have hb := hA.hbox l.1.1 l.1.2 j
  have hlj := abs_le.mp hb
  have h2 : 0 < ((2 : ℝ) ^ A.P.S)⁻¹ := by positivity
  set lr := N * (-(((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / (2 * a j))) - w) with hlr
  have hkr : lr ≤ (A.kS l j : ℝ) := by
    unfold kS; rw [← hk]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hlr]
    have : -(((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / (2 * a j))) ≤ ((2 : ℝ) ^ A.P.S)⁻¹ * l.1.1 j := by
      have := mul_le_mul_of_nonneg_left hlj.1 h2.le; linarith
    nlinarith
  have hlo1 : (A.loS a j : ℝ) < lr + 1 := Int.ceil_lt_add_one lr
  have hlo2 : lr ≤ A.loS a j := Int.le_ceil lr
  constructor
  · have : A.loS a j ≤ A.kS l j := Int.ceil_le.mpr hkr
    unfold KS; omega
  · unfold KS
    push_cast
    have hku : (A.kS l j : ℝ) ≤ N * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / (2 * a j)) - w) := by
      unfold kS; rw [← hk]
      simp only [Pi.smul_apply, smul_eq_mul]
      have : ((2 : ℝ) ^ A.P.S)⁻¹ * l.1.1 j ≤ ((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / (2 * a j)) :=
        mul_le_mul_of_nonneg_left hlj.2 h2.le
      nlinarith
    have e : N * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j)) =
        N * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / (2 * a j)) - w) - lr := by
      rw [hlr]; have := hA.ha j; field_simp; ring
    rw [e]; linarith

lemma Hyp.ES_le (hA : A.Hyp a) (l : A.Lcls) (j : ι) : A.ES a l j ≤ A.Lp a (some j) := by
  obtain ⟨h0, h1⟩ := hA.KS_bounds l j
  unfold ES Lp
  simp only [Option.elim]
  apply Nat.le_floor
  have e : ((A.KS a l j).toNat : ℝ) = (A.KS a l j : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h0
  rw [e]; exact h1

lemma Hyp.ES_cast (hA : A.Hyp a) (l : A.Lcls) (j : ι) : ((A.ES a l j : ℕ) : ℤ) = A.KS a l j :=
  Int.toNat_of_nonneg (hA.KS_bounds l j).1

lemma Hyp.ES_injective (hA : A.Hyp a) : Function.Injective (A.ES a) := by
  intro l l' h
  apply A.kS_injective
  funext j
  have h1 := hA.ES_cast l j
  have h2 := hA.ES_cast l' j
  rw [congrFun h j] at h1
  have : A.KS a l j = A.KS a l' j := h1.symm.trans h2
  unfold KS at this; omega

lemma natDegree_Qp_le (l : A.Lcls) : (A.Qp l).natDegree ≤ A.P.L0 := by
  unfold Qp
  refine natDegree_sum_le_of_forall_le _ _ fun l₀ _ ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  exact (natDegree_genBinom_le ℂ _ _).trans (Nat.lt_succ_iff.mp l₀.2)

lemma natDegree_Qsh_le (l : A.Lcls) : (A.Qsh a l).natDegree ≤ A.P.L0 := by
  unfold Qsh
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  exact natDegree_Qp_le l

/-- `(∂^μ Q)(x) = μ!·(hasse_μ Q)(x)`. -/
lemma eval_iterate_derivative_eq_hasse (Q : ℂ[X]) (μ : ℕ) (x : ℂ) :
    (derivative^[μ] Q).eval x = μ.factorial * (hasseDeriv μ Q).eval x := by
  have e := congrFun (factorial_smul_hasseDeriv (R := ℂ) (k := μ)) Q
  rw [← e]
  simp [nsmul_eq_mul]

/-- **`zeroVal` of the shifted family** (`x = x' − t₀`). -/
lemma Hyp.zeroVal_eq (hA : A.Hyp a) (μ₀ : ℕ) (μ : ι → ℕ) (x' : ℕ) :
    zeroVal A.b A.j₀ A.vth (A.Lp a) (famCoeff (A.ES a) (A.Qsh a)) μ₀ μ x' =
      μ₀.factorial * ∑ l : A.Lcls,
        Complex.exp (((x' : ℂ) - A.t0) * ∑ j, (A.KS a l j : ℂ) * A.theta j) *
        (hasseDeriv μ₀ (A.Qp l)).eval ((x' : ℂ) - A.t0) *
        ∏ j ∈ univ.erase A.j₀, (((A.b A.j₀ * A.KS a l j - A.b j * A.KS a l A.j₀ : ℤ)) : ℂ) ^ μ j := by
  rw [zeroVal_family A.b A.j₀ A.vth (A.Lp a) (A.ES a) hA.ES_injective (A.Qsh a)
    (fun l ↦ natDegree_Qsh_le l) (fun l j ↦ hA.ES_le l j), mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  have hder : (derivative^[μ₀] (A.Qsh a l)).eval (x' : ℂ) =
      Complex.exp (-((A.t0 : ℂ) * ∑ j, (A.KS a l j : ℂ) * A.theta j)) *
        (μ₀.factorial * (hasseDeriv μ₀ (A.Qp l)).eval ((x' : ℂ) - A.t0)) := by
    unfold Qsh
    rw [iterate_derivative_C_mul, iterate_derivative_comp_sub, eval_mul, eval_C, eval_comp]
    simp only [eval_sub, eval_X, eval_C]
    rw [eval_iterate_derivative_eq_hasse]
  have hprod : ∏ j ∈ univ.erase A.j₀,
      (((A.b A.j₀ * (A.ES a l j : ℤ) - A.b j * (A.ES a l A.j₀ : ℤ) : ℤ)) : ℂ) ^ μ j =
      ∏ j ∈ univ.erase A.j₀, (((A.b A.j₀ * A.KS a l j - A.b j * A.KS a l A.j₀ : ℤ)) : ℂ) ^ μ j := by
    refine prod_congr rfl fun j _ ↦ ?_
    rw [hA.ES_cast l j, hA.ES_cast l A.j₀]
  have hvth : ∏ j, A.vth j ^ (x' * A.ES a l j) =
      Complex.exp ((x' : ℂ) * ∑ j, (A.KS a l j : ℂ) * A.theta j) := by
    unfold vth
    simp_rw [← Complex.exp_nat_mul]
    rw [← Complex.exp_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    have : ((x' * A.ES a l j : ℕ) : ℂ) = (x' : ℂ) * (A.KS a l j : ℂ) := by
      have h' : ((A.ES a l j : ℕ) : ℂ) = ((A.KS a l j : ℤ) : ℂ) := by
        exact_mod_cast hA.ES_cast l j
      push_cast; rw [h']
    rw [this]; ring
  rw [hder, hprod, hvth]
  have hexp : Complex.exp (-((A.t0 : ℂ) * ∑ j, (A.KS a l j : ℂ) * A.theta j)) *
      Complex.exp ((x' : ℂ) * ∑ j, (A.KS a l j : ℂ) * A.theta j) =
      Complex.exp (((x' : ℂ) - A.t0) * ∑ j, (A.KS a l j : ℂ) * A.theta j) := by
    rw [← Complex.exp_add]; ring_nf
  rw [← hexp]
  ring

end AuxSetup




end Matveev
