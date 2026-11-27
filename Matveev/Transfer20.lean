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

end AuxSetup

end Matveev
