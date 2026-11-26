import Matveev.InitialAux

/-!
# The auxiliary functions for general `s` ([M] §§9, 17)

Blueprint M6c4c, item 2. `AuxSetup` bundles the fixed data of the irreducible case: the
parameters `P`, the field data `σ, α, ℓ`, the coefficients `b` with the distinguished index `j₀`
([M]'s `n`), the set `𝓛₀ ∋ v₀`, and the coefficients `p(l₀, l)` of the auxiliary function (from
`Valid.initial_aux`).

For `s ≤ S` the multipowers are `L_s = 2^{−s}𝓛₀ ∩ (𝓜ₙ + v_s)`. The coefficient of `2^{−s}l`
is `p(l₀, l)` ([M] §9: "this enables us to avoid renumbering the `p(l')`"). We sum over all
`(l₀, l) ∈ [0, L₀] × 𝓛₀` and keep the terms with `λ = 2^{−s}(l − v₀) ∈ 𝓜ₙ` (`inLs`).
* `phiS s x m ∈ K`: [M]'s `Φ_s(x, m̃')` (9.8)–(9.9), for `x ∈ ℤ`. It has the binomial
  differential part `Δ(Nχ̃(λ − w), m̃)`, the polynomial part `d₀ Δ^{[m₀]}(2^{S−s}x, l₀, H)` and the
  exponential part `ᾱ^{xλ}`. For `s = 0` it is the sum of `Valid.initial_aux` (`phiS_zero`).
* `beta λ = Σ_j λ_jℓ_j − λ_{j₀}Λ/b_{j₀}`: the exponent after the substitution (9.4), with
  `Λ = Σ_j b_jℓ_j`. Note `b_{j₀}·beta λ = Σ_{j≠j₀} χ̃_j(λ)ℓ_j`.
-/

open Real Finset Height

namespace Matveev

set_option maxHeartbeats 1000000 in -- the structure with dependent fields elaborates slowly
/-- The fixed data of the irreducible case (see the module docstring). -/
structure AuxSetup (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]
    [DecidableEq ι] where
  P : MData
  hP : P.Valid
  σ : K →+* ℂ
  α : ι → K
  ℓ : ι → ℂ
  hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)
  hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0
  b : ι → ℤ
  j₀ : ι
  hb : b j₀ ≠ 0
  v₀ : ι → ℝ
  L₀ : Finset (ι → ℝ)
  hL₀ : ∀ l ∈ L₀, l - v₀ ∈ fracMult σ α ℓ
  p : Fin (P.L0 + 1) × {l // l ∈ L₀} → K

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : AuxSetup K ι)

/-- The lattice `𝓜ₙ`. -/
abbrev lat : AddSubgroup (ι → ℝ) := fracMult A.σ A.α A.ℓ

/-- `λ = 2^{−s}l − v_s`, `v_s = 2^{−s}v₀`. -/
noncomputable def lam (s : ℕ) (l : {l // l ∈ A.L₀}) : ι → ℝ :=
  ((2 : ℝ) ^ s)⁻¹ • l.1 - ((2 : ℝ) ^ s)⁻¹ • A.v₀

/-- `2^{−s}l ∈ L_s`, i.e. `λ ∈ 𝓜ₙ`. -/
def inLs (s : ℕ) (l : {l // l ∈ A.L₀}) : Prop := A.lam s l ∈ A.lat

/-- `Λ = Σ_j b_jℓ_j`. -/
noncomputable def Lam : ℂ := ∑ j, (A.b j : ℂ) * A.ℓ j

/-- `λ·ℓ = Σ_j λ_jℓ_j`. -/
noncomputable def dot (t : ι → ℝ) : ℂ := ∑ j, (t j : ℂ) * A.ℓ j

/-- The substituted exponent `β(λ) = λ·ℓ − λ_{j₀}Λ/b_{j₀}` of (9.4). -/
noncomputable def beta (t : ι → ℝ) : ℂ := A.dot t - (t j₀ : ℂ) * A.Lam / A.b A.j₀
  where j₀ := A.j₀

/-- The coefficient of `p(l₀, l)` in `Φ_s(x, m)` (zero unless `2^{−s}l ∈ L_s`). -/
noncomputable def coeffS (s : ℕ) (x : ℤ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    K := by
  classical
  exact if h : A.inLs s u.2 then
    algebraMap ℚ K (polyPart A.P.H A.hP.one_le_H A.P.L0 (A.P.S - s) (m A.j₀) u.1 x *
        binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
          (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m) *
      expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h x)
  else 0

/-- **`Φ_s(x, m̃')`** ([M] (9.8)–(9.9)), for `x ∈ ℤ`. -/
noncomputable def phiS (s : ℕ) (x : ℤ) (m : ι → ℕ) : K :=
  ∑ u, A.coeffS s x m u * A.p u

lemma lam_zero (l : {l // l ∈ A.L₀}) : A.lam 0 l = l.1 - A.v₀ := by simp [lam]

lemma inLs_zero (l : {l // l ∈ A.L₀}) : A.inLs 0 l := by
  rw [inLs, lam_zero]; exact A.hL₀ l.1 l.2

/-- `Φ₀(x, m)` is the sum of `Valid.initial_aux`: so `initial_aux` gives the base case of the
induction. -/
lemma phiS_zero (x : ℤ) (m : ι → ℕ) :
    A.phiS 0 x m = ∑ u, coeff A.P.H A.hP.one_le_H A.P.L0 A.P.S A.b A.j₀ A.v₀ A.L₀ A.hL₀ A.hN x m u *
      A.p u := by
  unfold phiS
  refine sum_congr rfl fun u _ ↦ ?_
  congr 1
  unfold coeffS coeff
  simp only [A.inLs_zero u.2, ↓reduceDIte]
  have e1 : ((2 : ℝ) ^ 0)⁻¹ • u.2.1 = u.2.1 := by simp
  have e2 : ((2 : ℝ) ^ 0)⁻¹ • A.v₀ = A.v₀ := by simp
  have hk : kInt (l := ((2 : ℝ) ^ 0)⁻¹ • u.2.1) (v₀ := ((2 : ℝ) ^ 0)⁻¹ • A.v₀)
      (A.inLs_zero u.2) A.hN = kInt (A.hL₀ u.2.1 u.2.2) A.hN :=
    kInt_congr e1 e2 _ _ A.hN
  have he : expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ (A.inLs_zero u.2) x) =
      expVec A.σ A.α A.ℓ A.v₀ A.L₀ A.hL₀ x u.2 := by
    unfold expVec
    exact expPart_congr (by rw [show A.lam 0 u.2 = u.2.1 - A.v₀ from A.lam_zero u.2]) _ _
  rw [hk, he]
  rfl

/-! ### The complex functions -/

/-- The term of `u = (l₀, l)` in the complex functions, with exponential factor `E`:
`σ(p(l₀, l)) d₀(m₀) Δ^{[m₀]}(2^{S−s}z, l₀, H) Δ(Nχ̃(λ − w), m̃) E` (zero unless `2^{−s}l ∈ L_s`). -/
noncomputable def term (s : ℕ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (z E : ℂ) :
    ℂ := by
  classical
  exact if h : A.inLs s u.2 then
    A.σ (A.p u) * (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) *
      (Polynomial.hasseDeriv (m A.j₀) (genBinom ℂ A.P.H u.1)).eval ((2 : ℂ) ^ (A.P.S - s) * z) *
      ((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
          (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℂ) * E
  else 0

/-- The function with the true exponentials, `z ↦ Σ_u term(z, e^{z λ·ℓ})`. Its values at
integers are `σ(Φ_s(x, m))` (`sigma_phiS`). -/
noncomputable def strue (s : ℕ) (m : ι → ℕ) (z : ℂ) : ℂ :=
  ∑ u, A.term s m u z (Complex.exp (z * A.dot (A.lam s u.2)))

/-- **The substituted function** `Ψ_s(z, m)` ((9.10)): `z ↦ Σ_u term(z, e^{zβ(λ)})`. -/
noncomputable def psi (s : ℕ) (m : ι → ℕ) (z : ℂ) : ℂ :=
  ∑ u, A.term s m u z (Complex.exp (z * A.beta (A.lam s u.2)))

/-- **`σ(Φ_s(x, m)) = Σ_u term(x, e^{x λ·ℓ})`** for `x ∈ ℤ`. -/
lemma sigma_phiS (s : ℕ) (x : ℤ) (m : ι → ℕ) : A.σ (A.phiS s x m) = A.strue s m x := by
  classical
  unfold phiS strue
  rw [map_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  unfold coeffS term
  by_cases h : A.inLs s u.2
  · simp only [h, ↓reduceDIte, map_mul]
    rw [← expPart_exp]
    have hpoly : ((polyPart A.P.H A.hP.one_le_H A.P.L0 (A.P.S - s) (m A.j₀) u.1 x : ℚ) : ℂ) =
        (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) *
          (Polynomial.hasseDeriv (m A.j₀) (genBinom ℂ A.P.H u.1)).eval
            ((2 : ℂ) ^ (A.P.S - s) * (x : ℂ)) := by
      rw [polyPart]; push_cast; rw [hasse_genBinom_cast]; push_cast; ring_nf
    have hexp : Complex.exp (∑ j, (((x • A.lam s u.2) j : ℝ) : ℂ) * A.ℓ j) =
        Complex.exp ((x : ℂ) * A.dot (A.lam s u.2)) := by
      congr 1
      unfold dot
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      simp [Pi.smul_apply, zsmul_eq_mul]; ring
    have hσ : ∀ q : ℚ, A.σ (algebraMap ℚ K q) = (q : ℂ) := fun q ↦ by
      rw [eq_ratCast (algebraMap ℚ K) q, map_ratCast]
    rw [hσ, hσ, hpoly, hexp]
    ring
  · simp [h]

end AuxSetup

end Matveev
