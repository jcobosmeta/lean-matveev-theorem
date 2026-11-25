import Matveev.Baker.SiegelCh3
import Matveev.Baker.SizeBox3
import Matveev.ApproxSchwarz

/-!
# Extrapolation of small values (Baker, Ch. 3, Lemma 6), explicit step

Blueprint C8, first part. In Chapter 3 the auxiliary function is only *small* at the
interpolation points. We carry an *exact* invariant instead: the algebraic proxies vanish,

`ProxVanish R T`: `ξ_{m₀, m}(l) = 0` for `1 ≤ l ≤ R`, `m₀ + Σ m ≤ T`.

Then at those points `f_{m₀, m}(l)` equals its proxy error, which is at most some `ε` depending
only on `|ℓ̃ₙ − ℓₙ|`, not on the step. **One step** (`proxVanish_step`):

1. `|f_{m'}(r)| ≤ ε` at the old points `r ≤ R₀` for `|m'| ≤ T` (proxies vanish, error `≤ ε`);
2. hence `|f_m^{(k)}(r)| ≤ (N+1)^s ε` for `k < s`, `|m| ≤ T'`, `s + T' ≤ T`
   (`norm_iteratedDeriv_fG_le`);
3. the Schwarz lemma with approximate zeros (`norm_le_of_approx_zeros`) at the `R₀` points gives
   `|f_m(l)| ≤ (M + E)(2ρ/(R − ρ))^{R₀ s} + E` at the new points `l ≤ R₁ ≤ ρ`, with
   `E = (N+1)^s ε · s R₀ (8R)^{s R₀}`;
4. if a new proxy were nonzero, the Liouville-type hypothesis `hlower` says
   `|∏ ℓ^m| |σ ξ| > (M + E)(2ρ/(R−ρ))^{R₀ s} + E + ε`, contradicting
   `|∏ ℓ^m| |σ ξ| ≤ |f_m(l)| + ε`. So the new proxies vanish too: `ProxVanish R₁ T'`.
-/

open Metric Finset

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N)

/-- All the Chapter 3 proxies vanish at `1 ≤ l ≤ R`, `m₀ + Σ m ≤ T`. -/
def ProxVanish (La L h : ℕ) (p : Idx3 N → ℤ) (R T : ℕ) : Prop :=
  ∀ l m₀ (m : Fin N → ℕ), 1 ≤ l → l ≤ R → m₀ + ∑ r, m r ≤ T →
    A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l = 0

variable {A}

lemma ProxVanish.mono {La L h : ℕ} {p : Idx3 N → ℤ} {R T R' T' : ℕ}
    (hv : A.ProxVanish La L h p R T) (hR : R' ≤ R) (hT : T' ≤ T) :
    A.ProxVanish La L h p R' T' :=
  fun l m₀ m h1 h2 hm ↦ hv l m₀ m h1 (h2.trans hR) (hm.trans hT)

/-- The integer points `1, …, R₀`, as complex numbers, are `1`-separated. -/
lemma separated_natPoints (R₀ : ℕ) :
    Matveev.Separated ((Icc 1 R₀).image fun r : ℕ ↦ (r : ℂ)) := by
  intro a ha b hb hab
  obtain ⟨r₁, -, rfl⟩ := mem_image.mp ha
  obtain ⟨r₂, -, rfl⟩ := mem_image.mp hb
  have hne : (r₁ : ℤ) - r₂ ≠ 0 := by
    intro h; apply hab; congr 1; omega
  have : ((r₁ : ℂ) - r₂) = (((r₁ : ℤ) - r₂ : ℤ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hne

variable {σ : K →+* ℂ} {ℓ : Fin N → ℂ}

/-- **Baker's Chapter 3 Lemma 6, one step, explicit form.** -/
theorem proxVanish_step {La L h : ℕ} {p : Idx3 N → ℤ} {R₀ R₁ T T' s : ℕ}
    (hvan : A.ProxVanish La L h p R₀ T) (hs : s + T' ≤ T) {ρ R M ε : ℝ} (hρ : 0 < ρ)
    (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hR₁ρ : (R₁ : ℝ) ≤ ρ) (hρR : 3 * ρ < R) (hR1 : 1 ≤ R) (hM : 1 ≤ M)
    (hε : 0 ≤ ε)
    (hbound : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T' → ∀ z ∈ closedBall (0 : ℂ) R,
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m z‖ ≤ M)
    (herr : ∀ l : ℕ, l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T →
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m l -
        (∏ r, ℓ r ^ m r) * σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ ≤ ε)
    (hlower : ∀ l : ℕ, R₀ < l → l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T' →
      A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l ≠ 0 →
      (M + ((N : ℝ) + 1) ^ s * ε * (s * R₀) * (8 * R) ^ (s * R₀)) *
          (2 * ρ / (R - ρ)) ^ (R₀ * s) + ((N : ℝ) + 1) ^ s * ε * (s * R₀) * (8 * R) ^ (s * R₀) +
          ε < ‖∏ r, ℓ r ^ m r‖ * ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖) :
    A.ProxVanish La L h p R₁ T' := by
  classical
  intro l m₀ m hl1 hlR₁ hm
  rcases le_or_gt l R₀ with hlR₀ | hlR₀
  · exact hvan l m₀ m hl1 hlR₀ (by omega)
  by_contra hne
  set f := (A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3
  -- the points
  set Z : Finset ℂ := (Icc 1 R₀).image fun r : ℕ ↦ (r : ℂ) with hZ
  have hcard : Z.card = R₀ := by
    rw [hZ, card_image_of_injective _ Nat.cast_injective, Nat.card_Icc, Nat.add_sub_cancel]
  -- small values and derivatives at the old points
  have hsmall0 : ∀ r : ℕ, 1 ≤ r → r ≤ R₀ → ∀ m₀' (m' : Fin N → ℕ), m₀' + ∑ i, m' i ≤ T →
      ‖f m₀' m' r‖ ≤ ε := by
    intro r hr1 hrR m₀' m' hm'
    have h := herr r (by omega) m₀' m' hm'
    rwa [hvan r m₀' m' hr1 hrR hm', map_zero, mul_zero, sub_zero] at h
  have hsmall : ∀ a ∈ Z, ∀ k < s, ‖iteratedDeriv k (f m₀ m) a‖ ≤ ((N : ℝ) + 1) ^ s * ε := by
    intro a ha k hk
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
    rw [mem_Icc] at hr
    have h := (A.toData σ ℓ).norm_iteratedDeriv_fG_le (box3 N La L) (fun i ↦ (p i : ℂ))
      (F3 ℂ h) lam3 (z := r) (T := T) (ε := ε) (hsmall0 r hr.1 hr.2) k m₀ m (by omega)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hε)
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hk.le
  -- the approximate Schwarz lemma at the new point `l`
  have hZρ : ∀ a ∈ Z, ‖a‖ ≤ ρ := fun a ha ↦ by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
    rw [mem_Icc] at hr
    rw [Complex.norm_natCast]
    exact (Nat.cast_le.mpr hr.2).trans hR₀ρ
  have hlρ : ‖(l : ℂ)‖ ≤ ρ := by
    rw [Complex.norm_natCast]; exact (Nat.cast_le.mpr hlR₁).trans hR₁ρ
  have hfl := norm_le_of_approx_zeros ((A.toData σ ℓ).differentiable_fG _ _ _ _ m₀ m)
    (separated_natPoints R₀) (s := s) (mul_nonneg (by positivity) hε) hρ hρR hR1 hM hZρ hsmall
    (hbound m₀ m hm) hlρ
  rw [hcard] at hfl
  -- the proxy error at `l`
  have herrl := herr l hlR₁ m₀ m (by omega)
  have hlow := hlower l hlR₀ hlR₁ m₀ m hm hne
  have htri : ‖∏ r, ℓ r ^ m r‖ * ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ ≤
      ‖f m₀ m l‖ + ε := by
    rw [← norm_mul]
    have := norm_sub_norm_le ((∏ r, ℓ r ^ m r) * σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l))
      (f m₀ m l)
    rw [norm_sub_rev] at this
    linarith
  linarith

/-- The `ℂ`-factors are the images of the `K`-factors. -/
lemma F3_map [CharZero K] (σ : K →+* ℂ) (h : ℕ) :
    (fun i : Idx3 N ↦ (F3 K h i).map σ) = F3 ℂ h := by
  funext i
  exact map_bakerF σ h i.1 (i.2.1 + 1)

/-- **The proxy error, explicitly** (blueprint C8b). With the data bounded by `B ≥ 1`,
`|p| ≤ P` on the box, `|ℓ̃ₙ − ℓₙ| ≤ δ'` and `l L δ' ≤ 1`:
`|f_{m₀, m}(l) − (∏ ℓ^m) σ(ξ)| ≤ #box · P · S_l · 2e · l L δ'`, where `S_l` is the size bound of
one term on `|z| ≤ l` (`norm_termG_box3_le`). -/
theorem norm_fG_box3_sub_proxy_le [CharZero K] {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    {La L h : ℕ} {B P δ' : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (p : Idx3 N → ℤ)
    (hp : ∀ i ∈ box3 N La L, ((p i).natAbs : ℝ) ≤ P) {T m₀ : ℕ} {m : Fin N → ℕ}
    (hm : m₀ + ∑ r, m r ≤ T) (l : ℕ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hsmall : (l : ℝ) * L * δ' ≤ 1) :
    ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m l -
        (∏ r, ℓ r ^ m r) * σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ ≤
      (box3 N La L).card * (P * ((m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈(l : ℝ)⌉₊ + La + h + 1) * (L + 1)) * (2 * (L + 1) * B ^ 2) ^ T *
        Real.exp (2 * (N + 1) * (L + 1) * B ^ 2 * l)) * (2 * Real.exp 1 * (l * L * δ'))) := by
  set Λ' := (σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn
  set St : ℝ := (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
    2 ^ ((⌈(l : ℝ)⌉₊ + La + h + 1) * (L + 1)) * (2 * (L + 1) * B ^ 2) ^ T *
    Real.exp (2 * (N + 1) * (L + 1) * B ^ 2 * l) with hSt
  have hδ0 : 0 ≤ δ' := (norm_nonneg _).trans hΛ
  have hz : ∀ i ∈ box3 N La L, ‖(l : ℂ) * (lam3 i).2 * Λ'‖ ≤ l * L * δ' := fun i hi ↦ by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, -, hlamn⟩ := mem_box.mp hi2
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    gcongr
    · exact_mod_cast hlamn
  have herr := norm_fG_natCast_sub_le (box3 N La L) p (F3 K h) lam3 hℓ hℓn m₀ m l
    (fun i hi ↦ (hz i hi).trans hsmall)
  rw [F3_map σ h] at herr
  refine herr.trans ?_
  have hterm : ∀ i ∈ box3 N La L,
      ‖(p i : ℂ)‖ * ‖(∏ r, ℓ r ^ m r) * σ (A.τG (F3 K h) lam3 i m₀ m l)‖ *
      (2 * ‖(l : ℂ) * (lam3 i).2 * Λ'‖) ≤ P * St * (2 * Real.exp 1 * (l * L * δ')) := by
    intro i hi
    have hT := termG_natCast_eq (F3 K h) lam3 hℓ hℓn i m₀ m l
    rw [F3_map σ h] at hT
    -- `(∏ ℓ^m) σ(τ_i) = term_i(l) · e^{−z_i}`
    have hX : (∏ r, ℓ r ^ m r) * σ (A.τG (F3 K h) lam3 i m₀ m l) =
        (A.toData σ ℓ).termG (F3 ℂ h) lam3 i m₀ m l *
          Complex.exp (-((l : ℂ) * (lam3 i).2 * Λ')) := by
      rw [hT, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    have hsize := (A.toData σ ℓ).norm_termG_box3_le (h := h) hB hβc hβ₀c hℓc hm
      (Nat.cast_nonneg l) (z := (l : ℂ)) (by rw [Complex.norm_natCast]) hi
    have hexp : ‖Complex.exp (-((l : ℂ) * (lam3 i).2 * Λ'))‖ ≤ Real.exp 1 :=
      (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by
        rw [norm_neg]; exact (hz i hi).trans hsmall))
    have hpi : ‖(p i : ℂ)‖ ≤ P := by
      rw [Complex.norm_intCast]
      have := hp i hi
      rwa [Nat.cast_natAbs, Int.cast_abs] at this
    rw [hX, norm_mul]
    have hzi := hz i hi
    have hP0 : 0 ≤ P := (norm_nonneg _).trans hpi
    have hSt0 : 0 ≤ St := by positivity
    have hPS : 0 ≤ P * (St * Real.exp 1) := mul_nonneg hP0 (mul_nonneg hSt0 (Real.exp_pos 1).le)
    calc ‖(p i : ℂ)‖ * (‖(A.toData σ ℓ).termG (F3 ℂ h) lam3 i m₀ m l‖ *
          ‖Complex.exp (-((l : ℂ) * (lam3 i).2 * Λ'))‖) * (2 * ‖(l : ℂ) * (lam3 i).2 * Λ'‖)
        ≤ P * (St * Real.exp 1) * (2 * (l * L * δ')) := by gcongr
      _ = P * St * (2 * Real.exp 1 * (l * L * δ')) := by ring
  calc ∑ i ∈ box3 N La L, ‖(p i : ℂ)‖ * ‖(∏ r, ℓ r ^ m r) * σ (A.τG (F3 K h) lam3 i m₀ m l)‖ *
        (2 * ‖(l : ℂ) * (lam3 i).2 * Λ'‖)
      ≤ ∑ _i ∈ box3 N La L, P * St * (2 * Real.exp 1 * (l * L * δ')) := sum_le_sum hterm
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end Matveev.Baker.AlgData
