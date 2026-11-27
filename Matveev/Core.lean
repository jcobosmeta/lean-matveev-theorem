import Matveev.Setup7b
import Matveev.Chain20
import Matveev.SmallOmega
import Matveev.Assembly20

/-!
# Theorem 2.1 in the irreducible case ([M] §§8–20)

Blueprint M6c7b9. `matveev_irreducible_core` follows from the setup (`exists_setup`: the data
`S : AuxSetup K ι`, `S.Hyp A`, `p ≠ 0`, `‖p‖_𝒬 ≤ e^{nε₁G}`, `|𝓛₀| ≤ X + 1`, `κ_σ = χ`, and
(17.1) at `(0, 0)`) and `matveev_irreducible_main`.

`matveev_irreducible_main` argues by contradiction: if `ln|Λ| ≤ −C(n)C₀W₀D²Ω`, then (12.1)
holds (`Valid.lam_bound`), so (17.1) holds at `(s, n)` for every `s ≤ S` (`Hyp.van_chain`).

The small-`ω` case `C₀ω < e^{−3}n²c₁/3` is impossible (`Hyp.small_omega_false`, M6c7d).
🔶 `matveev_irreducible_large` is **the planned `sorry`** of M6c7e–f: under (20.1), Prop. 19.2
applies, and (20.3) with `g(ν) ≤ ½(4e²)^{n−ν}` contradicts irreducibility.
-/

open NumberField Height Real Finset

namespace Matveev

/-- 🔶 **The contradiction for (20.1)** (planned `sorry`, M6c7e–f; see the module docstring). -/
theorem matveev_irreducible_large {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S : AuxSetup K ι) (A : ι → ℝ) (hS : S.Hyp A) (hp : S.p ≠ 0)
    (hLp : log (wLen (fun u ↦ (S.P.qw u)⁻¹) S.p) ≤ S.P.D * (S.P.n * S.P.e1 * S.P.G))
    (hL₀c : (S.L₀.card : ℝ) ≤ S.P.Xc + 1) (hκ : S.kapSigma = S.P.κ)
    (hind : LinearIndependent ℤ S.ℓ) (hreal : S.P.κ = 1 → ∀ j, (S.ℓ j).im = 0)
    (hΩ : S.P.Ω = ∏ j, A j)
    (hL : 0.99 * (Cn S.P.n S.P.κ * C0 S.P.n S.P.D * W0 S.P.B S.P.D * S.P.D ^ 2 * S.P.Ω) ≤
      S.P.n * (S.P.B * A S.j₀))
    (hirr : ¬ Reducible S.b A)
    (hpv : ∃ u : Fin (S.P.L0 + 1) × {l // l ∈ S.L₀}, u.2.1 = S.v₀ ∧ S.p u ≠ 0)
    (hΛ : log ‖S.Lam‖ ≤ -(Cn S.P.n S.P.κ * C0 S.P.n S.P.D * W0 S.P.B S.P.D * S.P.D ^ 2 * S.P.Ω))
    (hchain : ∀ s ≤ S.P.S, S.Van s S.P.n)
    (h201 : Real.exp (-3) * (S.P.n : ℝ) ^ 2 * S.P.c1 / 3 ≤ S.P.C0N * S.P.om) : False := by
  sorry

/-- **The contradiction**: the small-`ω` case (`Hyp.small_omega_false`, M6c7d) and (20.1). -/
theorem matveev_irreducible_contra {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S : AuxSetup K ι) (A : ι → ℝ) (hS : S.Hyp A) (hp : S.p ≠ 0)
    (hLp : log (wLen (fun u ↦ (S.P.qw u)⁻¹) S.p) ≤ S.P.D * (S.P.n * S.P.e1 * S.P.G))
    (hL₀c : (S.L₀.card : ℝ) ≤ S.P.Xc + 1) (hκ : S.kapSigma = S.P.κ)
    (hind : LinearIndependent ℤ S.ℓ) (hreal : S.P.κ = 1 → ∀ j, (S.ℓ j).im = 0)
    (hΩ : S.P.Ω = ∏ j, A j)
    (hL : 0.99 * (Cn S.P.n S.P.κ * C0 S.P.n S.P.D * W0 S.P.B S.P.D * S.P.D ^ 2 * S.P.Ω) ≤
      S.P.n * (S.P.B * A S.j₀))
    (hirr : ¬ Reducible S.b A)
    (hpv : ∃ u : Fin (S.P.L0 + 1) × {l // l ∈ S.L₀}, u.2.1 = S.v₀ ∧ S.p u ≠ 0)
    (hΛ : log ‖S.Lam‖ ≤ -(Cn S.P.n S.P.κ * C0 S.P.n S.P.D * W0 S.P.B S.P.D * S.P.D ^ 2 * S.P.Ω))
    (hchain : ∀ s ≤ S.P.S, S.Van s S.P.n) : False := by
  by_cases hsmall : S.P.C0N * S.P.om < Real.exp (-3) * (S.P.n : ℝ) ^ 2 * S.P.c1 / 3
  · exact hS.small_omega_false hpv (hchain S.P.S le_rfl) hsmall
  · push Not at hsmall
    exact matveev_irreducible_large S A hS hp hLp hL₀c hκ hind hreal hΩ hL hirr hpv hΛ hchain
      hsmall

/-- **The irreducible case from the setup**, by contradiction (see the module docstring). -/
theorem matveev_irreducible_main {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S : AuxSetup K ι) (A : ι → ℝ) (hS : S.Hyp A) (hp : S.p ≠ 0)
    (hLp : log (wLen (fun u ↦ (S.P.qw u)⁻¹) S.p) ≤ S.P.D * (S.P.n * S.P.e1 * S.P.G))
    (hL₀c : (S.L₀.card : ℝ) ≤ S.P.Xc + 1) (hκ : S.kapSigma = S.P.κ) (h00 : S.Van 0 0)
    (hind : LinearIndependent ℤ S.ℓ) (hreal : S.P.κ = 1 → ∀ j, (S.ℓ j).im = 0)
    (hΩ : S.P.Ω = ∏ j, A j)
    (hL : 0.99 * (Cn S.P.n S.P.κ * C0 S.P.n S.P.D * W0 S.P.B S.P.D * S.P.D ^ 2 * S.P.Ω) ≤
      S.P.n * (S.P.B * A S.j₀))
    (hirr : ¬ Reducible S.b A)
    (hpv : ∃ u : Fin (S.P.L0 + 1) × {l // l ∈ S.L₀}, u.2.1 = S.v₀ ∧ S.p u ≠ 0) :
    -(Cn S.P.n S.P.κ * C0 S.P.n S.P.D * W0 S.P.B S.P.D * S.P.D ^ 2 * S.P.Ω) < log ‖S.Lam‖ := by
  by_contra hcon
  push Not at hcon
  have h121 := S.hP.lam_bound hcon
  have hchain := hS.van_chain hp hLp hL₀c hκ h121 h00
  exact matveev_irreducible_contra S A hS hp hLp hL₀c hκ hind hreal hΩ hL hirr hpv hcon
    hchain

/-- **Theorem 2.1 in the irreducible case** for `K` with Masser's discriminant bound (for example
`K = ℚ(α)`), from `exists_setup` and `matveev_irreducible_main`. The general case is
`matveev_irreducible` (`Matveev/ReduceField.lean`). -/
theorem matveev_irreducible_core {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (hdisc : DiscBound K α) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0)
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
  classical
  obtain ⟨S, hS, hσ, hα, hℓS, hb, hj₀, hPn, hPκ, hPD, hPB, hPΩ, hp, hLp, hL₀c, hκ, h00, hpv⟩ :=
    exists_setup σ α hdisc ℓ hℓ hind hreal b A hA j₀ hbj₀ B hB1 hBw hn hL
  have hL' : 0.99 * (Cn S.P.n S.P.κ * C0 S.P.n S.P.D * W0 S.P.B S.P.D * S.P.D ^ 2 * S.P.Ω) ≤
      S.P.n * (S.P.B * A S.j₀) := by
    rw [hPn, hPκ, hPD, hPB, hPΩ, hj₀]; exact hL
  have h := matveev_irreducible_main S A hS hp hLp hL₀c hκ h00 (by rw [hℓS]; exact hind)
    (by rw [hPκ, hℓS]; exact hreal) hPΩ hL' (by rw [hb]; exact hirr) hpv
  have hLam : S.Lam = ∑ j, (b j : ℂ) * ℓ j := by
    unfold AuxSetup.Lam; rw [hb, hℓS]
  rw [hLam, hPn, hPκ, hPD, hPB, hPΩ] at h
  exact h

end Matveev
