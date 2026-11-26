import Matveev.FracMult
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cited: Blichfeldt's theorem, counting form ([M] §10)

📌 **Cited, not proved.** Blichfeldt's theorem (Cassels, *An introduction to the geometry of
numbers*, Ch. 3, Theorem 1; [M] §10 cites it as [7]). Let `Λ ⊆ ℝⁿ` be a lattice of covolume `d`
and `S` a bounded measurable set. Then some translate `Λ + v₀` meets `S` in at least `vol(S)/d`
points.

Here `Λ ⊇ ℤⁿ` has finite index `N = [Λ : ℤⁿ]`, so `d = 1/N` and the bound is `N vol(S)`. [M]
states it with a strict `>`; the `≥` form suffices for §10, where it gives
`|L₀| ≥ (½nη)^{−κ}(N/Ω) Lⁿ`.

This is a classical result and a candidate to prove later. Mathlib has the fundamental domain
`ZSpan.isAddFundamentalDomain` and the first moment method `exists_setLAverage_le`. Averaging
the counting function over `[0, 1)ⁿ` and over the `N` cosets of `ℤⁿ` in `Λ` gives it.
-/

open MeasureTheory

namespace Matveev

/-- 📌 **Blichfeldt** (counting form; cited, see the module docstring). -/
theorem blichfeldt_count {ι : Type*} [Fintype ι] (Λ : AddSubgroup (ι → ℝ))
    (hΛ : intLattice ι ≤ Λ) (hN : (intLattice ι).relIndex Λ ≠ 0) (S : Set (ι → ℝ))
    (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) :
    ∃ (v₀ : ι → ℝ) (P : Finset (ι → ℝ)), (↑P ⊆ S) ∧ (∀ p ∈ P, p - v₀ ∈ Λ) ∧
      ((intLattice ι).relIndex Λ : ENNReal) * volume S ≤ P.card := by
  sorry

end Matveev
