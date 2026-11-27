import Matveev.MatveevConstants
import Matveev.DiscBound
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Theorem 2.1 in the irreducible case ([M] §§8–20) — planned

Blueprint M6c (`docs/blueprint/m6c.md`). In [M] §7, the linear form `Λ = Σ b_j ln α_j` is
*reducible* if `b` lies in the `ℚ`-span of `r < n` independent vectors `Z_i ∈ ℤⁿ` whose
weighted sum-norms `‖Z_i‖_A = Σ_j |Z_{i,j}| A_j` satisfy
`∏ ‖Z_i‖_A ≤ ½ (4e²)^{n−r} A₁ ⋯ Aₙ` ((7.2), (7.3); `Reducible`). A reducible form is handled
by induction (Lemma 7.1, `Matveev/Thm21.lean`).

`matveev_irreducible_core` is the remaining case. It is **a planned `sorry`** (steps M6c2–M6c7: the
auxiliary functions, Siegel's lemma, extrapolation, division of the argument and the zero
estimate, [M] §§8–20). Its hypotheses are what the reductions of `Matveev/Thm21.lean` provide:

* Masser's discriminant bound (`DiscBound`, [M] Lemma 14.1), which holds for `K = ℚ(α)`
  (`Matveev/ReduceField.lean` reduces to it);
* real logarithms when `χ = 1` ([M] §3). Theorem 2.1 assumes them; when `σ(K) ⊄ ℝ` but
  `σ(ℚ(α)) ⊆ ℝ`, `Matveev/ReduceField.lean` works over `ℚ(α, i)` instead;
* `n ≥ 2` and `b_{j₀} ≠ 0`;
* the Liouville reduction `0.99·C(n) C₀ W₀ D² Ω ≤ n B A_{j₀}` ([M]'s (6.1); it gives (6.2) and
  (6.3), which fail with the factor `2n` in place of `n/0.99`);
* irreducibility.
-/

open NumberField Height Real

namespace Matveev

/-- [M] (7.2)–(7.3): `b` lies in the `ℚ`-span of `r < n` independent integer vectors `Z_i`
with `∏_i ‖Z_i‖_A ≤ ½ (4e²)^{n−r} ∏_j A_j`. -/
def Reducible {ι : Type*} [Fintype ι] (b : ι → ℤ) (A : ι → ℝ) : Prop :=
  ∃ (r : ℕ) (Z : Fin r → ι → ℤ), r < Fintype.card ι ∧ LinearIndependent ℤ Z ∧
    (∃ (m₀ : ℤ) (m : Fin r → ℤ), m₀ ≠ 0 ∧ m₀ • b = ∑ i, m i • Z i) ∧
    ∏ i, (∑ j, |(Z i j : ℝ)| * A j) ≤ 1 / 2 * (4 * exp 1 ^ 2) ^ (Fintype.card ι - r) * ∏ j, A j

/-- 🔶 **Theorem 2.1 in the irreducible case, for `K = ℚ(α)`** (planned `sorry`, M6c2–M6c7; see
the module docstring). The general case is `matveev_irreducible` (`Matveev/ReduceField.lean`). -/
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
  sorry

end Matveev
