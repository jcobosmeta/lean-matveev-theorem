import Mathlib.NumberTheory.Chebyshev

/-!
# Cited: the Rosser–Schoenfeld bound for `ψ`

📌 **Cited, not proved.** J. B. Rosser, L. Schoenfeld, *Approximate formulas for some functions of
prime numbers*, Illinois J. Math. 6 (1962), 64–94, Theorem 12: `ψ(x)/x` takes its maximum at
`x = 113`, and `ψ(x) < 1.03883 x` for `x > 0`. Here `ψ` is the Chebyshev function (Mathlib's
`Chebyshev.psi`).

This is the analytic half of [M] Lemma 8.1 (8.2); the algebraic half is proved
(`Matveev/LcmHasse.lean`). It replaces the citation of (8.2) itself (2026-11-30).

Notes.
* We state it at the natural numbers, with `≤`, which is weaker than the source.
* Checked numerically for `1 ≤ n ≤ 5·10⁶` (floating point): the maximum of `ψ(n)/n` is
  `1.0388206`, at `n = 113`, in agreement with the source.
* The bound and the maximum at `113` are as quoted in the TME-EMT survey of explicit estimates; the
  theorem number is as in the PrimeNumberTheoremAnd project. We have not read the paper itself.
* PrimeNumberTheoremAnd (Kontorovich, Tao et al.) states the same bound in Lean, as
  `RS_prime.theorem_12`, with `sorry` (2026-11-30). Its `psi_upper_clean` (`1.11 x`) is too weak.
-/

namespace Matveev

/-- 📌 **Rosser–Schoenfeld**: `ψ(n) ≤ 1.03883 n` (cited; see the module docstring). -/
theorem rosser_schoenfeld_psi (n : ℕ) : Chebyshev.psi n ≤ 1.03883 * n := by
  sorry

end Matveev
