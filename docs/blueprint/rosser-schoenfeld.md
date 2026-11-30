# Removing the cited Rosser–Schoenfeld bound: options and plan

Feasibility study of 2026-11-30. Nothing here is proved in Lean yet. Target:
`rosser_schoenfeld_psi`, `ψ(n) ≤ 1.03883 n` (`Matveev/Cited/RosserSchoenfeld.lean`).

## Existing proof

[teorth/IEANTN](https://github.com/teorth/IEANTN), `RosserSchoenfeld1962.v1` (Apache-2.0; solution by
Akula, a port of `RS_prime.theorem_12` from hakonlonmo's PNT+ fork). The verification run of
2026-11-02 succeeded. We read it; we did not build it.

* `0 < x ≤ 500000`: kernel-checked tables (about 4.3 MB).
* `x ≥ 500000`: `ψ(x) ≤ 1.021 x + ψ(x/60)`, from a Chebyshev-type weight function `w` on 134
  divisors of `360360`, with `Σ w(d)/d = 0` and `E(y) = Σ w(d)⌊y/d⌋ ≥ 0`, `≥ 1` on `[1, 60)`. The
  period check is another 1.1 MB of tables. Then strong induction.
* The rest is about 60 KB. LeanCert is imported by two files (`Small`, `KernelLogs`), for `x ≤ 600` and
  for six logarithms.

## Options

* **A. Depend on it.** It is on Lean v4.34.0-rc2 and we are on v4.36.0. It also brings LeanCert and
  IEANTN as dependencies. Not recommended.
* **B. Vendor a port.** 5.5 MB, of which 5.4 MB are tables, and memory intensive to build.
* **C. Our own proof, with their weights (credited).** Replace the tables by computation. Recommended.

## Plan for C

1. **Finite part, `n ≤ N`, without tables.** For a block `(b, b']` and `A = ∏_{p ≤ √N} p`, multiply the
   `n` with `gcd(n, A) = 1`. Every prime in the block is kept, so this bounds `θ(b') − θ(b)` from
   above. Mathlib's Costa-Pereira inequality (`psi_sub_theta_le_psi_add_psi_add_psi`) bounds `ψ − θ`.
   Take the logarithm only of the accumulated product (`log M ≤ (log₂ M + 1) log 2`), so the error is
   at most `log 2` in total, not per block. Below about 500 check directly.
   * Tested in Python: with `N = 500000` and starting at 2000, 149 checkpoints are enough, and the
     filter is exact (compared with a sieve). Starting at 500 works up to 60000.
   * Tested in Lean: 16 lemmas of 4096 numbers each, by `decide +kernel`, take about 5 s in total.
     Only the bit length of the product was checked there.
   * ⚠ Keep the lemmas small (`2^12`). One lemma with `2^16` numbers or more did not finish, and one
     with `2^19` reached 10 GB of memory.
   * Stripping whole blocks by `gcd(∏ n, A^k)` does **not** work: `2p` leaves `p`.
2. **Recurrence.** `ψ(x) − ψ(x/60) ≤ Σ w(d) log⌊x/d⌋!`, with Stirling bounds for the factorials. For
   their weights: `Σ|w| = 169.13`, `−Σ w(d) log d/d = 1.01546`. With the error `log(x/d) + 1` per
   factorial (checked numerically only), the induction closes for `x ≥ 200000`, barely, and with room
   for `x ≥ 300000`. So take `N = 300000`.
3. **Period check**, `0 ≤ E(n)` for `n < 360360`. Not tested. `E(n) − E(n−1) = Σ_{d ∣ n} w(d)` depends
   only on `gcd(n, 360360)`, so a running sum with a table over the 192 divisors should do. By
   symmetry (`E(M−1−n) = −Σw − E(n)`), half a period with `0 ≤ E ≤ −Σw` is enough. A smaller weight
   function would help; a small search found none better than Chebyshev's (`1.1056`).

The main uncertainty is step 3.
