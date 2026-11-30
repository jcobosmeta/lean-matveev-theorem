# The results that are still cited: sources and plans

Written 2026-11-30, after reading the sources below. **Nothing in this file is formalized**, except what is
marked ✅. Numerical claims are floating-point checks, not proofs.

## Sources

| Key | Paper | Read |
|---|---|---|
| [1] | E. M. Matveev, Izv. Math. 62:4 (1998), 723–772 (part I) | statements, proofs of Lemmas 5.1, 6.2, 9.1 |
| [8] | E. M. Matveev, *On linear and multiplicative relations*, Russian Acad. Sci. Sb. Math. 78:2 (1994), 411–425 (Mat. Sb. 184:4 (1993), 23–40) | pp. 412–423 |
| [5] | E. M. Matveev, *On the successive minima of the extended logarithmic height of algebraic numbers*, Sb. Math. 190:3 (1999), 407–425 | pp. 414–424 |
| [Z] | E. M. Matveev, *A relationship between the Mahler measure and the discriminant of algebraic numbers*, Math. Notes 59:3 (1996), 293–297 (Mat. Zametki 59:3, 415–420, in Russian) | pp. 415–419 |
| [11] | E. M. Matveev, *On algebraic numbers of small logarithmic height*, Moscow Univ. Press (1996), 90–98, in Russian | **not available** |
| [19] | G. Wüstholz, *A new approach to Baker's theorem on linear forms in logarithms III* (1988) | **not available** |

**Agreement with our statements.** [5] Theorem 6.2 (p. 418) is [M] Prop. 5.1. [8] Theorem 2 (p. 413) is [M]
Lemma 4.3, inequality (4.1). [8] Theorem 3 (p. 417) is [M] Lemma 13.1, with the weights, for any rank. No
discrepancy was found. [M] (remark at the end of §22, p. 1268) points out that Theorems 4 and 6 of [8] are
wrong: a factor, the volume of the unit ball, was overlooked. We use neither.

[8] proves Theorem 3 from Minkowski's theorem, by the volumes of the kernel lattice and of a ball. Our proof
(`siegel-131.md`) was found without it and uses the same ideals and Hadamard's inequality, but
Minkowski's theorem on linear forms instead.

## ✅ `matveev_53`: `1/max{D h(α), |ℓ|} ≤ 1.5 D ln(eD)`

**Proved 2026-11-30**: `MahlerDet.lean` (step 3 and 4), `SmallDegree.lean` (degrees 2–4), `MahlerBound.lean` (the
rest). [M] takes it from [11], which we do not have. The proof, with the determinant of [Z] (formula (7), there used for
Theorem 2; the method is due to Dobrowolski and Cantor–Straus):

1. *`α` a root of unity* of order `N`: `|ℓ| ≥ 2π/N` and `φ(N) ≤ D`. Since `N/φ(N) ≤ ω(N) + 1`, this is
   elementary. Numerically the bound holds with a factor 4.7.
2. *`α` not integral, or `1/α` not integral:* `D h(α) ≥ ln 2`.
3. *Otherwise* let `d = deg α ≥ 2` and `M = M(α)`, so `D h(α) = (D/d) ln M`. For a prime `p` with
   `deg α^p = d`, the squared Vandermonde determinant of the `2d` numbers `α_i, α_i^p` is a nonzero integer
   divisible by `Δ² p^{2d}`, with `Δ = |disc ℚ(α)|`, and Hadamard bounds it by
   `(2d)^{2d} M^{2(2d−1)(p+1)}`. So
   `ln M ≥ (d ln(p/(2d)) + ln Δ)/((2d − 1)(p + 1))`.
4. *Choice of `p`.* If `p > d + 1` then `deg α^p = d`. Otherwise `X^p − α^p` is reducible over `ℚ(α^p)`
   (its degree `p` exceeds `d`), so `α = ζγ` with `γ ∈ ℚ(α^p)` and a primitive `p`-th root of unity
   `ζ ∈ ℚ(α)`, and `p − 1 ≤ d`. Bertrand's postulate gives a prime `d + 1 < p ≤ 2d + 2`. This avoids
   the reduction to the set `Ω` in [Z].
5. *Discriminant.* Minkowski's bound `Δ ≥ (d^d/d!)² (π/4)^d` is in Mathlib (`NumberField.abs_discr_ge'`).

6. *The determinant.* In the basis `1, …, X^{d−1}, f, X f, …, X^{d−1} f` (`f` the minimal polynomial) the matrix
   is block triangular, with blocks `σ(x^i)` and `σ(f(x^p) x^{pi})`. Both are bounded below by
   `discr_mul_absNorm_sq_le` (`DiscHeight.lean`), with the ideals `(1)` and `(p)`, since `p ∣ f(x^p)`.
7. *Numerics.* For `d ≥ 7` and every `d + 2 ≤ p ≤ 2d + 2` (`numeric`); `p = 11` for `d = 5, 6`.
8. *`d = 2, 3, 4`.* The determinant method is too weak there (it gives 0.47, 0.71 and 0.86 of the bound).
   Pad the conjugates with `1`s to four numbers. Their elementary symmetric functions are integers with
   `|e₁| ≤ 4`, `|e₂| ≤ 6`, `|e₃| ≤ 4`, `e₄ = ±1`, and their power sums satisfy
   `|t_k − (4 − d)| ≤ d − 1 + M^k`. The kernel checks for each of the 2106 polynomials that either some `t_k`
   (`k ≤ 8`, or `16` for `d = 2`) violates the bound, or `t_{k+120} = t_k`. In the second case `x^120 = 1` by
   Vandermonde. (With `k ≤ 6` the check fails, as it should.)

## `matveev_prop51_index`: (5.1)

[5] proves it completely (§§7–9), and the tools are mostly formalized here already.

1. ✅ *Lemma 7.2* (interpolation determinant, after Laurent): `interp_det` in `Matveev/InterpDet.lean`. Let `x_1, …, x_J` be points of the extended
   logarithmic space, congruent modulo the lattice, giving distinct numbers of `K`. With bounds `X, Y` for
   their coordinates outside and at the place(s) `σ`, and `δ = D/κ`:
   `δ ln J/(J − 1) + 1 + XJ/(J − 1) − ln(2(J − 1)/(JY)) ≥ 0`. The proof: the squared determinant of
   `α_j^{n−T}`, the product formula, Hadamard, and the maximum principle for a function of one variable that
   vanishes to order `J(J − 1)/2` at `0`.
2. *Blichfeldt* (`blichfeldt_count`, proved) gives `J` points in the truncated box, and the volume of the
   truncated box is bounded below by `SectionVolume` (proved).
3. *Finiteness of the index* follows from 1 and 2: `J` is bounded, and a subgroup of infinite index has
   intermediate subgroups of arbitrarily large finite index.
4. *Numerics.* [5] needs `J ≤ max{6, n − 1, δ ln(4.64δ)}`, checked by computer for `J ≤ 20000`. Our (5.1) is
   much weaker (`ln(e^{4+n}D)` in place of `ln(4.64δ)`). With `ϑ = 2` for `κ = 2` and `ϑ = 1` for `κ = 1`,
   `n ≥ 2`, the inequality of 1 fails with a margin for all `n < 60` and all `D < 400` and some large `D`
   tested. So no such computation should be needed.
5. *`n = 1`*: for `κ = 2` as in 4. For `κ = 1` the method is not strong enough for `D ≥ 94`, but the claim
   follows from `matveev_53` applied to a generator of the lattice.

## `matveev_small_relations`: (21.5)

[8] Theorem 2 has a complete proof (pp. 413–415): Minkowski's second theorem for the lattice of relations,
the Cauchy–Binet formula, and Vaaler's theorem that central sections of a cube of volume 1 have volume at
least 1. The volume bound (5.5) uses `matveev_53` and a Euclidean ball ([M] §22). Mathlib v4.36 has
neither Minkowski's second theorem nor Vaaler's. A weaker form of Vaaler's theorem may be enough, because the
constant `4√n (nR)^{r/2}` leaves some room; this has not been examined.

## `matveev_prop192`: the zero estimate

No progress. Baker and Wüstholz, *Logarithmic Forms and Diophantine Geometry* (Cambridge, 2007), have a chapter on
multiplicity estimates (Ch. 5; §5.6 on subgroups of the torus). Only its front matter was seen. [1] avoids a zero estimate, but only under the Kummer condition and with an extra factor
`ln Ω′`. [19] is needed, or another source for the multiplicity estimate on `𝔾ₐ × 𝔾ₘⁿ`.

## Suggested order

1. ✅ Lemma 7.2 of [5].
2. ✅ `matveev_53`.
3. `matveev_prop51_index`, from 1, 2 and what is already proved.
4. `matveev_small_relations`.
5. `matveev_prop192`.
