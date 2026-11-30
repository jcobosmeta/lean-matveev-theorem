# Audit of the cited results (2026-11-28)

> **Now 8.** Six of the 14 below have since been proved (rows 1–6), and row 9 is proved from the
> cited Rosser–Schoenfeld bound `ψ(n) ≤ 1.03883 n` (`rosser_schoenfeld_psi`), which replaces it. The independent
> review of 2026-11-28 (`release-review.md` §5) also closed the open notes on row 13.

After M6c7, the only `sorry`s in the repository were the 14 cited 📌 theorems in `Matveev/Cited/`.
All 14 were used on the path to `Matveev/Statement.lean`. A false cited statement would make the
proof vacuous, so each Lean statement was read against its source and checked for edge cases
where the Lean form could say more than the source (empty index sets, `0⁻¹ = 0`, `finprod`
conventions, real versus rational exponents).

**Result: none of the 14 statements was found to be false or stronger than its source.** Three
carry open verification notes, marked ⚠ below. None of these notes points to an actual error.

| # | Theorem (file) | Source | Used in | Verdict |
|---|---|---|---|---|
| 1 | `blichfeldt_count` (Blichfeldt) | Cassels Ch. 3 Thm 1; [M] §10 | `Multipowers` | ✅ **now proved** (`Matveev/BlichfeldtProof.lean`). The `≥` form of a classical theorem. The covolume of `Λ ⊇ ℤⁿ` is `1/[Λ:ℤⁿ]`; `S` bounded, so `P` is finite. Empty `ι`: `P = {0}`. |
| 2 | `logHeight₁_ringHom` (HeightBaseChange) | Bombieri–Gubler 1.5.13 | `Half18b`, `ReduceField` | ✅ **now proved** (`Matveev/HeightBaseChange.lean`). `logHeight₁ = [K:ℚ]·h`, so both sides are `[K:ℚ][L:ℚ]h`. |
| 3 | `wLen_ringHom` (HeightBaseChange) | same | `Phi185` | ✅ **now proved** (`Matveev/WLenBaseChange.lean`). Arch: over each place `v` of `K`, the archimedean entries of `L` (complex ones counted twice) number `[L:K]` times `v`'s own multiplicity, and they restrict to `v`. Nonarch: `|f x|_w = |x|_v^{e f}` and `Σ e f = [L:K]`. `p = 0` or `J = ∅`: both sides are `0`; with infinite support `finprod = 1`, but the arch factor is `0`. |
| 4 | `interp_bound` (Interpolation) | [M] (16.1), residue theorem | `Extrap` | ✅ **now proved** (`Matveev/InterpFormula.lean`). Residues at `z` and at the `x_k`; only Taylor terms `τ ≤ T` contribute. Each small circle encloses only its own pole (`r ≤ δ/2`, `|z−x| ≥ 2r`), so disjointness is not needed. `X = 0` is Cauchy's formula. |
| 5 | `lemma161_small_circle` (Interpolation) | [M] Lemma 16.1 = [1] Lemma 9.1 | `Extrap` | ✅ **now proved** (`Matveev/SmallCircle.lean`, blueprint `small-circle.md`). The `X = 1` case was checked by hand, and the `\|z\| → ∞` asymptotics have a margin of `2^X`. Earlier numerical check: worst ratio 0.74. |
| 6 | `kummer_sqrt_indep` (Kummer) | Lang VI §8; [15] Lemma 3 | `Kummer18`, `KummerSplit` | ✅ **now proved** (`Matveev/KummerProof.lean`). The classical fact that square roots in distinct classes `K^×/K^{×2}` are `K`-independent (char ≠ 2). `hdist` with `a = 0` is consistent with `hβ0`. |
| 7 | `masser_discr` (Masser) | [M] Lemma 14.1 = [1] Lemma 6.2 (Masser) | `DiscBound`, `Lemma142` | ✅ transcribed from p. 1246. `D h = logHeight₁` turns `2D(D−1)h` into `2(D−1)a`. Empty `ι`: `K = ℚ`, `0 ≤ 0`. A multiquadratic example `ℚ(√p₁,…,√p_k)` is consistent. The single-generator case is `\|disc\| ≤ D^D M(α)^{2D−2}`. |
| 8 | `matveev1_lemma51` (Matveev1Lemma51) | [1] Lemma 5.1; [M] §10 | `Multipowers` | ✅ `sup_𝒲 \|w·ℓ\| ≤ nL/2 = L/η₀`. Symmetric log-concave section densities (Brunn–Minkowski) give the factor `t^ρ`, `t = η₀/η`, `ρ ≤ χ`; `hreal` gives `ρ = 1` for `χ = 1`. Empty `ι`: `0⁻¹ = 0` makes the left side `0`. |
| 9 | `matveev_lemma81` (MatveevLemma81) | [M] Lemma 8.1 (8.2) = [13] | `AuxSystem` | ✅ **now proved from `rosser_schoenfeld_psi`** (`Matveev/LcmHasse.lean`). Checked against p. 1233. `m₀ = 0` forces `d = 1`, consistent: `Δ(x, l, H)` is a product of binomials `C(x+H, H)`, which are integers for every `x ∈ ℤ`. |
| 10 | `matveev_prop192` (MatveevProp192) | [M] Prop. 19.2 | `Transfer20`, `Apply192` | ✅ transcription in `pdf-transcriptions.md` §19. `zeroVal` rewrites (19.2) via (3.1); `descFactorial` is `0` when `k₀ < μ₀`. "For some `S`" equals [M]'s maximum, which is attained. |
| 11 | `matveev_prop51_index` (MatveevProp51) | [M] (5.1) = [5] Thm 6.2 | `Setup20`, `Setup7b` | ✅ (5.1) checked against p. 1228. The extra claim `[𝓜ₙ : ℤⁿ] < ∞` holds for `fracMult` (real `l`): off the kernel of `l ↦ Σ l_jΛ(α_j)`, the image lies in the `S`-unit lattice; the kernel is a rational subspace, and on it `l ↦ Σ l_jℓ_j ∈ 2πiℝ` is injective on `ℤ^k`, so `k ≤ 1` and the `l` there are rational with bounded denominators. Hence `𝓜ₙ` is discrete. |
| 12 | `matveev_53` (MatveevProp52) | [M] Prop. 5.2, (5.3) = [11] Cor. 4 | `Setup7b` | ✅ `d = 1` was handled by hand (`±1`: `\|ℓ\| ≥ π`; otherwise `h ≥ ln 2`). Roots of unity: `\|ℓ\| ≥ 2π/m` against `φ(m) ≤ D`. `ℓ ≠ 0` excludes `x = 1`, `ℓ = 0`. |
| 13 | `matveev_small_relations` (MatveevRelations) | [M] (21.5): Lemma 4.3 + (5.7) | `Thm22Mid` | ⚠ **[verify] `D = 1`**: [M] uses (5.6) there instead of (5.7). Spot checks (`ℚ`, `n = 2`, `r = 1`, with `2, 4`, with `−1, 1` and `2πi`, and with `2^a, 2^b`) all hold with room (`≤ 8A₁A₂`). Also used for `r = 1`, beyond [M]'s `1 < r < n`; the file docstring has the estimate. |
| 14 | `matveev_lemma131` (MatveevSiegel) | [M] Lemma 13.1 + (13.2) = [8] Thm 3 | `Lemma152` | ⚠ **🔍 [8] not available**; follows [M]'s wording. Checks: `K = ℚ`, `I = 0`, `q ≡ 1` gives `p = e₁`; `J = 1`, `I = 0` is an equality; it scales correctly under `q ↦ c q`. It is a special case of [M]'s weights. |

⚠ (7, Masser): no open note in the file, but the multi-generator form with `max_j h(α_j)`
rather than `Σ_j h(α_j)` is the strongest quantitative claim among the general-theory citations.
It is as stated in [M] and [1], and the examples are consistent with it.

## Not covered by this audit

* The proofs in the sources themselves; we cite them.
* Whether [M]'s proof of the main theorem has other gaps like the §3 gap (`m6c.md` 7b6). That gap
  was found by formalizing, and the formal proof avoids it. The cited results are used only
  through their Lean statements, so a gap in [M] elsewhere cannot affect the Lean proof.

## Candidates to prove rather than cite

Done (2026-11-28): `logHeight₁_ringHom`, `wLen_ringHom` (via ideal norms) and `blichfeldt_count`
(averaging the count `#{g ∈ Λ : x − g ∈ S}` over a fundamental domain of `Λ`, whose volume is
`covolume ℤⁿ / [Λ:ℤⁿ] = 1/N` by `ZLattice.covolume_div_covolume_eq_relIndex`), and
`lemma161_small_circle` ((16.3); [M] gives no proof, so the proof is ours: `small-circle.md`).
Then (2026-11-30) `kummer_sqrt_indep` and `interp_bound`, and `matveev_lemma81` from
the new citation `rosser_schoenfeld_psi`. 8 cited `sorry`s remain.

Assessed after that (2026-11-28), with Mathlib v4.36:
* `interp_bound`: Mathlib has Cauchy's formula for one circle
  (`circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`) but **no residue theorem**,
  for several poles or for poles of higher order. The identity `f = f₁ − f₂` needs one, for
  example through principal parts plus `circleIntegral.integral_sub_zpow_*` and removable
  singularities. That is a multi-session project.
  (Wrong estimate: proved 2026-11-30 in one session.)
* `kummer_sqrt_indep`: needs Kummer theory for the group generated by the `β_c` (only pairwise
  distinct classes are assumed). Mathlib v4.36 treats a single radical. Also multi-session.
  (This estimate was wrong: proved 2026-11-30 in one session, with one automorphism at a time.)
* `matveev_lemma81`: the constant `1.03883` is a Rosser–Schoenfeld bound for `ψ(x)`, which needs
  explicit analytic number theory. `matveev1_lemma51`: needs Brunn–Minkowski. The Matveev-specific results (5.1), (5.3), (21.5), Lemma 13.1, Lemma 14.1
and Prop. 19.2 are deep and stay cited.

## Order of attack for the remaining citations (2026-11-28; items 1 and 2 done)

From easiest to hardest. The estimates are rough. Each entry names the Mathlib v4.36 support
it would build on.

1. ✅ **`kummer_sqrt_indep`**: done 2026-11-30 (`Matveev/KummerProof.lean`). No character theory was
   needed: for `c ≠ c'`, an automorphism of the algebraic closure of `K` with
   `β_c/β_{c'} ↦ −β_c/β_{c'}` gives a shorter relation; induct on its size.
2. ✅ **`interp_bound`**: done 2026-11-30 (`Matveev/InterpFormula.lean`). It needed a residue theorem
   only for `F/W`, `F` entire and `W` a product of linear factors (`circle_eq_sum`): remove a factor
   with `dslope`, split two different factors by partial fractions, and integrate `(ζ − a)^{−n}`.
3. **`rosser_schoenfeld_psi`**: `ψ(n) ≤ 1.03883 n`, the analytic half of `matveev_lemma81`. **Proved
   elsewhere; here it is a question of porting.**
   ✅ The algebraic half is done (2026-11-30, `Matveev/LcmHasse.lean`): `lcm(1, …, H)^m` clears the
   `m`-th Hasse derivative, and Mathlib has `ψ(n) = log lcm(1, …, n)`. About the bound:
   * *Corrected 2026-11-30.* An earlier version of this note said that the bound is still a `sorry` in
     PrimeNumberTheoremAnd. That is the old copy. The explicit estimates moved to
     [teorth/IEANTN](https://github.com/teorth/IEANTN), where `RosserSchoenfeld1962.v1` proves
     `ψ(x) < 1.03883 x` for all `x > 0` (solution by Akula, a port of `RS_prime.theorem_12` from
     hakonlonmo's PNT+ fork). It has a verification receipt of 2026-11-02, and its records give only
     the standard axioms. We read its records and statement; we have not built it.
   * Its proof is elementary: a kernel-checked certificate for `x ≤ 500000`, then
     `ψ(x) ≤ 1.021 x + ψ(x/60)` and induction. So the estimate "explicit analytic number theory"
     above was wrong too.
   * Using it here: it is Apache-2.0, on Lean v4.34.0-rc2 (we are on v4.36.0), about 5.5 MB of Lean in 52
     files, memory intensive, and depends on LeanCert. See
     `rosser-schoenfeld.md` for the options and a plan for a much smaller proof of our own.
   * (15.4) needs a constant `c` with `c · 0.96 ≤ 1`, that is `c ≤ 1.0417`.
4. **`matveev1_lemma51`**: large. It needs Brunn–Minkowski (not in Mathlib) or a direct argument.
   The sections of a box by a linear map to `ℝ` or `ℂ` have symmetric quasi-concave volume, and the
   1-dimensional case (`χ = 1`) is a unimodality fact about convolutions of uniform densities. The
   case `χ = 2` is harder.
5. **`masser_discr`**: large. Discriminant against heights for several generators. For one
   generator it is `|disc| ≤ D^D M(α)^{2D−2}`. The general case is Masser's argument.
6. **`matveev_lemma131`** (Siegel lemma with weights): large. A Bombieri–Vaaler-type statement
   over all places, with the discriminant factor. Mathlib's house version of Siegel's lemma does
   not give this normalization.
7. **`matveev_53`** ([M] Prop. 5.2): very large. An explicit Dobrowolski-type lower bound for
   heights.
8. **`matveev_small_relations`** ([M] (21.5)): very large. Lemma 4.3 (Minkowski's second
   theorem, Mahler's basis lemma) plus the volume bounds of Lemma 5.3, which themselves use
   Prop. 5.2.
9. **`matveev_prop51_index`** ([M] (5.1) = Matveev 1999): very large. Successive minima of the
   extended logarithmic height.
10. **`matveev_prop192`** (the zero estimate): the largest. Wüstholz's multiplicity estimate on
    `𝔾ₐ × 𝔾ₘⁿ` plus [M] §19.

Steps 1–3(a) are within reach and give reusable Mathlib material. From step 4 on, each item is
a project of its own, and items 7–10 are research-level formalizations.
