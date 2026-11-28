# Pre-release review (2026-11-28)

Done before making the repository public. It has three parts: does the repository contain
material owned by others, is everything we used credited, and do the Lean statements say what the
human-language sources say? It complements `cited-audit.md`, which covers the 10 cited results
one by one. This review read them again independently and reached the same verdicts.

The review was done by the same AI model that wrote the code. That limits its value. An
independent reader (a human, or a different model) should repeat part 3 in particular.

## 1. Material owned by others

* **No third-party code.** The past sessions fetched only papers (arXiv, mathnet.ru), the Lean
  evaluation problem page, a Zulip archive page and Wikipedia. No source files from other
  repositories were fetched. The Gelfond–Schneider formalization (Karatarakis–Wiedijk) was studied
  for its architecture only (`ROADMAP.md` §4: "Port ideas, not files"). Mathlib is a dependency,
  not vendored.
* **No PDFs or scans.** No paper or book files are tracked. The PDFs were read locally and never
  committed.
* **Transcriptions.** `pdf-transcriptions.md` and the blueprint notes restate theorem statements
  and formulas from [M], Baker's book and BMS, with our own wording and notation, interleaved with
  our own analysis. They contain no long verbatim prose. Restating statements and formulas with a
  citation is standard practice for formalization blueprints. This is not legal advice. The
  longest near-verbatim item is the statement of Baker's Theorem 3.1 quoted at the top of
  `baker-ch3.md`, which is a single theorem statement.

## 2. Credit

* `README.md` now has a "Sources and credits" section: [M] (parts I and II), BMS, Baker, Wüstholz,
  the sources of the cited results, Robbins, Karatarakis–Wiedijk (related work) and Mathlib.
* Every cited `sorry` names its source in its docstring (`Matveev/Cited/*.lean`).
* Proofs that are our own, rather than from a source, are marked as such: (16.3)
  (`small-circle.md`) and the way around the §3 gap (`m6c.md` 7b6). Lemma 7 of Baker's Chapter 2
  is replaced by coefficient extraction (`Matveev/Baker/Extraction.lean`).
* The README says that the code was written by an AI model under the owner's direction.

## 3. Do the statements say the right thing?

`#print axioms` (2026-11-28):

| Theorem | Axioms |
|---|---|
| `Matveev.Baker.baker`, `Matveev.Baker.baker_effective` | `propext`, `Classical.choice`, `Quot.sound` |
| `Matveev.blichfeldt_count`, `Matveev.lemma161_small_circle` | the same |
| `Matveev.matveev`, `Matveev.matveev_real` | the same plus `sorryAx` (the 10 cited results) |

### The contract, `Matveev/Statement.lean`

Checked against BMS Theorem 9.4: `log|Λ| > −3·30^{n+4}(n+1)^{5.5} D²(1 + log D)(1 + log nB) A₁⋯Aₙ`,
and in the real case `−1.4·30^{n+3} n^{4.5} D²(1 + log D)(1 + log B) A₁⋯Aₙ`.

* **Height normalization** (the point where a mistake would make the theorem false). Mathlib's
  `logHeight₁` on a number field is `Σ_v log⁺|x|_v` over the infinite places with multiplicity
  (`InfinitePlace.mult`: 1 real, 2 complex) and the normalized finite places
  (`Mathlib/NumberTheory/Height/NumberField.lean`, `instAdmissibleAbsValues`). That is `D·h(x)`,
  the quantity in `A_j ≥ max{D h(α_j), |log α_j|, 0.16}`. If it were the absolute height `h`, the
  hypothesis would be weaker and the theorem stronger than BMS, possibly false. It is not.
* `|log α_j|` is the principal branch, which has the smallest modulus, so this is the strongest
  admissible hypothesis.
* `Λ ≠ 0` is stated as `∏ α_i^{b_i} ≠ 1` in `K`. That is equivalent, because `σ` is injective.
* `B ≥ max|b_i|` instead of `B = max|b_i|`. That only weakens the conclusion.
* `D = [K:ℚ]` for any number field `K` containing the `α_i`, as in BMS.
* **Real case.** It is stated for a real embedding with `σα_i > 0`. That is stronger than needed
  (BMS allow any signs "if L is real"), so it is a weaker theorem, and the docstring says so.
* Constants, the strict inequality and `n ≥ 1` all match BMS.

Verdict: the contract is a faithful statement of BMS Theorem 9.4, slightly weakened in the two
documented ways.

### The two Baker theorems (`sorry`-free)

* `baker` is Baker, *TNT*, Theorem 2.1: `α_i` algebraic, `exp ℓ_i = α_i`, the `ℓ_i` linearly
  independent over `ℚ`, and `β₀ + Σβ_iℓ_i = 0` with algebraic `β` imply that all `β = 0`. ✅
* `baker_effective` is *TNT* Theorem 3.1 in a fixed number field `K`. The size of the `β` is
  measured by a common denominator `δ ≤ B` and houses `|δβ| ≤ B` instead of heights. This is
  equivalent up to changing `C`, since height ≤ `log B` gives `δ, house ≤ B^{O(D)}` and
  conversely. `C` depends only on `K, σ, α, ℓ`. ✅

### The 10 cited results

Each statement was read for whether it could be false, which would make the main theorem
vacuous. The edge cases checked were empty index sets, `0⁻¹ = 0`, branches of the logarithm and
the normalizations. Brief reasons follow; details are in `cited-audit.md`.

| Cited result | Why it is believed true | Residual risk |
|---|---|---|
| `interp_bound` (16.1) | Residue theorem: poles at `z` and at the nodes, and each small circle encloses one node only (`r ≤ δ/2`, `\|z − x\| ≥ 2r`). The remainder of the Taylor expansion of order `T` has no residue. The estimates are the trivial ones. | low |
| `kummer_sqrt_indep` | The `β_c` are eigenvectors of `Gal(K(β)/K)` with characters `g ↦ gβ_c/β_c`. Pairwise distinct classes give distinct characters, and so linear independence. | low |
| `masser_discr` | One generator: `\|disc\| ≤ D^D M(α)^{2D−2}`. The multiquadratic examples are consistent. | low–medium (strong `max_j` form; as in [M] and [1]) |
| `matveev1_lemma51` | The section densities are symmetric and quasi-concave (Brunn–Minkowski). For a symmetric convex `C` inside a disc of radius `T`, `C ∩ D_s ⊇ (s/T)C`, which gives the factor `(η₀/η)^χ`. | low |
| `matveev_lemma81` | `d = lcm(1..H)^{m₀}` clears all the Hasse derivatives, and `log lcm(1..H) = ψ(H) < 1.03883 H` (Rosser–Schoenfeld). | low |
| `matveev_53` | [M] Prop. 5.2 for degree > 1 (`(9/8)d ln(2.2d) ≤ 1.5 D ln(eD)`). For rationals: `±1` has `\|ℓ\| ≥ π`, otherwise `h ≥ ln 2`. | low |
| `matveev_prop51_index` | (5.1) as on p. 1228. Finite index: `fracMult` fixes all the absolute values of `γ`, so it is discrete. | medium (source [5] not checked) |
| `matveev_small_relations` | Lemma 4.3 + (5.7). Spot checks hold with room. | medium: used for `r = 1` and `D = 1`, outside the range [M] states |
| `matveev_lemma131` (Siegel) | Scale-covariant in `q`, tight for `J = 1`, and consistent with Bombieri–Vaaler. | medium (source [8] not checked) |
| `matveev_prop192` (zero estimate) | Transcribed from p. 1256–1258. `zeroVal` rewrites (19.2) on monomials. | **highest**: the longest statement, and it can only be checked against the paper |

## What an independent reviewer should look at first

1. `matveev_prop192` against [M] pp. 1256–1259 (hypotheses (19.1), (19.4)–(19.6); conclusion
   (19.7)/(19.8), (19.9)).
2. `matveev_small_relations` for `r = 1` and for `K = ℚ`.
3. `matveev_lemma131` and `matveev_prop51_index` against Matveev's earlier papers [8] and [5].
4. The contract, `Matveev/Statement.lean`, against BMS Theorem 9.4.
