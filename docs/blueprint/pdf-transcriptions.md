# Transcriptions from Matveev 2000 (read from the page images, 2026-11-26)

E. M. Matveev, Izv. Math. 64:6 (2000), 1217–1269 ([M]). These are read from the rendered pages
(not the garbled text extraction). Page numbers are the journal's. `κ ∈ {1, 2}` (`κ = 1` iff
`K ⊆ ℝ`); in Lean `chi`.

## §1–§2 (pp. 1218–1219) — the statements ✅ (match our Lean definitions)

* (1.3) `B = max{1, max{|b_j| A_j / A_n : 1 ≤ j ≤ n}}`; (1.4) `B* = max{|b₁|, …, |bₙ|}`.
* Global: `ln α₁, …, ln αₙ` are arbitrary fixed **non-zero** values of the logarithms.
* (2.1) `A_j ≥ max{D h(α_j), |ln α_j|}`; `Ω = A₁ ⋯ Aₙ`.
* (2.2) `C(n) = C(n, κ) = 16/(n! κ) · eⁿ (2n + 1 + 2κ)(n + 2)(4(n + 1))^{n+1} (en/2)^κ`,
  `C₀ = ln(e^{4.4n+7} n^{5.5} D² ln(eD))`, `W₀ = ln(1.5 e B D ln(eD))`.
* Theorem 2.1: `ln α_j` linearly independent over `ℤ`, `bₙ ≠ 0` ⇒ `ln|Λ| > −C(n) C₀ W₀ D² Ω` (2.3).
* Theorem 2.2: `ln α₁, …, ln α_r` independent over `ℤ` (some `1 ≤ r ≤ n`); (2.1) for `j ≤ r`;
  (2.4) `A_j ≥ max{D h(α_j), |ln α_j|, 0.16}` for `j > r`, and for `j = n` when `bₙ = 0`;
  `Λ ≠ 0` ⇒ `ln|Λ| > −C(n) max{1, n/6} C₀ W₀ D² Ω` (2.5).
* Corollary 2.3: `Λ ≠ 0`, all `A_j` by (2.4), `B` by (1.3) ⇒
  `ln|Λ| > −C₁(n) D² Ω ln(eD) ln(eB)`, `C₁(n, κ) = min{(1/κ)(en/2)^κ 30^{n+3} n^{3.5}, 2^{6n+20}}`
  (2.6); `B` may be replaced by `B*`.

## §4 — lattices (pp. 1222–1225)

* **Prop. 4.1** (Minkowski II, Cassels Ch. 8 Thm 5): norm `‖·‖` on a Euclidean space, lattice
  `Mₙ` of rank `n`, successive minima `λ₁ ≤ ⋯ ≤ λₙ` attained at `v₁, …, vₙ`,
  `M'ₙ = ⟨v₁, …, vₙ⟩_ℤ`:
  `(1/n!) 2ⁿ [Mₙ : M'ₙ] Volₙ Mₙ ≤ λ₁ ⋯ λₙ Volₙ W(‖·‖) ≤ 2ⁿ Volₙ Mₙ`.
* **Lemma 4.2** (Mahler): `Mₙ` has a basis with `‖e₁‖ ⋯ ‖eₙ‖ Volₙ W(‖·‖) ≤ 2^{1−n} n! Volₙ Mₙ`.
* **Lemma 4.3** (= [8] Thm 2, Matveev 1993): norm `‖·‖` on a Euclidean space `V`, vectors `v_j`
  with `0 < ‖v_j‖ ≤ A_j`, `M = ⟨v₁, …, vₙ⟩_ℤ` a lattice of rank `r < n`. Then there are `n − r`
  independent relations `Σ_j m_{i,j} v_j = 0` (`m_{i,j} ∈ ℤ`) with
  `∏_{i=1}^{n−r} max_j{|m_{i,j}| A_j} ≤ (n choose r)^{1/2} · B(‖·‖, r)/Vol_r M · A₁ ⋯ Aₙ` (4.1),
  and for `r = n − 1`: `|m_j| A_j ≤ B(‖·‖, r)/Vol_r M · A₁ ⋯ Aₙ` (4.2), where
  `B(‖·‖, r) = sup{Vol_r⟨e₁, …, e_r⟩_{[0;1]} : e_j ∈ V, ‖e_j‖ ≤ 1}`.
* (4.3) weighted max-norm `|m|_A = max_j |m_j| A_j`; `‖·‖` = sum-norm (weights `A_j` unless stated).
* **Lemma 4.4**: `A₁, …, Aₙ > 0`, `A₁ ≤ ⋯ ≤ A_{n−1}`, `x_i ∈ ℤⁿ` independent with `‖x_i‖_A ≤ X_i`
  (`i = 1, …, ν ≤ n`), `b ∈ ℤⁿ`, `bₙ ≠ 0`, dependent on them over `ℤ`. Then
  `m₀ b = m₁ x₁ + ⋯ + m_ν x_ν` non-trivially with
  `|m₀| ≤ X₁ ⋯ X_ν / (A₁ ⋯ A_{ν−1} Aₙ)` and `|m_j| X_j ≤ ν |b|_A · X₁ ⋯ X_ν / (A₁ ⋯ A_{ν−1} Aₙ)`.
  With max-norms `|x_i|_A ≤ X_i` instead: multiply both bounds by `ν^{ν/2}` and drop the `ν`
  in the second. (Proof: Cramer's rule, Hadamard.)
* `Vol_r W(‖·‖₂) = π^{r/2}/(r/2)!`, `(x)! = Γ(x + 1)`.

## §5 — heights (pp. 1225–1229)

* `h(α) = (1/D) Σ_σ max{0, ln|α|_σ} = (1/(2D)) Σ_σ |ln|α|_σ|`; extended log height
  `H_ϑ(α) = max{(Dϑ/κ) h(α), max_{σ ≤ κ} |ln α^{(σ)}|}`, and `H_κ(α) = max{D h(α), |ln α|}`.
* **Prop. 5.1** (= [5] Thm 6.2, Matveev 1999): `v₁, …, vₙ` independent in `M_κ(K)`,
  `N = [Mₙ : M'ₙ]`: `H*_ϑ(v₁) ⋯ H*_ϑ(vₙ) ξ₀* max{6, n − 1, (D/κ) ln(4.64 D/κ)} > N`,
  `ξ₀* = (2 + 1/(2ϑ))ⁿ (e^{n/(1+4ϑ)} n)^κ`. Used as
  (5.1) `A₁ ⋯ Aₙ ξ₀(n) (D/N) ln(e^{4+n} D) > 1` (independent logs),
  `ξ₀(0) = 1, ξ₀(1) = 1.5, ξ₀(ν) = 3.1^ν ν^κ / κ (ν ≥ 2)`; (5.2) `A₁ ⋯ A_ν ξ₀(ν) D ln(e^{4+ν} D) > 1`.
* **Prop. 5.2** (= [11] Cor. 4, Matveev 1996): `α ∈ K*`, `deg α = d > 1` ⇒
  `max{d h(α), |ln α|} ≥ 8/(9 d ln(2.2 d))`. Rewritten (5.3): `1/A_j ≤ 1.5 D ln(eD)` (also for
  `D = 1`).
* (5.4) `‖v‖₂² = Σ^{(*)} y_σ² + Σ_σ x_σ²`.
* **Lemma 5.3**: on `E_κ(K)` with `‖·‖ = H_κ(·)` and (5.4) with `k` terms `y_σ²`:
  `B(‖·‖, r) ≤ (k + 2)^{r/2}`; for `K ≠ ℚ` every `r`-dim lattice `M ⊆ M_κ(K)` has
  `Vol_r M ≥ π^{r/2}/(r/2)! · ((9/8) D^{3/2} ln(eD))^{−r}` (5.5); for `K = ℚ`,
  `Vol_r M ≥ P₁ ⋯ P_r` (5.6) (`P_i` = logs of successive primes, `π` inserted as `P₁₀`; removed
  for `ℚ⁺`); for `K ≠ ℚ, k ≤ 1` and for `ℚ⁺, k = 0`:
  `B(‖·‖, r)/Vol_r M ≤ 2.2 (r/2)! (3/π)^{r/2} ((9/8) D^{3/2} ln(eD))^r` (5.7). Proof in §22.

## §6 — Liouville (pp. 1230–1231)

* **Lemma 6.1** (= [1] Lemma 13.1): `Λ ∉ 2πiℤ` ⇒ `|e^Λ − 1| ≥ 2^{1−D} e^{−nBAₙ}`.
* Lemma 6.2: Theorem 2.1 holds for `|Λ| ≥ 0.001`; Lemma 6.3: holds for `n = 1`.
* (6.1) `B ≥ 0.99 (1/n) C(n) D² A₁ ⋯ A_{n−1} C₀ W₀`; (6.2) `B ≥ 1.98 C(n) C₀ D / (n ξ₀(n−1))`;
  (6.3) `W₀ ≥ 2.25n + 1.5 ln n + 13 + 2 ln D`; (6.4) `A₁ ⋯ A_{n−1} ≤ B (0.99 (1/n) C(n) D² C₀ W₀)^{−1}`.

## §7 — inductive assumption (pp. 1231–1233)

* (7.2) `Z_i ∈ ℤⁿ` independent, primitive `m₀, …, m_r`, `m₀ ≠ 0`, `m₀ b = Σ m_i Z_i`;
  (7.3) `‖Z₁‖_A ⋯ ‖Z_r‖_A ≤ (1/2)(4e²)^{n−r} A₁ ⋯ Aₙ`.
* Lemma 7.1: then Theorem 2.1 for `n` follows from it for `r < n`. Uses
  `C(n)/C(n−1) > 4e(1 + 1/n)^{n+2} > 4e²(1 + 1/n)`.

## §21 — corollaries (pp. 1263–1266)

* `r = 1`: `ln α_j = ±m_j ln α`, `A = H_κ(α) ≤ min A_j`, `|Λ| ≥ |ln α|`, `|Λ| ≥ exp(−D ln 2 − A)`.
* `r = n`, `bₙ = 0` (21.1): `−ln|Λ| ≤ C(n−1) C₀ D² A₁ ⋯ A_{n−1} ln((1.5 D ln(eD))² e B Aₙ)`.
* (21.2) `A₁ ⋯ Aₙ ξ₀(r) 0.16^{r−n} D ln(e^{n+4} D) ≥ 1`; (21.3) `B ≥ B₀ = 0.16ⁿ C(n) C₀ D / n`.
* `B' = |b'|_A / A_r`, `W₀' = ln(1.5 e B' D ln(eD))`; **Lemma 21.1** (`1 < r < n`, (2.4), (6.1)):
  `W₀' ≤ (3/4) n ln(1.5 e B Aₙ D ln(eD))` (21.4).
* (21.5) `∏_{i=1}^{n−r} |m_i|_A ≤ 2.2 · 3^{r/2} (n choose r)^{1/2} ((9/8) D^{3/2} ln(eD))^r (r/2)!/π^{r/2} · A₁ ⋯ Aₙ
  ≤ 4 √n (nR)^{r/2} A₁ ⋯ Aₙ`, `R = D³ ln²(eD)`.
* (21.6) `|z₀| ≤ n^{(n−r)/2} |m₁|_A ⋯ |m_{n−r}|_A / (A_{r+1} ⋯ Aₙ)`.
* Final: `2nε₁ C(n) + (3/(4·0.16)) n C(n−1) ≤ (1/6) n C(n)`; (21.7)
  `2 C(n, κ) C₀(n, D) min{1, n/6} ≤ C₁(n, κ) ln(eD)` for `n ≥ 2` (the PDF prints `min`; with
  `max{1, n/6}` from (2.5) it is what we proved in `two_Cn_le_C1`, a stronger inequality).

## §19 — zero estimate (pp. 1256–1259), resolving the [verify] marks of `wuestholz.md`

* Subgroups `H = H_a × H_m ⊆ G_a × G_mⁿ`; `H_m` connected of rank `ν` defined by `Y^l = 1`, `l ∈ M`,
  `M = ⟨v₁, …, v_ν⟩_ℤ ⊆ ℤⁿ` of rank `ν`; `r = rank H = ν + ε` (`ε ∈ {0, 1}` from `H_a`);
  `d(j₁, …, j_ν) = |det(v_{i, j_k})|`; Hilbert coefficients:
  `δ(H; 0, i₂, …, i_r) ≥ d(i₂, …, i_r)` (`r = ν + 1`), `δ(H; i₁, …, i_r) ≥ d(i₁, …, i_r)` (`r = ν`).
* Data: `b = (b₁, …, bₙ)`, `bₙ ≠ 0`; `ϑ₁, …, ϑₙ ≠ 0` algebraic; `∂_j` as (3.1):
  `∂₀ = ∂/∂Y₀`, `∂_j = bₙ Y_j ∂/∂Y_j − b_j Yₙ ∂/∂Yₙ`. Integers `L'₀, …, L'ₙ ≥ 0`;
  `X'₀ ≥ ⋯ ≥ X'ₙ ≥ 0`, `Σ X'_i ≤ X'`; `M'₀ ≥ ⋯ ≥ M'ₙ ≥ 0`, `Σ M'_i ≤ M'`; for all `0 ≤ ν ≤ n`,
  `m ∈ {0,1}^{n+1}`, `‖m‖ = ν + 1`:
  `(X'_ν + 1) · binom(M'_ν + ν + 1 − δ_{ν,n}, ν + 1 − δ_{ν,n}) > (ν + 1)! L'₀^{m₀} ⋯ L'ₙ^{mₙ}` (19.1).
* Cases: (i) `Lie H ⊆ (∂₀, …, ∂_{n−1})` ⇒ `σ = r − 1`, else `σ = r`; (ii) some `x ∈ {1, …, X'}`
  has `(x, ϑ₁^x, …, ϑₙ^x) ∈ H(ℚ̄)` ⇒ `E = 1`, else `E = X'_{r−1} + 1`.
* **Prop. 19.1** (= Wüstholz 1988, Thm 1.1): if `P ≠ 0`, `deg_{Y_j} P ≤ L'_j`, and
  `∂₀^{μ₀} ⋯ ∂_{n−1}^{μ_{n−1}} P(x, ϑ₁^x, …, ϑₙ^x) = 0` for `x = 0, …, X'` and `‖μ'‖ ≤ M'` (19.2),
  then there is a connected algebraic group `H ⊊ G_a × G_mⁿ` (rank `r ≤ n`) with
  `δ(H; i₁, …, i_r) ≤ γ_r L'_{i₁} ⋯ L'_{i_r}` for all `0 ≤ i₁ < ⋯ < i_r ≤ n`,
  `γ_r = r! E^{−1} binom(M'_{r−1} + σ, σ)^{−1}` (19.3).
* Extra hypotheses: `ln ϑ_j` independent over `ℤ`, `|b₁ ln ϑ₁ + ⋯ + bₙ ln ϑₙ| < 2π/(X' + 1)` (19.4),
  `M'₀ + 1 > L'_j` (19.5), `n(n + 1) L'₀ > M'ₙ + n` (19.6).
* **Prop. 19.2**: under (19.1), (19.2), (19.4)–(19.6) there are `1 ≤ ν < n` and independent
  `Z₁, …, Z_ν ∈ ℤⁿ` with `b ∈ ⟨Z_i⟩_ℚ` such that `A'_i = ‖Z_i‖_A = Σ_j A_j |Z_{i,j}|` satisfy
  `(X'_{ν−1} + 1) binom(M'_{ν−1} + ν − 1, ν − 1) A'₁ ⋯ A'_ν ≤ C(ν) max{A^m L'^m}` (19.7) or
  `(X'_ν + 1) binom(M'_ν + ν, ν) A'₁ ⋯ A'_ν ≤ C(ν)(ν + 1) L'₀ max{A^m L'^m}` (19.8), max over
  `m ∈ {0,1}ⁿ`, `‖m‖ = ν`, with `C(ν) = 2^ν (2n/π)^{ν/2} (ν/2)! ν! binom(n, ν)^{1/2}` (19.9).

## References used by the cited inputs (p. 1268–1269)

[1] Matveev, Izv. Math. 62 (1998) 723–772 (part I). [5] Matveev, *On the successive minima of the
extended logarithmic height of algebraic numbers*, Sb. Math. 190 (1999) 407–425. [8] Matveev, *On
linear and multiplicative relations*, Russ. Acad. Sci. Sb. Math. 78 (1994) 411–425. [11] Matveev,
*On algebraic numbers of small logarithmic height* (1996, Russian). [13] Matveev, Math. Notes 54
(1993) 1031–1034. [16] Bombieri–Vaaler, Invent. Math. 73 (1983). [19] Wüstholz, *A new approach to
Baker's theorem on linear forms in logarithms III* (1988) 399–410.
