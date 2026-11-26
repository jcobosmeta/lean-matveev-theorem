# What we need read off the PDFs

✅ **Matveev 2000 is now fully readable (2026-11-26):** the file reader renders all 53 pages as
images. Items 1–7 and §19 are transcribed in `pdf-transcriptions.md`; the rest can be read on
demand. Only the *other* sources below are still wanted.

The text extraction garbles math symbols. Below is what has to be read from the page images,
in priority order. A photo or screenshot of the page is enough. Alternatively, installing
poppler (`pdftoppm`) lets Claude render the pages itself.

## Matveev 2000, Izv. Math. 64:6 (the file we already have)

**Now (verify pins, unblock M6b2):**
1. p. 1218: (1.3), (1.4), the definitions of `B`.
2. p. 1219: (2.2) `C(n, χ)`, `C₀`, `W₀`; (2.6) `C₁(n, χ)` (both branches of the `min`); exact
   hypotheses (2.1), (2.4), (2.5) of Theorems 2.1–2.2 and Corollary 2.3.
3. p. 1223: Lemma 4.3, inequalities (4.1), (4.2), and the definition of `B(‖·‖, r)`.
4. pp. 1224–1225: Lemma 4.4 (both inequalities, and the max-norm variant).
5. pp. 1227–1228: Proposition 5.1 with `κ₀`; (5.1), (5.2) with `κ₀(n)`; Proposition 5.2; (5.3).
6. p. 1229: Lemma 5.3 (`B(‖·‖, r) ≤ …` and (5.5)); the norm (5.4).
7. pp. 1263–1265: §21, (21.1)–(21.7), Lemma 21.1 with (21.4)–(21.6), and `R`.

**Later (M6c, Theorem 2.1):**

8. p. 1230: Lemma 6.1, (6.1)–(6.4).
9. pp. 1231–1232: (7.1)–(7.3), Lemma 7.1.
10. §8, pp. 1233–1235: Lemmas 8.1–8.3.
11. §§9–12: the definitions (9.1)–(9.9) and every parameter of §12, (12.1), (12.2).
12. §§13–18: Lemmas 13.1–13.2, 14.1–14.2, 15.1–15.2, 16.1, (17.1)–(17.6), Lemma 18.1.
13. §19, pp. 1256–1258: Proposition 4.1 (p. 1222) as used there; (19.1); cases (i) and (ii);
    `κ_r` in (19.3); (19.4)–(19.6); Proposition 19.2 with (19.7)–(19.9) and `C(ϰ)`.
14. §20 (pp. 1259–1262) and §22 (Proposition 22.1, Lemma 22.2, proof of Lemma 5.3).
15. The reference list (last pages), to identify [1], [5], [8], [11], [13], [19].

In practice M6c needs almost every page, so page images of the whole paper are the simplest
option.

## Other sources (for cited results, second checks)

* Wüstholz, *A new approach to Baker's theorem on linear forms in logarithms III* (1988),
  Theorem 1.1: second source for Proposition 19.1.
* Voutier, *An effective lower bound for the height of algebraic numbers*, Acta Arith. 74
  (1996): the bound behind Proposition 5.2.
* Matveev's refs [5] (Theorem 6.2, Proposition 5.1) and [8] (Theorems 2–3, Lemmas 4.3 and 13.1).
* For the cited (21.5) (`Matveev/Cited/MatveevRelations.lean`): [M] §22, the proof of Lemma 5.3,
  and whether (21.5) also covers `K = ℚ` via (5.6). This is the [verify] mark there.
* Matveev 1998, part I (ref. [1]): Lemmas 3.2, 6.2, 9.1, 13.1, used as Lemmas 5.4, 14.1, 16.1, 6.1.
