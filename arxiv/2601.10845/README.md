# Formalization of *The $n$-total graph of an integral domain*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Myriam AbiHabib, Ayman Badawi
- **Title**: *The $n$-total graph of an integral domain*
- **Source**: `arXiv:2601.10845v1` (dated 2026-01-15, updated 2026-01-19; compiled source `Myriam-Ayman-Article.tex`)

## Source & Attribution

- **Title**: *The $n$-total graph of an integral domain*
- **Author(s)**: Myriam AbiHabib, Ayman Badawi
- **Copyright**: Copyright © 2026 Myriam AbiHabib, Ayman Badawi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10845 (`arXiv:2601.10845`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, corollaries, remarks, and 22 examples in Sections 1, 2, and 2.1 of the compiled manuscript `Myriam-Ayman-Article.tex`, up to `\end{document}`. Where literal statements in the manuscript require sharper hypotheses or corrected numerical invariants, the formalization proves explicit counterexamples and literal refutations alongside the sharp repaired theorems (no downstream results needed to be omitted).

## Formalization Notes

Each note below records a divergence observed between the literal statement in `Myriam-Ayman-Article.tex` (`arXiv:2601.10845v1`) and the formalized mathematics, together with the Lean counterexample/refutation in [`Counterexamples.lean`](Papers/arxiv_2601_10845/Counterexamples.lean) (or [`ExamplesAndCounterexamples.lean`](Papers/arxiv_2601_10845/ExamplesAndCounterexamples.lean)) and the sharp proved statement:

1. **Section 1, `Myriam-Ayman-Article.tex:89` — Cross-edges between `D` and `R \ D` when `D` is not an ideal**:
   The manuscript asserts that if `D` is not an ideal, `n-TG(D)` and `n-TG(R \ D)` are never disjoint. When `n` is even and `-1` is not an `n`-th power modulo the prime ideals forming `D`, no cross-edges need exist, both over products of domains (`Papers.arxiv_2601_10845.section_1_cross_edge_literal_refutation`, witnessed on `ZMod 3 × ZMod 7` with `n = 2` in `Papers.arxiv_2601_10845.not_connected_nTotalGraph_zmod_three_prod_seven_two`) and over a single integral domain (`Papers.arxiv_2601_10845.section_1_cross_edge_domain_literal_refutation`, witnessed on `ℤ` with `3ℤ ∪ 7ℤ` and `n = 2`). The sharp repaired statements are proved in `Papers.arxiv_2601_10845.exists_adj_mem_notMem_of_odd` and `Papers.arxiv_2601_10845.exists_adj_mem_notMem_of_pow_eq_neg_one`.
2. **Section 2, Example 2.7, `Myriam-Ayman-Article.tex:164` — Connectedness of `n-TG(ℤ_m \ D)`**:
   The opening sentence writes that `n-TG(ℤ_m \ D)` is connected for an odd prime `m` and `D = {0}`, omitting the condition `gcd(n, m - 1) = (m - 1) / 2` from Corollary 2.9 (`Papers.arxiv_2601_10845.nTotalGraph_induce_compl_zero_connected_iff`). The concrete example `3-TG(ℤ_7 \ {0}) ≃g K_{3,3}` is connected (`Papers.arxiv_2601_10845.nTotalGraph_induce_compl_zero_zmod_seven_three_iso`), whereas `2-TG(ℤ_7 \ {0})` is edgeless and disconnected (`Papers.arxiv_2601_10845.example_2_7_sharpness_not_connected`).
3. **Section 2, Example 2.8 & Figure `fig:F6graph`, `Myriam-Ayman-Article.tex:196–229` — Edge pairings in `5-TG(𝔽₉ \ {0})`**:
   `5-TG(𝔽₉ \ {0})` is indeed isomorphic to four disjoint copies of `K_{1,1}` (`Papers.arxiv_2601_10845.nTotalGraph_induce_compl_zero_galoisField_three_two_five_iso`). However, in `𝔽₉ = 𝔽₃[x]/(x² + 1)` we have `x⁵ = x`, so `1⁵ + x⁵ = 1 + x ≠ 0` and `2⁵ + (2x)⁵ = 2 + 2x ≠ 0`; thus the pairs `{1, x}` and `{2, 2x}` drawn in Figure `fig:F6graph` are nonadjacent, while the actual matching edges are `{1, 2}` and `{x, 2x}` (`Papers.arxiv_2601_10845.nTotalGraph_induce_compl_zero_ff9_figure_discrepancy`).
4. **Section 2, Example 2.11(2), `Myriam-Ayman-Article.tex:260` — Diameter of `5-TG(𝔽₉ \ {0})`**:
   The manuscript states `diam(5-TG(𝔽₉ \ D)) = 1`. Because `5-TG(𝔽₉ \ {0})` is four disjoint copies of `K_{1,1}` (as in Example 2.8), it is disconnected and its extended diameter is `⊤`, not `1` (`Papers.arxiv_2601_10845.nTotalGraph_induce_compl_zero_galoisField_three_two_five_ediam_egirth`, consistent with `Papers.arxiv_2601_10845.nTotalGraph_induce_compl_zero_ediam_mem`).
5. **Section 2.1, Remark 2.13(2), `Myriam-Ayman-Article.tex:281` — Connectivity vs. sums equal to `1` from `D`**:
   The manuscript states an unconditional equivalence between connectivity of `n-TG(R)` and writing `1` as a finite sum from `D`. The forward direction holds for all `1 ≤ n` (`Papers.arxiv_2601_10845.idealUnion_sum_one_of_connected`), but the converse fails for even `n` without an `n`-th root of `-1` (`Papers.arxiv_2601_10845.remark_2_13_2_literal_refutation`, witnessed on `ℤ` with `D = 3ℤ ∪ 7ℤ` and `n = 2` in `Papers.arxiv_2601_10845.not_connected_nTotalGraph_int_three_seven_two`). Sharp equivalences hold under `Odd n` (`Papers.arxiv_2601_10845.connected_iff_sum_one_of_odd`) or `∃ u, u ^ n = -1` (`Papers.arxiv_2601_10845.connected_iff_sum_one_of_pow_eq_neg_one`).
6. **Section 2.1, Corollary 2.16, `Myriam-Ayman-Article.tex:305` — Distinctness of maximal ideals**:
   Corollary 2.16 states `D = M_1 ∪ ⋯ ∪ M_k` (`k ≥ 2`) for maximal ideals `M_i`; pairwise distinctness (`Pairwise (fun i j ↦ M i ≠ M j)`) follows from the section-level incomparability standing assumption (`Myriam-Ayman-Article.tex:275`) and is recorded explicitly in `Papers.arxiv_2601_10845.nTotalGraph_maximalUnion_connected_and_ediam_eq_two_of_odd`.
7. **Section 2.1, Corollary 2.25 proof step, `Myriam-Ayman-Article.tex:385` — `diam(n-TG(R)) = d(0, 1)`**:
   The inequality `m - 2 ≤ diam(n-TG(R \ D))` holds unconditionally for all finite products of integral domains (`Papers.arxiv_2601_10845.sub_two_le_ediam_induce_compl_of_ediam_eq`, with `2 ≤ m` from `Papers.arxiv_2601_10845.two_le_ediam_of_prod_isDomain_idealUnion`). However, the intermediate identity `diam(n-TG(R)) = d(0, 1)` used in the manuscript proof fails for `R = ℤ`, `D = 2ℤ ∪ 3ℤ`, and `n = 2`, where `edist 0 1 = 2` while `ediam = 3` (`Papers.arxiv_2601_10845.nTotalGraph_int_two_three_two_edist_ne_ediam`).
8. **Section 2.1, Example 2.26, `Myriam-Ayman-Article.tex:389` — Diameter of `n-TG(ℤ[X])` over `(2, X) ∪ (3, X)`**:
   The manuscript states `diam(n-TG(ℤ[X])) = 3`. Since `(2, X)` and `(3, X)` are coprime (`3 - 2 = 1`), `n-TG(ℤ[X])` has extended diameter `2`, not `3`, while `1 ≤ ediam (induce Dᶜ)` still holds (`Papers.arxiv_2601_10845.nTotalGraph_polynomial_int_two_three_X_ediam_eq_two`).
9. **Section 2.1, Theorem 2.28, `Myriam-Ayman-Article.tex:397` — Connectivity over first-coordinate prime pullbacks**:
   The literal coprimality equivalence (`n-TG(R)` is connected iff `P_r` and `P_s` are coprime in `R_1`) is refuted under all standing hypotheses for both the existential and universal coprimality readings (`Papers.arxiv_2601_10845.theorem_2_28_literal_refutation`, and even when restricted to `Odd n` at `n = 1` in `Papers.arxiv_2601_10845.theorem_2_28_odd_literal_refutation`): for `ℓ ≥ 3`, `n-TG(R)` can be connected when no two ideals are coprime (`Papers.arxiv_2601_10845.exists_three_primes_pi_fst_connected_not_coprime` on `(ZMod 2)[X₀, X₁]`), and for even `n`, coprime primes need not yield connectivity (`Papers.arxiv_2601_10845.exists_two_primes_pi_fst_coprime_not_connected` on `ℤ × ℤ`, `n = 2`). The sharp repaired characterizations are proved in `Papers.arxiv_2601_10845.nTotalGraph_pi_fst_connected_iff_of_odd`, `Papers.arxiv_2601_10845.nTotalGraph_pi_fst_connected_iff_of_pow_eq_neg_one`, `Papers.arxiv_2601_10845.nTotalGraph_pi_fst_two_primes_connected_iff_coprime_of_odd`, and `Papers.arxiv_2601_10845.nTotalGraph_pi_fst_two_primes_connected_iff_coprime_of_pow_eq_neg_one`. No downstream results in the paper depend on the unrefined statement.
10. **Section 2.1, Example 2.32 & Figure `f9`, `Myriam-Ayman-Article.tex:426–472` — Edges in `2-TG(ℤ₂ × ℤ₃)`**:
    `2-TG(ℤ₂ × ℤ₃)` is indeed connected (`Papers.arxiv_2601_10845.nTotalGraph_zmod_two_prod_three_two_connected`), yet Figure `f9` draws edges `(0, 1) - (1, 1)` and `(0, 2) - (1, 2)` (which do not exist since `(0, 1)² + (1, 1)² = (1, 2) ∉ D` and `(0, 2)² + (1, 2)² = (1, 2) ∉ D`) while omitting the edges `(0, 0) - (0, 2)` and `(1, 0) - (1, 2)` (`Papers.arxiv_2601_10845.nTotalGraph_zmod_two_prod_three_two_figure_discrepancy`).
11. **Section 2.1, Example 2.35, `Myriam-Ayman-Article.tex:483` — Connectivity of `n-TG(𝔽₅ × 𝔽₅)`**:
    The manuscript claims `n-TG(𝔽₅ × 𝔽₅)` is always connected. Because `a⁴ = 1` for every `a ∈ 𝔽₅ˣ`, `(1, 1)` is isolated whenever `4 ∣ n`. The sharp characterization `(nTotalGraph (ZMod 5 × ZMod 5) D n).Connected ↔ ¬ 4 ∣ n` for all `n ≥ 1` (with explicit disconnection at `n = 4`) is proved in `Papers.arxiv_2601_10845.nTotalGraph_zmod_five_prod_five_connected_iff`.
12. **Section 2.1, Theorem 2.38 & Example 2.39, `Myriam-Ayman-Article.tex:509–518` — Girth of `n-TG(R \ D)` and cycles in `2-TG(ℤ₂ × ℤ₃)`**:
    In Theorem 2.38(2)–(3), the manuscript proof assumes `char(R) ≠ 2`; the classification `egirth ∈ {3, 4, ⊤}` actually holds unconditionally across all characteristics and all `n : ℕ` (`Papers.arxiv_2601_10845.nTotalGraph_induce_compl_egirth_mem`). In Example 2.39(1)–(2), `egirth(2-TG(D)) = 3` and `egirth(2-TG(R \ D)) = ⊤` both hold, yet `(1, 0)` and `(0, 2)` are nonadjacent in `2-TG(ℤ₂ × ℤ₃)` (`Papers.arxiv_2601_10845.nTotalGraph_induce_mem_zmod_two_prod_three_two_egirth`), and `2-TG(R \ D)` is not totally disconnected since `(1, 1)` and `(1, 2)` are adjacent (`Papers.arxiv_2601_10845.nTotalGraph_induce_compl_zmod_two_prod_three_two_egirth`).

## Module-by-Module Mapping

| Manuscript Section | Lean Module | Key Contents |
| :--- | :--- | :--- |
| Section 1 (defs, primes) | [`Defs.lean`](Papers/arxiv_2601_10845/Defs.lean) | `nTotalGraph`, `minSpanSize`, finite prime-union avoidance lemmas |
| Section 1 (`n-TG(D)`, metrics) | [`GraphMetrics.lean`](Papers/arxiv_2601_10845/GraphMetrics.lean) | Connectivity and completeness of `n-TG(D)`, cross-edges between `D` and `R \ D`, `ediam`/`egirth` of `sigmaSum` and `completeBipartiteGraph` |
| Section 2 (lines 91–271) | [`FiniteFieldCase.lean`](Papers/arxiv_2601_10845/FiniteFieldCase.lean) | `TauCeti.powerSubgroup Rˣ n`, Lemmas 2.1–2.2, `char(R) = 2` clique decomposition, `char(R) ≠ 2` `⊥` vs. `K_{d,d}`, connectivity criterion, `ediam`/`egirth` classifications, finite-product disconnectedness |
| Section 2.1 (lines 273–378) | [`DomainConnectivity.lean`](Papers/arxiv_2601_10845/DomainConnectivity.lean) | Sum-to-one connectivity (Remark 2.13), `0`-to-`1` reachability (Theorem 2.14), coprime/maximal ideal diameter `2`, complement-to-ambient connectivity, `ediam = minSpanSize = edist 0 1` |
| Section 1 & Cor. 2.25 | [`ComplementDiameter.lean`](Papers/arxiv_2601_10845/ComplementDiameter.lean) | Single-prime disjointness, `2 ≤ ediam` on products of domains, unconditional `m - 2 ≤ ediam (induce Dᶜ)` |
| Section 2.1 (lines 396–521) | [`ProductAndGirth.lean`](Papers/arxiv_2601_10845/ProductAndGirth.lean) | Coordinate-pullback connectivity transfer, repaired Theorem 2.28 (general span & two-ideal coprimality), distinct-coordinate diameter `2`, girth classifications `{3, ⊤}` and `{3, 4, ⊤}` |
| Section 2.1 (lines 522–529) | [`PrescribedDiameter.lean`](Papers/arxiv_2601_10845/PrescribedDiameter.lean) | Theorem 2.40 integral domains `(ZMod 2)[X₀, ..., X_{d-1}]` with prescribed `ediam = m ≥ 2` for all `n ≥ 1` |
| Sections 2 & 2.1 examples | [`ExamplesAndCounterexamples.lean`](Papers/arxiv_2601_10845/ExamplesAndCounterexamples.lean) | All 22 manuscript examples on `GaloisField`, `ZMod`, `ℤ`, `Polynomial`, and `MvPolynomial`, plus TikZ figure discrepancy checks (`fig:F6graph`, `f9`) |
| Discrepancies & non-vacuity | [`Counterexamples.lean`](Papers/arxiv_2601_10845/Counterexamples.lean) | Counterexamples, literal refutations (Sec. 1 product & domain, Rem. 2.13(2), Thm. 2.28 all `n` & `Odd n`), Ex. 2.7 sharpness, and non-degenerate joint-hypothesis non-vacuity witnesses |

Umbrella import: [`Papers/arxiv_2601_10845.lean`](Papers/arxiv_2601_10845/).
