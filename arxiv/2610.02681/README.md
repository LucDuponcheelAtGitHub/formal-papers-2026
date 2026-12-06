# Positive Discrepancy of Graphs Far from Turán Graphs (`arXiv:2610.02681v2`)

Lean 4 formalization of Leyou Xu and Bo Zhou, *Positive discrepancy of graphs far from Turán graphs*, `arXiv:2610.02681v2` (`turan_discrepancy-2.tex`).

## Source & Attribution

- **Title**: *Positive discrepancy of graphs far from Turán graphs*
- **Author(s)**: Leyou Xu, Bo Zhou
- **Copyright**: Copyright © 2026 Leyou Xu, Bo Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02681 (`arXiv:2610.02681v2`, staged source `turan_discrepancy-2.tex`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Lower bound $1 \le d$ in the introductory sparse branch (`turan_discrepancy-2.tex:99-109`, `arXiv:2610.02681v2`)**: In Section 1 (*Introduction*), the unnumbered quotation of Räty, Sudakov, and Tomon (*Trans. Amer. Math. Soc.* 379 (2026), 2111–2140, Theorem 1.2) writes the first piecewise regime as $d \le n^{2/3}$, omitting the lower bound $1 \le d$ present in Räty–Sudakov–Tomon (2026), Theorem 1.2. Without $1 \le d$, for every constant $c > 0$ and threshold $N \ge 2$, a single-edge graph $G$ on $n = 2k^2 \ge \max\{N, 3\}$ vertices ($k > 1/c$) has positive average degree $d = 2/n = 1/k^2 \in (0, n^{2/3}]$ and positive discrepancy $\disc^+(G) = 1 - \binom{n}{2}^{-1} \le 1 < 2ck = c\, d^{1/2} n$. We record a compiling counterexample (`Papers.arxiv_2610_02681.intro_raty_sudakov_tomon_omitted_lower_bound_counterexample` and `Papers.arxiv_2610_02681.not_intro_raty_sudakov_tomon_without_one_le`, proved under standard Lean axioms in `Papers/arxiv_2610_02681/IntroLiterature.lean`) and formalize `Papers.arxiv_2610_02681.intro_raty_sudakov_tomon_discrepancy` with the hypothesis `1 ≤ G.averageDegree` ($1 \le d$) restored. None of the main results or proofs of Xu and Zhou in `arXiv:2610.02681v2` depend on this introductory quotation.
2. **Typographical duplication in Conjectures 1 and 2 (`turan_discrepancy-2.tex:115-116`, `132-133`, `arXiv:2610.02681v2`)**: In Section 1 (*Introduction*), Conjecture 1 and Conjecture 2 contain a minor LaTeX typographical duplication (`Let $\eps>0>0$` and `$\eps>0$-far`, consistent with `\eps` accidentally expanded to `\eps>0`). `Papers.arxiv_2610_02681.RatySudakovTomonPositiveDiscrepancyFarFromTuranConjecture` (`raty_sudakov_tomon_conjecture_one`) and `Papers.arxiv_2610_02681.RatySudakovTomonSecondEigenvalueFarFromTuranConjecture` (`raty_sudakov_tomon_conjecture_two`) formalize the intended hypothesis `ε > 0` and `IsEpsFarFromEveryTuran G ε`, matching Theorem 1.2, Corollary 1.3, and Conjectures 8.1–8.2 of Räty–Sudakov–Tomon (2026).

## Module Map

### Shared `PaperLib/` Foundations
- `PaperLib/Combinatorics/SimpleGraph/PositiveDiscrepancy.lean`: canonical `SimpleGraph.globalEdgeDensity`, `SimpleGraph.setDiscrepancy`, `SimpleGraph.positiveDiscrepancy`, order characterizations, isomorphism invariance, single-edge bounds, and extremal evaluations (`⊥`, `⊤`), proved under standard Lean axioms.
- `PaperLib/Combinatorics/SimpleGraph/RatySudakovTomon.lean`: Räty–Sudakov–Tomon (2026) density-regime theorems `SimpleGraph.raty_sudakov_tomon_sparse_medium`, `SimpleGraph.raty_sudakov_tomon_subhalf`, unified `SimpleGraph.raty_sudakov_tomon_discrepancy`, $1$-regular matching base case (`SimpleGraph.pairedMatchingGraph`), $d < 1$ sparse-regime counterexample (`SimpleGraph.exists_counterexample_without_one_le_averageDegree`), and $T_2(2m)$ boundary sharpness (`SimpleGraph.positiveDiscrepancy_turanGraph_two_mul_two_le`), all proved unconditionally under standard Lean axioms.

### `Papers/arxiv_2610_02681/` Modules
- `Papers/arxiv_2610_02681/GraphDefs.lean`: labeled and isomorphism edit distances (`labeledEditDist`, `isoEditDist`), $\varepsilon$-far / $\varepsilon$-close predicates (`IsEpsFarFrom`, `IsEpsFarFromEveryTuran`), induced $P_3$ counts, unions and balanced unions of cliques, cluster/balanced-cluster edit distances (`clusterEditDist`, `balancedClusterEditDist`), Turán complement bridges, and $\delta$-dense/empty/full/exceptional pair predicates.
- `Papers/arxiv_2610_02681/MatrixDefs.lean`: paper bridges on canonical `SimpleGraph.allOnesMatrix`, `Matrix.frobInner`, `PaperLib.Matrix.frobNorm`, `Matrix.l2OpNorm`, `Matrix.IsHermitian.posPart`/`negPart`/`posSquareEnergy`, and `PaperLib.FullyNonlinearElliptic.subspaceProjMatrix`/`subspaceTrace` (`posSemidef_allOnesMatrix`, `frobInner_nonneg_of_posSemidef`, `l2OpNorm_le_frobNorm`, `subspaceTrace_eq_frobInner`), ordered eigenvalues (`leastEigenvalue`, `secondEigenvalue`, `graphLeastEigenvalue`, `graphSecondEigenvalue`), and PSD Gram realizations (`exists_gram_vectors_of_posSemidef_rank_le`).
- `Papers/arxiv_2610_02681/MatrixPreliminaries.lean`: Lemma 2.1 (`leastEigenvalue_sub_ge_weyl`), Lemma 2.2 (`abs_arcsin_sub_le_sq`, `integral_sign_mul_bivariateStdGaussian`, `frobInner_sub_frobNorm_sq_le_of_rounding`), and Lemma 2.3 (`posPartEnergy` calculus on `Matrix.IsHermitian.posSquareEnergy`, Fréchet differentiability `contDiff_posPartEnergy_selfAdjoint`, and coordinate derivatives `hasDerivAt_posPartEnergy_sub_diagonal_update`).
- `Papers/arxiv_2610_02681/RegularGraphSpectral.lean`: Lemma 2.4 (`regular_secondEigenvalue_nonneg`, `regular_compl_leastEigenvalue_eq`, `regular_positiveDiscrepancy_le`, `regular_secondEigenvalue_ge_sqrt_two_sub_one_of_not_isUnionOfCliques_compl`, `regular_positiveDiscrepancy_le_of_not_isUnionOfCliques_compl`).
- `Papers/arxiv_2610_02681/BalancedCliques.lean`: Lemma 3.2 (`clusterEditDist_le_three_mul_sqrt_card_mul_inducedP3Count`), subset isolation (`clusterEditDist_le_sub_card_mul_add_induce`), and Lemma 3.6 (`balancedClusterEditDist_le_of_clusterEditDist_le`).
- `Papers/arxiv_2610_02681/StructuralPartition.lean`: Lemma 3.1 (`not_exists_deltaFull_deltaFull_deltaEmpty_of_leastEigenvalue_ge`) and Lemma 3.4 (`exists_equipartition_few_exceptional_of_lowRank_posSemidef_approx`).
- `Papers/arxiv_2610_02681/SpectralTail.lean`: Lemma A.1 (`eigTailSum_compression`, `eigTailSum_le_max_quadratic`) and Lemma A.2 (`eigTailSum_tail_le`).
- `Papers/arxiv_2610_02681/SpectralCompression.lean`: Proposition 3.3 (`exists_lowRank_posSemidef_approx`).
- `Papers/arxiv_2610_02681/StructureTheorem.lean`: Theorem 3.5 (`exists_card_threshold_clusterEditDist_le`).
- `Papers/arxiv_2610_02681/DiscrepancyCertificate.lean`: Lemma 4.1 (`sum_abs_degree_sub_averageDegree_le`) and Lemma 4.2 (`exists_diag_posSemidef_certificate`).
- `Papers/arxiv_2610_02681/MainResults.lean`: Theorem 1.2 (`exists_pos_positiveDiscrepancy_ge_of_isEpsFarFromEveryTuran`), Corollary 1.3 (`exists_pos_graphSecondEigenvalue_ge_of_isEpsFarFromEveryTuran`), affirmative proofs of Conjectures 1 and 2 (`raty_sudakov_tomon_conjecture_one`, `raty_sudakov_tomon_conjecture_two`), and joint-hypotheses verification on $C_5$ (`joint_hypotheses_witness_cycle5`).
- `Papers/arxiv_2610_02681/IntroLiterature.lean`: introductory Räty–Sudakov–Tomon bound (`intro_raty_sudakov_tomon_discrepancy`), counterexamples without `1 ≤ d` (`intro_raty_sudakov_tomon_omitted_lower_bound_counterexample`, `not_intro_raty_sudakov_tomon_without_one_le`), and balanced bipartite Turán sharpness (`intro_turan_bipartite_linear_positiveDiscrepancy`).
- `formalization.yaml`: v0.4 formalization provenance, license, and status manifest.

## Source Item Map (19 Compiled Items)

1. Section 1, unnumbered theorem (`turan_discrepancy-2.tex` L99–109, citing Räty–Sudakov–Tomon 2026 Theorem 1.2) -> `IntroLiterature.intro_raty_sudakov_tomon_discrepancy` (repaired with `1 ≤ d`; counterexample `intro_raty_sudakov_tomon_omitted_lower_bound_counterexample`, `not_intro_raty_sudakov_tomon_without_one_le`).
2. Section 1, Conjecture 1 (`\label{c1}`, L115–120) -> `MainResults.RatySudakovTomonPositiveDiscrepancyFarFromTuranConjecture`, `MainResults.raty_sudakov_tomon_conjecture_one`.
3. Section 1, Conjecture 2 (`\label{c2}`, L132–134) -> `MainResults.RatySudakovTomonSecondEigenvalueFarFromTuranConjecture`, `MainResults.raty_sudakov_tomon_conjecture_two`.
4. Section 1, Theorem 1.2 (`\label{thm:discrepancy}`, L145–148) -> `MainResults.exists_pos_positiveDiscrepancy_ge_of_isEpsFarFromEveryTuran`.
5. Section 1, Corollary 1.3 (`\label{cor:eigenvalue}`, L155–158) -> `MainResults.exists_pos_graphSecondEigenvalue_ge_of_isEpsFarFromEveryTuran`.
6. Section 2, Lemma 2.1 (`\label{weyl}`, L237–239) -> `MatrixPreliminaries.leastEigenvalue_sub_ge_weyl`.
7. Section 2, Lemma 2.2 (`\label{lem:rounding}`, L249–264) -> `MatrixPreliminaries.frobInner_sub_frobNorm_sq_le_of_rounding`.
8. Section 2, Lemma 2.3 (`\label{lem:positivepart}`, L268–274) -> `MatrixPreliminaries.posPartEnergy` and associated lemmas (`frobInner_sub_frobNorm_sq_eq_posSquareEnergy_iff`, `contDiff_posPartEnergy_selfAdjoint`, `hasFDerivAt_posPartEnergy_selfAdjoint`, `hasDerivAt_posPartEnergy_sub_diagonal_update`).
9. Section 2, Lemma 2.4 (`\label{lem:regular}`, L282–289) -> `RegularGraphSpectral.regular_*` lemmas.
10. Section 3.1, Lemma 3.1 (`\label{lem:obstruction}`, L314–342) -> `StructuralPartition.not_exists_deltaFull_deltaFull_deltaEmpty_of_leastEigenvalue_ge`.
11. Section 3.1, Lemma 3.2 (`\label{lem:editing}`, L348–383) -> `BalancedCliques.clusterEditDist_le_three_mul_sqrt_card_mul_inducedP3Count`.
12. Section 3.1, Proposition 3.3 (`\label{prop:lowrank}`, L390–395) -> `SpectralCompression.exists_lowRank_posSemidef_approx`.
13. Section 3.1, Lemma 3.4 (`\label{lem:partition}`, L403–413) -> `StructuralPartition.exists_equipartition_few_exceptional_of_lowRank_posSemidef_approx`.
14. Section 3.1, Theorem 3.5 (`\label{thm:structure}`, L418–481) -> `StructureTheorem.exists_card_threshold_clusterEditDist_le`.
15. Section 3.2, Lemma 3.6 (`\label{lem:balance}`, L490–526) -> `BalancedCliques.balancedClusterEditDist_le_of_clusterEditDist_le`.
16. Section 4.1, Lemma 4.1 (`\label{lem:degrees}`, L534–550) -> `DiscrepancyCertificate.sum_abs_degree_sub_averageDegree_le`.
17. Section 4.1, Lemma 4.2 (`\label{lem:certificate}`, L555–596) -> `DiscrepancyCertificate.exists_diag_posSemidef_certificate`.
18. Appendix A, Lemma A.1 (`\label{lem:compression}`, L721–755) -> `SpectralTail.eigTailSum_compression`.
19. Appendix A, Lemma A.2 (`\label{lem:tail}`, L766–812) -> `SpectralTail.eigTailSum_tail_le`.
