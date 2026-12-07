# Formalization of `arXiv:2606.19650v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. All definitions, lemmas, remarks, theorems, and examples from `arXiv:2606.19650v1` are formalized directly as stated in the paper.

## Source & Attribution

- **Title**: *A Capacitary Approach to Semilinear Elliptic Inequalities with Potentials on Weighted Graphs*
- **Author(s)**: Mohamed Jleli, Bessem Samet
- **Copyright**: Copyright © 2026 Mohamed Jleli, Bessem Samet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.19650 (`arXiv:2606.19650v1`, `article.tex`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2606_19650.lean` and `Papers/arxiv_2606_19650/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory provides a complete, unconditional formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all definitions, lemmas, remarks, nonexistence theorems, and comparison/sharpness examples in `arXiv:2606.19650v1` (Sections 1–6), with all paper declarations isolated inside `namespace Papers.arxiv_2606_19650`:

- **Axioms**: Verified under standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`, via `lake exe axioms --module Papers.arxiv_2606_19650`).
- **Imported `megatheorem`s**: None.
- **Assumed open conjectures or conditional hypotheses**: None. Every theorem (including the Monticelli–Punzo–Somaglia pseudo-metric annular nonexistence criterion in Section 1, the main $H$-Laplacian capacitary nonexistence theorem in Sections 3–4, the comb-graph comparison example in Section 5, and the sharpness example and positive solution construction in Section 6) is proved unconditionally under standard Lean axioms.

## Section-to-Module Mapping

| Source section (`article.tex`) | Module | Formalized content |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2606_19650.lean` | Public re-export of all modules for `arXiv:2606.19650v1`. |
| Section 1 (Eq. (1.3)) | `Papers/arxiv_2606_19650/CapacitaryNonexistence.lean` | Gu–Huang–Sun edge-to-measure lower bound `HasGuHuangSunCondition`. |
| Section 1 (Eq. (1.4), Theorem 1.1) | `Papers/arxiv_2606_19650/PseudoMetricNonexistence.lean` | Annular `IsBigO` equivalence `eventually_vertexSetMeasure_annulus_le_iff_isBigO`, unconditional proof of Theorem 1.1 (`eq_zero_of_semilinear_ineq_of_pseudometric` and `eq_zero_of_semilinear_ineq_of_pseudometric_isBigO`) on `[PseudoMetricSpace V]` by reducing `(H1)`–`(H4)` to Theorem 3.3 via `quinticCutoff`, and joint hypothesis verification on the unweighted half-line $\mathbb{N}$ (`pseudometric_hypotheses_pathWeight`, `eq_zero_of_semilinear_ineq_pathWeight`). |
| Section 2 (Eq. (2.1), Lemma 2.1, Subsection 2.3, Remark 2.2) | `PaperLib/Combinatorics/WeightedGraph/NormalizedLaplacian.lean` | Extended vertex-set measure `WeightedGraph.vertexSetMeasure`, difference operator `WeightedGraph.edgeDiff` and normalized Laplacian `WeightedGraph.muLaplacian` on `(V, ω, μ)`, discrete integration by parts (`tsum_muLaplacian_mul_eq_neg_half_tsum_edgeDiff`, `neg_half_tsum_edgeDiff_eq_tsum_mul_muLaplacian`, `tsum_muLaplacian_mul_eq_tsum_mul_muLaplacian`), Lemma 2.1 (`eq_zero_or_forall_pos_of_muLaplacian_nonpos`), transformed measure `WeightedGraph.gstMeasure` and $H$-Laplacian `WeightedGraph.muHLaplacian`, Remark 2.2 (`eq_zero_or_forall_pos_of_muHLaplacian_nonpos`), and quotient formula `WeightedGraph.muHLaplacian_div`. |
| Sections 3 & 4 (`(A1)`–`(A3)`, Eqs. (3.1)–(3.3), Theorem 3.3, Eq. (4.1)) | `Papers/arxiv_2606_19650/CutoffCalculus.lean`, `Papers/arxiv_2606_19650/CapacitaryNonexistence.lean` | Positive part `posPart`, smooth $C^2$ cutoff `quinticCutoff`, general $C^2([0, \infty))$ difference bounds `exists_deriv_bounds_of_contDiffOn_Ici`, discrete power-ratio inequality `abs_rpow_add_one_sub_div_add_le`, potential absorption (`muHLaplacian_div_of_potential`, `muLaplacian_mul_add_potential`), transformed inequality `muHLaplacian_div_add_le_zero` (Eq. (4.1)), power-cutoff convexity bound `neg_muHLaplacian_rpow_le`, Theorem 3.3 (`eq_zero_of_semilinear_ineq_of_capacitary`), and its `Finset` `IsBigO` specialization (`eventually_vertexSetMeasure_le_iff_isBigO_finset`, `eq_zero_of_semilinear_ineq_of_capacitary_finset`). |
| Section 5 (Example 5.1, Eqs. (5.1)–(5.2), (5.9)–(5.10)) | `Papers/arxiv_2606_19650/ComparisonCombGraph.lean`, `Papers/arxiv_2606_19650/ComparisonSeparation.lean` | Comb-like weighted graph on $\mathbb{N} \oplus \mathbb{N}$ ($D > 2$, $\mu(b_n) = e^{n^2}$), verification of `(A1)`–`(A3)` and $O(R^D)$ capacity bound, nonexistence for $1 < \sigma \le D / (D - 2)$ (`eq_zero_of_semilinear_ineq_comparison`), failure of `HasGuHuangSunCondition` (`not_hasGuHuangSunCondition_comparison`), dyadic annular-to-ball volume bound (`eventually_vertexSetMeasure_ball_le_of_annulus`), and impossibility of `(H2)` and `(H4)` holding simultaneously for any `PseudoMetricSpace (ℕ ⊕ ℕ)` (`not_pseudometric_annular_growth_comparison`, `not_pseudometric_hypotheses_comparison`). |
| Section 6 (Example 6.1, Eqs. (6.1)–(6.11)) | `Papers/arxiv_2606_19650/SharpnessGraph.lean`, `Papers/arxiv_2606_19650/SharpnessAsymptotics.lean`, `Papers/arxiv_2606_19650/SharpnessSolution.lean` | Weighted half-line on $\mathbb{N}$ with $D = 1 + 2 / (\sigma - 1) + \varepsilon$, $v \equiv 1$, nontrivial potential $w$, and harmonic profile $H(n) = n + n_0$, verifying `(A1)`–`(A3)` with $\gamma = 2$, proving the two-sided capacitary growth $\Theta(R^{2\sigma / (\sigma - 1) + \varepsilon})$ (`exists_capacity_theta_sharpness`, `not_exists_capacity_bigO_sharpness`), proving the asymptotic formula `tendsto_muHLaplacian_sharpnessProfile` and uniform upper bound `exists_muHLaplacian_sharpnessProfile_le`, and constructing a strictly positive solution $u(n) = A (n + n_0)^{1 - \delta} > 0$ (`exists_pos_solution_sharpness`). |

## Verification

```bash
lake build --no-ansi -q PaperLib.Combinatorics.WeightedGraph.NormalizedLaplacian Papers.arxiv_2606_19650
lake exe runLinter --no-build PaperLib.Combinatorics.WeightedGraph.NormalizedLaplacian Papers.arxiv_2606_19650
lake exe module-system PaperLib.Combinatorics.WeightedGraph.NormalizedLaplacian Papers.arxiv_2606_19650
lake exe axioms --module PaperLib.Combinatorics.WeightedGraph.NormalizedLaplacian
lake exe axioms --module Papers.arxiv_2606_19650
```
