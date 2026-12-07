# Stability of Shifted Complexes via the Second-Moment Defect of the Up-Laplacian

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Vinayak Gupta, *"Stability of Shifted
Complexes via the Second-Moment Defect of the Up-Laplacian"* (`arXiv:2608.15358v1`), proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All compiled definitions, examples, lemmas, propositions, theorems, and corollaries in
Vinayak Gupta, *"Stability of Shifted Complexes via the Second-Moment Defect of the
Up-Laplacian"* (`arXiv:2608.15358v1`, `stability_1_.tex`) hold
verbatim under the paper's standing hypotheses.

None.

## Source & Attribution

- **Title**: *Stability of Shifted Complexes via the Second-Moment Defect of the Up-Laplacian*
- **Author(s)**: Vinayak Gupta
- **Copyright**: Copyright © 2026 Vinayak Gupta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15358 (`arXiv:2608.15358v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2608.15358v1` (`stability_1_.tex`).
- **Coverage**: All definitions, examples, remarks, lemmas, propositions, theorems, and corollaries of Sections 1–6, including the quantitative stability theorem for $r$-uniform families, the spectral stability theorem for pure $k$-dimensional simplicial complexes, the zero-defect shiftedness characterization (`\eqref{eq:equality}`), and the threshold-graph stability corollary.

## Module Overview

- [`Papers/arxiv_2608_15358.lean`](Papers/arxiv_2608_15358/): Top-level umbrella module re-exporting all five paper modules.
- [`Papers/arxiv_2608_15358/Defect.lean`](Papers/arxiv_2608_15358/Defect.lean): $r$-uniform families (`IsUniform`), vertex degrees (`vertexDegree`), elementary shifts (`elementaryShift`), shiftedness (`IsShifted`), admissible/successful shift counts (`admissibleCount`, `successfulCount`), shifting defect (`shdef`), ridge-adjacency count (`adjCount`), exchange distance (`halfSymmDiff`, `distShifted`), active-vertex shrinking witnesses (`vanishingExample`), and the closed defect formula (`shdef_eq_nat`, `shdef_eq_int`, `shdef_eq_real`).
- [`Papers/arxiv_2608_15358/Compression.lean`](Papers/arxiv_2608_15358/Compression.lean): Full $(i, j)$-compression (`compression`, `movedSet`, `keptSet`), degree and distance formulas, monotonicity of `adjCount` (`adjCount_le_adjCount_compression`), defect drop (`shdef_compression_add_le`), weight termination (`weight`, `not_exists_infinite_nontrivial_compression`), quantitative stability (`exists_shifted_stability_nat`, `exists_shifted_stability`, `distShifted_le_shdef`), sharpness examples (`sharpExampleTwo`, `sharpExampleThree`), and unbounded singleton gap witnesses (`shdef_singleton_eq`, `exists_singleton_gap_ge`).
- [`Papers/arxiv_2608_15358/Spectral.lean`](Papers/arxiv_2608_15358/Spectral.lean): Facet families (`facets`), complex shiftedness (`IsShiftedComplex`), conjugate degrees (`conjDegree`, `sum_conjDegree_sq_eq`, `tsum_conjDegree_sq_eq`), the up-Laplacian second-moment defect identity (`secondMomentDefect_eq_two_mul_shdef`, `tsum_secondMomentDefect_eq_two_mul_shdef`), spectral stability (`spectral_stability`, `tsum_spectral_stability`), zero-defect shiftedness and permutation-isomorphism characterizations (`isShiftedComplex_of_secondMomentDefect_eq_zero`, `secondMomentDefect_eq_zero_iff_exists_perm_isShiftedComplex`), and four-vertex witnesses (`pathFourOrderedComplex`, `ambientComplexWitness`, `ambientComplexTarget`).
- [`Papers/arxiv_2608_15358/GraphBridge.lean`](Papers/arxiv_2608_15358/GraphBridge.lean): Correspondence between simple graphs and $2$-uniform families (`edgeFamily`, `graphOfEdgeFamily`), equivalence between shifted $2$-uniform families and threshold graphs (`isThresholdGraph_graphOfEdgeFamily`, `isShifted_edgeFamily_iff_isThresholdGraph`, `exists_perm_isShifted_edgeFamily_iff_isThresholdGraph`), graph Laplacian second moment (`sum_eigenvalues_sq_lapMatrix`), and the graph second-moment defect identity (`graphSecondMomentDefect_eq_two_mul_shdef`, `tsum_graphSecondMomentDefect_eq_two_mul_shdef`).
- [`Papers/arxiv_2608_15358/ThresholdGraphStability.lean`](Papers/arxiv_2608_15358/ThresholdGraphStability.lean): Active-vertex reduction to `spectral_stability` (`k = 1`), threshold-graph stability (`thresholdGraph_stability`, `tsum_thresholdGraph_stability`), zero-defect thresholdness characterizations (`isThresholdGraph_of_graphSecondMomentDefect_eq_zero`, `graphSecondMomentDefect_eq_zero_iff_isThresholdGraph_unlabeled`), and four-vertex graph witnesses (`diamondGraphOrdered`, `pathGraphFourOrdered`).
- `## Formalization Notes`: Formalization notes log (`None.`).

## Source-to-Lean Correspondence

| Source Reference | Mathematical Content | Lean Declaration(s) |
|:--- |:--- |:--- |
| `\label{def:shift}` | Elementary shift $S_{ij}(A)$ and shiftedness | `elementaryShift`, `elementaryShift_eq_map_swap`, `elementaryShift_invol`, `IsShifted` |
| `\label{def:NR}`, `\eqref{eq:defzero}` | Admissible/successful counts $N_{ij}, R_{ij}$ and defect $\mathrm{shdef}(\mathcal{F})$ | `admissibleCount`, `successfulCount`, `shdef`, `shdef_eq_zero_iff_isShifted` |
| `\label{def:A}` | Ridge-adjacency count $A(\mathcal{F})$ | `adjCount`, `orderedAdjPairs`, `card_orderedAdjPairs_eq_two_mul_adjCount` |
| `\label{def:dist}` | Symmetric-difference distance $\mathrm{dist}_{\mathrm{sh}}(\mathcal{F})$ | `halfSymmDiff`, `distShifted`, `distShifted_le`, `distShifted_eq_zero_of_isShifted` |
| `\label{ex:vanishing}` | Active-vertex shrinking example $\{123, 124\}$ on $\mathrm{Fin}\,5$ | `vanishingExample`, `vanishingExampleShifted`, `vanishingExampleCompressed`, `compression_vanishingExample_zero_one` |
| `\label{lem:formula}` | Closed defect formula $\mathrm{shdef}(\mathcal{F}) = \sum_v v\,d_v(\mathcal{F}) - \binom{r}{2}m - A(\mathcal{F})$ | `weightedDegreeSum`, `sum_admissibleCount_add_choose`, `sum_successfulCount_eq_adjCount`, `shdef_add_choose_add_adjCount`, `shdef_eq_nat`, `shdef_eq_real` |
| `\label{def:compression}`, `\label{lem:basic}` | Full $(i, j)$-compression $C_{ij}\mathcal{F}$, degrees, and exchange distance | `movedSet`, `keptSet`, `compression`, `card_compression`, `vertexDegree_compression_left`, `vertexDegree_compression_right`, `halfSymmDiff_self_compression` |
| `\label{lem:Amonotone}` | Monotonicity $A(C_{ij}\mathcal{F}) \ge A(\mathcal{F})$ for $i < j$ | `adjCount_le_adjCount_compression` |
| `\label{prop:drop}` | Defect drop $\mathrm{shdef}(C_{ij}\mathcal{F}) \le \mathrm{shdef}(\mathcal{F}) - (j - i)t$ | `weightedDegreeSum_compression_add`, `shdef_compression_add_le`, `shdef_compression_add_card_le` |
| `\label{def:weight}`, `\label{lem:termination}` | Weight $W(\mathcal{F})$ and finite termination of compressions | `weight`, `weight_compression_add`, `weight_compression_lt`, `not_exists_infinite_nontrivial_compression` |
| `\label{thm:introA}`, `\label{thm:stability}` | Quantitative stability $\tfrac{1}{2}\lvert \mathcal{F} \triangle \mathcal{H} \rvert \le W(\mathcal{F}) - W(\mathcal{H}) \le \mathrm{shdef}(\mathcal{F})$ and $\mathrm{dist}_{\mathrm{sh}}(\mathcal{F}) \le \mathrm{shdef}(\mathcal{F})$ | `exists_shifted_stability_nat`, `exists_shifted_stability`, `exists_shifted_halfSymmDiff_le_shdef`, `distShifted_le_shdef`, `exists_eq_distShifted`, `distShifted_eq_zero_iff` |
| `\label{rmk:sharp}` | Sharpness examples $\{0, 2\} \subseteq \binom{\mathrm{Fin}\,3}{2}$ and $\{0, 1, 3\} \subseteq \binom{\mathrm{Fin}\,5}{3}$ | `sharpExampleTwo`, `shdef_sharpExampleTwo`, `distShifted_sharpExampleTwo`, `sharpExampleThree`, `shdef_sharpExampleThree`, `distShifted_sharpExampleThree` |
| `\label{rmk:gap}` | Exact singleton defect $\sum_t (v_t - t)$ and unbounded gap | `shdef_singleton_eq`, `distShifted_singleton_le_one`, `exists_singleton_gap_ge` |
| `\label{thm:import}`, `\eqref{eq:defect}` | Second-moment defect identity $\sum_{r \ge 1} (d_r^{\mathrm{v},\mathsf{T}}(K))^2 - \sum_r \lambda_r(K)^2 = 2\,\mathrm{shdef}(K)$ | `conjDegree`, `sum_conjDegree_sq_eq`, `tsum_conjDegree_sq_eq`, `card_ridgeAdjacentCellPairs_eq_adjCount`, `secondMomentDefect_eq_two_mul_shdef`, `tsum_secondMomentDefect_eq_two_mul_shdef` |
| `\label{thm:introB}`, `\label{thm:spectral}` | Spectral stability bound for pure $k$-dimensional simplicial complexes | `spectral_stability`, `tsum_spectral_stability`, `distShifted_facets_le_secondMomentDefect`, `tsum_distShifted_facets_le_secondMomentDefect` |
| `\label{cor:graph}` | Threshold-graph stability and zero-defect thresholdness | `edgeFamily`, `graphOfEdgeFamily`, `isThresholdGraph_graphOfEdgeFamily`, `isShifted_edgeFamily_iff_isThresholdGraph`, `sum_eigenvalues_sq_lapMatrix`, `thresholdGraph_stability`, `tsum_thresholdGraph_stability`, `isThresholdGraph_of_graphSecondMomentDefect_eq_zero` |
| `\label{rmk:ambient}`, `\eqref{eq:equality}` | Active-vertex shrinking witness and zero-defect isomorphism characterizations | `ambientComplexWitness`, `ambientComplexTarget`, `not_exists_pure_facets_eq_ambientComplexTarget`, `permuteVertices`, `secondMomentDefect_eq_zero_iff_exists_perm_isShiftedComplex`, `graphSecondMomentDefect_eq_zero_iff_isThresholdGraph_unlabeled` |
