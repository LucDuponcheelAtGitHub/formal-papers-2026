# Quantum Bootstrap Product Codes (`arXiv:2601.22363v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Meng-Yuan Li, *Quantum bootstrap product codes* (`arXiv:2601.22363v1`; `QBP20260129.tex`).

## Source & Attribution

- **Title**: *Quantum bootstrap product codes*
- **Author(s)**: Meng-Yuan Li
- **Copyright**: Copyright © 2026 Meng-Yuan Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.22363 (`arXiv:2601.22363v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Restricted boundary factorization in `(p, q, 0)` QBP (`QBP20260129.tex:274`, `arXiv:2601.22363v1`):** In the final paragraph of *Fracton QBP codes* (`QBP20260129.tex:274`), considering $I^1_{q+1} = \{1, 2, \dots, q+1\}$ and the branch operator $\partial^1_2 = \delta^1 + \delta^2$, the compiled text writes
  $$R_{I^1_{q+1}}[\partial^{(p,q,0)}_1] = (\delta^1 + \delta^2)\prod_{i \in I^1_{q+1}\setminus\{1,2\}} \delta^i.$$
  - **When $q = 1$:** $I^1_2 \setminus \{1,2\} = \emptyset$, so the empty product is $1$ and the literal identity $R_{I^1_2}[\partial^{(p,1,0)}_1] = \delta^1 + \delta^2$ holds (`Papers.arxiv_2601_22363.hiddenToric_literal_identity_eq_one`).
  - **When $2 \le q < p$:** $R_{I^1_{q+1}}[\partial^{(p,q,0)}_1]$ is the degree-$q$ elementary symmetric polynomial in $\{\delta^i \mid i \in I^1_{q+1}\}$ ($q+1$ monomials), so the literal product omits the $q - 1$ cross terms $\delta^1 \delta^2 \sum_{r \in I^1_{q+1}\setminus\{1,2\}} \prod_{i \in I^1_{q+1}\setminus\{1,2,r\}} \delta^i$.
  - **Counterexamples & non-vacuity:** `Papers.arxiv_2601_22363.hiddenToric_literal_identity_false` disproves the literal factorization for all $q \ge 2$, `Papers.arxiv_2601_22363.hiddenToric_xcube_counterexample` gives the concrete $(3, 2, 0)$ counterexample on $I = \{0, 1, 2\}$ with $a = 0, b = 1$, and `Papers.arxiv_2601_22363.hiddenToric_hypotheses_nonvacuous` proves joint non-vacuity of all hypotheses.
  - **Sharp repair & downstream validity:** `Papers.arxiv_2601_22363.hiddenToric_repaired_identity` and `Papers.arxiv_2601_22363.hiddenToric_xcube_discrepancy` establish the exact repaired identity including the $\delta^a \delta^b$ sum. Since $(\delta^a + \delta^b)\delta^a \delta^b = 0$ over $\mathbb{F}_2$ (`Papers.arxiv_2601_22363.delta_add_mul_repaired_rhs`), all downstream results—including the bootstrap equation $R_I[\partial^{(p,q,0)}_1]\partial^1_2 = 0$ (`Papers.arxiv_2601_22363.hiddenToricBranch`) and the embedded 2D hypergraph-product / toric slice (`Papers.arxiv_2601_22363.embed2DSlice`, `Papers.arxiv_2601_22363.qbpBoundary1_embed2DSlice_hgp2D`, `Papers.arxiv_2601_22363.branchMap_embed2DSlice_hgp2D`, `Papers.arxiv_2601_22363.hiddenToric_2D_toric_embedding_nonvacuous`)—hold without restriction.

## Scope & Summary

This formalization covers all compiled mathematical definitions, constructions, theorems, algorithms (End Matter and Supplementary Materials §§S1–S3), and figure geometries (Figs. 1–5 and Fig. S1) in `arXiv:2601.22363v1` (`QBP20260129.tex`), formalized inside `namespace Papers.arxiv_2601_22363` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Canonical carriers reused:**
  - `QuantumCoding.CSSCode`, `QuantumCoding.CSSCode.hgpCode`, `QuantumCoding.CSSCode.repetitionParityCheck` (`PaperLib.InformationTheory.Coding.CSSCode.{Basic,HypergraphProduct}`)
  - `SimpleGraph.johnsonGraph`, `SimpleGraph.preconnected_johnsonGraph` (`PaperLib.Combinatorics.SimpleGraph.JohnsonMetric`)
  - `TauCeti.LinearCode`, `TauCeti.repetitionCode`, `TauCeti.singleParityCheckCode`, `TauCeti.hammingMinDist_repetitionCode` (`TauCeti.InformationTheory.Coding.*`)
  - `PiTensorProduct`, `Basis.piTensorProduct`, `ExteriorAlgebra` (`Mathlib.LinearAlgebra.*`)
- **Restricted-boundary factorization:** The restricted-boundary factorization in `QBP20260129.tex:274` omits $q - 1$ cross terms when $2 \le q < p$; both the counterexample and the sharp repaired identity (together with $\mathbb{F}_2$ annihilation and the embedded 2D toric / HGP slice) are proved in [`HiddenToricErrata.lean`](Papers/arxiv_2601_22363/HiddenToricErrata.lean) and documented under `## Formalization Notes` above.
- **Numerical scatter plot & external code note:** Fig. 4 (`QBP20260129.tex:267-272`) displays a log-log scatter comparison of normalized code rate $\lg(k/n)$ and normalized code distance $\lg(d/n)$ across seven codes (`[0,1,2,2]`, `[0,1,2,3]`, `[0,1,2,4]`, `[1,2,3,3]`, `[1,2,3,4]`, `[2,3,4,4]`, and 4D TC); all exact code parameters $(n, k, d_Z, d_X, d)$ and asymptotic scaling bounds $\Theta(L^{p-2}) = \Theta(n^{1-2/p})$ plotted in Fig. 4 are formally proved (`toric4DCode_params`, `td0122_params`, `td1233_params`, `td2344_params`, `td1234_params`, `td0124_params`, `xcubeTDCode_*`, `td012_logicalDim_pow_bounds`), while the companion Python repository referenced in the *Code availability* note is external software outside the mathematical text.

## Module Inventory

| Module | Source Coverage (`QBP20260129.tex`) | Key Formalized Declarations |
| :--- | :--- | :--- |
| [`ChainComplexDefs.lean`](Papers/arxiv_2601_22363/ChainComplexDefs.lean) | L195–197, L207–210, End Matter (L1191–1197), SM §S2 (L1274–1292) | `ClassicalCode`, `ClassicalCode.Decomp`, `BinaryCSSComplex`, `toCSSCode`, `rep1DCode`, `LocalSpace`, `extDiff`, `GlobalSpace`, `sectorSubmodule`, `tpChainGroup` |
| [`PolyAlgebra.lean`](Papers/arxiv_2601_22363/PolyAlgebra.lean) | L211–221, SM §S2 (L1289–1320) | `PolyAlg`, `monomial`, `polyRep`, `polyGrade`, `supportSubalg`, `restrictPoly`, `polyRep_injective`, `bootstrap_eq_iff` |
| [`BootstrapFork.lean`](Papers/arxiv_2601_22363/BootstrapFork.lean) | L185–192 (Fig. 1), L200–230 | `tpBoundaryMap`, `qbpBoundary1`, `IsBootstrapSolution`, `BootstrapBranch`, `ForkComplex`, `qbpForkComplex`, `xcubeBranch01`, `xcubeBranch02`, `xcubeBranch12`, `xcubeBranch12_redundant` |
| [`BootstrapAlgorithm.lean`](Papers/arxiv_2601_22363/BootstrapAlgorithm.lean) | SM §S3 (L1321–1369) | `mulTauMatrix`, `solSpace`, `embedMap`, `redSpace`, `primSpace`, `greedyOptimize`, `span_greedyOptimize`, `greedyOptimize_isLocalMin`, `greedyOptimize_branch_iSup_range` |
| [`KunnethHomology.lean`](Papers/arxiv_2601_22363/KunnethHomology.lean) | L233–247, End Matter (L1198–1203) | `localHomotopy`, `tpHomotopy`, `tpHomologyProj`, `tpHomology_kunneth_equiv`, `finrank_tpHomology_kunneth`, `finrank_tpHomology_rep1D` |
| [`HypergraphEquiv.lean`](Papers/arxiv_2601_22363/HypergraphEquiv.lean) | L233, L246–247 | `hgpBranch`, `solSpace_hgp_eq_span`, `primSpace_hgp_base_finrank`, `primSpace_hgp_subsingleton`, `qbpHomology1_hgp_equiv_tpHomology`, `logicalDim_qbpHGP_rep1D` |
| [`ExplicitQBP2D.lean`](Papers/arxiv_2601_22363/ExplicitQBP2D.lean) | L233, L246–247 | `qbpExplicitCSSCode`, `qbp210CSSCode`, `qbp210CSSCode_hX_eq_hgpHZ`, `qbp210CSSCode_hZ_eq_hgpHX`, `qbp210CSSCode_dual_logicalDim_and_dists` |
| [`Toric4DCode.lean`](Papers/arxiv_2601_22363/Toric4DCode.lean) | L235–245 (Fig. 2) | `toric4DCode`, `toric4DCode_commutes`, `toric4DCode_card_qubits`, `toric4DCode_xCheckWeight`, `toric4DCode_zCheckWeight`, `toric4DCode_logicalDim`, `toric4DRectMembrane_zSyndrome`, `toric4DCode_membrane2x1_syndrome_card` |
| [`Toric4DDistance.lean`](Papers/arxiv_2601_22363/Toric4DDistance.lean) | L235, L244, L267–272 (Figs. 2, 4, 5) | `qbp421_general_branches`, `qbp320_vs_hgp3D_comparison`, `zMembrane4D`, `xMembrane4D`, `toric4DCode_zDist`, `toric4DCode_xDist`, `toric4DCode_dist`, `toric4DCode_params` |
| [`FractonQBP.lean`](Papers/arxiv_2601_22363/FractonQBP.lean) | L252, L263, End Matter (L1205–1211) | `fractonBranch`, `solSpaceEquivSingleParityCheckCode`, `subsingleton_primSpace_of_add_one_lt`, `fractonQBPComplex`, `xcube_solSpace_finrank_and_branches`, `fracton420_primSpace_subsingleton_and_branches`, `fractonQBPComplex_rep1D_commutes` |
| [`FractonAdaptedBasis.lean`](Papers/arxiv_2601_22363/FractonAdaptedBasis.lean) | L254–265 | `fractonQBPCode`, `rep1DDecomp`, `adaptedLocalBasis`, `adaptedEBasis`, `adaptedCBasis`, `adaptedTopBasis` |
| [`FractonDimension.lean`](Papers/arxiv_2601_22363/FractonDimension.lean) | L263–265 | `hRepGlobal`, `fractonQBPCode_logicalDim`, `rank_hX_fractonQBPCode`, `rank_hZ_fractonQBPCode` |
| [`FractonDistance.lean`](Papers/arxiv_2601_22363/FractonDistance.lean) | L182, L263–265, L1266 | `fractonQBPCode_logicalDim_pow_bounds`, `fractonQBPCode_zDist`, `fractonQBPCode_xDist`, `fractonQBPCode_dist`, `fractonQBPCode_2_3_params`, `fractonQBPCode_3_3_params`, `fractonQBPCode_4_3_params`, `fractonQBPCode_3_1_params` |
| [`TetraDigitCodes.lean`](Papers/arxiv_2601_22363/TetraDigitCodes.lean) | L250, SM §S1 (L1241–1256) | `tdCode`, `tdCode_commutes_iff`, `tdCode_commutes_of_step_one`, `tdCode_card_qubits`, `tdCode_xCheckWeight`, `tdCode_zCheckWeight`, `xcubeTDCode_zCheck_redundant` |
| [`TetraDigitDuality.lean`](Papers/arxiv_2601_22363/TetraDigitDuality.lean) | L254–265, L269–270 (Fig. 4) | `qbpPQ0Code`, `tdCode_logicalDim_eq_qbpPQ0Code`, `tdCode_dist_eq_qbpPQ0Code`, `td012_logicalDim`, `td012_dist`, `td012_logicalDim_pow_bounds`, `xcubeTDCode_logicalDim`, `td0124_params` |
| [`HiddenToricErrata.lean`](Papers/arxiv_2601_22363/HiddenToricErrata.lean) | L274 (restricted-boundary factorization) | `hiddenToric_literal_identity_false`, `hiddenToric_xcube_counterexample`, `hiddenToric_hypotheses_nonvacuous`, `hiddenToric_literal_identity_eq_one`, `hiddenToric_repaired_identity`, `hiddenToric_xcube_discrepancy`, `hiddenToricBranch`, `embed2DSlice`, `qbpBoundary1_embed2DSlice_hgp2D`, `branchMap_embed2DSlice_hgp2D` |
| [`ToricTDParameters.lean`](Papers/arxiv_2601_22363/ToricTDParameters.lean) | L265 | `adaptedQBasis`, `hRepQGlobal`, `qbpPQ0Code_logicalDim`, `tdCode_step_one_logicalDim` |
| [`ToricTDDistance.lean`](Papers/arxiv_2601_22363/ToricTDDistance.lean) | L250, L265, L269–270 (Fig. 4), L1253 | `qbpPQ0Code_zDist`, `qbpPQ0Code_xDist`, `qbpPQ0Code_dist`, `tdCode_step_one_dist`, `toricTD_commutes`, `toricTD_logicalDim`, `toricTD_dist`, `td0122_params`, `td1233_params`, `td2344_params`, `td1234_params` |
| [`SyndromeGeometry.lean`](Papers/arxiv_2601_22363/SyndromeGeometry.lean) | L259 (Fig. 3(b)), L270 (Fig. 4), L1260–1266 (Fig. S1(b)–(c)) | `xcubeRectMembrane_zSyndrome_card`, `xcubeTDLogicalXString`, `xcubeTurningXString_excited_vertices`, `td1234FoldedMembrane_hinge_syndrome`, `td1234FoldedMembrane_junction_degree`, `td2344Prism_xSyndrome_card` |
| [`../arxiv_2601_22363.lean`](Papers/arxiv_2601_22363/) | Full paper | Public re-export umbrella for all 19 formalization modules |

## Building & Checking

```bash
lake build
```
