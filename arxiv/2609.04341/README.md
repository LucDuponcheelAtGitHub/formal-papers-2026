# Formalization of `arXiv:2609.04341v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory, exact representation-theoretic
reductions, complexity bounds, and exact numerical-stability/size identities from Martin Áron
Juhász and Mihály Weiner, *"Schatten norms and determinants of linear combinations of matrix tensor
powers via virtual representations"* (`arXiv:2609.04341v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized pillars.

## Source & Attribution

- **Title**: *Schatten norms and determinants of linear combinations of matrix tensor powers via virtual representations*
- **Author(s)**: Martin Áron Juhász, Mihály Weiner
- **Copyright**: Copyright © 2026 Martin Áron Juhász, Mihály Weiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.04341 (`arXiv:2609.04341v1`); arXiv math.RT (2026), submitted 2026-09-03.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

All formalized mathematical definitions, propositions, lemmas, theorems, corollaries, asymptotic
bounds, exact partition/block-size calculations, and cancellation indicators from Sections 1–8 of
`arXiv:2609.04341v1` are proved under standard Lean axioms.

* **Motivating background (Section 1)**: The cited asymptotic quantum Chernoff exponent identity
  (Eq. (1.5), Audenaert et al. 2007) and the discussion of composite Chernoff bounds
  (Mosonyi–Szilágyi–Weiner 2022) appear strictly as background context; the paper's own finite-copy
  formulas (Eqs. (1.2), (1.3), (1.4), and (1.6)) are formalized in full in `ElementaryTensor.lean`.
* **Sequential vs. cached symmetric-power storage (Section 7, Theorem 7.1, see [Formalization Notes](#formalization-notes))**:
  `sequentialDenseStorage_isBigO` proves the worst-case peak dense-matrix storage bound
  $O(n^{2(d-1)^2})$ for every fixed $d \ge 1$. For simultaneous caching of all active symmetric
  powers (Proof of Theorem 7.1, Section 7), `cachedDenseStorage_isBigO` proves the same
  $O(n^{2(d-1)^2})$ bound for $d = 1$ and all $d \ge 3$, while
  `not_cachedDenseStorage_isBigO_fin_two` proves that for $d = 2$ and $s \ge 1$ simultaneous
  caching of all active symmetric powers fails $O(n^2)$ (requiring $\Omega(n^3)$ storage).
* **Empirical benchmarks and timing plots (Section 8.2)**: The single-thread CPU/GPU runtime
  measurements (Table 2), pseudo-random Gaussian sample generation (seed `20260729`), software
  library metadata (`tensorpow` 0.4.2, NumPy, SciPy, OpenBLAS), and the timing-plot figures
  (Figure 1) are empirical timing data outside mathematical theorem scope, as is prose Section 9.

## Module Map

Root import module: `Papers/arxiv_2609_04341.lean` (`Papers.arxiv_2609_04341`).

| Module | Paper Section(s) | Key Formalized Results |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2609_04341/Defs.lean) | Preliminaries, §1–§4 | `linCombTensorPower`, `tensorPowerMap`, `opSchattenRpow`, `coreOfHermitianForm`, `schattenRpowWithCore`, `spechtDim`, `weylModuleAction`, `symDim`, `PolyRep`, `polyRepK0` |
| [`PolyExtension.lean`](Papers/arxiv_2609_04341/PolyExtension.lean) | §2–§3 | `polyExtension`, `polyExtension_eq_of_unitary`, `polyExtension_intertwines`, `IsUnitaryCore`, `exists_isUnitaryCore`, `Phi_p`, `Delta`, `charpolyDelta` |
| [`ElementaryTensor.lean`](Papers/arxiv_2609_04341/ElementaryTensor.lean) | §1 (Eqs. (1.2)–(1.4), (1.6)) | `schattenNorm_kroneckerPower`, `det_kroneckerPower`, `occVectors`, `card_occVectors`, `det_two_term_linCombTensorPower`, `bayesianDiscriminationError_eq_helstrom`, `bayesianDiscriminationError_helstrom`, `bayesianDiscriminationError_compositeHelstrom` |
| [`UnitaryDecomp.lean`](Papers/arxiv_2609_04341/UnitaryDecomp.lean) | §2 (Eq. (2.1), Theorem 2.1, Corollary 2.3, Remark 2.4) | `spechtDim_eq_factorial_mul_div_real`, `universalBlockEquiv`, `universalBlockEquiv_inner`, `universalBlockEquiv_intertwines`, `schattenRpow_linCombTensorPower_eq_sum_weyl`, `l2_opNorm_linCombTensorPower_eq_iSup_weyl` |
| [`VirtualFunctionals.lean`](Papers/arxiv_2609_04341/VirtualFunctionals.lean) | §3 (Proposition 3.1, Proposition 3.3) | `unitaryEquiv_of_intertwining`, `Phi_p_eq_schattenRpowWithCore`, `Phi_pK0`, `Phi_pK0_unique`, `charpolyDelta_virtual_eq`, `Delta_virtual_cross`, `Delta_virtual_quotient` |
| [`JacobiTrudiMaster.lean`](Papers/arxiv_2609_04341/JacobiTrudiMaster.lean) | §4–§5 (Eqs. (4.1)–(4.2), Theorem 4.1, Corollary 4.3, Eqs. (5.1)–(5.3), Pieri remark) | `detTwistExp`, `reducedDiagram`, `nonempty_equiv_weylRepOfShape_detPower_tprod`, `weylClass_eq_det_jacobiTrudiMatrix`, `weylClass_eq_sum_jacobiTrudiPerm`, `BPolyRep`, `schattenRpow_linCombTensorPower_eq_masterFormula`, `det_linCombTensorPower_eq_prod_Delta`, `Delta_weyl_cross`, `schattenRpow_linCombTensorPower_fin_two`, `weylClass_fin_three_eq_virtual_diff`, `schattenRpow_linCombTensorPower_fin_three`, `exists_cores_and_unitaryEquiv_twoRowConcrete_fin_three_of_pieri` |
| [`SymmetricMatrices.lean`](Papers/arxiv_2609_04341/SymmetricMatrices.lean) | §6 (Eq. (6.1), Proposition 6.1, Eq. (6.3), Eq. (6.4) aggregation) | `symPowerCore`, `symOccBasis`, `contingencyTables`, `symPowerMatrix`, `toMatrix_symOccBasis_symPowerMap`, `sparseCoeffMatrix`, `mulVec_sparseCoeffMatrix_monomialVec`, `Phi_p_detPower_symPower_tprod_eq_matrix`, `d3AggregatedWeight`, `d3AggregatedKeys`, `sum_d3AggregatedKeys_eq` |
| [`Complexity.lean`](Papers/arxiv_2609_04341/Complexity.lean) | §6.1, §7 (Eq. (6.4), Eq. (7.1), Theorem 7.1) | `schattenRpow_linCombTensorPower_fin_three_aggregated`, `card_support_col_sparseCoeffMatrix_le_one`, `card_activePartitions_isBigO`, `maxBlockOrder_isBigO`, `denseOnlineOps_isBigO`, `sequentialDenseStorage_isBigO`, `cachedDenseStorage_isBigO`, `not_cachedDenseStorage_isBigO_fin_two`, `denseComplexity_fin_three` |
| [`Numerics.lean`](Papers/arxiv_2609_04341/Numerics.lean) | §8.1, §8.3 (Table 1, Eq. (8.3)) | `d3PartitionCount`, `card_activePartitions_fin_three`, `d3TableMaxBlockOrder_eq_choose`, `d3MaxBlockOrder_eq_aggregated_max`, `table_one_size_comparisons`, `virtCancellationIndicator`, `one_le_virtCancellationIndicator`, `virtCancellationIndicator_fin_three`, `d3AggregatedCancellationIndicator`, `one_le_d3AggregatedCancellationIndicator`, `d3AggregatedCancellation_numerator_le_unaggregated` |

## Verification

Build, lint, module-system, and axiom checks run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2609_04341
lake exe axioms --module Papers.arxiv_2609_04341
```

## Formalization Notes

### Statement Discrepancies and Formalization Notes

1. **Simultaneous symmetric-power caching at $d = 2$ in the proof of Theorem 7.1 (Section 7, `arXiv:2609.04341v1`)**:
   - **Compiled source statement**: In Section 7, Theorem 7.1 (equations `(7.2)`–`(7.3)`) states that a direct dense implementation has worst-case online arithmetic complexity $O(n^{3(d - 1)^2 + d - 1})$ and peak dense-matrix storage $O(n^{2(d - 1)^2})$ for fixed $d$ and $s$. The proof of Theorem 7.1 (Section 7) concludes: *"Processing the terms sequentially gives the asserted storage bound. Caching the symmetric powers adds lower-order dense storage for fixed $d$ and does not change the exponent."*
   - **Discrepancy**: Theorem 7.1 itself holds as stated for every fixed $d \ge 1$ when terms are processed sequentially (`Papers.arxiv_2609_04341.denseOnlineOps_isBigO` and `Papers.arxiv_2609_04341.sequentialDenseStorage_isBigO`). However, simultaneously retaining all requested symmetric-power matrices $\operatorname{Sym}^k(A_i)$ across active Jacobi–Trudi blocks (`Papers.arxiv_2609_04341.cachedDenseStorage`) adds $O(n^{2d - 1})$ storage, which is dominated by $n^{2(d - 1)^2}$ for $d = 1$ (no nontrivial symmetric-power factors) and $d \ge 3$ ($2d - 1 \le 2(d - 1)^2$), but **not** for $d = 2$ when $s \ge 1$, where $2d - 1 = 3 > 2 = 2(2 - 1)^2$. Specifically, for $d = 2$ and every $m \ge 0$ with $2m < n$, the active partition $(n - m, m) \vdash n$ contributes symmetric degree $k = n - 2m$ of dimension $\dim \operatorname{Sym}^k(\mathbb{C}^2) = k + 1$, so simultaneous caching requires $\Omega(n^3)$ storage and violates $O(n^2)$.
   - **Formalization resolution**:
     - Sequential dense storage $O(n^{2(d - 1)^2})$ is proved unconditionally for all $d \ge 1$ (`Papers.arxiv_2609_04341.sequentialDenseStorage_isBigO`).
     - Simultaneous caching preservation of $O(n^{2(d - 1)^2})$ is proved under the sharp condition `d = 1 ∨ 3 ≤ d` (`Papers.arxiv_2609_04341.cachedDenseStorage_isBigO`).
     - The failure of the simultaneous-caching bound at $d = 2$ for every $s \ge 1$ is proved under standard Lean axioms in `Papers.arxiv_2609_04341.not_cachedDenseStorage_isBigO_fin_two`.
