# Rank One Completion for Higher Order Tensors (`arXiv:2604.23104v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Linghao Zhang, Ioana Dumitriu, and Jiawang Nie, *Rank One Completion for
Higher Order Tensors* (`arXiv:2604.23104v1`), formalized inside `namespace Papers.arxiv_2604_23104`.

## Formalization Notes

All counterexamples, disproofs, and repaired perturbation theorems below are formalized inside
`namespace Papers.arxiv_2604_23104` and depend solely on **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s. Source locations refer to
`rank1TC_arXiv1st.tex`
(`arXiv:2604.23104v1`).

### 1. Statement Discrepancy and Adjusted Formulations: Section 5, Theorem 5.1(b)

- **Source location**: Section 5, Theorem 5.1,
  `rank1TC_arXiv1st.tex:1766–1805` (and proof steps `1828–1850`), `arXiv:2604.23104v1`.
- **Note**: Theorem 5.1 assumes that `(A, Ω)` is a rank-one completable, rank-one
  determinable, mode-full tensor with nonzero entries on `Ω`, and states in condition (b)
  (`1782–1785`) that at each recursive step `j = 0, ..., m - 2` there exists `μ_j > 0` such that

  $$\min_{i \in [m] \setminus \{k_0, \dots, k_j\}} \sigma_{\min}(B_j^{(i)}) \ge \sigma_{\min}(B_j^{(k_j)}) + \mu_j,$$

  deducing mode-selection stability (`\tilde{k}_j = k_j`) in lines `1828–1850` by applying Weyl's
  inequality to `σ_min`.
- **Why literal Hypothesis 5.1(b) cannot hold**: Under the standing hypotheses of Theorem 5.1
  (nonzero observed entries on a nonempty observation set `Ω`, and `(A, Ω)` rank-one completable),
  every intermediate mode flattening `B_j^{(i)}` has a nontrivial right nullvector given by the
  nonzero product of the remaining factor vectors (`obsRow_factor_mem_extractableSolSubspace_and_entirelyNonzero`),
  and therefore `σ_min(B_j^{(i)}) = 0` for **every** mode `i`. Hence Hypothesis 5.1(b) is never
  satisfied at any step (`μ_j > 0` requires `0 ≥ 0 + μ_j`).
- **Why replacing `σ_min` by `singularValueGap` is still insufficient without graph sparsity or gap-first selection**:
  Even if condition (b) is replaced by strict separation of the bottom singular-value gap
  `σ_{r-1}(B_j^{(i)}) - σ_r(B_j^{(i)})` (`singularValueGap`), unmodified Step 1 of Algorithm 4.1
  (`IsStep1Mode`, which minimizes `σ_min` first and uses `singularValueGap` only to break ties among
  `σ_min = 0` modes) remains unstable when the chosen flattening's observation graph contains a
  `4`-cycle while a competing mode has an isolated `K_{2,1}` bipartite component: an arbitrarily small
  perturbation breaks the `4`-cycle minor compatibility, raises `σ_min(\widetilde{B}_0^{(k_0)}) > 0`
  while keeping `σ_min(\widetilde{B}_0^{(i)}) = 0`, and forces Step 1 of unmodified Algorithm 4.1 to
  switch away from `k_0`.
- **Lean disproofs (`TensorPerturbationExamples.lean`)**:
  - `Papers.arxiv_2604_23104.not_allStepsMinSVGap_of_completable` and
    `Papers.arxiv_2604_23104.not_allStepsMinSVGap_of_determinable`: prove `¬ c.AllStepsMinSVGap`
    for **every** execution chain `c : AlgChain P A Ω` under the standing hypotheses of Theorem 5.1.
  - `Papers.arxiv_2604_23104.cyclePerturbCounterexample_step1_unstable`: constructs an explicit
    `9`-entry, mode-full, nonzero, rank-one determinable `3 × 3 × 3` tensor
    `(cycleCounterexampleTensor, cycleCounterexampleObs)` whose Step-1 `singularValueGap` is strictly
    separated at `k_0 = 2`, yet for every `ε > 0` admits a perturbation `δA` with `‖δA‖_Ω < ε`
    satisfying `¬ IsStep1Mode (A + δA) Ω 2` and `c'.origMode 0 ≠ 2` for every `RecursiveChain`.
- **Sharp Case-1 Repairs and Non-Vacuity Witness (`TensorPerturbation.lean`, `TensorPerturbationExamples.lean`)**:
  1. **Unmodified Algorithm 4.1 on sparse/acyclic flattenings**
     (`Papers.arxiv_2604_23104.thm_tensor_perturb_tree`): assuming `c.AllStepsSparse`
     (`|Ω_j^{(k_j)}| < |obsRows| + |obsCols|`, automatic whenever the bipartite observation graph is
     acyclic or a tree via `minSingularValue_extractableSysMatrix_eq_zero_of_isAcyclic`) together with
     `c.AllStepsGapSeparated`, every perturbed chain `c' : RecursiveChain (A + δA) Ω` (including the
     deterministic `algRecursive`) preserves `c'.origMode = c.origMode` and satisfies all norm,
     mode-factor, and outer-product Lipschitz bounds `(i)`–`(ii)` of Theorem 5.1.
  2. **Gap-first Step 1 on arbitrary observation graphs**
     (`Papers.arxiv_2604_23104.thm_tensor_perturb_gap`): selecting at Step 1 a mode maximizing
     `singularValueGap` (`IsStep1GapMode`, `GapRecursiveChain`) recovers all conclusions `(i)`–`(ii)`
     under `c.AllStepsGapSeparated` on general (possibly cyclic) observation graphs.
  3. **Mode-coincidence core theorem** (`Papers.arxiv_2604_23104.thm_tensor_perturb_of_origMode_eq`):
     establishes intermediate-tensor, factor, and outer-product Lipschitz stability directly whenever
     `c'.origMode = c.origMode` holds under extractability.
  4. **Joint non-vacuity witness** (`Papers.arxiv_2604_23104.treePerturbWitness_nonvacuous`):
     exhibits an incomplete `7`-entry `3 × 3 × 3` tree tensor `(treePerturbTensor, treePerturbObs)`
     (`7 < 27`) satisfying all standing and amended hypotheses of `thm_tensor_perturb_tree`
     simultaneously, together with an explicit nonzero perturbation `δA` inside the stability ball
     satisfying all stability inequalities.

### 2. Formalization Note: Appendix A, Theorem A.1 at `n = 1`

- **Source location**: Appendix A, Theorem A.1,
  `rank1TC_arXiv1st.tex:2589–2771`, `arXiv:2604.23104v1`.
- **Observation**: The SVD proof of Theorem A.1 writes `Σ_1 = diag(σ_1, ..., σ_{n-1})` with
  `σ_{n-1} > 0` and sets `C_0 = 4√2 / σ_{n-1}` (when `ℓ ≥ n`) or `C_0 = 3√2 / σ_{n-1}` (when `ℓ < n`),
  implicitly assuming `n ≥ 2`. When `n = 1`, `rank(B) = n - 1 = 0` forces `B = 0`, and any two unit
  vectors `v, v' ∈ ℝ^1` with `⟨v, v'⟩ ≥ 0` coincide (`v' = v`), so `‖v' - v‖ = 0 ≤ C_0 ‖δB‖` holds
  trivially for every `C_0 > 0`.
- **Lean formalization (`NullspacePerturbation.lean`)**: The explicit constant theorems
  (`nullspace_perturbation_ge_explicit`, `nullspace_perturbation_lt_explicit`) carry the explicit
  hypothesis `2 ≤ Fintype.card n`, while the existential bounds (`nullspace_perturbation_ge`,
  `nullspace_perturbation_lt`, `nullspace_perturbation`,
  `exists_aligned_step_two_and_nullspace_perturbation`) hold uniformly for all `1 ≤ Fintype.card n` and
  are witnessed non-vacuously in both rectangular regimes by `tallNullWitness_perturbation_nonvacuous`
  (`3 × 2`) and `wideNullWitness_perturbation_nonvacuous` (`1 × 2`).

## Source & Attribution

- **Title**: *Rank One Completion for Higher Order Tensors*
- **Author(s)**: Linghao Zhang, Ioana Dumitriu, Jiawang Nie
- **Copyright**: Copyright © 2026 Linghao Zhang, Ioana Dumitriu, Jiawang Nie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23104 (`arXiv:2604.23104`, formalized version `arXiv:2604.23104v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every Lean 4 definition, lemma, theorem, counterexample, and non-vacuity witness in
`Papers.arxiv_2604_23104` builds cleanly with zero `sorry`s under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems or conjecture axioms.

- **Sections 1–4 and Appendix A**: All mathematical definitions, main theorems (Theorem 2.3,
  Theorem 2.5, Proposition 2.7, Theorem 3.5, Algorithm 4.1, Theorem 4.4, and Appendix A Theorem A.1),
  and exact worked examples (Example 2.2, Example 2.6, the three remarks after Theorem 2.3,
  Example 3.2, Example 3.3, Example 3.6, and Example 4.3) are faithfully formalized.
  For Appendix A, Theorem A.1, the closed-form constants `4√2 / σ_{n-1}` and `3√2 / σ_{n-1}`
  explicitly carry `2 ≤ Fintype.card n`, while the existential stability statements cover all
  `1 ≤ Fintype.card n` (see `## Formalization Notes`).
- **Section 5 (Theorem 5.1) — Statement Discrepancy and Adjusted Formulations**:
  Literal Hypothesis 5.1(b) (`min_{i ≠ k_j} σ_min(B_j^{(i)}) ≥ σ_min(B_j^{(k_j)}) + μ_j`, `μ_j > 0`)
  is unsatisfiable under the standing hypotheses of Theorem 5.1 because every mode flattening of a
  nonempty, nonzero, rank-one completable tensor has a nontrivial nullvector and `σ_min = 0`
  (`not_allStepsMinSVGap_of_completable`, `not_allStepsMinSVGap_of_determinable`). Moreover, even when
  replacing `σ_min` separation by positive `singularValueGap` separation, Step 1 of unmodified
  Algorithm 4.1 (`IsStep1Mode`) can switch modes under arbitrarily small perturbations if the selected
  flattening contains a `4`-cycle (`cyclePerturbCounterexample_step1_unstable`). Both phenomena are
  disproved publicly under standard Lean axioms, and adjusted formulations recover all conclusions `(i)`–`(ii)`
  of Theorem 5.1 for unmodified Algorithm 4.1 on sparse/acyclic flattenings (`thm_tensor_perturb_tree`,
  witnessed jointly non-vacuously by `treePerturbWitness_nonvacuous`), for gap-first mode selection on
  arbitrary observation graphs (`thm_tensor_perturb_gap`), and whenever perturbed execution preserves the
  mode sequence (`thm_tensor_perturb_of_origMode_eq`). Details appear in `## Formalization Notes`.
- **Section 6 & Section 7**: Exact rational/radical Example 6.1 (`3 × 3 × 5 × 9`) and the recursive
  bipartite zigzag observation-graph construction (Section 6, lines 2314–2382:
  connectedness, rank-one extractability, mode-fullness, and rank-one determinability of `Φ_m`) are
  formalized in full. Floating-point MATLAB R2023b numerical evaluations (Examples 6.2 and 6.3 printed
  to 4 decimal places and randomized Gaussian Tables 1–2 benchmarking against `lsqnonlin`) and Section 7
  (`Conclusions`) are numerical/prose reports and are outside the deductive formalization.

## Shared Upstream Carriers

Rather than duplicating standard multilinear or spectral machinery, this formalization builds directly
on canonical upstream carriers:

- [`PaperLib/LinearAlgebra/TensorProduct/OuterProduct.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/TensorProduct/OuterProduct.lean):
  `Matrix.outerProd`, `Matrix.frobeniusNorm`, `Matrix.frobeniusInner`, `Matrix.outerProd_update_smul`.
- [`PaperLib/LinearAlgebra/TensorUnfolding/MatrixSpectral.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/MatrixSpectral.lean):
  `Matrix.maxSingularValue`, `Matrix.frobNorm`, `Matrix.IsMaxSingularVecPair`.
- [`PaperLib/NumericalAnalysis/LinearAlgebra/RandomizedSketching.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/RandomizedSketching.lean):
  `Matrix.minSingularValue`, `Matrix.minPosSingularValue`.
- `TauCeti`: `TauCeti.Analysis.Matrix.EuclideanLin`, `TauCeti.Analysis.Normed.Lp.PiLp`,
  `TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung`.

## Module Map & Source Correspondence

Source line references refer to `rank1TC_arXiv1st.tex`
(`arXiv:2604.23104v1`).

| Module | Source correspondence | Main declarations |
|:--- |:--- |:--- |
| [`SingularValueGap.lean`](Papers/arxiv_2604_23104/SingularValueGap.lean) | Weyl singular-value perturbation (Eq. (5.7), L1828–1831), SVD gap, row/col sign invariance | `IsMinRightSingularVector`, `abs_minSingularValue_sub_le`, `singularValueGap`, `abs_singularValueGap_sub_le`, `singularValueGap_pos_iff_rank_add_one_eq` |
| [`NullspacePerturbation.lean`](Papers/arxiv_2604_23104/NullspacePerturbation.lean) | Appendix A, Theorem A.1 (L2589–2771) | `nullspace_perturbation_ge_explicit`, `nullspace_perturbation_lt_explicit`, `nullspace_perturbation`, `exists_aligned_step_two_and_nullspace_perturbation`, `tallNullWitness_perturbation_nonvacuous`, `wideNullWitness_perturbation_nonvacuous` |
| [`PartiallyObservedMatrix.lean`](Papers/arxiv_2604_23104/PartiallyObservedMatrix.lean) | §2 carriers & `2 × 2` minor linear system (Definition 2.1, L469–544) | `obsRows`, `obsCols`, `obsColSlice`, `IsMatrixRankOneCompletion`, `HasUniqueMatrixRankOneCompletion`, `obsBipartiteGraph`, `extractableSysMatrix`, `extractableSolSubspace`, `IsRankOneExtractable`, `isRankOneExtractable_iff_rank_add_one` |
| [`ExtractableMatrix.lean`](Papers/arxiv_2604_23104/ExtractableMatrix.lean) | §2 Example 2.2 (L545–554); Theorem 2.3 (L569–714); remarks (L729–764); Theorem 2.5 (L784–829); Example 2.6 & Proposition 2.7 (L851–898) | `isRankOneExtractable_example22`, `hasUniqueMatrixRankOneCompletion_iff_connected`, `isRankOneExtractable_iff_completable_of_connected`, `tfae_extractable_unique_connected`, `isRankOneExtractable_iff_transpose_of_completable`, `isRankOneExtractable_and_not_transpose_example` |
| [`AcyclicExtractable.lean`](Papers/arxiv_2604_23104/AcyclicExtractable.lean) | §5 minor-rank & sparsity lemmas (acyclic/`K_{2,1}` `σ_min = 0`, mismatched `4`-cycle `σ_min > 0`) | `rank_extractableSysMatrix_add_card_obsCols_le`, `minSingularValue_extractableSysMatrix_eq_zero_of_isAcyclic`, `minSingularValue_extractableSysMatrix_eq_zero_of_isolated_col_pair`, `minSingularValue_extractableSysMatrix_pos_of_connected_of_four_cycle_mismatch` |
| [`ModeLeastSquares.lean`](Papers/arxiv_2604_23104/ModeLeastSquares.lean) | §5 minor-system perturbation (Eq. (5.5), L1818–1822) & §4 column least squares (Eq. (4.9), L1356–1407) | `matObsNorm`, `extractableSysPerturbConst`, `maxSingularValue_extractableSysMatrix_sub_le`, `extendObsRows`, `IsColLeastSquaresMinimizer`, `colLeastSquaresVec`, `eq_of_isColLeastSquaresMinimizer_of_completion` |
| [`LeastSquaresPerturbation.lean`](Papers/arxiv_2604_23104/LeastSquaresPerturbation.lean) | §5 least-squares bounds (Eqs. (5.12)–(5.15), L1914–2003) & outer-product telescoping (L2005–2013) | `abs_colLeastSquaresVec_sub_le_of_completion`, `colLeastSquares_perturbation_explicit`, `exists_colLeastSquares_perturbation_bound`, `outerProdPerturbConst`, `frobeniusNorm_outerProd_sub_le`, `lsWitness_perturbation_nonvacuous` |
| [`DeterminableTensor.lean`](Papers/arxiv_2604_23104/DeterminableTensor.lean) | §1 cubic minors (Eqs. (1.1)–(1.2)); §3 mode flattenings, Definition 3.1, and Theorem 3.5 (L915–1247) | `IsTensorRankOneCompletion`, `HasUniqueTensorRankOneCompletion`, `cubic_minor_eq_zero_of_isTensorRankOneCompletion`, `flatMatrix`, `flatObs`, `flatSysMatrix`, `reshapeObsSet`, `reshapeObsTensor`, `IsModeFull`, `IsRankOneDeterminable`, `hasUniqueTensorRankOneCompletion_of_isRankOneDeterminable` |
| [`DeterminableExamples.lean`](Papers/arxiv_2604_23104/DeterminableExamples.lean) | §3 Example 3.2 (L1015–1059); Example 3.3 (L1064–1163); Example 3.6 over `ℂ` and `ℝ` (L1255–1292) | `isRankOneDeterminable_example32`, `finrank_extractableSolSubspace_example32_modes`, `isRankOneDeterminable_example33`, `not_isRankOneDeterminable_example36`, `hasUniqueTensorRankOneCompletion_example36TensorC`, `hasUniqueTensorRankOneCompletion_example36TensorR` |
| [`RecursiveAlgorithm.lean`](Papers/arxiv_2604_23104/RecursiveAlgorithm.lean) | §4 Algorithm 4.1 (L1408–1478) & Remark 4.2 recursive chains (Eq. (4.7), L1483–1526) | `IsStep1Mode`, `IsStep1GapMode`, `IsStep2Vec`, `canonicalOrderOneCompletion`, `tensorModeLSVec`, `AlgChain`, `RecursiveChain`, `GapRecursiveChain`, `algRecursiveChain`, `algRecursive`, `gapAlgRecursive` |
| [`RecursiveCompletion.lean`](Papers/arxiv_2604_23104/RecursiveCompletion.lean) | §4 Theorem 4.4 (L1588–1688) | `isRankOneDeterminable_of_allStepsExtractable`, `isTensorRankOneCompletion_of_algChain`, `thm_alg_unique`, `thm_alg_unique_algRecursive`, `thm_alg_unique_gap` |
| [`RecursiveExamples.lean`](Papers/arxiv_2604_23104/RecursiveExamples.lean) | §4 Example 4.3 (`2^5`, L1535–1576) & §6 Example 6.1 (`3 × 3 × 5 × 9`, L2107–2145) | `example43PaperChain_steps_and_output`, `hasUniqueTensorRankOneCompletion_example43`, `example61Chain_extractable_and_output`, `hasUniqueTensorRankOneCompletion_example61` |
| [`ZigzagObservationGraph.lean`](Papers/arxiv_2604_23104/ZigzagObservationGraph.lean) | §6 bipartite zigzag observation construction (L2314–2382) | `zigzagPairs`, `zigzagSubObs`, `obsBipartiteGraph_zigzagPairs_connected`, `isRankOneExtractable_zigzagSubObs`, `IsZigzagObsSet`, `IsZigzagObsSet.isRankOneDeterminable`, `IsZigzagObsSet.hasUniqueTensorRankOneCompletion` |
| [`TensorPerturbation.lean`](Papers/arxiv_2604_23104/TensorPerturbation.lean) | §5 repaired Theorem 5.1 (L1766–2067) | `AlgChain.AllStepsGapSeparated`, `AlgChain.AllStepsSparse`, `AlgChain.SignAligned`, `thm_tensor_perturb_of_origMode_eq`, `thm_tensor_perturb_tree`, `thm_tensor_perturb_gap` |
| [`TensorPerturbationExamples.lean`](Papers/arxiv_2604_23104/TensorPerturbationExamples.lean) | §5 Theorem 5.1(b) literal vacuity disproofs, `3 × 3 × 3` cycle counterexample, `3 × 3 × 3` tree witness | `not_allStepsMinSVGap_of_completable`, `not_allStepsMinSVGap_of_determinable`, `cyclePerturbCounterexample_step1_unstable`, `treePerturbWitness_nonvacuous` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2604_23104
lake exe axioms --module Papers.arxiv_2604_23104
```
