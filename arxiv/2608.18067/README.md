# Planning Against Learning in Rank-1 Games (`arXiv:2608.18067`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of William Overman,
*"Planning Against Learning in Rank-1 Games"* (`arXiv:2608.18067`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2608_18067`.

## Source & Attribution

- **Title**: *Planning Against Learning in Rank-1 Games*
- **Author(s)**: William Overman
- **Copyright**: Copyright © 2026 William Overman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18067 (`arXiv:2608.18067v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

The formalization directly builds on canonical carriers and theorems from `Mathlib`, `Cslib`, and
`CslibFrontier`:

- **`Mathlib`**:
  - `SimpleGraph.isGreatest_quadraticForm_adjMatrix` (Motzkin–Straus theorem, used for
    Lemma `lem:dynamic-q` and Proposition `prop:value-approx`),
  - `Real.sigmoid` (`Mathlib.Analysis.SpecialFunctions.Sigmoid`),
  - `Matrix.rank`, `Matrix.vecMulVec`, `Matrix.rank_vecMulVec_le`, `Matrix.rank_submatrix`,
  - `intervalIntegral` / Lebesgue FTC (`intervalIntegral.integral_eq_sub_of_hasDerivAt`,
    `MeasureTheory.IntegrableOn`), `HasFDerivAt`, `ConvexOn`, `ConcaveOn`.
- **`Cslib`**:
  - `Cslib.GameTheory.IsMixedStrategy`, `Cslib.GameTheory.BimatrixGame`,
  - `Cslib.GameTheory.PredictionMarket.lmsrCost`, `lmsrPrice`, `hasFDerivAt_lmsrCost`,
    `convexOn_lmsrCost`, `bregmanDivergence`, `lmsrCost_bregmanDivergence_eq` (bridging
    the scaled log-partition `Φ_η`, softmax `y(h)`, and discrete-time MWU Bregman/KL identity).
- **`CslibFrontier`**:
  - `Cslib.Complexity.P`, `Cslib.Complexity.NP`, `Cslib.Complexity.Clique`,
    `Cslib.Complexity.Clique_npComplete`, `Cslib.Complexity.Graph`, `Cslib.Complexity.encCliqueInstance`,
  - `Turing.MultiTapeTM.ComputableInPolyTime` and polynomial-time combinators over
    `encBimatrix`, `encRat`, `encUnary`, `encPair`,
  - `Cslib.GameTheory.BimatrixCode` (rational bimatrix game encoding for `thm:hardness` and
    `cor:bounded-hardness`),
  - `Matrix.rank_sub_le` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2608_18067.lean](Papers/arxiv_2608_18067/) | Root re-export of all 10 submodules |
| [Defs.lean](Papers/arxiv_2608_18067/Defs.lean) | Continuous-time RD model, `Φ_η`/`softmax` bridge to LMSR, `gameRank`, `IsRankOneFactorization`, **Proposition `prop:decomposition`**, shift/scaling/reindexing lemmas |
| [TrainHarvest.lean](Papers/arxiv_2608_18067/TrainHarvest.lean) | Principal `lambertW`, **Example `ex:train-harvest`** + **Appendix A.4**, **Proposition `prop:lambert`**, **Proposition `prop:linear-gap`** |
| [HardnessGadget.lean](Papers/arxiv_2608_18067/HardnessGadget.lean) | Hyperbolic edge gadget, **Lemmas `lem:hyperbolic`, `lem:approx`, `lem:endpoint`, `lem:dynamic-q`**, **Proposition `prop:value-approx`**, §5.6 threshold separation, §5.7 `[0, 1]` normalization |
| [HardnessComplexity.lean](Papers/arxiv_2608_18067/HardnessComplexity.lean) | Multi-tape TM polynomial-time reduction from `Clique`, **Theorem `thm:hardness`** (general & constant), **Corollary `cor:bounded-hardness`** (general, constant, & no FPTAS) |
| [Curvature.lean](Papers/arxiv_2608_18067/Curvature.lean) | **Appendix A.1**: `gradRankOneField`, `strategicCurvature`, **Proposition `prop:curvature`**, **Proposition `prop:swap`** |
| [PathIndependence.lean](Papers/arxiv_2608_18067/PathIndependence.lean) | **Appendix A.2**: `interior_domD_eq`, **Theorem `thm:pathind`**, **Corollary `cor:vconstant`**, **Corollary `cor:onedim`** |
| [BlockApprox.lean](Papers/arxiv_2608_18067/BlockApprox.lean) | **Appendix A.3 (Part 1)**: two-action identities (`eq:two-defs`, `eq:two-curvature`), block schedules, sorting inequality, **Lemma `lem:block-approx`** |
| [TwoActionOrdering.lean](Papers/arxiv_2608_18067/TwoActionOrdering.lean) | **Appendix A.3 (Part 2)** & **Appendix A.6**: **Theorem `thm:sorting`**, **Corollary `cor:one-switch`** (`eq:Psi`, `eq:block-reward`, `eq:2x2-value`), `concave_subclass_objective_eq`, concave-subclass proposition |
| [ControlDiscrete.lean](Papers/arxiv_2608_18067/ControlDiscrete.lean) | **Appendix A.5** (HJB cancellation & Pontryagin switching score), **Appendix A.7** (weak-learning Taylor expansion `eq:small-eta-order`), **Appendix A.8** (discrete-time MWU decomposition) |
| [Witnesses.lean](Papers/arxiv_2608_18067/Witnesses.lean) | Concrete non-degenerate witnesses for the main predicates and theorems |

## 1:1 Result Mapping (`main.tex`)

All declarations below live in `namespace Papers.arxiv_2608_18067`.

| Paper item (`main.tex` lines) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §2 Model (`eq:state`, `eq:rd`, `eq:rcont`, `eq:rstar`, `eq:phi`, Def. Rank, `main.tex:135-195`) | `IsAdmissibleStrategy`, `cumPlay`, `learnerState`, `logPartition`, `softmax`, `contReward`, `optContValue`, `optConstValue`, `gameRank`, `IsRankOneFactorization`, `hasFDerivAt_logPartition` | `Defs.lean` |
| **Proposition `prop:decomposition`** (`eq:rankone-decomp`, `eq:path-form`, `main.tex:199-248`) | `rankOne_decomposition`, `rankOne_decomposition_field` | `Defs.lean` |
| **Example `ex:train-harvest`** & **Appendix A.4** (`eq:train-matrices`, `eq:train-reward`, `eq:train-functional`, `main.tex:260-281, 966-985`) | `trainHarvestA`, `trainHarvestB`, `trainHarvest_rank_eq_one`, `trainHarvest_contReward_eq`, `contReward_trainHarvestStrategy`, `contReward_trainHarvest_le` | `TrainHarvest.lean` |
| **Proposition `prop:lambert`** (`eq:lambert`, `main.tex:285-304, 986-1010`) | `lambertW`, `trainHarvest_opt_le_two`, `trainHarvest_opt_gt_two` | `TrainHarvest.lean` |
| **Proposition `prop:linear-gap`** (`eq:linear-gap`, `main.tex:308-321, 1012-1032`) | `trainHarvest_constReward_eq`, `trainHarvest_optConstValue_eq`, `trainHarvest_linear_separation` | `TrainHarvest.lean` |
| **Theorem `thm:hardness`** (`eq:additive-hard`, `main.tex:340-350, 587-612`) | `constant_additive_hardness`, `constant_additive_hardness_const` | `HardnessComplexity.lean` |
| **Lemma `lem:hyperbolic`** (`eq:hyperbolic`, `main.tex:406-437`) | `hyperbolic_gadget_representation` | `HardnessGadget.lean` |
| **Lemma `lem:approx`** (`eq:multiplicative-approx`, `eq:additive-approx`, `main.tex:439-490`) | `elementary_hyperbolic_bounds`, `uniform_quadratic_approx` | `HardnessGadget.lean` |
| **Lemma `lem:endpoint`** (`eq:endpoint-bound`, `main.tex:494-519`) | `endpoint_bound` | `HardnessGadget.lean` |
| **Lemma `lem:dynamic-q`** & Motzkin–Straus (`eq:dynamic-q`, `eq:motzkin-straus`, `main.tex:528-556`) | `motzkin_straus_isMixedStrategy`, `dynamic_homogeneous_quadratic` | `HardnessGadget.lean` |
| **Proposition `prop:value-approx`** (`eq:value-approx`, `main.tex:560-585`) | `value_approx` | `HardnessGadget.lean` |
| §5.6 Threshold separation & §5.7 Normalization (`eq:error-small`, `eq:clique-gap`, `eq:positive-shift`, `eq:time-scale`, `eq:scaling-value`, `main.tex:587-657`) | `clique_threshold_separation`, `gadgetBar_entries_unit`, `gadgetBar_rank_eq_one`, `gadgetBar_value_eq` | `HardnessGadget.lean` |
| **Corollary `cor:bounded-hardness`** (`main.tex:659-673`) | `bounded_payoff_additive_hardness`, `bounded_payoff_additive_hardness_const`, `bounded_payoff_no_fptas`, `bounded_payoff_no_fptas_const` | `HardnessComplexity.lean` |
| **Proposition `prop:curvature`** (`eq:omegaij`, `eq:curvature-matrix`, `eq:gradg`, `main.tex:722-755`) | `gradRankOneField`, `gradRankOneField_eq_matrix`, `strategicCurvature`, `hasFDerivAt_rankOneField`, `strategicCurvature_rank_le_two` | `Curvature.lean` |
| **Proposition `prop:swap`** (`eq:swap`, `main.tex:760-776`) | `pureBlockReward`, `swapDiff`, `adjacent_swap_identity`, `contReward_adjacent_swap` | `Curvature.lean` |
| **Theorem `thm:pathind`** (`eq:pathind-value`, `main.tex:781-806`) | `interior_domD_eq`, `pathInd_tfae`, `pathInd_optContValue_eq` | `PathIndependence.lean` |
| **Corollary `cor:vconstant`** (`eq:vconstant`, `main.tex:810-822`) | `cor_vconstant` | `PathIndependence.lean` |
| **Corollary `cor:onedim`** (`main.tex:824-839`) | `centeringProj`, `cor_onedim` | `PathIndependence.lean` |
| Two-action curvature (`eq:two-defs`, `eq:two-curvature`, `main.tex:842-872`) | `twoActionD`, `twoActionDelta`, `twoActionLogOdds`, `twoAction_stateStrategy_zero`, `twoAction_rankOneField`, `twoAction_strategicCurvature` | `BlockApprox.lean` |
| **Lemma `lem:block-approx`** (`main.tex:874-895`) | `pure_block_approximation`, `continuous_contiguousBlockReward`, `exists_isMaxOn_contiguousBlockReward` | `BlockApprox.lean` |
| **Theorem `thm:sorting`** (`eq:rho`, `main.tex:897-911`) | `twoAction_global_ordering`, `exists_twoAction_global_ordering` | `TwoActionOrdering.lean` |
| **Corollary `cor:one-switch`** (`eq:Psi`, `eq:block-reward`, `eq:2x2-value`, `main.tex:915-964`) | `softplusL`, `blockPsi`, `blockRewardJ`, `integral_sigmoid_affine`, `pureBlockReward_twoAction_eq`, `twoByTwo_one_switch` | `TwoActionOrdering.lean` |
| **Appendix A.5** HJB & Pontryagin (`eq:hjb`, `eq:rankone-hjb`, `eq:costate`, `main.tex:1035-1083`) | `rankOne_hjb_transform`, `pontryagin_switching_score_deriv` | `ControlDiscrete.lean` |
| **Appendix A.6** Concave subclass (`eq:concave-objective`, Proposition, `main.tex:1084-1112`) | `concaveLogOddsSeq`, `concave_subclass_objective_eq`, `concave_subclass_concaveOn` | `TwoActionOrdering.lean` |
| **Appendix A.7** Weak-learning expansion (`eq:small-eta-order`, `main.tex:1114-1146`) | `uniformStrategy`, `uniformCovMatrix`, `weakLearningVec`, `softmax_firstOrder_bound`, `weakLearning_field_expansion`, `weakLearning_block_order_expansion` | `ControlDiscrete.lean` |
| **Appendix A.8** Discrete-time MWU Proposition (`main.tex:1148-1180`) | `discreteState`, `discreteStrategy`, `bregmanLogPartition`, `discreteKL`, `discrete_bregman_eq_klDiv`, `discreteKL_nonneg`, `discrete_rankOne_decomposition` | `ControlDiscrete.lean` |
