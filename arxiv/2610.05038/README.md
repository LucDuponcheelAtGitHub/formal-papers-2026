# Optimal Oracle Complexity for Finite-Sum Monotone Inclusions (`arXiv:2610.05038`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of every mathematical definition, lemma, theorem, corollary, and baseline analysis in Qihao Zhou, *Optimal Oracle Complexity for Finite-Sum Monotone Inclusions* (`arXiv:2610.05038`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Optimal Oracle Complexity for Finite-Sum Monotone Inclusions*
- **Author(s)**: Qihao Zhou
- **Copyright**: Copyright © 2026 Qihao Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.05038 (`arXiv:2610.05038v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every declaration across all modules depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In particular, Lemma 4 (`VRContract`, citing Cai–Alacaoglu–Diakonikolas, ICLR 2024, Theorem 4.6) is proved from first principles via an explicit Lyapunov contraction analysis rather than axiomatized.
- **Canonical carriers**: Ambient Euclidean space `EuclideanSpace ℝ (Fin d)`, maximally monotone and strongly monotone set-valued operators and resolvents (`MonotoneOperator.IsMaximalMonotone`, `MonotoneOperator.IsSetStronglyMonotone`, `MonotoneOperator.resolvent`, `MonotoneOperator.zeroSet`) from `PaperLib.Optimization.MonotoneOperator.{MaximalMonotone,SumTheorem,Yosida}`, and `MeasureTheory.Measure` / `IsProbabilityMeasure` integrals and Lebesgue integrals from `Mathlib`.
- **Empirical section**: Section 5 and Appendix E report empirical simplex-game experiments (`fig:experiments`) and tuned heuristics explicitly noted in the paper as outside Theorem 1; all mathematical statements and proofs (Sections 2–4 and Appendices A–D) are formalized in full.

## Module Map

| Module | Paper Coverage | Key Declarations (`Papers.arxiv_2610_05038.*`) |
|---|---|---|
| `Defs.lean` | §2.1 Assumption 1, §2.2 `fbResidual`, §3.1–3.3 parameters | `MainAssumption`, `meanOp`, `IsMeanSquareLipschitz`, `regOp`, `shiftedOp`, `fbResidual`, `rmsNorm`, `unifFinMeasure`, `bernMeasure`, `FinStep`, `finStepMeasure`, `muParam`, `stageLam`, `totalStages`, `switchStage`, `centeredTau`, `centeredSteps`, `trackBatchSize` |
| `OperatorFacts.lean` | §2.1 eq. (3), §2.2, §3.4 invariance, App. A.1 | `norm_meanOp_sub_le`, `isMaximalMonotone_opAdd_meanOp`, `isMaximalMonotone_regOp`, `norm_resolvent_sub_le_of_stronglyMonotone`, `norm_sub_le_of_stronglyMonotone_perturbation`, `resolvent_regOp_eq`, `shiftedZero`, `shiftedZero_doubling`, `norm_sub_resolvent_le_of_mem_zeroSet`, `norm_fbResidual_le`, `meanOp_add_const_of_sum_eq_zero` |
| `VRContract.lean` | App. A.2 Lemma 4 (`lem:early`) | `vrContract`, `vrMeasure`, `vrCompCost`, `vrResCost`, `vrContract_contraction`, `vrContract_expected_compCost_le`, `vrContract_resCost_le` |
| `CenteredContract.lean` | §3.2 eqs. (5)–(6), App. B.1 Lemma 5 (`lem:centered`) | `centeredContract`, `centeredMeasure`, `centeredSteps_le`, `centeredContract_contraction` |
| `StageAnalysis.lean` | §3.1, §3.3, Alg. 1, App. B.2–B.3 Lemmas 6 & 7 (`lem:invariants`, `lem:regularizer`) | `SRSample`, `srMeasure`, `srRun`, `srX`, `srB`, `srV`, `srErr`, `srRoot`, `sr_stage_invariants`, `sr_final_err_le`, `sr_regularizer_identity`, `sr_tail_displacement_le`, `sr_accumulated_regularizer_le` |
| `UpperBound.lean` | §3.3 eq. (8), §3.5 Theorem 1 (`thm:upper`), App. B.4–B.5, App. D | `srOutputY`, `srOutputG`, `srOutputG_mem`, `sr_final_residual_le`, `sr_observable_fbResidual_le`, `theorem_upper_bound`, `full_operator_upper_bound`, `restarted_regularization_upper_bound` |
| `OracleModel.lean` | §4, App. C.1 oracle model, App. C.2 additive lower bound | `DetComponentAlg`, `DetComponentAlg.IsLinearSpan`, `DetComponentAlg.IsZeroRespecting`, `RandComponentAlg`, `expectedCost`, `expectedResidual`, `hiddenOp`, `mainAssumption_hiddenOp`, `det_hidden_cost_residual_bound`, `additive_lower_bound` |
| `LowerBound.lean` | §4 Theorem 2 (`thm:lower`), App. C.3–C.6, Lemma 8 (`lem:chain`) | `shiftOp`, `diffOp`, `chain_lower_bound`, `chain_lower_bound_attained`, `blockChainOp`, `mainAssumption_blockChainOp`, `zeroRespecting_blockChain_output_support`, `pathwise_blockChain_lower`, `expected_blockChain_lower`, `theorem_lower_bound`, `theorem_lower_bound_of_isLinearSpan`, `blockChainOp_avg_cocoercive`, `blockChainOp_avg_cocoercive_attained` |
| `Optimality.lean` | §4 Corollary 3 (`cor:optimal`), Algorithm 1 linear-span compilation, non-vacuity | `srDetAlg`, `srDetAlg_isLinearSpan`, `srDetAlg_output_eq`, `srRandAlg`, `srRandAlg_isLinearSpan`, `srRandAlg_expectedResidual_le`, `srRandAlg_expectedCost_le`, `corollary_optimal_complexity`, `exists_nontrivial_mainAssumption` |
