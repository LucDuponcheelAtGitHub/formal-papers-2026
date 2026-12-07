# A Primal Perspective on Distributionally Robust Optimization (`arXiv:2608.04123`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Standing regularity in conic dualizations (Theorems 2 and Proposition 13)**: `linear_dro_iff` and `as_dro_dual_iff` explicitly carry the paper's standing Assumption 1(ii) controlled-growth / integrability hypothesis alongside conic Slater and moment Slater, matching the proofs in Appendix A.2.
- **Exact `Fin n` indexing in unbounded discretization (Theorem 3)**: `discretize_unbounded_finite_support` re-indexes Appendix A.3's $2 m^2$ grid cells at truncation level $m(n) = \lfloor \sqrt{n / 2} \rfloor$ ($2 m(n)^2 \le n$) so that exact `Fin n` support and weight sequences are constructed for every $n \ge 1$.
- **Regional strong duality in DRCCP conic dualization (Proposition 15)**: `prop_drccp_dual_iff` formalizes the bilinear conic reformulation for $M = 1$ and $h_1 = |I|$ using explicit predicates for nonemptiness of the strict violation regions (`drccpStrictVioRegion`), moment Slater feasibility, and regional strong duality (`HasDrccpRegionalStrongDuality`).

## Source & Attribution

- **Title**: *A Primal Perspective on Distributionally Robust Optimization: An Investigation on Modeling and Solution Strategies*
- **Author(s)**: Yiqi Tian, Bo Zeng
- **Copyright**: Copyright © 2026 Yiqi Tian, Bo Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04123 (`arXiv:2608.04123v1`, submitted 2026-08-04, updated 2026-08-06); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes the mathematical definitions, assumptions, theorems, propositions,
corollaries, analytical examples, and supplementary master/subproblem reformulations of Tian and
Zeng (`arXiv:2608.04123`) in Lean 4 inside `namespace Papers.arxiv_2608_04123`.

All declarations are proved **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero additional axioms and zero `sorry`s.

- **Formalized mathematical content**: Sections 2.2, 3, 4, 5, the Section 6 moment-interval and
  Wasserstein-ball ambiguity-set definitions (`momentIntervalAmbiguitySet` and
  `wassersteinBallAmbiguitySet`), and Appendix A (Appendices A.1–A.5), including all numbered
  theorems, propositions, corollaries, analytical remarks, and concrete analytical examples
  (`Example 1`, `Example 2`, `Tables 3–4`, `Example 3`).
- **Excluded empirical material**: Section 6 computational benchmarks and solver runtime tables
  (empirical Gurobi experiments on random knapsack instances) are empirical data rather than
  mathematical theorems and are not formalized.
- **Reusable mathematical prerequisites**: General weak compactness / primal attainment for
  coercive moment ambiguity sets (`PaperLib.Optimization.MomentDuality.Compactness`) and the
  Richter–Rogosinski finite-support moment reduction
  (`PaperLib.Optimization.MomentDuality.RichterRogosinski`) are formalized under standard Lean
  axioms alongside existing `Mathlib`, `TauCeti`, and `PaperLib` carriers
  (`Optimization.momentAmbiguitySet`, `Optimization.simplexLPOptVal`, `TauCeti.wassersteinEDist`,
  `ChanceConstrained.IsDRJCCFeasible`, `ProbabilityTheory.rvValueAtRisk`,
  `ProbabilityTheory.rvExpectedShortfall`).

## Section-to-Module Map

| Paper Section / Labels | Lean Module | Key Declarations (`Papers.arxiv_2608_04123`) |
|:--- |:--- |:--- |
| Sec. 2.2 (`eq_demo`, `tab:risk_treatments`, Example 1) | `RiskTreatments.lean` | `supRisk`, `essSupRisk`, `cvarRisk`, `varRisk`, `expectationRisk`, `riskTreatment_conservatism_chain`, `exampleOne_strict_conservatism`, `exampleOne_demo_separation` |
| Sec. 3.0 & Sec. 6 Defs (`ambiguity_set_define`, `rem:regularity-unification`, `assumption:regularity`, `p_m_ambiguity`, `p_w_ambiguity`) | `MomentRegularity.lean` | `genMomentAmbiguitySet`, `genMomentAmbiguitySet_eq_momentAmbiguitySet`, `roFeasible`, `droFeasible`, `IsMomentRegular`, `image_fst_liftedMomentAmbiguitySet_eq_wassersteinBall`, `momentIntervalAmbiguitySet`, `wassersteinBallAmbiguitySet` |
| Sec. 3.1–3.2 & App. A.1–A.2 (`linear-robust`, `linear-dro`) | `ConicDuality.lean` | `conicUncertaintySet`, `roDualFeasible`, `linear_robust_iff`, `linear_robust_optVal_eq`, `droDualFeasible`, `linear_dro_iff`, `linear_dro_optVal_eq`, `linear_dro_coupled_witness_finTwo` |
| Sec. 3.3 & App. A.3 (`thm:discretize_unbounded`) | `UnboundedDiscretization.lean` | `discretize_unbounded_finite_support`, `discretize_unbounded_finiteProbMeasure`, `discretize_unbounded_euclidean`, `discretize_finite_support_exact` |
| Sec. 3.3.1–3.3.3 & App. A.4–A.5 (`BiCSalgorithm`, `convergence-BiCS`, `cor:discrete-X`, `prop:multi-vs-single`, `prop:BiCS-vs-fixed`, `ex:strict-fixed-cut`, `appendix:master`, `appendix:scenario_reduction`) | `BiCSFramework.lean` | `restrictedAmbiguitySet`, `mpDroFeasible`, `IsBiCSRun`, `bics_eps_optimal_of_terminates`, `bics_finite_termination`, `convergence_BiCS`, `cor_discrete_X`, `prop_multi_vs_single`, `prop_BiCS_vs_fixed`, `ex_strict_fixed_cut`, `master_inner_dual_reform_iff`, `master_inner_kkt_iff`, `scenarioReduction_preserves_value_and_feasibility` |
| Sec. 3.4.2–3.4.3 (`assumption:light-tail`, `prop:SP-O1`, `cor:SP-O1-oracle`, `SPCG`, `prop:PMP-infeasible`, `ConvergeProofSPCG`, `EnhancedSPCG`) | `SubproblemOracles.lean` | `IsLightTailDominated`, `spO1Feasible`, `prop_SP_O1`, `cor_SP_O1_oracle`, `exists_pmpFarkasRay_of_infeasible`, `prop_PMP_infeasible`, `spcg_primal_dual_bounds`, `convergence_SPCG`, `enhancedSpcg_soundness` |
| Sec. 4 (`def:Marginal-ambiguity`, `as_dro-c`, `RO_DRO_Inclusion`, `rem:strict`, `tab:discrete_example`, `tab:continuous_example`, `AS-dro-dual`, `sec:ASDRO-BiCS`) | `AlmostSureDRO.lean` | `jointMarginalAmbiguitySet`, `asDroFeasible`, `asDro_eq_dro_violationSlack`, `asDroJointFeasible_eq_asDroFeasible`, `ro_subset_asDro_subset_dro`, `table_discrete_example_P1`, `table_discrete_example_P2`, `table_continuous_example_strict_inclusions`, `as_dro_dual_iff`, `spO1AsDro_eq_worstCase` |
| Sec. 5.1 (`chanceDRO`, `eq:DRCCP-J`, `eq:DRCCP-I`, `thm:RO_DRCCP_Inclusion`, `prop:drccp_dual`, `DRCCP_remark`, BiCS for DRCCP) | `DRCCP.lean` | `groupSatisfactionEvent`, `drccpFeasible`, `drccpFeasible_iff_isDRJCCFeasible`, `ro_asDro_drccpJ_drccpI_inclusions`, `exists_drccpI_not_dro`, `exists_dro_not_drccpI`, `closure_drccpStrictVioRegion_eq`, `prop_drccp_dual_iff`, `drccp_dual_box_witness_finTwo`, `mpDrccp_mip_iff`, `spO1_drccp_eq_inf`, `pmp_psp_drccp_bounds` |
| Sec. 5.2 (`Local-constraint`, `ex.local`, `local_alpha_max_expression`, `SP-bilinear-Local-DRO-cor`) | `LocalInformation.lean` | `localInfoAmbiguitySet`, `localInfoAmbiguitySet_eq_genMomentAmbiguitySet`, `localInfo_lowerProb_iff`, `localNormalAmbiguitySet`, `localNormalAmbiguitySet_nonempty_witness`, `local_dro_first_dual_iff`, `cor_spO1_local_dro`, `pmp_psp_localDro_bounds` |
