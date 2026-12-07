# Formalization of `arXiv:2608.25145v1`: Barycentric Weak Inner-Product Gromov–Wasserstein

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Youssef Mroueh, *"Barycentric Weak Inner-Product Gromov-Wasserstein"* (`arXiv:2608.25145v1`, `main.tex` and `proofs_appendix_v_4.tex`), built on canonical carriers and theorems from `Mathlib`, `TauCeti`, and `PaperLib` under `namespace Papers.arxiv_2608_25145`.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, table equivalences, and algorithmic formulations in Sections 1–11 and Appendices A–F of the source archive (`main.tex` and `proofs_appendix_v_4.tex`) are formalized and machine-checked with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero megatheorems.

Section 12 (Experiments) and Appendix G (Experimental configurations and evaluation metrics) report empirical numerical experiments (synthetic point-cloud/graph runs and PBMC multiome atlas cell-type transfer benchmarks) rather than mathematical theorems; as empirical evaluation sections, they are out of mathematical formalization scope. Their exact finite zero-wIGW and contraction mechanism is verified instead by the concrete $2 \times 4$ non-vacuity witness `Papers.arxiv_2608_25145.finite_convergence_and_zero_wigw_witness`.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Barycentric Weak Inner-Product Gromov-Wasserstein*
- **Author(s)**: Youssef Mroueh
- **Copyright**: Copyright © 2026 Youssef Mroueh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.25145v1 (`arXiv:2608.25145v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source Coverage |
|:--- |:--- |
| `Papers/arxiv_2608_25145.lean` | Root module re-exporting all 15 leaf modules |
| `Papers/arxiv_2608_25145/Defs.lean` | Shared Euclidean moment operators, ordinary IGW, weak GW, barycentric wIGW, outer matrix balls, ridge costs/envelopes, `ImplementedABState` |
| `Papers/arxiv_2608_25145/AnalyticFoundations.lean` | Weak compactness, direct method in Hilbert/$L^2$ spaces (Appendix A.1), Fenchel duals of outer balls, Strassen/Danskin/Sion bridges (Appendix F) |
| `Papers/arxiv_2608_25145/OrdinaryIGW.lean` | Subsection 2.1 ordinary IGW OT envelope, Kantorovich dual, and 1-potential dual (Appendix A.2) |
| `Papers/arxiv_2608_25145/BarycentricPrimal.lean` | Sections 3–5 & Appendix E weak GW conditional-law lifts, ordinary GW specialization, admissible map geometry, map primal, moment reduction, directionality/asymmetry |
| `Papers/arxiv_2608_25145/VariationalFoundations.lean` | Subsection 2.2 convex order, Strassen characterization, weak OT blueprint, Gozlan–Juillet projection (Appendix A.2) |
| `Papers/arxiv_2608_25145/ProjectionExistence.lean` | Sections 5–6 zero set, martingale noise, orthogonal invariance, convex-order projection, target refinement monotonicity, comparison with ordinary IGW, existence and gluing |
| `Papers/arxiv_2608_25145/CompactDomains.lean` | Section 7 compact convex-hull radii, outer balls, bounded convex potentials on $C(\mathrm{conv}(K_Y))$, indicator dual (Appendix C.1) |
| `Papers/arxiv_2608_25145/CompactDuality.lean` | Sections 7–8.1 compact-support duality, compact weak OT envelope, unregularized matrix representation, singular coercivity failure (Appendix C.1) |
| `Papers/arxiv_2608_25145/RidgeWOT.lean` | Subsection 8.2 ridge regularization gap, strong convexity of `ridgeCost`, weak OT duality, map uniqueness & Lipschitzness (Appendix C.1) |
| `Papers/arxiv_2608_25145/RidgeDuality.lean` | Subsection 8.3 ridge weak OT envelope and spectral outer minimax swap (Appendix C.1) |
| `Papers/arxiv_2608_25145/Reconstruction.lean` | Section 10 Danskin gradients of $F_\varepsilon$, martingale kernel reconstruction, and gluing (Appendix D.1) |
| `Papers/arxiv_2608_25145/FiniteOracle.lean` | Subsection 11.1 finite oracle, normalized KL mirror step, exact outer balls, Frobenius/PSD projections, and implemented projected $A$–$B$ solver (Appendix D.1) |
| `Papers/arxiv_2608_25145/FiniteBridge.lean` | Section 9 equivalent formulations (Table 2), finite-to-measure oracle bridge, gradients & moment Lipschitz bounds (Appendix D.1) |
| `Papers/arxiv_2608_25145/OuterOperator.lean` | Subsection 11.2 product Frobenius space, block Hilbert projection, saddle operator $G$, strong monotonicity, $2 \times 2$ spectral Lipschitz constant (Appendix D.1) |
| `Papers/arxiv_2608_25145/FiniteConvergence.lean` | Subsection 11.2 projected outer contraction, inner-gap error bound, and $2 \times 4$ non-vacuity witness (Appendix D.1) |

## Source-to-Lean Correspondence

| Source Reference (`main.tex` / `proofs_appendix_v_4.tex`) | Primary Lean Declaration(s) in `Papers.arxiv_2608_25145` |
|:--- |:--- |
| Theorem 2.1 (`thm:ordinary-igw-envelope`) | `igw_exists_minimizer`, `ordinary_igw_envelope`, `bilinearOT_kantorovich_dual`, `bilinearOT_one_potential_dual` |
| Definition 2.2 (`def:convex-order`), Theorem 2.3 (`thm:strassen`) | `ProbabilityTheory.ConvexOrder`, `strassen_characterization`, `convexOrder_iff_linearGrowth` |
| Theorem 2.4 (`thm:wot-blueprint`) | `barycentric_wot_blueprint`, `barycentric_wot_unique_map`, `wot_projection_blueprint` |
| Definition 3.1 (`def:generic-wgw`), Proposition 3.2 (`prop:gw-specialization`) | `weakGW`, `gwAveragedLift`, `gwAggregatedLift`, `weakGW_averagedLift_eq`, `weakGW_averagedLift_igw` |
| Lemma 4.1 (`lem:feasible-set`), Definition 4.2 (`def:wigw`) | `admissibleMapSet`, `convex_admissibleMapSet`, `isWeaklyCompact_admissibleMapSet`, `wigw`, `wigwSq` |
| Remark 4.3 (`rem:conditional-law-alternatives`), Remark E.1 (`rem:conditional-law-relations`) | `barycentricCondRelation`, `maxCovRelation`, `maxCovRelation_eq_half_moments_sub_wasserstein`, `wassersteinCondRelation`, `kernelIPRelation`, `kernelMMDRelation` |
| Proposition 4.4 (`prop:map`), Directionality remark | `wigwSq_eq_sInf_admissibleMapSet`, `wigwSq_eq_sInf_isAdmissibleMeanMap`, `weakGW_barycentric_eq_wigwSq`, `exists_wigw_asymmetric` |
| Proposition 5.1 (`prop:moment`) | `wigwMapObj_eq_moment_norms`, `wigwLpObj_eq_moment_norms`, `wigwSq_eq_moment_inf` |
| Corollary 5.2 (`cor:zero`), Corollary 5.3 (`cor:noisy-isometry`), Orthogonal invariance | `wigw_eq_zero_iff`, `wigw_eq_zero_of_linearIsometry_convexOrder`, `wigw_eq_zero_of_martingale_noise`, `wigw_map_linearIsometryEquiv` |
| Theorem 6.1 (`thm:projection`), Corollary 6.2 (`cor:target-refinement`), Corollary 6.3 (`cor:igw-comparison`) | `wigwSq_eq_projection_convexOrder`, `wigw_antitone_target_convexOrder`, `wigw_le_igw` |
| Theorem 6.4 (`thm:existence`) | `wigw_exists_map_minimizer`, `wigw_forward_realization`, `wigw_converse_reconstruction`, `wigw_existence_and_gluing` |
| Theorem 7.1 (`thm:compact-dual`) | `wigwSq_compact_dual`, `compactWOTBlock_duality`, `wigwSq_compact_wot_envelope`, `compact_convexOrder_indicator` |
| Lemma 8.1 (`lem:unregularized-map-matrix`), Singular failure | `unreg_map_matrix_representation`, `unregCost_not_coercive_of_singular` |
| Proposition 8.2 (`prop:wot`) | `ridgeCost_coercive_and_strongConvex`, `ridge_wot_duality`, `ridgeOptMap`, `ridgeWOT_lipschitz`, `exists_distinct_couplings_same_condMeanMap` |
| Theorem 8.3 (`thm:ridge-dual`), Theorem 8.4 (`thm:swap`) | `wigwRidgeSq_sub_wigwSq_bounds`, `ridge_wigw_envelope`, `ridge_outer_minimax_swap`, `exists_ridgeOuterMax_minimizer` |
| Table 2 (`tab:equivalent-forms`) | `equivalent_forms_p2`, `table_equivalent_forms` |
| Proposition 10.1 (`prop:reconstruction`) | `hasGradientAt_ridgeEnvelope_fst`, `hasGradientAt_ridgeEnvelope_snd`, `hasGradientAt_ridgeOuterMax`, `prop_reconstruction` |
| Proposition 11.1 (`prop:finite-inner-mirror`) | `finiteOracleObj`, `exists_isMinOn_finiteOracleObj`, `finiteOracleObj_barycentric_strong_convexity`, `mirrorStep_proximal_equiv_and_unique` |
| Proposition 11.2 (`prop:balls`), Algorithm 1 (`alg:implemented-ab`) | `prop_balls`, `projBallA_mem_and_optimal`, `projBallB_mem_and_optimal`, `implementedABSolver`, `implementedABStep_invariants` |
| Theorem 11.3 (`thm:convergence`), Proposition 11.4 (`prop:inner-gap-oracle-error`) | `thm_convergence`, `prop_inner_gap_oracle_error`, `finite_convergence_and_zero_wigw_witness` |
| Definition A.1 (`def:app-weak-compactness`), Theorem A.2 (`thm:app-direct-method`), Appendix F (Theorems F.1–F.3) | `TendstoWeak`, `IsWeaklyCompact`, `direct_method_reflexive`, `strassen_characterization`, `danskin_hasGradientAt_max`, `sion_minimax` |
