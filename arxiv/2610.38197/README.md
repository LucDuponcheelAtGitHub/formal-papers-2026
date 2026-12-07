# Convex-SKM-Net: Low-Latency Block Halfspace Corrections for Neural Convex Constraint Satisfaction (`arXiv:2610.38197v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, lemmas, propositions, theorems,
corollaries, and analytical subgradient oracles from *Convex-SKM-Net: Low-Latency Block Halfspace
Corrections for Neural Convex Constraint Satisfaction* (`arXiv:2610.38197v1`).

## Source & Attribution

- **Title**: *Convex-SKM-Net: Low-Latency Block Halfspace Corrections for Neural Convex Constraint Satisfaction*
- **Author(s)**: Haoyu Zhu, Xiaochen Zhang, Qingchun Hou
- **Copyright**: Copyright © 2026 Haoyu Zhu, Xiaochen Zhang, Qingchun Hou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.38197 (`arXiv:2610.38197v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2610_38197` and are proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external
megatheorems.

- **Formalized mathematical content**:
  - **Sections 3.1–3.3 & Algorithm 1**: Affine-equality coordinate reduction (`C y = d` via
    orthonormal nullspace basis `N`), subgradient halfspace linearizations, row normalization,
    block selection (`IsTopBSelection`, `topBSelection`), `b × b` dual QP and `T`-step Dual PGD
    solver, shifted-residual inner loop (`innerLoop`), and the full repair layer (`convexSKMRepair`,
    Algorithm 1).
  - **Section 4 & Appendix A (Core Theory)**:
    - Lemma A.1 (`subgradient_ne_zero_of_pos`) and Lemma A.2
      (`feasibleSet_subset_linearizationHalfspace`), plus normalized halfspace equivalence,
      positive row-scaling invariance, and exact `b = 1` single-constraint SKM projection
      (`singleRowSKMDisp`, `exactBlockProj_singleRow_eq_singleRowSKMDisp`,
      `add_singleRowSKMDisp_eq_nearestPointProj_linearizationHalfspace`).
    - Exact block projection Fejér descent (Lemma A.10, `exact_block_proj_fejer_descent`) and Gram
      spectral progress lower bound (Lemma A.11, `exact_block_proj_gram_lower_bound`).
    - Dual feasibility descent (Lemma A.3, `dual_descent_feasibleSet`, `dual_descent_full_step`),
      weak duality (`dualProgress_le_exactBlockDispNorm_sq_le_infDist_sq`), and Dual PGD ascent
      (Lemma A.4, `pgd_step_ascent`, `dualProgress_ge_of_stable_step`).
    - Theorem 4.1 (`progress_at_finite_dual_depth`), dual sandwich and primal displacement error
      bound in Appendix A.3 (`finite_depth_displacement_error`), and `T = 1` ray-maximization /
      extrapolated parallel halfspace connection in Appendix A.7
      (`primalDisp_dualPGDIter_one_eq_avgViolatedDisp`, `isMaxOn_dualObj_posPart_ray`).
    - Corollary A.5 (`dualProgress_ge_gershgorin`), amplified finite-depth Gershgorin bound
      (`dualProgress_gershgorin_finite_depth_ge`), exact-projection Gershgorin sandwich
      (`dualProgress_gershgorin_exact_proj_ge`), and Rayleigh step stability
      (`rayleigh_step_stable_iff`).
    - Proposition A.6 (`inner_composition_descent`, `inner_composition_relaxed_descent`).
    - Corollary A.7 (`outer_weighted_descent_and_best_iterate`, `outer_positive_tol_complexity`,
      `outer_tendsto_feasible`, `outer_linear_rate_of_error_bound`, `outer_general_standard_step`),
      fixed-point characterization `Fix(𝒯) = Ω` (`fixedPoints_outerStep_eq_feasibleSet`),
      Lemma A.8 (`slater_implies_normalized_residual_error_bound`), Corollary 4.2
      (`main_convergence_and_slater_linear_rate`), Corollary A.9 (`block_geometry_linear_rate`,
      `block_geometry_linear_rate_gershgorin`), and Proposition A.12
      (`local_quadratic_infeasibility_decrease`).
  - **Appendix B.1–B.2 (Mobility Metric Equivalence)**: Bounded-ratio unit-determinant diagonal
    mobility (`mobilityParam`, `reducedMobility_posDef`), `P_z^{1/2}` Euclidean coordinate
    equivalence (`infDist_mobilityInvSqrt_image_eq`, `tendsto_mobilitySqrt_iff`), rectangular
    factor `R = Nᵀ P^{1/2}` weighted QP / single-row projection equivalence
    (`weightedQP_isMinOn_of_euclideanQP`, `singleRowWeightedDisp_feasible_and_isMinOn`,
    `dualPGD_primalDisp_sqrtTransformedRow_eq`), and Jacobian column-scaling / lifted-subgradient
    certificates (`mul_rectFactor_eq`, `mem_hilbertSubdiff_liftCoord_rect`).
  - **Appendix C (Analytical Subgradient Oracles, Table 7)**: Convexity and subgradient
    certificates for affine, squared-hinge, log-sum-exp, SOC / norm-minus-affine (including
    rotated SOC equivalence `rotatedSOC_norm_sub_le_zero_iff`), squared Euclidean norm, convex
    QCQP, and Hermitian PSD (`-λ_min`) residuals.
- **Experimental sections**: Empirical benchmark tables, latency measurements, and training curves
  in Section 5, Appendix B.3, and Appendix D are experimental evaluations rather than mathematical
  theorems.

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2610_38197.lean` | Top-level umbrella re-exporting all modules |
| `Papers/arxiv_2610_38197/Defs.lean` | Core geometric carriers, row normalization, block polyhedra, Dual PGD, top-`b` selection, Lemmas A.1 and A.2 |
| `Papers/arxiv_2610_38197/DualPGD.lean` | Lemmas A.3 and A.4, Theorem 4.1, displacement error bound (Appendix A.3), Corollary A.5, and Gershgorin finite-depth bounds |
| `Papers/arxiv_2610_38197/ExactProjection.lean` | Lemmas A.10 and A.11, single-row halfspace equivalence and `b = 1` projection, `T = 1` ray-extrapolation equivalence (Appendix A.7), and Proposition A.12 |
| `Papers/arxiv_2610_38197/MobilityOracles.lean` | Reduced affine coordinates, diagonal mobility metric equivalence, weighted QP reduction, and Appendix C subgradient oracles |
| `Papers/arxiv_2610_38197/InnerLoop.lean` | Shifted-residual inner loop, Proposition A.6, Algorithm 1 (`convexSKMRepair`), column-scaling and lifted-subgradient certificates, top-`b` capture, and `Fix(𝒯) = Ω` |
| `Papers/arxiv_2610_38197/OuterConvergence.lean` | Outer Fejér monotonicity, Corollary A.7, Lemma A.8, Corollary 4.2, and Corollary A.9 |
| `Papers/arxiv_2610_38197/Instantiations.lean` | Concrete intended-domain instantiations verifying joint satisfiability of headline theorem hypotheses |

## Formalization Notes

None.
