# Joint-Range Inequalities for Nonconvex QCQPs (`arXiv:2608.03318`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Liding Xu and Sebastian Pokutta, *Joint-Range Inequalities for Nonconvex
QCQPs* (`arXiv:2608.03318`, 2026-08-04). All formalized definitions and theorems live inside
`namespace Papers.arxiv_2608_03318` on shared canonical carriers (`Matrix.SymmFrobenius`,
`EuclideanSpace ℝ (Fin n)`, `Matrix.PosSemidef`, `Matrix.pinv`, `convexHull ℝ`,
`closedConvexHull ℝ`) and are verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Joint-Range Inequalities for Nonconvex QCQPs*
- **Author(s)**: Liding Xu, Sebastian Pokutta
- **Copyright**: Copyright © 2026 Liding Xu, Sebastian Pokutta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03318 (`arXiv:2608.03318v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Formalized results**: Every compiled mathematical definition, lemma, proposition, theorem,
  corollary, mathematical remark (`rem:mir-projected`, `rem:mir-vs-chvatal`,
  `rem:mir-as-lifted-intersection-cut`, `rem:parabolic-secant-intersection-cuts`,
  `rem:mixed-generalization`, and the unlabeled Remark *A sparse outer approximation of Shor's SDP
  relaxation*), constructive classification algorithm (`alg:joint-range`), and illustrative 4D
  parabolic example (`ex:parabolic`) in `main.tex` (Sections 1–6
  and Appendices A–B) is formalized and proved under standard Lean axioms.
- **Outside mathematical theorem scope**: Empirical benchmark tables, runtime/area-ratio numerical
  solver data (`results_ratio_table.tex`), and illustrative TikZ
  diagrams (`media/*.tex`) are computational/expository artifacts
  rather than mathematical theorems, while the underlying RLT/7-case structures and Appendix B
  instance-generator invariants are formalized in `RLTAndExperimentalCases.lean`.

## Module Map

- **`Papers/arxiv_2608_03318.lean`**: Umbrella entry point re-exporting all nine modules below.
- **`Papers/arxiv_2608_03318/Defs.lean`** (Sections 1–5, Appendix A): sparse symmetric matrix
  subspace `sparseSymmSubmodule`, `IsSparseLifted`, `qcqpFeasibleSet`, `extendedQCQPFeasibleSet`,
  `affineJR`, `quadMap`, `quadHomog`, `quadLin`, `jointRange`, `coneJR`, `jointRangeSet`,
  `jointRangeHull`, `simpleMISet`, `simpleMICone`, `miSet`, `IsSFree`, `rayStepLength`,
  `bowlFn`, `parabolicBowl`, `parabolicBoundary`, `parabolicExterior`, `orthFrame2`,
  `canonTransform`, `rayQuadNu`, `rayQuadChi`, `rayQuadEval`, `IsRecessionRay`, `supportFn`,
  `aggQuad`, `aggLin`, `commonKernel`, and `CondB1`–`CondB4`.
- **`Papers/arxiv_2608_03318/MixedIntegerAndIntersection.lean`** (Sections 2–3):
  - Section 2: `simpleMIR_valid`, `convexHull_simpleMISet` (`lem:MIR`, `eq:MIR`), `mirAffineMap`,
    `mir_as_lifted_cone`, `alternativeMIR_valid` (`lem:alternative-mir`, `rem:mir-projected`),
    `simpleRounding_valid`, `chvatal_rounding_valid` (`rem:mir-vs-chvatal`).
  - Section 3: `simplicialCone`, `simplicialRay`, `simplicialCone_eq_raySpan`,
    `intersectionCut_valid`, `liftedIntersectionCut_valid` (`thm:lifted-intersection-cut`),
    `isSFree_preimage_of_surjective_affine` (`thm:preimage-free`), `mirInterval`,
    `mirSlackFreeSet`, `mir_as_liftedIntersectionCut` (`rem:mir-as-lifted-intersection-cut`).
- **`Papers/arxiv_2608_03318/ParabolicHull.lean`** (Section 4.1):
  - `canonTransformHomeomorph`, `canonTransformAffineEquiv`, `image_closedConvexHull_canonTransform`,
    `transformedCone`, `mem_transformedCone_iff_exists_nonneg`, `canonTransformInv_image_coneJR`,
    `bowlFn_add_smul_eq_rayQuadEval`, `convex_parabolicBowl`, `interior_parabolicBowl`.
  - `trivialCase_subsingleton`, `trivialCase_solid` (`thm:trivial-case`);
    `containedBowl_boundary`, `containedBowl_solid` (`thm:conv-hull-contained-bowl`);
    `recession_ray_mem_closedConvexHull` (`lem:recession-limit`);
    `nonInteriorApex_boundary`, `nonInteriorApex_solid` (`thm:closure-conv-diff`);
    `secantHalfSpace`, `recessionSecantHalfSpace`, `interiorApex_twoIntersections`,
    `interiorApex_recessionRay` (`thm:conv-hull-interior-apex`).
- **`Papers/arxiv_2608_03318/ParabolicSeparation.lean`** (Section 4.2):
  - `parabolicBowl_isSFree`, `rayStepLength_parabolicBowl_exit`,
    `rayStepLength_parabolicBowl_recession`, `secantHalfSpace_iff_intersectionCut`,
    `recessionSecantHalfSpace_iff_intersectionCut` (`rem:parabolic-secant-intersection-cuts`).
  - `parabolicProjSqDist`, `parabolic_proj_hasDerivAt`, `parabolic_proj_cubic_iff`,
    `parabolic_proj_cubic_of_isLocalMin` (`eq:cubic-proj`), `parabolic_tangent_valid`,
    `parabolic_tangent_tight`, `mem_canonJointRangeHull_of_isSparseLifted`,
    `lifted_nonconvex_jointRange_valid`.
- **`Papers/arxiv_2608_03318/ConvexSeparation.lean`** (Section 4.3):
  - `supportFn_jointRange_eq_top`, `supportFn_jointRange_eq_of_domain`, `supportFn_jointRange_eq`,
    `supportFn_jointRange_attained` (`lem:sigma-formula`, `eq:sigma_formula`).
  - `sdp_lmi_iff`, `sdp_domain_iff_exists_lmi`, `mem_dom_supportFn_iff`,
    `sdp_separation_equivalence` (`thm:sdp-separation`, `eq:sdp-domain`,
    `eq:separation-problem`, `eq:sdp-separation`).
  - `affineJR_outerSelf`, `lifted_convex_jointRange_valid`, `affineJR_agg_eq`,
    `aggQuad_mem_sparseSymmSubmodule`, `aggQuad_support_subset`,
    `closure_jointRange_eq_closure_sdpShadow`, `affineJR_mem_convexHull_jointRange_of_sdpShadow`,
    `sdpShadow_eq_jointRange_of_convex`, `shor_sdp_implies_lifted_jointRange_ineq`
    (`eq:lifted-joint-range-inequality`, `cor:sdp-lifted-joint-range`,
    `eq:sdp-lifted-joint-range`, and the Remark *A sparse outer approximation of Shor's SDP
    relaxation*).
- **`Papers/arxiv_2608_03318/MixedJointRange.lean`** (Section 5):
  - `affineMP`, `mixedSlack`, `mixedSlack_affineMP`, `coneMP`, `mixedRay`, `coneMP_ray_decomp`,
    `mixedCylinder`, `interior_mixedCylinder`, `mixed_freeSet_and_apex`
    (`lem:free-set-apex-condition`), `secantMixedJointRange_cut_valid`,
    `secantMixedJointRange_valid` (`thm:mixed-joint-range-secant`),
    `secantMixedJointRange_generalized_valid` (`rem:mixed-generalization`).
- **`Papers/arxiv_2608_03318/RLTAndExperimentalCases.lean`** (Section 6 & Appendix B):
  - `boxRLTPolytope`, `projectedRLTSet`, `mem_boxRLTPolytope_outerSelf`,
    `jointRangeSet_subset_projectedRLT_of_unitBox`, `nonconvexCaseHull`,
    `case7_spectrahedralShadow_closure_eq`, `hyperbolicRot2`, `minkowskiMetric2`,
    `hyperbolic_rotation_preserves_minkowski`, `case7Eig₁`, `case7Eig₂`,
    `case7_eigenvalue_bounds`.
- **`Papers/arxiv_2608_03318/QuadraticRangeConvexity.lean`** (Appendix A.1 & A.4):
  - `dines_homog_jointRange_convexCone`, `dines_homog_jointRange_convex`
    (`thm:fbop-dines-homogeneous`); `CondC1`–`CondC4` and `not_condC1_iff_condB1`–
    `not_condC4_iff_condB4`; `convex_jointRange_of_linearIndependent`, `ray_convex_of_C1_C4`,
    `jointRange_convex_of_forall_C1_C4`, `exists_condB_of_not_convex_jointRange`;
    `canonNonconvexShape` (`not_convex_canonNonconvexShape`,
    `not_convex_canonNonconvexShape_add_ray`, `not_convex_canonTransform_image`,
    `not_convex_canonTransform_image_add_ray`).
- **`Papers/arxiv_2608_03318/CanonicalClassification.lean`** (Algorithm `alg:joint-range`,
  Appendix A.1–A.5):
  - `eq_smul_aggQuad_left`, `eq_smul_aggQuad_right`, `commonKernel_eq_ker_aggQuad`,
    `activeQuad_inertia_eq`, `mMinus_eq_one_of_condB2_B4` (`prop:Q-cases`), `b1_active_coords`
    (`prop:b1-active`), `canonTranslate`, `canonPosRot`, `canonHypRot`, `canonM3`, `canonDelta`,
    `canonDelta_eq_t1_sq_sub_t2_sq`, `b4_iff_delta_le_zero_and_t2_ne_zero` (`prop:t2-nonzero`),
    `jointRange_eq_canonTransform_shape`, `fixed_direction_nonconvexity_iff`
    (`thm:fbop-fixed-direction`), `ray_converse_convexity` (`thm:fbop-ray-converse`),
    `global_convexity_iff` (`thm:fbop-global-convexity`), `nonconvexity_iff_exists_condB`
    (`char.nonconvexity`), `cor_LD_necessary` (`cor:LD-necessary`), `classifyJointRange`,
    `classifyJointRange_correct` (`alg:joint-range`), `jointRange_classification`
    (`thm:classification`), and `example_parabolic_4d` (`ex:parabolic`).

## Formalization Notes

Source: Liding Xu, Sebastian Pokutta, *Joint-Range Inequalities for Nonconvex QCQPs*,
`arXiv:2608.03318` (2026-08-04).
