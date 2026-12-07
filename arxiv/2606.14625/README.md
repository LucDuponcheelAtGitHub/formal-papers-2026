# Formalization of `arXiv:2606.14625`: *Wetzel's $30^\circ\!-\!60^\circ\!-\!90^\circ$ Triangle Covers Unit Arcs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Wetzel's 30-60-90 Triangle Covers Unit Arcs*
- **Author(s)**: Wacharin Wichiramala, Chatchawan Panraksa
- **Copyright**: Copyright © 2026 Wacharin Wichiramala, Chatchawan Panraksa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.14625 (`arXiv:2606.14625v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and
certified second-order cone lower bounds of `arXiv:2606.14625` unconditionally under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
axioms.

All declarations reside in `namespace Papers.arxiv_2606_14625` on canonical `EuclideanSpace ℝ (Fin 2)`,
bounded-variation, convex-hull, Blaschke compactness, Jordan-curve, singular-value, and planar
Lebesgue measure carriers. In particular:

- **Geometric prerequisites proved self-containedly**: the Wetzel–Wichiramala polygonal
  approximation reduction (`wetzel_wichiramala_polygonal_reduction`), the Alexander–Bishop–Ghrist
  parallel $\Lambda$-property (`exists_parallel_lambda_contacts`), support-contact unimodality
  (`support_contact_unimodality`), normal-fan cyclic exposure, Jordan-curve interleaving exclusion,
  and all compactness and weak support-order reductions are proved directly under standard Lean axioms.
- **Exact algebraic dual certificates (`599` + `24` models)**: every closed SOCP branch model and
  companion inner-order model (`599` representative/raw-order models across `CertData01`–`CertData12`
  plus `24` companion models in `CertData13`) carries an explicit exact dual vector and multiplier
  certificate verified in the ring $\mathbb{Z}[\sqrt{2}, \sqrt{3}, \sqrt{6}]$ with outward-rounded
  rational norm certification strictly exceeding `1.0048`.
- **Scaling margin & area bound**: `scaled_wetzel_triangle_covers_unit_arcs` establishes that
  `(1 / 1.0048) • wetzelTriangle` covers every planar unit arc and has Lebesgue area strictly below
  `π / 12` (the area of the $30^\circ$ unit sector).
- **Non-vacuity**: `unitVeeArc`, `unitVeeArc_covered_by_scaledWetzel`, and
  `noncoveredEllObstruction_nonempty` exhibit explicit non-collinear polygonal arcs inhabiting both the
  covering theorems and the obstruction hypothesis of `finite_case_tree_exhaustion`, while
  `noncoveredCase11Pentagon`, `case11b_modelFeasible_nonempty`, and `case11c_modelFeasible_nonempty`
  realize feasible `23`-variable closed SOCP witnesses for `.case11b` and `.case11c` from genuine
  `TouchesSupport` contacts.

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Mathematical Content | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Section 1 (`thm:main`) | Wetzel's triangle `a=(3+4√3)/18, b=(4+√3)/6, c=2a` covers all unit arcs | `wetzel_triangle_covers_unit_arcs`, `wetzel_triangle_covers_arcs_le_margin`, `wetzelTriangle_vertex_distances`, `inscribedSquare_subset_wetzelTriangle` | `CaseExhaustion.lean`, `SupportGeometry.lean` |
| Section 1 (`rem:conditional-scale`), Section 5 (`prop:scaled-cover`) | Scaled cover `T / 1.0048` covers unit arcs with area `< π / 12` | `scaled_wetzel_triangle_covers_unit_arcs`, `volume_real_scaledWetzelTriangle`, `volume_real_scaledWetzelTriangle_lt_sector` | `CaseExhaustion.lean`, `BranchCertificates.lean` |
| Section 2.1 (`subsec:support-distance`) | Oriented support lines $L_\theta$, $n_\theta$, $h_\theta$, directional distance $d(X,\theta)$ | `unitDir`, `supportNormal`, `dirDist`, `supportProj`, `supportOffset`, `supportHalfPlane`, `supportLine`, `TouchesSupport` | `SupportGeometry.lean` |
| Section 2.2 (`subsec:lambda`) | Normalized $\Lambda$-configuration for simple non-collinear arcs | `InNormalizedLambdaPosition`, `exists_parallel_lambda_contacts`, `exists_parallel_lambda_contacts_of_not_coveredBy` | `SupportUnimodality.lean` |
| Section 2.2 (`lem:closed-contact-order`) | Subsequential limit stability of support faces and weak parameter orders | `closed_witness_contact_order_of_length`, `closed_witness_contact_order` | `WeakObstruction.lean` |
| Section 2.3 (`def:weak-obstruction`, `lem:reduction`) | Weak obstructions and Hausdorff convex-hull reduction | `WeakObstructionOfLength`, `WeakObstruction`, `weak_hull_reduction_of_length`, `weak_hull_reduction` | `WeakObstruction.lean` |
| Section 2.3 (`lem:closed-order-selection`, `lem:reduced-obstruction`) | Compactness & length minimizer in $\mathcal{A}(K, \mathcal{R})$; weak support-reduced normalized obstructions | `closed_weak_order_selection`, `NormalizedSupportObstruction`, `reduction_to_support_reduced` | `WeakObstruction.lean`, `ContactOrder.lean` |
| Section 2.4 (`thm:imported-support-contact`), Appendix B.3 (`app:unimodality`) | Support-contact unimodality and cyclic exposure arc `< π` | `support_exposure_arc_lt_pi`, `support_contact_step_structure`, `support_contact_no_zigzag`, `support_contact_unimodality` | `SupportUnimodality.lean` |
| Section 2.4 (`prop:support-input`, `lem:middle-skeleton`, `lem:order`, `lem:contact-alternatives`) | Finite upper-boundary sweep, ordered middle skeleton, special-contact order, role alternatives | `finite_support_contact_input`, `ordered_middle_support_skeleton`, `order_of_special_contacts`, `support_contact_alternatives` | `ContactOrder.lean` |
| Section 2.5 (`lem:wedge`) | Wedge-shortening & kink deletion on closed planar wedges | `wedge_shortening` | `PolygonalReduction.lean` |
| Section 2.5 (`lem:subcase11-tail-reduction`, `lem:case2-order-reduction`, `lem:case3-order-reduction`) | Subcase 1.1 tail reduction, Case 2 6-order enumeration, Case 3 24-order enclosure | `subcase11_tail_reduction`, `case12_order_reduction`, `case13_order_reduction`, `case2_order_reduction`, `case3_order_reduction` | `ContactOrder.lean` |
| Section 2 (`wetzel_wichiramala`) | Simple rectifiable arc reduction to simple polygonal arcs | `IsSimpleArcOfLengthAtMost`, `IsUnitArc`, `SimplePolygonalArc`, `wetzel_wichiramala_polygonal_reduction` | `PolygonalReduction.lean` |
| Section 3 (`sec:triangle`, `lem:canonical-tests`, `lem:forced-placements`) | Twelve canonical placements, escape predicate, forced placement inequalities | `CanonicalOrientation`, `canonicalPlacement`, `canonical_escape_test`, `forced_canonical_placements`, `canonical_escape_on_support_face` | `SupportGeometry.lean`, `BranchCertificates.lean` |
| Section 4 (`lem:ordered-chain`) | Ordered polygonal chain lower bound for rectifiable curves | `ordered_chain_length_le`, `rectifiable_ordered_chain_length_le` | `SupportGeometry.lean`, `PolygonalReduction.lean` |
| Section 4.1 (`prop:case-tree`) | Finite case-tree exhaustion across all 9 role combinations (`599` + `18` models) | `finite_case_tree_exhaustion`, `branch_cert_case11`, `branch_cert_case11b`, `branch_cert_case11c`, `branch_cert_case12`..`branch_cert_case3` | `CaseExhaustion.lean`, `BranchCertificates.lean` |
| Section 5 (`prop:scale`) | Homothetic scale invariance of supports, escapes, coverings, and arc lengths | `scale_invariance`, `touchesSupport_smul_iff`, `isCoveredBy_smul_iff`, `isSimpleArcOfLengthAtMost_smul` | `SupportGeometry.lean`, `BranchCertificates.lean`, `CaseExhaustion.lean` |
| Appendix A.4 (`thm:socp-cert`, `prop:dual-certificate`) | Finite SOCP perturbation certificate & dual lower bounds (`> 1.0048`) | `socp_perturbation_cert`, `dual_lower_bound_certificate`, `aux_dual_lower_bound_certificate`, `verifyDualWitness_sound`, `allCertifiedBranchKinds_verified` | `PerturbationCert.lean`, `CertTypes.lean`, `CertData01`–`13.lean`, `BranchCertificates.lean` |
| Appendix A.6 (`lem:row-audit`) | Row-to-placement soundness between model rows and canonical anchors | `evalVarTag`, `coordVec`, `assembleModel_feasible`, `row_to_placement_soundness`, `buildBranchModel_case11b_dims`, `buildBranchModel_case11c_dims`, `case11b_row_to_placement_soundness`, `case11c_row_to_placement_soundness` | `RowAudit.lean` |
| Appendix B.3 (`lem:cyclic-exposure`, `lem:cyclic-exposure-same-face`, `lem:interleaving`, `cor:role-trichotomy`) | Jordan frontier, cyclic boundary exposure, interleaving exclusion, role trichotomy | `isJordanCurve_frontier_of_isCompact_convex`, `cyclic_exposure_order`, `cyclic_exposure_same_face`, `interleaving_exclusion`, `role_trichotomy` | `SupportExposure.lean`, `SupportUnimodality.lean` |

## Module Architecture

- `Papers/arxiv_2606_14625.lean`: Top-level re-export module importing the entire formalization.
- `Papers/arxiv_2606_14625/CertTypes.lean`: Exact arithmetic in $\mathbb{Z}[\sqrt{2}, \sqrt{3}, \sqrt{6}]$, `599`-branch SOCP grammar (`BranchKind`, `buildBranchModel`), and kernel-checkable dual verifier (`verifyDualWitness`, `verifyDualWitness_sound`).
- `Papers/arxiv_2606_14625/CertData01.lean` – `CertData12.lean`: Verified dual certificates for all `599` representative and raw-order branch models.
- `Papers/arxiv_2606_14625/CertData13.lean`: Companion `AuxBranchKind` models (`18` Subcase 1.1 delimiter orders + `6` Subcase 2.1 inner-$P_{-5}$ orders) and verified dual witnesses.
- `Papers/arxiv_2606_14625/SupportGeometry.lean`: Wetzel's triangle `wetzelTriangle`, 3-halfplane characterization, inscribed square, oriented support lines, all 12 canonical orientations, escape inequalities, and homothety scaling.
- `Papers/arxiv_2606_14625/PerturbationCert.lean`: `socp_perturbation_cert` via `Matrix.singularValue` pseudoinverse stationarity repair and dual lower-bound theorems.
- `Papers/arxiv_2606_14625/RowAudit.lean`: Coordinate realization `coordVec`, affine row evaluations, `row_to_placement_soundness`, and unguarded `1.1b`/`1.1c` dimension and row audits (`case11b_row_to_placement_soundness`, `case11c_row_to_placement_soundness`).
- `Papers/arxiv_2606_14625/SupportExposure.lean`: Convex-hull Jordan boundary, normal-fan cyclic exposure order, and planar Jordan-curve interleaving exclusion.
- `Papers/arxiv_2606_14625/PolygonalReduction.lean`: Rectifiable simple arcs, `SimplePolygonalArc`, total-variation chain inequality, `wedge_shortening`, and `wetzel_wichiramala_polygonal_reduction`.
- `Papers/arxiv_2606_14625/WeakObstruction.lean`: Uniform support-offset stability, `closed_witness_contact_order`, `WeakObstruction`, `weak_hull_reduction`, and `closed_weak_order_selection`.
- `Papers/arxiv_2606_14625/SupportUnimodality.lean`: Normalized $\Lambda$-positions, `role_trichotomy`, existence of parallel $\Lambda$-contacts, and self-contained `support_contact_unimodality`.
- `Papers/arxiv_2606_14625/ContactOrder.lean`: `NormalizedRoleData`, `NormalizedSupportObstruction`, reflection symmetry, `reduction_to_support_reduced`, `finite_support_contact_input`, and tail-order reductions across Cases 1–3.
- `Papers/arxiv_2606_14625/BranchCertificates.lean`: Unified `599`-model verification lookup, forced canonical anchors, branch-level geometric chain lower bounds `> 1.0048` (including `branch_cert_case11b`, `branch_cert_case11c`), and planar Lebesgue area calculation.
- `Papers/arxiv_2606_14625/CaseExhaustion.lean`: `wetzelTriangle_vertex_distances`, `diam_wetzelTriangle_le_sideC`, `finite_case_tree_exhaustion`, `wetzel_triangle_covers_unit_arcs`, `scaled_wetzel_triangle_covers_unit_arcs`, and non-vacuity witnesses (`unitVeeArc`, `noncoveredEllObstruction_nonempty`, `case11b_modelFeasible_nonempty`, `case11c_modelFeasible_nonempty`).
