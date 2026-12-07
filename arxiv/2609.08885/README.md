# A $(\log n)^{1/4}$ Bound for the Komlós Problem (`arXiv:2609.08885`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Eren Ercan**, *A $(\log n)^{1/4}$ Bound for the Komlós Problem* (`arXiv:2609.08885`, 2026), inside `namespace Papers.arxiv_2609_08885`.

## Formalization Notes

**Paper**: Eren Ercan, *A $(\log n)^{1/4}$ Bound for the Komlós Problem*, `arXiv:2609.08885` (2026).

None.

## Source & Attribution

- **Title**: *A $(\log n)^{1/4}$ Bound for the Komlós Problem*
- **Author(s)**: Eren Ercan
- **Copyright**: Copyright © 2026 Eren Ercan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.08885 (`arXiv:2609.08885v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, corollary, numbered equation, and diagram identity in `arXiv:2609.08885` (Sections 1–7, Figure 1, Appendix A, and Appendix B) is formalized in Lean 4:

- For any real matrix $A \in \mathbb{R}^{M \times N}$ whose columns satisfy $\sum_{i \in M} A_{ij}^2 \le 1$, `matrixDiscrepancy_le_komlos_quarter` (and its `PaperLib.Combinatorics.Discrepancy.Basic` bridge `komlosSeq_hasDiscrepancyAtMost_quarter`) establishes
  $$\mathrm{disc}(A) \le 2395 \left(1 + \log_+ \frac{|N|}{9}\right)^{1/4} + 2\sqrt{2}.$$
- The cited Bansal–Jiang semidefinite covariance theorem (`thm:source`, which Appendix C of the preprint notes was left as an assumed parameter in the author's separate Lean 4.33.1 ancillary repository) is proved from first principles in `Covariance.lean` (`bansal_jiang_source`) via Sion's minimax theorem (`PaperLib.Optimization.Minimax.SionMinimax`) and self-duality of the positive-semidefinite cone (`PaperLib.Optimization.Conic.SemidefiniteCone`).
- Appendix C (`appendices/formalization.tex`) is a prose overview of the author's external repository layout and reproduction commands rather than additional mathematical claims; bit-model running time is explicitly noted in Section 1 as outside the scope of the paper.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2609_08885/Covariance.lean` | Section 2: Bansal–Jiang SDP covariance theorem (`bansal_jiang_source`), finite-row reduction (`exists_posSemidef_finite_row`), symmetric unit direction law (`exists_directionLaw`), and cube preservation / squared-norm clock (`step_mem_cube_and_norm_sq`). |
| `Papers/arxiv_2609_08885/Derivatives.lean` | Appendix A: explicit constants (`fourthHb`, `fourthC4`) and uniform weighted fourth-derivative bound (`abs_iteratedDeriv_four_exp_quadExpSum_le`, `exists_weighted_fourth_deriv_bound`), plus fourth-order Taylor upper bounds for even functions (`even_four_taylor_upper_bound`). |
| `Papers/arxiv_2609_08885/Schedule.lean` | Section 6.1, Section 7.2, and Appendix B: schedule parameters (`largeRowCutoff`, `classSize`, `coordSI`, `traceFrac`, `affineSI`, `classWeight`, `classDelta`, `classLogParam`, `classThreshold`, `classLambda`, `classBeta`, `classTheta`, `classRho`, `classNormK`), schedule inequalities (`schedule_inequalities`), rational $\mathrm{artanh}$ logarithm enclosures (`atanhSeries16_le_log_and_log_le`), certified root table (`fourthTerm_lt_certA`, `sqrtTerm_lt_certD`, `certified_tail_ratios`), and threshold-sum bounds (`tsum_classThreshold_zero_lt`, `sum_classThreshold_le`, `numerical_reserve_eq`). |
| `Papers/arxiv_2609_08885/Rounding.lean` | Section 1 and Section 7.3: `logPlus`, `targetAlive`, `fractionalCoords`, `matrixDiscrepancy`, buffered frozen-coordinate rounding (`roundOutside`, `norm_mulVec_roundOutside_sub_le`), fractional-face restriction/restoration (`faceMatrix`, `facePoint`, `minDistToBoundary`, `restorePoint`), and Euclidean completion (`exists_signVector_euclidean_rounding`). |
| `Papers/arxiv_2609_08885/Regularized.lean` | Section 3 core definitions: `Sign`, `restrictVec`, `aliveSize`, `vecEnergy`, `regDiscrepancy`, `movingGrad`, exact quadratic step increment (`regDiscrepancy_add_smul_sub`), buffered gradient bounds (`abs_movingGrad_le_of_buffer`, `sum_sq_movingGrad_le_four_mul`), coordinate peeling (`peelSet`, `peelRemoved`, `peelRetained`), and multi-class normalization (`normalizeAux`, `normalizeFrom`). |
| `Papers/arxiv_2609_08885/Defs.lean` | Sections 3.3, 4, 6, and 7.1 state infrastructure: `affineSection`, `RowMode`, `PeelRecord`, `CompletedRecord`, `RowLedger`, `SlotStatus`, `ClassSlot`, `CompleteState` (`birthMass`, `weightedExpSum`, `centeredExpSum`, `potential`), `initState`, `updatedLiveCapVal`, `completeStep`, `RowModeInv`, `RowStateInv`, and `StateInvariant`. |
| `Papers/arxiv_2609_08885/Restrictions.lean` | Section 3 and Figure 1: column-size bounds (`sum_aliveSize_rows_le`, `card_largeRows_le_div`), peeling (`peel_decomposition_and_bounds`, `abs_dotProduct_peelRemoved_sub_le`), finite normalization (`normalizeFrom_spec`), increasing class labels (`increasing_class_labels`), regularized drift (`expect_regDiscrepancy_step_le`), single-lifetime discrepancy (`lifetime_discrepancy_bound`), Figure 1 retirement splitting (`retirement_splitting`, `worked_retirement_identity`), affine row identity (`affine_row_identity`, `rowStateInv_initState`, `rowStateInv_completeStep`), and historical row bound (`row_bound_from_history`). |
| `Papers/arxiv_2609_08885/Capital.lean` | Section 4 and Sections 6.2–6.3: historical column mass (`birthMass_le`, `weightedExpSum_le`, `exp_mul_sum_dangerousSlots_le`), current active mass (`sum_currentClassMass_le`), dangerous-slot set update (`dangerousSlots_completeStep_eq`), complete-event exponential-sum increment (`centeredExpSum_completeStep_sub`, `centeredExpSum_completeStep_sub_le`), mass-cap bounds (`affineSI_mul_slotWeight_le_classRho`, `affineSI_mul_sq_le_classRho_mul_exp`), dangerous-slot count (`jensen_centeredExpSum_le`, `card_dangerousSlots_lt`), and next-step SDP covariance feasibility (`exists_feasible_state_covariance`). |
| `Papers/arxiv_2609_08885/LocalEstimate.lean` | Section 5: local responses and covariances (`smoothIncrement`, `smoothOuter`, `coordSlack`, `affineSlack`, `capSlack`), exact second derivative (`slacks_nonneg_and_second_deriv_zero`), buffer negative curvature (`second_deriv_zero_le_neg_buffer`), uniform fourth-derivative parameters and positive analytic mesh (`classAnalyticMesh_pos`, `abs_iteratedDeriv_four_smoothOuter_le`), and one-step exponential bounds (`one_step_exponential_bound_smooth`, `one_step_exponential_bound`, `one_step_exponential_bound_capped`). |
| `Papers/arxiv_2609_08885/Trajectory.lean` | Section 7.1 and Section 1: `commonAnalyticMesh`, initialization (`initState_satisfies_invariant`), invariant-preserving successor (`exists_complete_successor`), finite prescribed-depth trajectory (`exists_finite_trajectory`), partial colouring (`exists_partial_coloring`), arbitrary-start completion (`exists_completion_signing`, `exists_completion_signing_small`), main $(\log n)^{1/4}$ Komlós discrepancy bound (`matrixDiscrepancy_le_komlos_quarter`, `komlosSeq_hasDiscrepancyAtMost_quarter`), and concrete $q = 10 > 8$ intended-domain witness (`exampleKomlos_nonvacuity`). |
| `Papers/arxiv_2609_08885.lean` | Top-level umbrella module re-exporting all modules above. |

## Source-to-Lean Correspondence

| Paper Item / Label | Lean Declaration(s) (`Papers.arxiv_2609_08885`) |
|---|---|
| Theorem 1.1 (`thm:main`, `eq:main`) | `matrixDiscrepancy_le_komlos_quarter`, `komlosSeq_hasDiscrepancyAtMost_quarter` |
| Theorem 1.2 (`thm:partial`, `eq:target`, `eq:partial`) | `targetAlive`, `coe_targetAlive`, `exists_partial_coloring` |
| Corollary 1.3 (`cor:completion`, `eq:completion`) | `exists_completion_signing`, `exists_completion_signing_small` |
| Figure 1 (`fig:restriction-history`, `eq:retirement-splitting`, `eq:worked-retirement`) | `retirement_splitting`, `worked_retirement_identity`, `affineSection_mono` |
| Theorem 2.1 (`thm:source`) | `bansal_jiang_source` |
| Corollary 2.2 (`cor:finite-row`, `eq:sdp-budget`, `eq:sdp-coordinate`, `eq:sdp-affine`) | `exists_posSemidef_finite_row` |
| Lemma 2.3 (`lem:direction-law`, `eq:direction-law`) | `exists_directionLaw`, `IsSymmetricUnitLaw` |
| Lemma 2.4 (`lem:clock`, `eq:clock`) | `step_mem_cube_and_norm_sq` |
| Lemma 3.1 (`lem:peeling`, `eq:peeling-bounds`) | `peel_decomposition_and_bounds`, `abs_dotProduct_peelRemoved_sub_le` |
| Lemma 3.2 (`lem:normalization`, `eq:restriction-birth`) | `normalizeFrom_spec` |
| Lemma 3.3 (`lem:one-birth`) | `increasing_class_labels` |
| Lemma 3.4 (`lem:increment`, `eq:exact-increment`, `eq:drift`) | `regDiscrepancy_add_smul_sub`, `expect_regDiscrepancy_step_le`, `regDiscrepancy_step_nonpos_of_orth` |
| Lemma 3.5 (`lem:lifetime`, `eq:lifetime`) | `abs_dotProduct_sub_le_of_regDiscrepancy_le`, `lifetime_discrepancy_bound` |
| Lemma 3.6 (`lem:row-identity`, `eq:row-identity`) | `affine_row_identity`, `rowStateInv_initState`, `rowStateInv_completeStep` |
| Corollary 3.7 (`cor:row-bound`, `eq:row-bound`) | `row_bound_from_history` |
| Lemma 4.1 (`lem:immigration`, `eq:immigration`, `eq:danger-capital`) | `birthMass_le`, `weightedExpSum_nonneg`, `weightedExpSum_le`, `exp_mul_sum_dangerousSlots_le` |
| Lemma 4.2 (`lem:event-identity`, `eq:event-equality`, `eq:event-upper`) | `dangerousSlots_completeStep_eq`, `centeredExpSum_completeStep_sub`, `centeredExpSum_completeStep_sub_le` |
| Lemma 5.1 (`lem:second-derivative`, `eq:second-identity`, `eq:second-direct`) | `slacks_nonneg_and_second_deriv_zero`, `second_deriv_zero_direct`, `second_deriv_zero_le_neg_buffer` |
| Lemma 5.2 & Appendix A (`lem:weighted-fourth`, `eq:weighted-fourth`, `eq:C4-explicit`) | `abs_iteratedDeriv_four_exp_quadExpSum_le`, `exists_weighted_fourth_deriv_bound`, `abs_iteratedDeriv_four_smoothOuter_le` |
| Theorem 5.3 (`thm:local-estimate`, `eq:one-step`) | `one_step_exponential_bound_smooth`, `one_step_exponential_bound`, `one_step_exponential_bound_capped` |
| Lemma 6.1 (`lem:schedule`, `eq:weight-sums`, `eq:schedule-basic`, `eq:K-bound`, `eq:fourth-budget`) | `schedule_inequalities`, `hasSum_classWeight`, `hasSum_classDelta`, `fourth_power_budget_lt` |
| Lemma 6.2 (`lem:danger-count`, `eq:danger-budget`, `eq:jensen`, `eq:danger-general`) | `jensen_centeredExpSum_le`, `card_dangerousSlots_general_le`, `card_dangerousSlots_lt` |
| Proposition 6.3 (`prop:feasibility`, `eq:chosen-coordinate`, `eq:chosen-affine`, `eq:affine-charge`) | `affine_charge_le`, `exists_feasible_state_covariance` |
| Lemma 7.1 (`lem:initialization`) | `initState_satisfies_invariant` |
| Proposition 7.2 (`prop:successor`, `eq:selected-step`) | `exists_complete_successor` |
| Theorem 7.3 (`thm:trajectory`, `eq:raw-endpoint`) | `exists_finite_trajectory` |
| Proposition 7.4 & Appendix B (`prop:threshold-sum`, `eq:threshold-sum`, `eq:depth-sum`, `tab:roots`) | `atanhSeries16_le_log_and_log_le`, `fourthTerm_lt_certA`, `sqrtTerm_lt_certD`, `certified_tail_ratios`, `tsum_classThreshold_zero_lt`, `sum_classThreshold_le`, `numerical_reserve_eq` |
| Lemma 7.5 (`lem:euclidean-rounding`, `eq:euclidean-rounding`) | `exists_signVector_euclidean_rounding`, `exists_signVector_euclidean_rounding_eight`, `matrixDiscrepancy_le_sqrt_card` |
