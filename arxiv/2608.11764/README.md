# `arXiv:2608.11764`: Schur--Riesz Refinement for Variational Approximation

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of every compiled mathematical theorem, proposition, corollary, and
algorithmic soundness property in Matthew Dixon, *Schur--Riesz Refinement for Variational
Approximation* (`arXiv:2608.11764v3`).

## Source & Attribution

- **Title**: *Schur--Riesz Refinement for Variational Approximation*
- **Author(s)**: Matthew Dixon
- **Copyright**: Copyright © 2026 Matthew Dixon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.11764 (`arXiv:2608.11764v3`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Compiled Source Coverage

All declarations reside in `namespace Papers.arxiv_2608_11764` and are re-exported through the
umbrella module `Papers.arxiv_2608_11764` (`Papers/arxiv_2608_11764.lean`, with submodules under
`Papers/arxiv_2608_11764/`).

The formalization covers all 15 compiled mathematical results in
`submission.tex` (Sections 2–3 and Appendices A–C), together with
the nesting monotonicity property (Section 2.2), discrete inf--sup stability characterization
(Eq. (9)), compact maximizer existence for certified compositional discovery (Eq. (15)), and
Algorithm 3.1 gate soundness. Section 4 consists of numerical PDE experiments and carries no
formal theorems; five additional theorem environments in `submission.tex` (`\secondarytheoryB`,
`\secondarytheoryC`, `\secondarytheoryD`) are expanded only inside an `\iffalse...\fi` block
(lines 5877–6634) and are not part of the compiled manuscript.

## Module Map

| Module | File | Contents |
|---|---|---|
| `Papers.arxiv_2608_11764` | `Papers/arxiv_2608_11764.lean` | Umbrella module re-exporting all five submodules |
| `Papers.arxiv_2608_11764.Defs` | `Papers/arxiv_2608_11764/Defs.lean` | Innovation operator `innovationOp`, Schur Gram `schurGram`, Schur residual `schurResidual`, Moore--Penrose gain `schurGain`, nesting monotonicity, orthogonal-projection identities, and Riesz gain bounds |
| `Papers.arxiv_2608_11764.StabilityAndWidth` | `Papers/arxiv_2608_11764/StabilityAndWidth.lean` | Quotient--Riesz stability (Theorem 2.1), projected-ellipsoid Kolmogorov-width identity (Proposition 2.2), exact Galerkin gain identity in inner-product and coercive-bilinear forms (Theorem 2.3), covariance form of Galerkin gain (Proposition A.1), minimum-residual covariance form (Theorem A.2), and discrete inf--sup stability |
| `Papers.arxiv_2608_11764.ErrorControlAndTransfer` | `Papers/arxiv_2608_11764/ErrorControlAndTransfer.lean` | Safe automatic-transfer selection via Hoeffding concentration (Theorem 2.4, Appendix C), discrete-to-continuum enclosure (Theorem 2.5), factorized residual majorant (Theorem 2.6), and equilibrated-flux identity in abstract Hilbert and `TauCeti.W1p0` Sobolev realizations (Theorem 3.3) |
| `Papers.arxiv_2608_11764.ProspectiveAndCalculus` | `Papers/arxiv_2608_11764/ProspectiveAndCalculus.lean` | Prospective operator-coordinate enrichment certificate (Theorem 3.1), variable projection in quotient coordinates with compositional chain rule and compact maximizer existence (Theorem 3.2), and perturbation-safe ranking (Proposition 3.4) |
| `Papers.arxiv_2608_11764.BulkAndNearOracle` | `Papers/arxiv_2608_11764/BulkAndNearOracle.lean` | Bulk-coverage contraction (Theorem 3.5), finite-run convergence and complexity certificate (Corollary 3.6), certified mixed-refinement near-oracle bound (Theorem 3.7, Appendix B), Algorithm 3.1 soundness lemmas, and non-vacuity witnesses |

## Statement Correspondence

| Compiled Source Result | TeX Location | Lean Declaration (`Papers.arxiv_2608_11764.*`) |
|---|---|---|
| Theorem 2.1 (`prop:main-successive-stability`) | `submission.tex:766` | `quotient_riesz_stability`, `levelInnovation_duplicate_invariance` |
| Proposition 2.2 (`prop:conditional-width`) | `submission.tex:807` | `projected_ellipsoid_width_eq_singularValue`, `projected_ellipsoid_width_eq_sqrt_eigenvalue`, `projected_ellipsoid_width_in_orthogonal` |
| Theorem 2.3 (`thm:main-exact-gain`) | `submission.tex:837` | `galerkin_gain_identity`, `galerkin_gain_coercive_bilin` |
| Theorem 2.4 (`thm:safe-automatic-transfer`, App. C) | `submission.tex:929`, `5840` | `safe_automatic_transfer`, `safe_transfer_rejection_recovery` |
| Discrete inf--sup stability (Eq. (9)) | `submission.tex:989` | `discreteInfSupConst_sq_eq_min_eigenvalue`, `discreteInfSupConst_mono_test`, `discreteInfSupConst_ge_of_fortin` |
| Theorem 2.5 (`thm:discrete-continuum-enclosure`) | `submission.tex:1009` | `discrete_continuum_enclosure`, `residual_continuum_enclosure`, `certified_improvement_of_enclosure` |
| Theorem 2.6 (`thm:factorized-residual-majorant`) | `submission.tex:1061` | `factorized_residual_majorant`, `factorized_residual_majorant_perturbed` |
| Theorem 3.1 (`thm:prospective-certificate`) | `submission.tex:1309` | `prospective_stability_transfer`, `prospective_injective_of_ker_eq_bot`, `prospective_enrichment_certificate`, `prospective_enrichment_certificate_exists`, `prospective_enrichment_certificate_sInf`, `prospective_strict_improvement`, `prospective_infsup_error_bound` |
| Theorem 3.2 (`thm:compositional-gain-calculus`) | `submission.tex:1382` | `compositional_gain_hasFDerivAt`, `schurGain_comp_continuousLinearEquiv`, `hasFDerivAt_innovationOp_compositionalLayer`, `exists_maximizer_certified_discovery_of_const_rank` |
| Theorem 3.3 (`thm:main-flux-bound`) | `submission.tex:1460` | `equilibrated_flux_identity_abstract`, `equilibrated_flux_upper_bound_abstract`, `equilibrated_flux_identity_w1p0`, `equilibrated_flux_upper_bound_w1p0` |
| Proposition 3.4 (`prop:main-safe-ranking`) | `submission.tex:1496` | `perturbation_safe_ranking_bound`, `positive_gain_of_ranking_margin`, `strict_ranking_of_margin_separation` |
| Theorem 3.5 (`thm:bulk-coverage`) | `submission.tex:1541` | `bulk_coverage_contraction`, `bulk_coverage_contraction_certified`, `bulk_coverage_geometric_rate`, `bulk_coverage_geometric_convergence` |
| Corollary 3.6 (`cor:finite-run-complexity`) | `submission.tex:1569` | `finite_run_residual_envelope`, `finite_run_batch_bound`, `finite_run_dimension_work_certificate`, `finite_run_dimension_work_certificate_of_injective`, `finite_run_batch_dimension_work_certificate` |
| Theorem 3.7 (`thm:mixed-near-oracle`, App. B) | `submission.tex:1612`, `5795` | `mixed_near_oracle_step`, `mixed_near_oracle_k`, `mixed_near_oracle_residual_k` |
| Algorithm 3.1 (`alg:hpc`) | `submission.tex:1715` | `algorithm_candidate_gate_sound`, `algorithm_prospective_gate_sound`, `algorithm_step_contraction_sound` |
| Proposition A.1 (`prop:operator-covariance-gain`) | `submission.tex:862`, `5791` | `expected_schurGain_eq_trace`, `expected_schurGain_eq_trace_covarianceOperator`, `expected_schurGain_scalar_normalized` |
| Theorem A.2 (`thm:minres-operator-covariance`) | `submission.tex:893`, `5791` | `minres_expected_drop_eq_trace`, `infsup_trial_error_control` |

## Formalization Notes

None.
