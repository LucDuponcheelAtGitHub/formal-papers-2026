# Convergence Analysis of Two Alternating Iterative Schemes for Tucker Decomposition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ren-Cang Li, Li Wang, and Mei Yang, *Convergence Analysis of Two Alternating Iterative Schemes for Tucker Decomposition* (`arXiv:2605.17793`, Section 1–5), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Ren-Cang Li, Li Wang, and Mei Yang, *Convergence Analysis of Two Alternating Iterative Schemes for Tucker Decomposition*, `arXiv:2605.17793` (`TDm.tex`).

1. **Real part in complex trace-norm bounds (Lemma 2.3(a,c) and Lemma 2.4, `TDm.tex:536-571`, `arXiv:2605.17793`)**:
   When extending the real-field trace-norm maximization results to complex matrices $B \in \mathbb{C}^{n \times k}$ and $P \in \mathrm{St}(k, n)$ ($1 \le k < n$), Lemma 2.3(a,c) writes $\mathrm{tr}(P^{\mathrm{H}} B) \le \|B\|_{\mathrm{tr}}$ and $\max_{P \in \mathrm{St}(k,n)} \mathrm{tr}(P^{\mathrm{H}} B) = \|B\|_{\mathrm{tr}}$, and Lemma 2.4 defines the trace gap $\eta = \|B\|_{\mathrm{tr}} - \mathrm{tr}(P^{\mathrm{H}} B)$ without taking the real part $\mathrm{Re}\,\mathrm{tr}(P^{\mathrm{H}} B)$. For general complex $B \in \mathbb{C}^{n \times k}$ of full column rank $k$ and $P \in \mathrm{St}(k, n)$, $\mathrm{tr}(P^{\mathrm{H}} B)$ can have nonzero imaginary part: `Papers.arxiv_2605_17793.polar2max_trace_not_real` (`Papers/arxiv_2605_17793/PolarTraceBound.lean`) exhibits full-rank $2 \times 1$ matrices $B$ and $P \in \mathrm{St}(1, 2)$ with $\mathrm{tr}(P^{\mathrm{H}} B) = -i \notin \mathbb{R}$.
   - **Formalization**: `polar2max_le`, `polar2max_isGreatest`, `polar2max_upper`, and `lm_polar2max'` state the sharp real-part bounds using `RCLike.re (Pᴴ * B).trace` (alongside `norm_trace_conjTranspose_mul_le_traceNorm` for `‖(Pᴴ * B).trace‖ ≤ traceNorm B` and `trace_conjTranspose_mul_eq_traceNorm_iff` for the complex-equality characterization in Lemma 2.3(b)). Moreover, `im_trace_conjTranspose_mul_hermitian_mul` verifies that whenever $B = H P$ with $H$ Hermitian (the setting of alternating subspace iteration in Section 5), $\mathrm{tr}(P^{\mathrm{H}} B) = \mathrm{tr}(P^{\mathrm{H}} H P)$ has zero imaginary part automatically.

2. **Local compactness in the isolated accumulation point lemma (Lemma 4.1, `TDm.tex:1151-1159`, `arXiv:2605.17793`)**:
   Lemma 4.1 restates Moré and Sorensen (*SIAM J. Sci. Statist. Comput.* 4(3):553–572, 1983, Lemma 4.10, proved there for bounded sequences in $\mathbb{R}^n$) for an arbitrary metric space $\mathscr{G}$ without assuming compactness of a closed neighborhood around the isolated accumulation point $\boldsymbol{y}_*$. In infinite-dimensional metric spaces, an isolated (even unique) accumulation point together with $\mathrm{dist}(\boldsymbol{y}_i, \boldsymbol{y}_{i+1}) \to 0$ along the entire sequence does not imply $\boldsymbol{y}_i \to \boldsymbol{y}_*$: `Papers.arxiv_2605_17793.isolatedconvg_not_general_metric` (`Papers/arxiv_2605_17793/IsolatedCluster.lean`) constructs a sequence in $\ell^2(\mathbb{N}, \mathbb{R})$ whose unique accumulation point is $0$ and which satisfies $\mathrm{dist}(\boldsymbol{y}_i, \boldsymbol{y}_{i+1}) \to 0$ while visiting unit-norm basis vectors infinitely often.
   - **Formalization**: `tendsto_of_isolated_mapClusterPt_subseq` supplies the sharp local-compactness hypothesis `IsCompact (Metric.closedBall yStar r)`, and `tendsto_of_isolated_mapClusterPt_subseq_properSpace` specializes it to `[ProperSpace X]`. Since finite-dimensional complex matrix spaces satisfy `ProperSpace`, Theorems 4.1(d) and 5.1(d) apply unchanged without any extra assumption.

## Source & Attribution

- **Title**: *Convergence Analysis of Two Alternating Iterative Schemes for Tucker Decomposition*
- **Author(s)**: Ren-Cang Li, Li Wang, Mei Yang
- **Copyright**: Copyright © 2026 Ren-Cang Li, Li Wang, Mei Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.17793 (`arXiv:2605.17793v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical definition, lemma, algorithm characterization, and convergence theorem in Sections 1–5 of `TDm.tex` is formalized inside `namespace Papers.arxiv_2605_17793` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Section 6 (Numerical Experiments on the Miranda scientific simulation dataset and MATLAB random tensor benchmarks) reports empirical timing and residual plots rather than mathematical theorems and is outside the scope of formal proof.
- Two minor statement-level hypotheses omitted when extending real-valued matrix/finite-dimensional lemmas to general complex matrices and general metric spaces (`Re` in complex trace-norm bounds and local compactness in the isolated accumulation point lemma) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2605_17793.lean`](Papers/arxiv_2605_17793/) | All | Root module re-exporting all formalization leaves |
| [`Papers/arxiv_2605_17793/SubspaceAngles.lean`](Papers/arxiv_2605_17793/SubspaceAngles.lean) | Section 2, Section 5 (Eq. (5.1)) | `isCompact_isUnitaryCols`, `sinThetaFrob_eq_inv_sqrt_two_mul_proj_sub`, `dist2_eq_opNorm_proj_sub`, `exists_isPolarFactor`, `isPolarFactor_unique_of_rank_eq`, `isPolarFactor_of_fullRank_formula`, `basis_align_eq_ui`, `basis_align_bounds_ui`, `basis_align_frob_eq`, `basis_align_frob_bounds` |
| [`Papers/arxiv_2605_17793/EigenspaceTraceBound.lean`](Papers/arxiv_2605_17793/EigenspaceTraceBound.lean) | Section 2 | `traceMaxK`, `IsTopEigenspaceBasis`, `re_trace_le_traceMaxK`, `isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK`, `abs_traceMaxK_sub_le`, `maxtrace_proj_lower`, `maxtrace_proj_upper`, `lm_maxtrace_proj` |
| [`Papers/arxiv_2605_17793/PolarTraceBound.lean`](Papers/arxiv_2605_17793/PolarTraceBound.lean) | Section 2 | `traceNorm`, `abs_traceNorm_sub_le`, `polar2max_le`, `polar2max_eq_iff`, `polar2max_isGreatest`, `polar2max_lower`, `polar2max_upper`, `lm_polar2max'`, `polar2max_trace_not_real` |
| [`Papers/arxiv_2605_17793/IsolatedCluster.lean`](Papers/arxiv_2605_17793/IsolatedCluster.lean) | Section 4 (Lemma 4.1) | `tendsto_of_isolated_mapClusterPt_subseq`, `tendsto_of_isolated_mapClusterPt_subseq_properSpace`, `isolatedconvg_not_general_metric` |
| [`Papers/arxiv_2605_17793/TuckerModel.lean`](Papers/arxiv_2605_17793/TuckerModel.lean) | Section 1, Section 3 | `frobenius_norm_modeUnfold`, `inner_toLp_multilinearContract`, `exists_unitaryCols_tuckerDecomp_eval_eq`, `tuckerApprox_error_sq_eq`, `tuckerObj_eq_re_trace_tuckerH`, `tuckerH_mul_unitary`, `IsTuckerKKT`, `opt_TD_necessary`, `exists_global_maximizer_tuckerObj`, `tuckerObj_succ_sub`, `tendsto_gsH_limitHatH` |
| [`Papers/arxiv_2605_17793/HOOI.lean`](Papers/arxiv_2605_17793/HOOI.lean) | Section 4 | `IsHOOISeq`, `exists_hooiSeq`, `IsInexactHOOISeq`, `isTopEigenspaceBasis_tuckerH_iff_isMax`, `isTopEigenspaceBasis_of_dim_eq`, `isTopEigenspaceBasis_rankOne_gsC`, `hooi_monotone_convergent`, `hooi_accumulation_hat_kkt`, `hooi_accumulation_kkt_of_gap`, `hooi_aligned_tendsto_of_isolated`, `hooi_summable_sinTheta`, `hooi_summable_residual`, `hooi_tendsto_normalized_residual` |
| [`Papers/arxiv_2605_17793/ASI.lean`](Papers/arxiv_2605_17793/ASI.lean) | Section 5 | `IsASISeq`, `exists_asiSeq`, `asi_thinQR_equiv`, `asi_thinQR_exists_unique_pos_diag`, `asi_eq_krdl_formula`, `polarFactor_gram_trace_sub_eq`, `asi_tuckerObj_monotone_and_tendsto`, `asi_limit_isPolarFactor`, `asi_limit_kkt_of_rank_eq`, `asi_tendsto_of_isolated_mapClusterPt`, `asi_summable_sigmaMin_mul_sinThetaFrob_sq`, `asi_summable_sigmaMin_mul_kkt_residual_sq`, `asi_kkt_residual_tendsto_zero`, `not_posDef_gsH_of_rank_one`, `asi_three_mode_nonvacuity_witness` |
