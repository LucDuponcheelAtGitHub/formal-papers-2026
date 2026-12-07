# Correlation-induced suppression of Granger causality and Gaussian transfer entropy (`arXiv:2610.32867v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, propositions, derivations, and analytical examples from Louis Cattafesta, Scott T. M. Dawson, and Ankit Srivastava, *Correlation-induced suppression of Granger causality and Gaussian transfer entropy* (`arXiv:2610.32867v1`).

## Source & Attribution

- **Title**: *Correlation-induced suppression of Granger causality and Gaussian transfer entropy*
- **Author(s)**: Louis Cattafesta, Scott T. M. Dawson, Ankit Srivastava
- **Copyright**: Copyright © 2026 Louis Cattafesta, Scott T. M. Dawson, Ankit Srivastava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.32867 (`arXiv:2610.32867v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalization theorem in `Papers.arxiv_2610_32867` is proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Analytical and theoretical scope**: All continuous-time and discrete-time LOCA definitions, two-state Granger and Barnett–Seth derivations, multivariate three-partition Schur-complement penalty identities and monotonic conditioning orderings, the `L²` full-history VAR(1) Granger/Geweke proposition, Gaussian transfer entropy equivalences and noise-whitened inequalities, the linearized Burgers advection chain (travel-time peak, continuum limit, Lyapunov covariance, horizon invariance, and exact `N = 4` Table 1 check), Cole–Hopf acoustic Burgers PDE scaling, exact DMD / errors-in-variables debiasing, and fMRI normalization invariances are proved in full.
- **Empirical / numerical scope**: Empirical HCP resting-state BOLD fMRI datasets and numerical quantile-binned / spectral simulation runs (Tables 1–2 and Figures 1–4) are external empirical computations; their underlying algebraic, statistical, and PDE properties are formalized here, while raw empirical datasets are not embedded.

## Module Structure

All declarations live strictly inside `namespace Papers.arxiv_2610_32867` and are re-exported by [`Papers/arxiv-2610.32867.lean`](Papers/arxiv_2610_32867/):

| Module | Coverage (`main.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| [`LinearOperatorCausality.lean`](Papers/arxiv_2610_32867/LinearOperatorCausality.lean) | LOCA & Appendices A–B (`si:continuous`, `si:group_loca`) | Continuous ODE trajectory `continuousLocaTraj` and sensitivity `[exp(τ A_c)]_{ij}`; VAR(1) unrolling and `steinSeries` Lyapunov solution; quadratic response expectation `𝔼[‖A_rs δx_s‖²] = tr(A_rs Σ_s A_rsᵀ)`; `scalarLoca` and `groupLoca`. |
| [`TwoStateGranger.lean`](Papers/arxiv_2610_32867/TwoStateGranger.lean) | Two-state system & Appendix C (`si:2d_derivation`, `eq:CG-op`) | Schur stability iff `|a|, |b| < 1`; stationary AR(1)/VAR(1) moments; finite-sample OLS (`pinv`) and population restricted coefficient `ã`; `scalarGranger_eq_scalarLoca_mul_one_sub_pearsonCorr_sq`; Barnett–Seth equivalence `barnettGranger_eq_scalarGranger_stationary`; stationary witness `exists_twoState_stationary_strict_suppression`. |
| [`MultivariatePenalty.lean`](Papers/arxiv_2610_32867/MultivariatePenalty.lean) | `N`-dimensional generalization & Appendix D (`si:ndim`, `eq:ordering`) | Three-way partition `partitionEquiv`; Schur-complement `condSourceCov` (`Σ_{s\|(r,o)}`) and `condSourceCov2p` (`Σ_{s\|r}`); normal equations & MSPE optimality; `groupGranger_eq_groupLoca_mul_one_sub_penalty`; iterative Schur identity and monotonic ordering `groupGranger_three_le_two`, `groupGranger_two_le_groupLoca`; scalar bivariate & multiple-`R²` reductions; unobserved-state counterexample `exists_unobserved_state_counterexample`. |
| [`FullHistoryGranger.lean`](Papers/arxiv_2610_32867/FullHistoryGranger.lean) | Full-history proposition (`si:fullhistory`) | `L²` orthogonal projection residuals `predErrorCov`; unrestricted Markov invariance; Loewner sandwich `var1_predErrorCov_loewner_sandwich`; `fullHistoryGranger_proposition` (`F^{GC,∞} ≤ F^{GC,p} ≤ F^{GC}_{3p} ≤ F^{op}`); `fullHistoryGeweke_inequality`; attenuation lower bounds; strict witness `exists_fullHistory_strict_hierarchy_witness`. |
| [`TransferEntropy.lean`](Papers/arxiv_2610_32867/TransferEntropy.lean) | Transfer entropy & Appendix E (`si:te`, `eq:TE_Ndim`) | Scalar differential-entropy & Barnett–Barrett–Seth identity `scalarTE_twoState_eq_and_bound`; conditional mutual information bridges `gaussianCondMutualInfoBase_jointTECov_eq_groupTE` and `gaussianCondMutualInfoBase_var1_eq_groupTE`; noise-whitening `det_one_add_inv_mul_eq_det_one_add_inv_sqrt_mul`; conditioning ordering `groupTE_three_le_two` / `groupTE_two_le_op`; exact equality iff `groupTE_eq_groupTE_op_iff` and `Σ_{sz} ≠ 0` witness. |
| [`BurgersChain.lean`](Papers/arxiv_2610_32867/BurgersChain.lean) | Linearized Burgers chain & Appendix F (`si:burgers`) | PDE linearization `burgersResidual_add_const`; nilpotent lower shift and binomial propagator `burgersChainProp_pow_eq_sum`; exact discrete unimodality at `h = 14, 15` (`chainImpulse_fourFifths_14_eq_15`, `chainImpulse_fourFifths_lt_15`); continuum travel-time limit `tendsto_chainImpulse_maximizer_mul_dt`; Schur stability & `burgersStatCov`; horizon invariance; exact `N = 4` Table 1 verification `burgers4_table1_verification`. |
| [`AcousticBurgers.lean`](Papers/arxiv_2610_32867/AcousticBurgers.lean) | Acoustic Burgers & HCP fMRI Appendices G–H (`si:hcp_methods`, `si:acoustic`) | Gaussian shock-formation time `gaussianPulse_shockTime_eq`; `β`-scaled Cole–Hopf bridge `acousticBurgersResidual_coleHopfTransform_eq_zero` and odd-windowed potential endpoint equality; Taylor-shock anti-monotonicity; exact DMD Pythagorean optimality and Lyapunov identity `dmd_lyapunov_identity`; errors-in-variables attenuation (`l2_opNorm_dmd_attenuation_le`, `frobenius_norm_dmd_attenuation_le`) and debiasing `debiasedDmdOperator_eq_of_eiv`; fMRI `T - 2` and source-block scaling invariances and mean-vs-ratio non-commutativity witness. |
