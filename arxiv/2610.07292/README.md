# Assumption-Lean Logistic Regression with Missing Covariates (`arXiv:2610.07292v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, theorems, propositions,
corollaries, claims, and supporting lemmas of `arXiv:2610.07292v1`.

## Formalization Notes

- **Paper**: Jyotishka Ray Choudhury, Kabir Aladin Verchand, Richard J. Samworth, and Ashwin Pananjady, *"Assumption-lean logistic regression with missing covariates"*, `arXiv:2610.07292v1` (2026), https://arxiv.org/abs/2610.07292.

None.

## Source & Attribution

- **Title**: *Assumption-lean logistic regression with missing covariates*
- **Author(s)**: Jyotishka Ray Choudhury, Kabir Aladin Verchand, Richard J. Samworth, Ashwin Pananjady
- **Copyright**: Copyright © 2026 Jyotishka Ray Choudhury, Kabir Aladin Verchand, Richard J. Samworth, Ashwin Pananjady (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.07292 (`arXiv:2610.07292v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Verification status**: All formalized theorems, propositions, corollaries, claims, and lemmas
  compile without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  No external megatheorems or conditional conjecture hypotheses are used.
- **Empirical simulation boundary**: Every theoretical definition, proposition, theorem, corollary,
  claim, and supporting lemma in Sections 2–4 and Appendices A, B, and D of `arXiv:2610.07292v1` is
  formalized. The Monte Carlo numerical experiment and plotting setup in Section 1.1 (`Figure 1`)
  and Appendix C (`sec:non-Gaussian-simulation-details`) are empirical numerical benchmarks rather
  than mathematical theorems and lie outside the formalization scope.

## Module Overview

All declarations reside in `namespace Papers.arxiv_2610_07292` and are re-exported by the
top-level umbrella `Papers/arxiv_2610_07292.lean`:

| Module | Contents (`arXiv:2610.07292v1`) |
|:--- |:--- |
| `Papers/arxiv_2610_07292/Model.lean` | Well-specified binary logistic kernel (`Real.sigmoid`, `unitInterval.sigmoid`, `logisticKernel`), covariate law class $\mathcal{P}_\mu$ (`ProbabilityTheory.secondMomentMatrix`, `IsCovariateLaw`), dimension-curvature inequality $d\mu \le 1$ (`dim_mul_mu_le_one`), MCAR observation laws (`mcarMaskMeasure`, `observedLaw`, `iidObservedLaw`), and `IsCovariateLaw` inhabitation (`exists_isCovariateLaw_of_dim_mul_mu_le_one`). |
| `Papers/arxiv_2610_07292/Defs.lean` | Population operator $\Psi(\theta)$ (`popOp`), exponential surrogate $\Phi(\theta)$ (`popExpLoss`), unbiased MCAR operator $\widehat{\Psi}(\theta; Y, M, Z)$ (`coordFactorHat`, `stochOp`), Euclidean closed-ball projection (`TauCeti.projClosedBall`, connected to `GameTheory.hilbertProjection` via `projSAIterate_succ_eq_hilbertProjection`), projected stochastic approximation iterates (`projSAIterate`), variance proxy $V_{\boldsymbol{q}, R}$ (`phiProfile`, `coordVarFactor`, `varianceProxy`), and minimax risk $\mathfrak{R}_n(R, \mu, q)$ (`ModelIndex`, `dimMinimaxRisk`, `minimaxRiskHomog`). |
| `Papers/arxiv_2610_07292/Operators.lean` | Hyperbolic fiber identities, Fréchet gradient $\nabla \Phi(\theta) = \Psi(\theta)$ (`hasGradientAt_popExpLoss`) and convexity of $\Phi$, root and $\alpha_R$-strong monotonicity of $\Psi$ over $\Theta_R$ (`popOp_self_eq_zero`, `isStronglyMonotoneOperatorOn_popOp`), unique variational inequality characterization (`isVariationalInequalitySol_popOp_iff`), and conditional unbiasedness and second-moment control of $\widehat{\Psi}$ (`integral_stochOp_observedLaw`, `integral_norm_stochOp_sq_le`). |
| `Papers/arxiv_2610_07292/HomogeneousRate.lean` | Critical root $x_\star$ and constants $(q_\star, \kappa_\star, \tau_q)$, exact least concave majorant $\overline{\phi}_q$ (`phiBar`) with majorization, concavity on $[0, \infty)$, and minimality (`phiProfile_le_phiBar`, `concaveOn_Ici_phiBar`, `phiBar_le_of_concaveOn_majorant`), homogeneous variance bound (`coordVarFactor_const_le`), perspective monotonicity of $\xi_q(D)$ (`monotoneOn_Ioi_xiEnvelope`), and three-regime envelope simplification (`simplifiedRegimeExponent`, `div_mu_mul_phiBar_le_simplified`). |
| `Papers/arxiv_2610_07292/UpperBound.lean` | Single-step contraction and inductive $O(1 / (n + 1))$ error recursion for `projSAIterate`, general inhomogeneous-MCAR rate bound (`projSAIterate_mse_le`), complete-case comparison (`projSAIterate_mse_le_inv_prod`), homogeneous-MCAR rate bounds (`projSAIterate_mse_homog_le`, `projSAIterate_mse_homog_of_two_mul_sub_one_lt`, `exists_projSAIterate_mse_homog_simplified`), and minimax risk upper bound (`exists_minimaxRiskHomog_upper_bound`). |
| `Papers/arxiv_2610_07292/BaselineAssouad.lean` | Euclidean hypercube Assouad reduction (`dimMinimaxRisk_ge_of_hypercube_chiSqDiv`, consuming $\chi^2$ data-processing, product tensorization, and TV bounds from `PaperLib.InformationTheory.KullbackLeibler.ChiSquareTensorization`), large-$R$ baseline hypercube construction, neighboring-edge observed $\chi^2$-divergence bounds (`chiSqDiv_observedLaw_baseline_flip_le`, `chiSqDiv_iidObservedLaw_baseline_flip_le`), and baseline Assouad minimax lower bound (`baselineAssouad_minimaxRiskHomog_ge`, `exists_baselineAssouad_lower_bound`). |
| `Papers/arxiv_2610_07292/BooleanFourier.lean` | Odd-hypercube majority function (`majorityCube`), exact Walsh–Fourier spectrum and Parseval identity (`fourierCoeff_majorityCube_eq`, `sum_fourierCoeff_majorityCube_sq`), subcube Fourier cancellation (`sum_fourierCoeff_majorityCube_inter_eq`), and closed-form upper-sum coefficients $h_U$ (`dualCoeffH`, `dualCoeffH_eq`). |
| `Papers/arxiv_2610_07292/BooleanMomentBound.lean` | Biased Rademacher product law (`biasedCubeMeasure`), Boolean hiding witness $J_{r, \lambda}$ (`dualWitnessJ`) and its oddness, low-degree conditional cancellation, and $L^\infty$ bounds (`twoPointValidity_part_a`), biased orthonormal basis (`biasedBasisPsi`), conditional Parseval representation of $\mathcal{W}_{2r+1, \lambda, q}$ (`missingMomentW_eq_closed_form`), and binomial moment bound $\mathcal{W}_{2r+1, \lambda, q} \le \mathcal{B}_{2r+1, \lambda, q}$ (`missingMomentW_le_missingMomentBoundB`). |
| `Papers/arxiv_2610_07292/TwoPoint.lean` | Two-point missing-covariate construction $(P_0, \theta_0)$ and $(P_1, \theta_1)$, latent uniform Rademacher independence of $V = Y B$ (`indepFun_twoPointLatentV`), well-specified logistic model validity (`isWellSpecifiedLogistic_twoPointCompleteLaw0`, `isWellSpecifiedLogistic_twoPointCompleteLaw1`), and complete-data Radon–Nikodym derivatives (`toReal_rnDeriv_twoPointCompleteLaw1`). |
| `Papers/arxiv_2610_07292/TwoPointDivergence.lean` | Null and alternative second-moment matrices and `IsCovariateLaw` verification (`isCovariateLaw_twoPointCovariateLaw0`, `isCovariateLaw_twoPointCovariateLaw1`), observed-data likelihood ratios, `MeasureTheory.condExp` characterization, and almost-sure low-degree cancellation (`condExp_twoPointCompleteLikelihoodRatio_ae`, `twoPointObservedLaw1_absolutelyContinuous`, `rnDeriv_twoPointObservedLaw1_ae`, `ae_twoPointObsLikelihoodRatio_eq_one_of_card_le`), and single-sample and $n$-sample observed $\chi^2$-divergence bounds (`chiSqDiv_twoPointObservedLaw1_eq`, `chiSqDiv_twoPointObservedLaw1_le`, `exists_twoPointObserved_chiSqDiv_le`). |
| `Papers/arxiv_2610_07292/MultidimAssouad.lean` | Multidimensional Assouad hypercube embedding onto $\mathbb{R}^{(2r+1)+p}$, block second-moment Loewner bounds (`isCovariateLaw_assouadCovariateLaw`), neighboring-edge $\chi^2$-divergence attenuation (`chiSqDiv_assouadObservedLaw_flip_le_div_twoPoint`, `chiSqDiv_iidObservedLaw_assouad_flip_le`), and generic Assouad minimax risk reduction (`genericAssouad_minimaxRiskHomog_ge`, `exists_generic_assouad_reduction`). |
| `Papers/arxiv_2610_07292/ModerateCurvature.lean` | Regime constants $(c', c'', \mu_{\mathrm{crit}})$, $r = 0$ ($m = 1$) two-dimensional patch validity and Le Cam lower bound (`twoDimPatch_validity`, `twoDimPatch_minimaxRiskHomog_ge`), and moderate-curvature minimax risk lower bound on $(\mu_{\mathrm{crit}}, 1 / 3]$ (`moderateMu_minimaxRiskHomog_ge`, `exists_moderate_mu_lower_bound`). |
| `Papers/arxiv_2610_07292/RegimeLowerBounds.lean` | Strict monotonicity and quadratic identity $\beta(t)^2 = t\{1 + \beta(t)\}$ (`strictMonoOn_Ici_betaRate`, `betaRate_sq_eq`), Regime I ($R\mu \le \sqrt{q}$) minimax lower bound (`regimeI_minimaxRiskHomog_ge`, `exists_lower_bound_regime_I`), and Regimes II–III ($R\mu > \sqrt{q}$) minimax lower bound (`regimesIIAndIII_minimaxRiskHomog_ge`, `exists_lower_bound_regimes_II_III`). |
| `Papers/arxiv_2610_07292/LowerBound.lean` | Unified three-regime missingness lower bound (`regimeDependent_minimaxRiskHomog_ge`, `exists_regime_dependent_lower_bound`), master minimax lower bound (`minimaxRiskHomog_ge_three_regimes`, `exists_minimaxRiskHomog_lower_bound`), two-sided minimax optimality (`exists_minimaxRiskHomog_two_sided_rate`), and joint intended-domain non-vacuity across all three regimes. |
