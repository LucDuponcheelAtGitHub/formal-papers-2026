# Formalization of `arXiv:2602.15256v1`: Environment-Driven Emergence of Higher-Order Collective Behavior

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Environment-Driven Emergence of Higher-Order Collective Behavior*
- **Author(s)**: Felipe S. Abril-Bermúdez, David N. Fisher, Jean-Baptiste Gramain, Francisco J. Pérez-Reche
- **Copyright**: Copyright © 2026 Felipe S. Abril-Bermúdez, David N. Fisher, Jean-Baptiste Gramain, Francisco J. Pérez-Reche (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.15256 (`arXiv:2602.15256v1`); arXiv physics.soc-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers the analytical theory of `arXiv:2602.15256v1` (`main.tex` and Appendices A–C of the companion Supplemental Material `2026_nature_supplementalmaterial_preprint.pdf`, cited as `\cite{SM}` in `main.tex`), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Three-Variable Langevin Model & Deterministic Interaction (`Defs.lean`)**:
   - Elementary symmetric polynomials $e_1(\mathbf{z}), e_2(\mathbf{z}), e_3(\mathbf{z})$ (linked to `MvPolynomial.esymm`) and polynomial interaction $m(\mathbf{z}) = m_1 e_1(\mathbf{z}) + m_2 e_2(\mathbf{z}) + m_3 e_3(\mathbf{z})$ (`main.tex` Eq. (4)), together with non-interacting, direct, and mean-reversed interaction regimes (`SM` Appendix B, p. 4).
   - Matrix SDE formulation with drift $\mathbf{M}(\mathbf{z})$, $3 \times 4$ noise matrix $F(t)$, and diffusion matrix $D(t) = F(t) F(t)^T$ (`SM` Eqs. (B1)–(B3)).

2. **Gaussian O-Information & Correlation-Space Geometry (`GaussianOInformation.lean`)**:
   - General $N$-variable O-information $\Omega = \mathrm{TC} - \mathrm{DTC}$, vanishing for $N \in \{1, 2\}$, and the $N = 3$ expansion (`SM` Eqs. (A1), (A4)).
   - Differential Shannon entropy (in bits, via `InformationTheory.shannonDiffEntropy` and `TauCeti.Probability.multivariateGaussianPDFReal`) of positive-definite multivariate Gaussians $\mathcal{N}(M, S)$ on `EuclideanSpace ℝ (Fin n)` (`SM` Eq. (A3), using the exact $\frac{n}{2}\log_2(2\pi e) + \frac{1}{2}\log_2(\det S)$ formula, whose additive constant cancels identically in the 3-variable O-information), 1D and 2D marginal Gaussian laws (`ProbabilityTheory.measurePreserving_eval_multivariateGaussian` and `measurePreserving_restrict₂_multivariateGaussian`), and derivation of the covariance and correlation O-information formulas (`main.tex` Eq. (6), `SM` Eqs. (A4)–(A6)).
   - Sylvester positive-definiteness criterion (`Elasticity.posDef_iff_isSylvesterPosDef3`) characterizing $g^*(\rho_{12}, \rho_{13}, \rho_{23}) > 0$ (`SM` Eq. (A8)), exact algebraic relation $g^* - (1 - \rho_{12}^2)(1 - \rho_{13}^2)(1 - \rho_{23}^2) = g$, and equivalence $\mathrm{sgn}(\Omega) = \mathrm{sgn}(g)$ on $g^* > 0$ (`main.tex` Eq. (7), `SM` Eq. (A7)).
   - Full $S_3 \times V_4$ symmetry invariance of $g^*$, $g$, and $\Omega$ (`SM` Appendix A, p. 2), Harary structural balance sign-motif theorems (`main.tex` p. 3), and concrete realizability witnesses across all sign-motif classes.

3. **Non-Interacting Fokker–Planck Equation (`FokkerPlanck.lean`)**:
   - Symmetry and positive semidefiniteness of $D(t)$ and $C(t)$, strict positive definiteness of $C(t)$ when $\theta_k > 0$ ($\forall k$) or when $\theta_1 = 0, \theta_2, \theta_3 > 0$ with $\int_{t_0}^t f_1(\tau)^2\,d\tau > 0$, Cauchy–Schwarz bounds $\rho_{kl}(t) \in [-1, 1]$, and normalized integral representation (`SM` Eqs. (B9)–(B11)).
   - Time derivative of the cumulant-generating function $K(p, t)$, agreement with the characteristic function of `ProbabilityTheory.multivariateGaussian (M t) (C t)`, and direct verification that `TauCeti.Probability.multivariateGaussianPDFReal (M t) (C t)` solves the 3D Fokker–Planck PDE (`SM` Eqs. (B4)–(B7)).

4. **Static Coupling No-Go Theorem & Dynamic Transition (`StaticNoGo.lean`)**:
   - **Theorem C.1** (`main.tex` pp. 3–4, `SM` Theorem C.1): for $m(\mathbf{z}) = 0$, constant coupling $f_k(t) = \varphi_k$, and $\theta_k > 0$ ($\forall k$), the O-information is constant and satisfies $\Omega \ge 0$ (ruling out synergy $\Omega < 0$), with $\Omega = 0 \iff \varphi_1 = 0 \lor \varphi_2 = 0 \lor \varphi_3 = 0$ and $\Omega > 0 \iff \varphi_1 \ne 0 \land \varphi_2 \ne 0 \land \varphi_3 \ne 0$ (`SM` Eqs. (C1)–(C5)).
   - Single-zero local noise boundary case ($\theta_1 = 0, \theta_2, \theta_3 > 0$, yielding $\rho_{23} = \rho_{12}\rho_{13}$ and $\Omega = -\frac{1}{2}\log_2(1 - \rho_{23}^2) \ge 0$, `SM` Eqs. (C6)–(C7)), verification of the `main.tex` Fig. 2(c) benchmark ($0.206 < \Omega < 0.208$), and degeneracy ($\det C = 0$, $g^* \le 0$) when two or more $\theta_k$ vanish (`main.tex` p. 4, `SM` Appendix C, p. 5).
   - Analytical proof of the dynamic redundancy-to-synergy transition (`main.tex` pp. 4–5 & Fig. 3): for the exponential-power coupling $f_k(t) = \varphi_k t^{\alpha_k} e^{-\beta_k t}$ with $\boldsymbol{\theta} = (0, 0.1, 0.1)$, $\boldsymbol{\varphi} = (0.1, 0.1, 0.1)$, $\boldsymbol{\alpha} = (0, 0, 1)$, and $\boldsymbol{\beta} = (0, 1, 0.1)$, the system is strictly positive definite for all $t > 0$, redundant at $t = 1$ ($\Omega(1) > 0$), synergistic at $t = 10$ ($\Omega(10) < 0$), and crosses $\Omega(t^*) = 0$ at some $t^* \in (1, 10)$.

**Excluded empirical material**: Numerical Euler–Maruyama Monte Carlo simulations (`main.tex` Figs. 2(c), 3, 4 and `SM` Appendix D) are empirical trajectory experiments and are not formalized.

## Module Map

| Source Section / Equation | Lean Module | Key Declarations (`namespace Papers.arxiv_2602_15256`) |
|:--- |:--- |:--- |
| `main.tex` Eqs. (1)–(7); `SM` Eqs. (A1)–(B11) | `Papers/arxiv_2602_15256/Defs.lean` | `elemSymm3₁`, `elemSymm3₂`, `elemSymm3₃`, `detInteraction`, `driftVec`, `noiseMatrix`, `diffusionMatrix`, `gaussianMean`, `gaussianCov`, `normCovIntegral`, `corrCoeff`, `corrMatrix`, `cumulantGenFn`, `expPowerCoupling`, `shannonEntropyBits`, `oInformation`, `gaussianOInfoCov`, `gaussianOInfoCorr`, `corrPosDefFunctional`, `zeroOInfoFunctional` |
| `main.tex` Eqs. (6)–(7); `SM` App. A Eqs. (A1)–(A8) | `Papers/arxiv_2602_15256/GaussianOInformation.lean` | `oInformation_eq_tc_sub_dtc`, `oInformation_one_eq_zero`, `oInformation_two_eq_zero`, `shannonEntropyBits_multivariateGaussianPDFReal`, `oInformation_multivariateGaussian3_eq_gaussianOInfoCorr`, `corrMatrix_posDef_iff`, `cov_posDef_iff_corrPosDefFunctional`, `gaussianOInfoCorr_pos_iff`, `gaussianOInfoCorr_perm_signFlip`, `zeroOInfoFunctional_neg_of_prod_neg`, `prod_pos_of_gaussianOInfoCorr_pos` |
| `main.tex` Eq. (5); `SM` App. B Eqs. (B1)–(B11) | `Papers/arxiv_2602_15256/FokkerPlanck.lean` | `diffusionMatrix_apply`, `diffusionMatrix_posSemidef`, `gaussianCov_posSemidef`, `gaussianCov_posDef_of_theta_pos`, `gaussianCov_posDef_of_one_theta_zero`, `corrCoeff_gaussianCov_mem_Icc`, `hasDerivAt_cumulantGenFn`, `charFun_multivariateGaussian_eq_cumulantGenFn`, `multivariateGaussianPDFReal_satisfies_fokkerPlanck` |
| `main.tex` pp. 3–5 & Figs. 2–3; `SM` App. C Thm. C.1 & Eqs. (C1)–(C7) | `Papers/arxiv_2602_15256/StaticNoGo.lean` | `static_gaussianCov_apply`, `static_corrCoeff_eq`, `static_gaussianOInfo_eq`, `static_oInfo_poly_identity`, `theorem_C1_no_go_synergy`, `single_theta_zero_corr_and_oInfo`, `fig2c_static_oInfo_benchmark`, `two_theta_zero_degenerate`, `dynamic_redundancy_to_synergy_transition` |
| All analytical results (`arXiv:2602.15256v1`) | `Papers/arxiv_2602_15256.lean` | Root module importing all four submodules |
