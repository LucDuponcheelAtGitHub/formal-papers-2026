# A Statistical Theory for Blind Denoising: Minimax Estimation of the Noise Level from a Single Sample (`arXiv:2609.33008v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Zhuoer Shen, *"A statistical theory for blind denoising: minimax estimation of the noise level from a single sample"* (`arXiv:2609.33008v1`, submitted 2026-09-26).

All formalized definitions, intermediate lemmas, propositions, and main minimax theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms and zero `sorry`s.

## Source & Attribution

- **Title**: *A statistical theory for blind denoising: minimax estimation of the noise level from a single sample*
- **Author(s)**: Zhuoer Shen
- **Copyright**: Copyright © 2026 Zhuoer Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.33008 (`arXiv:2609.33008v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Reusable Library Modules

- **Scope**: Every numbered definition, lemma, proposition, and theorem from Sections 2–4 and Appendices A–C of `arXiv:2609.33008v1` is formalized inside `namespace Papers.arxiv_2609_33008`, including a self-contained proof of uniform posterior-energy concentration (`lem:ld-posterior-energy`) using covering partitions, Gaussian concentration, and monotonicity of the posterior quadratic error $D_\lambda(y)$, as well as arbitrary constrained-MLE selector bounds (`IsConstrainedMLE`).
- **Reusable Library Modules**: Paper-independent generalizations of the Hellinger midpoint KL identity (`PaperLib.InformationTheory.Renyi.HellingerMidpoint`), Gaussian convolution preservation of strong log-concavity (`PaperLib.MeasureTheory.Integral.StrongLogConcave.Convolution`), and Talagrand's quadratic transport-entropy and Rényi-1/2 inequalities (`PaperLib.MeasureTheory.Integral.StrongLogConcave.Talagrand`) live in `PaperLib/`.

## Module Map

| Module | Contents & Source Mapping |
| :--- | :--- |
| [`Papers/arxiv_2609_33008.lean`](Papers/arxiv_2609_33008/) | Public umbrella exporting all six paper modules |
| [`Defs.lean`](Papers/arxiv_2609_33008/Defs.lean) | Statistical model, likelihood functionals, constrained MLE, minimax risks, structural classes $\mathcal{P}_{\mathrm{LD}}(k, R)$ and $\mathcal{P}_{\mathrm{SLC}}(\alpha)$, norm statistics (Sections 2–3) |
| [`Likelihood.lean`](Papers/arxiv_2609_33008/Likelihood.lean) | Observation density, Bayes posterior, Tweedie–Miyasawa identity, score/monotonicity identities (`lem:score-monotonicity`), MLE measurability, two-point bounds (`lem:two-point`), radial variance (`lem:radial-variance`), strong log-concavity moments (`lem:slc-moments`) (Sections 2 & 4, Appendix A) |
| [`LowDimLower.lean`](Papers/arxiv_2609_33008/LowDimLower.lean) | Universal parametric $1/d$ lower bound (`prop:ld-universal-lb`), empirical-cloud $\chi^2$ expectation (`lem:ld-single-layer-chi2`), indistinguishable Gaussian-mixture approximation (`lem:ld-indistinguishable-pair`), and low-dimensional minimax lower bound (Section 3.1, Appendix B.1–B.2) |
| [`LowDimUpper.lean`](Papers/arxiv_2609_33008/LowDimUpper.lean) | Uniform posterior-energy concentration (`lem:ld-posterior-energy`), arbitrary constrained-MLE localization & MSE upper bound (`prop:ld-mle-upper`), and norm-estimator variance counterexamples (`app:norm-estimators`) (Section 3.1, Appendix B.3–B.4) |
| [`StrongLogConcaveMLE.lean`](Papers/arxiv_2609_33008/StrongLogConcaveMLE.lean) | Gaussian convolution strong log-concavity, Loewner covariance inequality, Rényi-1/2 separation via Talagrand & Gelbrich–Bures (`app:slc-renyi`, Eq. C.1), uniform likelihood-ratio control (`app:slc-lr`, Eqs. C.2–C.7), and arbitrary constrained-MLE localization (`app:slc-mle`, Eqs. C.8–C.10) (Section 3.2, Appendix C.3–C.5) |
| [`Main.lean`](Papers/arxiv_2609_33008/Main.lean) | Strongly log-concave Gaussian lower bound (`app:slc-lower`), $P$-centered norm-estimator bound (`app:slc-norm`), headline Theorems 1–2 (`thm_ld_main`, `lowDimMinimaxRisk_tildeTheta`, `thm_slc`), and non-vacuity witnesses (`exists_lowDim_joint_witness`, `exists_slc_joint_witness`) (Section 3, Appendix C.1–C.2) |

## Key Formalized Results

- `Papers.arxiv_2609_33008.thm_ld_main` & `Papers.arxiv_2609_33008.lowDimMinimaxRisk_tildeTheta`: Low intrinsic dimensionality minimax lower bound $c \min\{\Delta_\Lambda^2, \lambda_{\min}^2(d^{-1} + k^2 d^{-2})\} \le \mathcal{R}^\star_{\mathrm{LD}}(d,k,R;\Lambda)$ for $1 \le k \le C_{kd} d$ and $C_R k \le R^2$, together with the upper bound for every constrained MLE $\widehat{\lambda}_{\mathrm{MLE},P} \in \arg\min_{\lambda \in \Lambda} \ell(\lambda \mid Y)$ (`IsConstrainedMLE`) and the two-sided $\widetilde{\Theta}_\Lambda(\min\{\Delta_\Lambda^2, d^{-1} + k^2 d^{-2}\})$ minimax characterization.
- `Papers.arxiv_2609_33008.thm_slc`: Strong log-concavity minimax characterization $\mathcal{R}^\star_{\mathrm{SLC}}(d,\alpha;\Lambda) \asymp_\Lambda \min\{\Delta_\Lambda^2, (1 + \alpha^{-1})^2 / d\}$ via the Gaussian submodel lower bound and admissibility + risk bound of the $P$-centered norm estimator, plus the $\log(2d)$-factor upper bound for every constrained MLE (`IsConstrainedMLE`).
