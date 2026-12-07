# WGFINNs: Weak Formulation-Based GENERIC Formalism Informed Neural Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, propositions,
lemmas, and theorems of `arXiv:2604.02601v2`.

## Formalization Notes

The notes below record two minor typographical discrepancies between displayed equations in Section 4
(`Analysis.tex`) and their derivations in Appendix A (`Appendix.tex`) of `arXiv:2604.02601v2`
(*WGFINNs: Weak formulation-based GENERIC formalism informed neural networks*). In both cases, the
appendix derivations calculate the intended mathematical expressions, and both the counterexamples
to the literal main-text formulas and the amended theorems matching Appendix A are formalized in
Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 4.1 (`thm:strong-form`, `Analysis.tex:33`, Equation (4.2))

- **Compiled Source Location (`arXiv:2604.02601v2`)**: Section 4.1, Theorem 4.1
  (`thm:strong-form`, `Analysis.tex:28-35`, Equation (4.2)),
  compared with Appendix A.1 (`Appendix.tex:89-96`).
- **Discrepancy Description**:
  In `Analysis.tex:33`, the almost-sure limit of $\Delta t \left[\theta_{\mathrm{strong}}^*(\Delta t) - \lambda\right]$
  as $\Delta t \to 0, K \to \infty$ with $\Delta t K = T$ is printed as
  $$-\frac{\sigma^2}{x_0^2 \frac{e^{\lambda T} - 1}{2 \lambda T} + \sigma^2},$$
  with exponent $\lambda T$ in the numerator $e^{\lambda T} - 1$. In the proof in Appendix A.1
  (`Appendix.tex:89-96`), the squared signal norm is computed via the geometric series
  $$\|\bm{P}_K(\lambda h)\|_2^2 = \sum_{j=0}^{K-1} \left(x_0 e^{j \lambda h}\right)^2 = x_0^2 \frac{e^{2 \lambda h K} - 1}{e^{2 \lambda h} - 1},$$
  whose average $\frac{1}{K} \|\bm{P}_K(\lambda h)\|_2^2$ with $h K = T$ converges as $h \to 0$ to
  $$\frac{1}{T} \int_0^T x_0^2 e^{2 \lambda s} \, \mathrm{d}s = x_0^2 \frac{e^{2 \lambda T} - 1}{2 \lambda T}.$$
  Consequently, the denominator derived in `Appendix.tex:92, 96` has $e^{2 \lambda T} - 1$ rather
  than $e^{\lambda T} - 1$. For any non-degenerate parameters $x_0 \neq 0$, $\lambda \neq 0$,
  $T > 0$, and $\sigma > 0$, we have $e^{2 \lambda T} - 1 \neq e^{\lambda T} - 1$.
- **Lean Counterexample and Amended Theorem (`Papers/arxiv_2604_02601/StrongFormBasic.lean`, `Papers/arxiv_2604_02601/StrongFormAnalysis.lean`)**:
  - `Papers.arxiv_2604_02601.strongLimitTrue_ne_strongLimitPrinted`: proves that for all
    $x_0 \neq 0$, $\lambda \neq 0$, $T > 0$, and $\sigma > 0$, the true limit
    `strongLimitTrue x₀ lam T σ` strictly differs from the printed expression
    `strongLimitPrinted x₀ lam T σ`.
  - `Papers.arxiv_2604_02601.strongLimitTrue_ne_strongLimitPrinted_counterexample`: concrete
    instantiation at $x_0 = 1, \lambda = 1, T = 1, \sigma = 1$.
  - `Papers.arxiv_2604_02601.thm_strong_form_printed_counterexample`: proves on the concrete
    i.i.d. standard Gaussian space $(\Omega = \mathbb{N} \to \mathbb{R}, \bigotimes \mathcal{N}(0, 1))$
    that all hypotheses of Theorem 4.1 hold while the literal printed limit formula
    `strongLimitPrinted 1 1 1 1` in Equation (4.2) fails to hold almost surely.
  - `Papers.arxiv_2604_02601.thm_strong_form_as_limit` and
    `Papers.arxiv_2604_02601.thm_strong_form_cont_as_limit`: prove the almost-sure convergence to
    $-\frac{\sigma^2}{x_0^2 \frac{e^{2 \lambda T} - 1}{2 \lambda T} + \sigma^2}$ matching
    `Appendix.tex:96`.

---

### 2. Theorem 4.2 (`thm:weak-form`, `Analysis.tex:142-143`, Equation (4.4))

- **Compiled Source Location (`arXiv:2604.02601v2`)**: Section 4.2, Theorem 4.2
  (`thm:weak-form`, `Analysis.tex:128-147`, Equation (4.4)), compared
  with Appendix A.2 (`Appendix.tex:197-204`) and Appendix A.3 (`Appendix.tex:224`).
- **Discrepancy Description**:
  In `Appendix.tex:200-203` (and `Appendix.tex:224`), the proof of Theorem 4.2 derives the relative
  error formula in terms of the standardized noise vector
  $\bm{E} = (\sigma^{-1} \varepsilon_{n_0 + \bar{n} i})_{i=-m}^m$ as
  $$\frac{\theta_{\mathrm{weak}}^* - \lambda}{\lambda} = \frac{-\langle \bm{E}, \Psi_{1, \lambda^{-1}} \rangle}{\frac{x_0}{\sigma}\left(1 + 2 \lambda^{-1} \sum_{k=1}^m \psi_k e_\lambda'(k h)\right) + \langle \bm{E}, \Psi_{1, 0} \rangle}.$$
  Multiplying the numerator and denominator by $\sigma$ gives
  $$\frac{\theta_{\mathrm{weak}}^* - \lambda}{\lambda} = \sigma \cdot \frac{-\langle \bm{E}, \Psi_{1, \lambda^{-1}} \rangle}{x_0 \left(1 + 2 \lambda^{-1} \sum_{k=1}^m \psi_k e_\lambda'(k h)\right) + \sigma \langle \bm{E}, \Psi_{1, 0} \rangle}.$$
  In `Analysis.tex:142-143` (Equation (4.4)), the factor of $\sigma$ multiplying
  the second denominator term $\langle \bm{E}, \Psi_{1, 0} \rangle$ is omitted, printing
  $x_0 (1 + 2 \lambda^{-1} \sum_{k=1}^m \psi_k e_\lambda'(k \Delta t)) + \langle \bm{E}, \Psi_{1, 0} \rangle$
  in the denominator. (Also, `Analysis.tex:134, 143` writes $\Delta t$ for $h$ in condition (4)
  and $e_\lambda'(k\Delta t)$; following `Appendix.tex:168`, which sets $h = \Delta t$, the Lean
  statements use $h$ uniformly, and `thm_weak_form_error_centered` covers general centers
  $t^*$ with $x(t^*) = x_0 e^{\lambda t^*}$ while `thm_weak_form_error` and
  `thm_weak_form_error_mul_sigma` cover $t^* = 0$.) Whenever $\sigma \neq 1$ and
  $\langle \bm{E}, \Psi_{1, 0} \rangle \neq 0$ (with nonzero numerator), the literal printed
  expression in `Analysis.tex:142-143` differs from the true relative error
  $(\theta_{\mathrm{weak}}^* - \lambda) / \lambda$.
- **Lean Counterexample and Amended Theorem (`Papers/arxiv_2604_02601/WeakFormBasic.lean`)**:
  - `Papers.arxiv_2604_02601.thm_weak_form_printed_counterexample`: verifies on the concrete
    three-point ($m = 1$) test function from Theorem 4.3 with $x_0 = 1, \lambda = 1, h = 1, S = 2$,
    symmetric positive trapezoidal quadrature weights $w_{-1} = 1/2, w_0 = 1, w_1 = 1/2$
    ($\sum_{i=-1}^1 w_i = 2 = S$), noise level $\sigma = 2$, and standardized noise
    $E_{-1} = 1, E_0 = 1, E_1 = 2$ that all standing and local hypotheses (1)–(5) of Theorem 4.2
    hold (and both denominators are nonzero) while the literal printed formula
    `weakFormErrorPrintedRHS` does not equal $(\theta_{\mathrm{weak}}^* - \lambda) / \lambda$.
  - `Papers.arxiv_2604_02601.thm_weak_form_error` and
    `Papers.arxiv_2604_02601.thm_weak_form_error_mul_sigma`: prove both equivalent forms of the
    repaired relative error identity matching `Appendix.tex:200-204, 224`.

---

### 3. Theorem 4.1 Zero-Crossing Non-Degeneracy Hypothesis (`thm_strong_form_zero_crossing_cond`)

- **Formalized Hypothesis (`Papers/arxiv_2604_02601/StrongFormAnalysis.lean`)**:
  In `Papers/arxiv_2604_02601.thm_strong_form_zero_crossing_cond`, establishing almost-sure
  continuity of the piecewise-linear extension `strongErrorCont` on $(0, T]$ (used in the
  Intermediate Value Theorem argument of Appendix A.1, `Appendix.tex:121-123`) requires the
  denominator
  $\|\bm{Y}_N(\lambda T / N)\|_2^2 = \sum_{j=0}^{N-1} (x_0 e^{\lambda j T / N} + \varepsilon_j)^2$
  to be strictly positive for every $N \ge 1$. At $N = 1$ ($t = T$), this equals
  $(x_0 + \varepsilon_0)^2$. Without the mild almost-sure non-degeneracy hypothesis
  `hy0 : ∀ᵐ ω ∂μ, x₀ + ε 0 ω ≠ 0`, `strongErrorCont` can fail to be almost surely continuous on
  $(0, T]$, as witnessed by
  `Papers.arxiv_2604_02601.strongErrorCont_not_ae_continuousOn_of_rademacher` (for i.i.d.
  symmetric Rademacher noise $\varepsilon_k \in \{-1, 1\}$ with $x_0 = \lambda = T = \sigma = 1$,
  all standing i.i.d. zero-mean unit-variance hypotheses hold yet `strongErrorCont` has a jump
  discontinuity at $t = 1$ on an event of probability $1/8$). The hypothesis `hy0` holds
  automatically for any non-degenerate Gaussian noise distribution (as discharged in
  `Papers.arxiv_2604_02601.thm_strong_form_zero_crossing_cond_of_gaussian` and
  `Papers.arxiv_2604_02601.thm_strong_form_nonvacuity`).

## Source & Attribution

- **Title**: *WGFINNs: Weak formulation-based GENERIC formalism informed neural networks*
- **Author(s)**: Jun Sur Richard Park, Auroni Huque Hashim, Siu Wun Cheung, Youngsoo Choi, Yeonjong Shin
- **Copyright**: Copyright © 2026 Jun Sur Richard Park, Auroni Huque Hashim, Siu Wun Cheung, Youngsoo Choi, Yeonjong Shin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.02601 (`arXiv:2604.02601v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical propositions, lemmas, and theorems in `arXiv:2604.02601v2` (Sections 2, 3, 4, and
Appendix A, together with the evaluation metric from Section 5 and affine calibration invariance
from Appendix B.1) are formalized and proved in Lean under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), without custom axioms or external megatheorems. The empirical
neural-network training experiments and numerical trajectory plots in Section 5 (`Examples.tex`)
and Appendix B (`Appendix.tex:285-532`) are computational studies; their mathematical loss
functions, test-error metric (Section 5 relative $\ell_2$ test error), and affine energy/entropy
calibration invariance (`Appendix.tex:337-340`) are formalized in
`Papers/arxiv_2604_02601/Setup.lean` and `Papers/arxiv_2604_02601/GENERIC.lean`.

Two minor typographical discrepancies in displayed equations of `Analysis.tex` relative to their
derivations in `Appendix.tex`, together with the non-degeneracy hypothesis in
`thm_strong_form_zero_crossing_cond`, are documented in `## Formalization Notes` along with
compiling counterexamples and amended statements.

## Section-to-Module Mapping

| Source Section / File | Mathematical Content | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2.1–2.2 (`Setup.tex:3-295`), Section 3 (`Method.tex:48-149`), & Section 5 (`Examples.tex:8-22`) | ODE dynamical systems Eq. (2.1) and Eq. (2.3), noisy measurements Eq. (2.2), noise-free one-step ODE uniqueness, $W$-norm, strong-form loss Eq. (2.5), **Proposition 2.1** (`prop:weak-form-motivation`, Eq. (2.7)), trapezoidal quadrature reduction, discrete weak-form loss Eq. (2.8), piecewise polynomial test functions (Section 2.2.1, including boundary differentiability for $p \ge 2$), State-RBA, and relative $\ell_2$ test error (Section 5) | `Papers/arxiv_2604_02601/Setup.lean` | `IsODESolution`, `noisyObs`, `oneStepPrediction_noiseless_eqOn`, `oneStepPrediction_noiseless_eq`, `weightedNormSq`, `weightedNorm`, `strongFormLoss`, `weak_formulation_identity`, `prop_weak_form_motivation_iff`, `prop_weak_form_motivation_integral`, `prop_weak_form_motivation_compactSupport`, `trapezoidalRuleSum_eq_interior_sum`, `weightedFrobeniusNormSq`, `weakFormLoss`, `polyTestFunc`, `hasDerivAt_polyTestFunc_left`, `hasDerivAt_polyTestFunc_right`, `testFuncOverlap`, `testFuncCount`, `empiricalStateMean`, `empiricalStateVar`, `stateRBAUpdate`, `weakRBAResidual`, `strongRBAResidual`, `relativeL2TestError` |
| Section 2.3 (`Setup.tex:360-432`) & Appendix B.1 (`Appendix.tex:337-340`) | Coordinate gradient, GENERIC formalism Eq. (2.9) with `Matrix.PosSemidef`, Fréchet chain-rule proofs of energy conservation (First Law) and entropy monotonicity (Second Law), full affine calibration invariance, **Theorem 2.2** (`lemma:skewQ`), GFINNs Poisson and friction matrices, and concrete 3D non-vacuity witnesses | `Papers/arxiv_2604_02601/GENERIC.lean` | `coordGrad`, `hasDerivAt_comp_coordGrad`, `GENERICSystem`, `GENERICSystem.vectorField`, `GENERICSystem.firstLaw_hasDerivAt_energy`, `GENERICSystem.firstLaw_energy_const`, `GENERICSystem.secondLaw_deriv_entropy_nonneg`, `GENERICSystem.secondLaw_entropy_monotone`, `GENERICSystem.affineScale`, `GENERICSystem.affineScale_vectorField`, `skewQMatrix`, `thm_skewQ`, `gfinnPoissonMatrix`, `gfinnFrictionMatrix`, `gfinnFrictionMatrix_posSemidef`, `gfinnGENERICSystem`, `dampedOscillatorGENERICSystem`, `dampedHarmonicGENERICSystem`, `gfinnNonvacuityExample` |
| Section 4.1 (`Analysis.tex:1-35`) & Appendix A.1 (`Appendix.tex:6-98`) | 1D linear dynamics, forward Euler strong-form loss Eq. (4.1), closed-form minimizer optimality, exact error decomposition Eq. (A.1), geometric sum limit, Abel summation-by-parts, lag-1 autocovariance SLLN, and printed vs. appendix limit comparison | `Papers/arxiv_2604_02601/StrongFormBasic.lean` | `linearTraj`, `eulerOneStep`, `strongFormLoss1D`, `thetaStrongStar`, `thetaStrongStar_le_strongFormLoss1D`, `eulerTruncationError`, `thetaStrongStar_sub_eq`, `tendsto_inv_mul_sum_linearTraj_sq`, `tendsto_cesaro_linearTraj_mul_of_cesaro_zero`, `strong_law_lag_one_autocovariance`, `ae_stdNoise_strong_laws`, `strongLimitTrue_ne_strongLimitPrinted`, `strongLimitTrue_ne_strongLimitPrinted_counterexample` |
| Section 4.1 (`Analysis.tex:28-80`) & Appendix A.1 (`Appendix.tex:80-125`) | **Theorem 4.1** (`thm:strong-form`): almost-sure scaled limit, almost-sure divergence, continuous piecewise-linear extension $e(t)$ and its continuity on $(0, T]$, conditional probability $1$ of an exact zero-crossing given $E_{\mathrm{po}}$, Gaussian specialization, joint non-vacuity, and printed-limit / non-degeneracy counterexamples | `Papers/arxiv_2604_02601/StrongFormAnalysis.lean` | `thm_strong_form_as_limit`, `thm_strong_form_as_diverges`, `piecewiseLinearSeqInterp`, `continuousOn_piecewiseLinearSeqInterp`, `strongErrorCont`, `continuousOn_strongErrorCont`, `ae_continuousOn_strongErrorCont`, `thm_strong_form_cont_as_limit`, `thm_strong_form_cont_as_diverges`, `thm_strong_form_zero_crossing_cond`, `thm_strong_form_zero_crossing_cond_of_gaussian`, `thm_strong_form_nonvacuity`, `thm_strong_form_printed_counterexample`, `strongErrorCont_not_ae_continuousOn_of_rademacher` |
| Section 4.2 (`Analysis.tex:89-167`) & Appendices A.2–A.3 (`Appendix.tex:127-230`) | 1D weak-form loss Eq. (4.3), truncation functions $e_\lambda$ and $e_\lambda'$, **Lemma A.1** (`lemma:Taylor`), **Theorem 4.2** (`thm:weak-form`, Eq. (4.4)), noiseless recovery, printed-denominator counterexample, and explicit $m = 1$ test function construction with smooth realization | `Papers/arxiv_2604_02601/WeakFormBasic.lean` | `weakFormLoss1D`, `thetaWeakStar`, `thetaWeakStar_unique_minimizer`, `eLambda`, `eLambdaDeriv`, `lemma_Taylor_central`, `lemma_Taylor_second_diff`, `thm_weak_form_error`, `thm_weak_form_error_centered`, `thm_weak_form_error_mul_sigma`, `thetaWeakStar_eq_lam_of_noiseless`, `thm_weak_form_printed_counterexample`, `phiL1`, `phiDerivL1`, `phiL1_satisfies_thm_weak_form`, `exists_smooth_phiL1` |
| Section 4.2 (`Analysis.tex:158-203`) & Appendix A.3 (`Appendix.tex:220-272`) | **Theorem 4.3** (`prop:weak-form-L1`): variance profile $V(z)$ bounds $1/2 < V(z) < 1$ and probabilistic variance identities, large-support almost-sure consistency and small-support divergence in probability (and almost surely) under Gaussian noise directly for `thetaWeakStar 1`, and joint non-vacuity | `Papers/arxiv_2604_02601/WeakFormAnalysis.lean` | `thetaWeakStarL1`, `thetaWeakStar_one_eq_thetaWeakStarL1`, `weakVarianceProfile`, `weakVarianceProfile_gt_half`, `weakVarianceProfile_lt_one`, `variance_symmInner_psiComb_one_zero`, `variance_symmInner_psiComb_one_inv`, `prop_weak_form_L1_tendsto_atTop`, `prop_weak_form_L1_diverge_ae_atZero`, `prop_weak_form_L1_diverge_in_prob_atZero`, `prop_weak_form_L1_nonvacuity` |
