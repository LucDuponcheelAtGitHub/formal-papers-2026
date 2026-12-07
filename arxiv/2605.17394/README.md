# Formalization of *Stochastic Zeroth-Order Optimization Under Heavy-Tailed Noise*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries, and analytical remarks from `arXiv:2605.17394v1` (`main.tex`), built on Mathlib, TauCeti, and two reusable mathematical foundations in `PaperLib`.

## Source & Attribution

- **Title**: *Stochastic Zeroth-Order Optimization Under Heavy-Tailed Noise*
- **Author(s)**: Taha El Bakkali, El Mahdi Chayti, Qiuyi Zhang, Imane Rahali, Omar Saadi
- **Copyright**: Copyright © 2026 Taha El Bakkali, El Mahdi Chayti, Qiuyi Zhang, Imane Rahali, Omar Saadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.17394 (`arXiv:2605.17394`, version `v1`, submitted 2026-05-17); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, lemma, proposition, corollary, and counterexample in `Papers/arxiv-2605.17394/` and its supporting `PaperLib` modules is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Mathematical scope (`arXiv:2605.17394v1`)**: All compiled mathematical statements in `main.tex` are formalized faithfully in Lean 4, subject to the two mathematical refinements and counterexamples documented in [Formalization Notes](#formalization-notes) (`p`-dependent clipping-bias/warm-start constants $C_{\mathrm{bias}}(p), C_B(p), C_G(p)$ scaling as $(p-1)^{-1}$, and the $\eta \ge \log 2$ / shifted-quantile condition in the Hilbert-space vector Freedman inequality).
- **Empirical / plot sections**: Numerical benchmark tables and plots (`sec:mezo-experiments` / Table `tab:roberta` on RoBERTa-large fine-tuning over SNLI/MNLI/TREC, `app:mezo-details`, and plotted empirical diagnostics in `subsec:controlled-exp-main` and `sec:experiments`) lie outside formal theorem scope. The exact algebraic and probabilistic identities motivating the controlled sparse-noise quadratic comparison (`inner_vectorClip_div_norm`, `twoPointSample_sparseQuad`, `popObj_sparseQuad`) are formalized in [`BaseConvergence.lean`](Papers/arxiv_2605_17394/BaseConvergence.lean).

## Reusable Foundations (`PaperLib`)

- `PaperLib.Optimization.FirstOrder.ZerothOrder.SphericalSmoothing` — `Optimization.IsGradSmooth`, `Optimization.sphericalSmooth`, `Optimization.twoPointDiff`, Leibniz differentiation under the ball average, smoothing bias, Flaxman–Kalai–McMahan spherical gradient identity, and isotropic directional $L^p$ moment/tail bounds.
- `PaperLib.Probability.Martingale.HilbertFreedman` — `StandardBorelSpace`-free conditional expectation under independence (`ProbabilityTheory.condExp_comp_prod_ae_eq_integral_map`), non-uniform-variance vector Bernstein inequality, Pinelis's dimension-free Hilbert-space vector Freedman supermartingale and tail/quantile bounds, and an $\eta \to 0^+$ sharpness counterexample.

## Module Inventory

Root entry point: [`../arxiv-2605.17394.lean`](Papers/arxiv_2605_17394/).

| Module | Source items (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2605_17394/Defs.lean) | `sec:setup`, `ass:Well-defined`, `ass:sample-smooth`, `ass:hp-shared-prob`, `alg:rsc-zo-unified`, `prop:descent-main`, `prop:hp-shared-onestep`, `lem:hp-shared-grad-subopt`, `Berst-thm`, `lem:hp-shared-vector-bernstein`, `lem:hp-shared-smoothing-bias` | `popObj`, `fStar`, `initGap`, `smoothedGap`, `IsSampleSmooth`, `HasWeakLpGradNoise`, `scalarClip`, `vectorClip`, `dirScale`, `estScale`, `twoPointSample`, `rscZoEstimator`, `baseRscZoIter`, `momentumRscZoIter`, `sphericalSmooth_oneStep_descent`, `hilbert_vector_bernstein_lt`, `euclidean_vector_bernstein_proxy` |
| [`WeakL2Counterexample.lean`](Papers/arxiv_2605_17394/WeakL2Counterexample.lean) | `prop:p2-infinite-variance` | `weakL2Density`, `weakL2Measure`, `prop_p2_infinite_variance`, `weakL2Counterexample_witness` |
| [`DirectionalClip.lean`](Papers/arxiv_2605_17394/DirectionalClip.lean) | `lem:hp-shared-clipped-bias-abstract`, `lem:hp-shared-clipped-second-moment`, `lem:hp-shared-directional-tail`, `lem:hp-shared-directional-signal-tail`, `lem:hp-shared-directional-total-tail`, `lem:hp-shared-clipping-bias` | `clipping_bias_abstract`, `clipped_second_moment_le`, `directional_noise_tail_le`, `directional_signal_tail_le`, `directional_total_tail_le`, `integral_twoPointSample_smul_eq_gradient`, `clipping_bias_le`, `rscZoEstimator_bias_le` |
| [`MomentumPathHelpers.lean`](Papers/arxiv_2605_17394/MomentumPathHelpers.lean) | Deterministic trajectory, Lyapunov, localization, and complexity helpers (`app:momentum`, `cor:momentum-complexity`, `rem:momentum-complexity`) | `zhat`, `momDrift`, `momLyapunov`, `drift_recurrence_eq`, `drift_recurrence_sq_le`, `momentum_descent_step_le`, `lyapunov_step_le`, `momentum_init_pointwise`, `momentum_localized_pointwise`, `momentum_params_sufficient_of_c0_c1`, `logInvThreshold`, `ceil_batch_rpow_bounds`, `qMom_upper_bound` |
| [`BaseDeviation.lean`](Papers/arxiv_2605_17394/BaseDeviation.lean) | `lem:hp-shared-empirical-fluctuation`, `cor:hp-shared-localized`, `thm:tuned-dev`, `cor:hp-shared-localized-tuned` | `baseCp`, `baseEta0`, `baseEta`, `empirical_fluctuation_le`, `localized_deviation_le`, `localized_deviation_tuned_le` |
| [`MomentumFiltrations.lean`](Papers/arxiv_2605_17394/MomentumFiltrations.lean) | `app:momentum` Setup, `lem:momentum-stopped-fluctuation` | `MomVec`, `MomSample`, `momLaw`, `momFiltration`, `momLexFiltration`, `indep_comap_momLexFiltration`, `indep_comap_momFiltration`, `momentumRscZoIter_measurable_pred`, `momCanonicalMeasure` |
| [`MomentumConditional.lean`](Papers/arxiv_2605_17394/MomentumConditional.lean) | `app:momentum` Setup, `lem:momentum-onestep-estimator`, `lem:momentum-stopped-fluctuation` | `momZbar`, `momCondMean`, `momNoiseErr`, `momBiasErr`, `momLocPred`, `momStoppedFluct`, `condExp_rscZoEstimator_ae_eq_momCondMean`, `condExp_momentumRscZoGrad_ae_eq` |
| [`MomentumOneStep.lean`](Papers/arxiv_2605_17394/MomentumOneStep.lean) | `lem:momentum-onestep-estimator` (with clipping-bias counterexample) | `integral_norm_clipSample_sub_momZbar_sq_le`, `condExp_norm_sub_momZbar_sq_ae_eq`, `momentum_onestep_estimator_bounds`, `not_exists_uniform_abs_const_clipping_bias` |
| [`MomentumFluctuation.lean`](Papers/arxiv_2605_17394/MomentumFluctuation.lean) | `lem:momentum-freedman` (with small-quantile counterexample), `lem:momentum-stopped-fluctuation`, `lem:momentum-onestep-bias` | `momentum_freedman_ge`, `momentum_freedman_shifted`, `momentum_freedman_all_eta_pos_false`, `momU`, `momB`, `momentum_stopped_fluctuation_step_le`, `momentum_stopped_fluctuation_all_ge`, `momentum_onestep_bias_le` |
| [`BaseConvergence.lean`](Papers/arxiv_2605_17394/BaseConvergence.lean) | `subsec:controlled-exp-main`, `thm:main`, `thm:hp-shared-clipped`, `rem:trivial`, `rem:hp-shared-trivial`, `rem:complexity`, `rem:hp-shared-complexity` | `vectorClip_eq_smul`, `inner_vectorClip_div_norm`, `twoPointSample_sparseQuad`, `popObj_sparseQuad`, `baseFiltration`, `baseLocPred`, `base_pathwise_convergence`, `base_rsc_zo_convergence`, `baseCanonicalMeasure`, `base_rsc_zo_canonical_convergence`, `base_trivial_regime`, `base_query_complexity_bound`, `base_query_complexity_p_two` |
| [`MomentumConvergence.lean`](Papers/arxiv_2605_17394/MomentumConvergence.lean) | `lem:momentum-drift-recurrence`, `lem:momentum-descent`, `thm:momentum-lyapunov-step`, `lem:momentum-warm-start`, `lem:momentum-initialization`, `thm:momentum-localized-convergence`, `cor:momentum-complexity`, `thm:momentum-main`, `rem:momentum-complexity` | `momentum_drift_recurrence_eq`, `momentum_drift_recurrence_sq_le`, `momentum_descent_le`, `momentum_lyapunov_step_le`, `momCG`, `momG`, `momentum_warm_start_ge`, `momentum_initialization_ge`, `momentum_localized_convergence_ge`, `momentum_complexity_convergence`, `momentum_canonical_convergence`, `momentum_unit_batch_of_le`, `momentum_unit_batch_of_beta` |

## Formalization Notes

This document records two mathematical discrepancies identified during the Lean 4 formalization of Taha El Bakkali, El Mahdi Chayti, Qiuyi Zhang, Imane Rahali, and Omar Saadi, *Stochastic Zeroth-Order Optimization Under Heavy-Tailed Noise* (`arXiv:2605.17394v1`, `main.tex`), along with the formalized counterexamples and the sharp repairs used in the proofs.

---

### 1. $p$-Dependence of One-Step Clipping Bias, Drift Bias, and Warm-Start Constants

- **Location in `arXiv:2605.17394v1`**:
  - `lem:momentum-onestep-estimator` (`main.tex:3229–3252`): claims there exist absolute constants $C_{\mathrm{bias}}, C_{\mathrm{var}} > 0$ independent of $p \in (1, 2]$ such that $\|\bar g - \nabla f_\mu(x)\|_2 \le C_{\mathrm{bias}} d S_\mu^p \tau^{1-p}$.
  - `app:momentum` Setup (`main.tex:3142–3143`), `lem:momentum-onestep-bias` (`main.tex:3448–3475`), and `lem:momentum-warm-start` (`main.tex:3713–3733`): inherit $C_B, C_G > 0$ as absolute constants depending only on $C_{\mathrm{bias}}, C_{\mathrm{var}}$ rather than on $p \in (1, 2]$. (Notice that in the main-text summary `rem:momentum-complexity` at `main.tex:775` and `cor:momentum-complexity` at `main.tex:4002`, the paper explicitly permits constants depending on $p$, and for Base RSC-ZO `thm:tuned-dev`/`thm:main` already carry a $p$-dependent factor $C_p$.)
- **Discrepancy**: Integrating the weak-$L_p$ directional tail bound $\Pr(|Y_\ell| > r \mid \mathcal{H}) \le (4 S_\mu / r)^p$ over $r \ge \tau$ yields
  $$\int_\tau^\infty \left(\frac{4 S_\mu}{r}\right)^p dr = \frac{(4 S_\mu)^p \tau^{1-p}}{p - 1},$$
  which blows up as $(p - 1)^{-1}$ when $p \to 1^+$. Consequently, no $p$-independent constant $C_{\mathrm{bias}} > 0$ satisfies the inequality uniformly over $p \in (1, 2]$.
- **Formalized counterexample**: `Papers.arxiv_2605_17394.not_exists_uniform_abs_const_clipping_bias` in [`MomentumOneStep.lean`](Papers/arxiv_2605_17394/MomentumOneStep.lean) disproves $\exists\, C_{\mathrm{bias}} > 0$ holding uniformly across $p \in (1, 2]$ for $d = 1, L = 1, \sigma = 1, \mu = 1/2, x_0 = x = 0$, and $F(w, \xi) = \frac{1}{2}\|w\|^2 - \xi w_1$, using an explicit finite-support asymmetric weak-$L_p$ probability distribution with $p = 1 + 1/K$ as $K \to \infty$.
- **Sharp formalized repair**: Replacing $C_{\mathrm{bias}}, C_B, C_G$ by explicit $p$-dependent constants for $p \in (1, 2]$ (while keeping $C_{\mathrm{var}} = 64$ and $C_U = 112$ absolute):
  - $C_{\mathrm{bias}}(p) = 2^{2p+1} / (p - 1)$ in `clipping_bias_le` ([`DirectionalClip.lean`](Papers/arxiv_2605_17394/DirectionalClip.lean)) and `momentum_onestep_estimator_bounds` ([`MomentumOneStep.lean`](Papers/arxiv_2605_17394/MomentumOneStep.lean)).
  - $C_B(p) = 2^{4-p} / (p - 1)$ in `momB` and `momentum_onestep_bias_le` ([`MomentumFluctuation.lean`](Papers/arxiv_2605_17394/MomentumFluctuation.lean)).
  - $C_G(p) = 130 + 2^{4-p} / (p - 1)$ in `momCG`, `momG`, and `momentum_warm_start_ge` ([`MomentumConvergence.lean`](Papers/arxiv_2605_17394/MomentumConvergence.lean)), propagating into `momentum_localized_convergence_ge`, `momentum_complexity_convergence`, `momentum_canonical_convergence`, `momentum_unit_batch_of_le`, and `momentum_unit_batch_of_beta`.

---

### 2. Quantile Condition ($\eta \ge \log 2$ or Shifted Quantile) in Vector Freedman

- **Location in `arXiv:2605.17394v1`**:
  - `lem:momentum-freedman` (`main.tex:3315–3335`): states that for any bounded Hilbert-space martingale-difference sequence $(X_i)_{i=1}^n$ with $\|X_i\|_2 \le R$ a.s. and predictable quadratic variation $\sum_{i=1}^n \mathbb{E}[\|X_i\|_2^2 \mid \mathcal{H}_{i-1}] \le V$ a.s., there exists an absolute constant $C_F > 0$ such that for *every* $\eta > 0$,
    $$\Pr\left(\left\|\sum_{i=1}^n X_i\right\|_2 \le C_F(\sqrt{V\eta} + R\eta)\right) \ge 1 - e^{-\eta}.$$
- **Discrepancy**: As $\eta \to 0^+$, the bound $C_F(\sqrt{V\eta} + R\eta) \to 0$, whereas the target probability $1 - e^{-\eta} \sim \eta$ remains strictly positive. For a symmetric Rademacher step $n = 1$ with $X_1 \in \{\pm e\}$ ($R = V = 1$), $\|X_1\|_2 = 1 > C_F(\sqrt{\eta} + \eta)$ for all sufficiently small $\eta > 0$, so the event has probability $0 < 1 - e^{-\eta}$.
- **Formalized counterexample**: `Papers.arxiv_2605_17394.momentum_freedman_all_eta_pos_false` in [`MomentumFluctuation.lean`](Papers/arxiv_2605_17394/MomentumFluctuation.lean) (instantiating `MeasureTheory.not_exists_const_hilbert_freedman_all_eta_pos` from `PaperLib/Probability/Martingale/HilbertFreedman.lean`) proves that in every nontrivial real Hilbert space, no absolute constant $C_F > 0$ satisfies the stated inequality for all $\eta > 0$.
- **Sharp formalized repair**: Pinelis's $\cosh$ supermartingale inequality yields the shifted-quantile bound valid for every $\eta > 0$,
  $$\Pr\left(\left\|\sum_{i=1}^n X_i\right\|_2 > \sqrt{2V(\eta + \log 2)} + \frac{2}{3}R(\eta + \log 2)\right) \le e^{-\eta}$$
  (`momentum_freedman_shifted` in [`MomentumFluctuation.lean`](Papers/arxiv_2605_17394/MomentumFluctuation.lean)), which implies the stated form with explicit constant $C_F = 2$ whenever $\eta \ge \log 2$ (`momentum_freedman_ge`). Because the running fluctuation proof in `lem:momentum-stopped-fluctuation` (`main.tex:3343`) evaluates $\eta = \lambda = \log(2T/\delta) \ge \log 8 > \log 2$ (for $T \ge 4$ and $\delta \in (0, 1]$), and warm start (`lem:momentum-warm-start`, `main.tex:3713`) uses $\lambda_0 = \log(2/\delta) \ge \log 2 > 0.64$ (so $1/\sqrt{\lambda_0} < 5/4$), all downstream momentum convergence and complexity theorems hold intact under the repaired constants from Section 1.
