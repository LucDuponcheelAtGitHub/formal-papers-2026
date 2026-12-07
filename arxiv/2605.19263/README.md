# From Simple to Complex: Curriculum-Guided Physics-Informed Neural Networks via Gaussian Mixture Models (`arXiv:2605.19263v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization notes comparing the compiled LaTeX source (`main.tex`, `arXiv:2605.19263v1`) with the Lean 4 formalization in `Papers/arxiv_2605_19263/`.

### 1. Constant-Objective Edge Case in Theorem A.13

- **Source location**: `main.tex`, lines 1873–1994, Appendix A.2.3 (Theorem A.13, unrolled and geometric-series neighborhood bounds); also summarized in Section 2.6, Remark 2.7.
- **Note**: Theorem A.13 assumes Assumption A.1 ($L$-smoothness), Assumption A.11 (uniform Polyak–Łojasiewicz inequality with $\mu > 0$ and reference level $\mathcal{L}^\star$), Assumption A.12 ($0 \le \xi_k \le \bar{\xi}$), and step size $\eta \in (0, 1/L]$. The proof sets $q := 1 - \eta \mu$ and asserts that $q \in [0, 1)$ (implicitly using $\mu \le L$), then unrolls
  $$E_k \le (1 - \eta \mu)^k E_0 + \sum_{t=0}^{k-1} (1 - \eta \mu)^{k-1-t} \xi_t$$
  and bounds the sum by $\frac{\bar{\xi}}{\eta \mu} (1 - (1 - \eta \mu)^k)$.
  However, Assumptions A.1 and A.11 alone do not rule out the completely constant family $\mathcal{L}_{\mathrm{total}}(\theta; k) \equiv \mathcal{L}^\star$, which satisfies Assumption A.11 vacuously for **every** $\mu > 0$. Taking $\mu > L$ allows $1 - \eta \mu < 0$, in which case odd powers of $1 - \eta \mu$ are negative and both the unrolled inequality and the middle geometric-series neighborhood bound can evaluate to strictly negative numbers below $E_k = 0$.
- **Formal counterexample**: `Papers.arxiv_2605_19263.exists_pl_neighborhood_unrolled_counterexample` in `Papers/arxiv_2605_19263/Errata.lean` constructs the concrete constant objective $\mathcal{L}_{\mathrm{total}}(\theta; k) = 0$ on $\mathbb{R}^1$ with $L = 1$, $\mathcal{L}_{\inf} = 0$, $\mu = 3$, $\mathcal{L}^\star = 0$, $\eta = 1$, $\bar{\xi} = 1$, $\theta_k \equiv 0$, $\xi_0 = 1$, and $\xi_k = 0$ ($k \ge 1$). All standing hypotheses hold, while at $k = 2$ one has $E_2 = 0$, $(1 - \eta\mu)^2 E_0 + \sum_{t=0}^1 (1 - \eta\mu)^{1-t} \xi_t = -2 < 0$, and $(1 - \eta\mu)^2 E_0 + \frac{\bar{\xi}}{\eta\mu}(1 - (1 - \eta\mu)^2) = -1 < 0$.
- **Repairs formalized in `Papers/arxiv_2605_19263/Convergence.lean`**:
  1. `pl_le_smooth_of_exists_gt` proves that as soon as $\mathcal{L}_{\mathrm{total}}$ attains even a single value strictly above $\mathcal{L}^\star$ ($\exists k\,\theta_0,\; \mathcal{L}^\star < \mathcal{L}_{\mathrm{total}}(\theta_0; k)$), smoothness and uniform PL jointly force $\mu \le L$ and hence $1 - \eta \mu \in [0, 1)$.
  2. `plGap_le_unrolled_of_le`, `plGap_le_unrolled_of_exists_gt`, `plGap_le_neighborhood_of_le`, and `plGap_le_neighborhood_of_exists_gt` prove the unrolled and geometric-series neighborhood bounds of Theorem A.13 under the sharp condition $\mu \le L$ or non-degeneracy $\exists k\,\theta_0,\; \mathcal{L}^\star < \mathcal{L}_{\mathrm{total}}(\theta_0; k)$.
  3. `plGap_le_unrolled_max_zero` proves an unconditional unrolled inequality using $\max(0, 1 - \eta \mu)$.
  4. `plGap_succ_le` (the one-step PL recursion of Theorem A.13), `plGap_limsup_le` (the $\limsup$ bound of Theorem A.13), `plGap_tendsto_zero_of_summable_drift` (Corollary A.14), and `plGap_zero_drift_linear` (Corollary A.15) all hold unconditionally without extra assumptions.

## Source & Attribution

- **Title**: *From Simple to Complex: Curriculum-Guided Physics-Informed Neural Networks via Gaussian Mixture Models*
- **Author(s)**: Jianan Yang, Yiran Wang, Shuai Li, Fujun Cao, Xuefei Yan, Junmin Liu
- **Copyright**: Copyright © 2026 Jianan Yang, Yiran Wang, Shuai Li, Fujun Cao, Xuefei Yan, Junmin Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19263 (`arXiv:2605.19263v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

This directory formalizes the mathematical definitions, curriculum-guided Gaussian mixture (CGM) weighting construction, ReLoBRaLo adaptive loss balancing, and all theoretical guarantees of `arXiv:2605.19263v1` (`main.tex`) in Lean 4 (`v4.36.0`), **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical core**:
  - **Loss equivalence (Theorem 2.1, Theorem A.7, Corollary A.8, Remark 2.2, ReLoBRaLo bounds)**: explicit uniform constants $0 < c_- \le c_+ < \infty$, step-by-step component-to-sample weight bounds, two-sided equivalence $c_- \mathcal{L}_{\mathrm{PDE}} \le \mathcal{L}_{\mathrm{PDE}}^w \le c_+ \mathcal{L}_{\mathrm{PDE}}$, approximate-minimizer transfer in both directions, sequence-varying zero-loss consistency, and softmax bounds for ReLoBRaLo weights.
  - **Optimization convergence (Theorem 2.3, Theorem A.9, Corollary A.10, Remark 2.7, Theorem A.13, Corollary A.14, Corollary A.15)**: sublinear $O((K+1)^{-1})$ minimum gradient-norm rate, square-summability and vanishing of gradients under summable drift, stationarity (`HasGradientAt LInfObj 0 θBar` and `gradient LInfObj θBar = 0`) of accumulation points and subsequential limits, and uniform PL convergence (including sharp $\mu \le L$ and non-degenerate objective repairs for the constant-objective edge case documented in [Formalization Notes](#formalization-notes), plus unconditional $\limsup$ and exact-convergence results).
  - **Statistical generalization (Theorem 2.5, Theorem A.18, Corollary A.19, Corollary A.20, Remark A.22)**: pointwise-separability and weighted Rademacher contraction on `EuclideanSpace ℝ (Fin p)` and `spaceTimeDomain`, one-sided high-probability PAC generalization bounds for both the weighted and unweighted population PDE risks, canonical $L^1(\rho)$ bias characterization, finite pseudo-dimension bounds ($1 \le d_{\mathcal{F}} \le N_\Omega$ with explicit constant $C_{\mathrm{R}} = 9$ and degenerate subsingleton case $d_{\mathcal{F}} = 0$), and nonvanishing terminal bias at $\tau = 1$.
  - **Joint non-vacuity witnesses**: nondegenerate concrete witnesses confirming joint satisfiability of all hypothesis bundles (GMM equivalence with heterogeneous parameters, time-varying nonconvex PL objective in $\mathbb{R}^2$, and space-time PDE residual family of exact pseudo-dimension $1$ with positive Rademacher complexity and positive weighting bias).
- **Experimental sections**: Section 3 (evaluating 1D/2D Poisson, Heat, Damped Wave, Advection-Diffusion, and Fisher-KPP benchmarks in PyTorch) and Appendix B report empirical numerical experiments and ablation tables with no mathematical theorems or proofs.

## Module Map

- [`Papers/arxiv_2605_19263.lean`](Papers/arxiv_2605_19263/): top-level export module re-exporting all modules below.
- [`Papers/arxiv_2605_19263/Defs.lean`](Papers/arxiv_2605_19263/Defs.lean): PDE/BC/IC residuals and empirical losses, GMM responsibilities (`TauCeti.Probability.gaussianMixturePDFReal`), CGM component/sample curriculum weights, ReLoBRaLo weights, nonnegativity of composite PINN losses, formal optimization/generalization assumptions (`IsSmoothTotalLoss`, `IsBoundedGMMVariances`, `IsGDSequence`, `HasSummableDrift`, `IsUniformPL`, `HasBoundedDrift`, `IsBoundedResidualClass`, `IsBoundedWeightFunction`), and population PDE risks.
- [`Papers/arxiv_2605_19263/LossEquivalence.lean`](Papers/arxiv_2605_19263/LossEquivalence.lean): uniform equivalence constants (`underlineV`, `cMinus`, `cPlus`), component/raw/normalized weight bounds, Theorems 2.1 and A.7 (plus direct `pdeResidual`/`curriculumParam` specialization), symmetric CGM minimizer transfer (Remark 2.2), Corollary A.8 consistency, ReLoBRaLo bounds, composite CGM/ReLoBRaLo loss nonnegativity (Remark A.2), and concrete equivalence witness.
- [`Papers/arxiv_2605_19263/Convergence.lean`](Papers/arxiv_2605_19263/Convergence.lean): nonconvex time-varying descent, $L^2$-gradient series bound (`tsum_grad_norm_sq_le`), and sublinear rate (Theorems 2.3 and A.9), accumulation-point stationarity (Corollary A.10), uniform PL convergence (Remark 2.7, Theorem A.13, Corollaries A.14 and A.15), and nonconvex time-varying PL witness.
- [`Papers/arxiv_2605_19263/Generalization.lean`](Papers/arxiv_2605_19263/Generalization.lean): pointwise separability and weighted Rademacher contraction, frozen-weight generalization and $L^1(\rho)$ bias bounds (Theorems 2.5 and A.18, Corollary A.19), pseudo-dimension generalization bounds (Corollary A.20), terminal bias witness at $\tau = 1$ (Remark A.22), and joint space-time non-vacuity witness.
- [`Papers/arxiv_2605_19263/Errata.lean`](Papers/arxiv_2605_19263/Errata.lean): formal constant-objective counterexample to the literal unrolled inequalities of Theorem A.13 when $\mu > L$.
- [Formalization Notes](#formalization-notes): detailed analysis of the Theorem A.13 constant-objective edge case and its adjusted formulations.

Reusable upstream empirical-process theory added in support of this formalization (proved under standard Lean axioms) lives in `PaperLib.Probability.EmpiricalProcess.PseudoDimRademacher` (`PaperLib/Probability/EmpiricalProcess/PseudoDimRademacher.lean`).
