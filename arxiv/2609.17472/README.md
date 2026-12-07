# Formalization of *Convergence in Hölder norms for Markovian approximations of stochastic Volterra equations* (`arXiv:2609.17472v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Convergence in Hölder norms for Markovian approximations of stochastic Volterra equations*
- **Author(s)**: Noé Corneille, Kristin Kirchner, Pietro Pezzoli Frigerio
- **Copyright**: Copyright © 2026 Noé Corneille, Kristin Kirchner, Pietro Pezzoli Frigerio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17472 (`arXiv:2609.17472v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, lemmas, propositions, theorems,
corollaries, analytical remarks, and proofs of `arXiv:2609.17472v1` in Lean 4 inside
`namespace Papers.arxiv_2609_17472`, exported through
[`Papers/arxiv_2609_17472.lean`](Papers/arxiv_2609_17472/).

- **Scope**: All analytical content in Sections 2–5, Subsections 6.1–6.2 (deterministic right-rectangle error and exact closed-form sinc RL-fBM covariance), and Appendices A–B is formalized with zero `sorry`s. Empirical Monte Carlo simulations and numerical plots in Section 6 are outside formal theorem scope.

## Formalization Notes

- **Proposition 3.1 (Section 3.1, `arXiv:2609.17472v1`) — local `essSup` condition in uniqueness**:
  Proposition 3.1 asserts that there exists a unique measurable $(\mathcal{F}_t)_{t \ge 0}$-adapted stochastic process $Y \colon [0, \infty) \times \Omega \to \mathbb{R}^m$ solving the Volterra equation (2.1) for a.e. $t \in [0, \infty)$, and separately adds afterward ("Furthermore...") that $\operatorname{ess\,sup}_{t \in [0, T]} \|Y_t\|_{L^p(\Omega)}^p < \infty$ for every $T \in (0, \infty)$. Without restricting uniqueness to measurable $(\mathcal{F}_t)_{t \ge 0}$-adapted solutions satisfying $\operatorname{ess\,sup}_{t \in [0, T]} \|Y_t\|_{L^p(\Omega)} < \infty$ on every $[0, T]$, uniqueness does not hold in general even for deterministic one-dimensional drift-only SVEs satisfying all standing hypotheses (`Measure.IsComplete`, `Filtration.IsRightContinuous`, null-complete $\mathcal{F}_0$, `HasLipschitzSVECoeffs`, `HasNonConvKernelDiagBounds`, and $X_0 \in L^p(\Omega, \mathcal{F}_0, \mathbb{P})$).
  - **Counterexample**: `Papers.arxiv_2609_17472.exists_nonunique_isMeasurableSVE_without_essSup_bound` ([`ErratumCounterexample.lean`](Papers/arxiv_2609_17472/ErratumCounterexample.lean)) exhibits two distinct measurable adapted solutions $Y_1 \equiv 0$ and $Y_2(t, \omega) = \exp(1/t)\mathbf{1}_{(0, \infty)}(t)$ on canonical completed `Fin 1`-Wiener space with $p = 2$, $X_0 \equiv 0$, $b(x) = x$, $\sigma \equiv 0$, $K_2 \equiv 0$, and $K_1(t, u) = (4/t)\exp(1/t - 1/u)\mathbf{1}_{(t/4, t/2)}(u) \in [0, 4]$.
  - **Sharp repair and downstream results**: Restricting uniqueness to measurable $(\mathcal{F}_t)_{t \ge 0}$-adapted processes satisfying $\operatorname{ess\,sup}_{t \in [0, T]} \|Y_t\|_{L^p(\Omega)} < \infty$ for all $T > 0$ restores uniqueness (`∀ᵐ t ∂nnvolume, Y' t =ᵐ[P] Y t`), proved in `Papers.arxiv_2609_17472.exists_unique_isMeasurableSVE` ([`ExistenceRegularity.lean`](Papers/arxiv_2609_17472/ExistenceRegularity.lean)). All downstream regularity, difference, and Markovian convergence results hold unconditionally and are proved in full.

## Module Map & Source Correspondence

| Module | Primary Contents & Source Correspondence |
| :--- | :--- |
| [`Papers/arxiv_2609_17472.lean`](Papers/arxiv_2609_17472/) | Root export umbrella for all 21 modules |
| [`StochasticNorms.lean`](Papers/arxiv_2609_17472/StochasticNorms.lean) | Sec. 2.1, Sec. 3.1, Cor. 3.10, Thm. 3.15 norms: `eC0LpNorm`, `eHolderLpNorm`, `eLpHolderNorm`, `eLpLqNorm`, Minkowski integral inequality, quantitative Kolmogorov–Chentsov embedding (`lpHolderNorm_le_kcHolderConst_mul`), global continuous adapted modification |
| [`StochasticNormsBdg.lean`](Papers/arxiv_2609_17472/StochasticNormsBdg.lean) | App. B.1 (Lemma B.1): progressive Volterra Itô integral and dimension-free `L^p` BDG inequality (`eLpNorm_volterraStochIntegralOn_le_bdg`, `norm_lp_volterraStochIntegralOn_le_of_essSup`) |
| [`VolterraKernels.lean`](Papers/arxiv_2609_17472/VolterraKernels.lean) | Sec. 2.2, Sec. 3.2 & App. A.1 (Assumptions 2.4, 2.6, 3.4, 3.5; Lemmas A.2–A.5): Volterra kernels, continuous representatives, continuity on `△[0, T]`, convolution increment bounds, and assumption implications |
| [`VolterraResolvent.lean`](Papers/arxiv_2609_17472/VolterraResolvent.lean) | App. A.2 (Proposition A.8, Lemma A.10, resolvent definitions and non-negativity remark): Neumann series resolvent and 1-variable Volterra Grönwall inequality |
| [`WeakDerivIncrement.lean`](Papers/arxiv_2609_17472/WeakDerivIncrement.lean) | Sec. 3.3 (Assumption 3.13(ii), Lemma 3.14, Proposition 5.10 bridge): weak-derivative tail bounds and shifted `L^q(0, s)` increment estimates |
| [`SincQuadrature.lean`](Papers/arxiv_2609_17472/SincQuadrature.lean) | Sec. 4.1 & App. B.2 (Proposition 4.1, Lemma 4.2, Lemma B.2): full infinite sinc quadrature series, residue error, and exponential tails |
| [`SincTruncatedError.lean`](Papers/arxiv_2609_17472/SincTruncatedError.lean) | Sec. 4.2 & Sec. 6.1 (Theorem 4.3 and accompanying parameter and fixed-node remarks): calibrated `L^r` kernel and derivative error bounds, `h`- and `N`-rates, and right-rectangle error (`abs_eLpNorm_sub_rightRectLpApprox_le`) |
| [`SveDefs.lean`](Papers/arxiv_2609_17472/SveDefs.lean) | Sec. 2.2, 3.3, 5.1 (Definition 2.1, Assumptions 2.3 and 3.13, exponential-sum kernels, and fractional sinc parameters): measurable/continuous SVEs, exponential-sum kernels, and fractional sinc parameters |
| [`FractionalSincKernel.lean`](Papers/arxiv_2609_17472/FractionalSincKernel.lean) | Sec. 5.1–5.3 (Propositions 5.6 and 5.10): unimodal majorization, exponential-sum equivalence (`fracSincKernel1_eq_markovApproxKernel`, `fracSincKernel2_eq_markovApproxKernel`), and Hölder kernel verification (`hasConvKernelHolderApprox_fracSincKernel`) |
| [`SveProgressive.lean`](Papers/arxiv_2609_17472/SveProgressive.lean) | Sec. 3.1 progressive Volterra Bochner and stochastic integrals and increment splitting (`volterraStochIntegral_sub_ae_eq`) |
| [`SvePicardBounds.lean`](Papers/arxiv_2609_17472/SvePicardBounds.lean) | Sec. 3.1 Picard slab `essSup` bounds and contraction estimates |
| [`ExistenceRegularity.lean`](Papers/arxiv_2609_17472/ExistenceRegularity.lean) | Sec. 3.1 (Proposition 3.1, Remark 3.2): Picard existence and sharp uniqueness under local `essSup` bounds (`exists_unique_isMeasurableSVE`) |
| [`ErratumCounterexample.lean`](Papers/arxiv_2609_17472/ErratumCounterexample.lean) | Counterexample (`exists_nonunique_isMeasurableSVE_without_essSup_bound`) demonstrating non-uniqueness in Proposition 3.1 when the local `essSup` bound is omitted |
| [`SveUniqueness.lean`](Papers/arxiv_2609_17472/SveUniqueness.lean) | Sec. 3.1 uniqueness up to indistinguishability for continuous SVEs (`IsContinuousSVE.indistinguishable`) |
| [`SveStability.lean`](Papers/arxiv_2609_17472/SveStability.lean) | Sec. 3.1 `C^0([0, T]; L^p)` and `C^{α_T}([0, T]; L^p)` a priori bounds (`IsContinuousSVE.eC0LpNorm_lt_top`, `IsContinuousSVE.holderLpNorm_lt_top`) |
| [`SveHolderRegularity.lean`](Papers/arxiv_2609_17472/SveHolderRegularity.lean) | Sec. 3.1 (Proposition 3.3): existence, uniqueness, `C^{α_T}(L^p)` regularity, and pathwise `ν`-Hölder continuous paths (`exists_unique_isContinuousSVE_holder`) |
| [`PointwiseDifference.lean`](Papers/arxiv_2609_17472/PointwiseDifference.lean) | Sec. 3.2 (Proposition 3.6, Remark 3.7, Theorem 3.8, Corollaries 3.9 and 3.10): uniform `C^0(L^p)` stability and `L^p(Ω; L^q)` error bounds (strictly generalizing `1/p < α_T` to `α_T ∈ (0, 1]`) |
| [`HolderDifference.lean`](Papers/arxiv_2609_17472/HolderDifference.lean) | Sec. 3.3 (Proposition 3.11, Corollary 3.12, Theorem 3.15): `L^p` increment estimates, `C^{α_T ∧ β_T}(L^p)`, and `L^p(C^ν)` error bounds |
| [`MarkovianAuxSde.lean`](Papers/arxiv_2609_17472/MarkovianAuxSde.lean) | Sec. 5.1 coupled Ornstein–Uhlenbeck SDE Picard existence, stability, and uniqueness (`IsMarkovianAuxSDE`) |
| [`MarkovianSde.lean`](Papers/arxiv_2609_17472/MarkovianSde.lean) | Sec. 5.1 & Sec. 6.2 (Proposition 5.1, coupled OU SDE system, and closed-form sinc RL-fBM covariance): OU reconstruction `X̂ = X₀ + Y w₁ + Z w₂` (`exists_unique_markovianAuxSDE_and_reconstruct`), variation of constants, and exact closed-form sinc RL-fBM covariance (`covariance_sincRlfBm_eq_closedCov`) |
| [`MarkovianConvergence.lean`](Papers/arxiv_2609_17472/MarkovianConvergence.lean) | Sec. 5.2–5.3 (Theorems 5.7 and 5.11 and accompanying node-count remarks): end-to-end fractional sinc convergence in step-size `h` and node counts `(N₁, N₂)`, Markovian OU link (`exists_unique_markovian_fracSinc_approximation`), and joint nonlinear non-vacuity witnesses (`fracSinc_markovian_nonvacuity`, `sincRlfBm_markovian_covariance_witness`) |

## Build & Verification

Verify the entire formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe axioms --module Papers.arxiv_2609_17472
```
