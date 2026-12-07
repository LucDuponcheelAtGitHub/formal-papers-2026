# Formalization of *Latent Twin Operator* (`arXiv:2609.35531v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Pinned source version: `arXiv:2609.35531v1` (`main.tex`).

### 1. Proposition A.4 (`prop:quadrature`, `main.tex:613-619`): missing small-bandwidth upper bound $\ell \le \ell_0$

- **Published statement (`main.tex:613-619`)**:
  Under Assumption 2.2 (`assum:reg`), for every $u \in \mathcal{K}$ and $x \in \Omega$,
  $$|\hat{u}_{c_{\mathrm{ctx}}}(x; u) - \bar{u}_\ell(x)| \lesssim C_{\mathcal{K}} \cdot \frac{\delta(c_{\mathrm{ctx}})}{\ell}$$
  for $N$ large enough that $(N / |\Omega|)\bar{\kappa} \gg \varepsilon$, where $C_{\mathcal{K}}$ is stated to be independent of $N$, $\ell$, and the placement of $c_{\mathrm{ctx}}$.
- **Note**:
  As written without an upper bound $\ell \le \ell_0$ on the bandwidth, the inequality is false as $\ell \to \infty$. The paper's own proof (`main.tex:657`) notes that the $\nabla u$ quadrature term is $O(\delta \cdot \ell^D)$, which is absorbed into the $O(\delta \cdot \ell^{D-1})$ kernel-gradient term *"as $\ell \to 0$"*—implicitly requiring $\ell \le \ell_0$. For large $\ell$, the kernel becomes nearly constant on the compact torus $\Omega$, so $\hat{u}_{c_{\mathrm{ctx}}, \varepsilon}(x; u)$ approaches the empirical average $\frac{1}{N} \sum_j u(c_j)$ while $\bar{u}_\ell(x)$ approaches the torus average $\frac{1}{|\Omega|} \int_\Omega u$. An equal-volume partition can place half the nodes at cell endpoints and half at cell midpoints, producing an $O(\delta)$ discrepancy while $C_{\mathcal{K}} \delta / \ell \to 0$ as $\ell \to \infty$.
- **Formalized counterexample (standard Lean axioms)**:
  `Papers.arxiv_2609_35531.prop_quadrature_counterexample_unbounded_bandwidth` in `Papers/arxiv-2609.35531/QuadratureCounterexample.lean` exhibits, for every candidate constant $C \in \mathbb{R}$, every regularization $\varepsilon \ge 0$, and every threshold $\Lambda \in \mathbb{R}$, the $1$-dimensional torus $\Omega = \mathbb{R} / 2\pi\mathbb{Z}$, the smooth periodic cosine field $u(x) = \cos(x)$ (satisfying Assumption 2.2(a) with $M = 1$ and $\|u\|_\infty \le 1$), an equal-volume partition with $N = 2k$ nodes satisfying Assumption 2.2(c), a bandwidth $\ell > 0$ with $(N / |\Omega|) \bar{\kappa}_\ell(0) > \Lambda \varepsilon$, and $x = \pi/2 \bmod 2\pi$ such that
  $$\|\hat{u}_{c_{\mathrm{ctx}}, \varepsilon}(x; u) - \bar{u}_\ell(x)\| > C \cdot \frac{\delta(c_{\mathrm{ctx}})}{\ell}.$$
- **Formalization**:
  1. All-bandwidth quadrature bounds (`Papers.arxiv_2609_35531.quadrature_error_bound_zero_eps` and `Papers.arxiv_2609_35531.quadrature_error_bound_regularized` in `Papers/arxiv-2609.35531/Quadrature.lean`): for all $\ell > 0$ and $\varepsilon \ge 0$,
     $$\|\hat{u}_{c_{\mathrm{ctx}}, \varepsilon}(x; u) - \bar{u}_\ell(x)\| \le C_1 \frac{\delta(c_{\mathrm{ctx}})}{\ell} + C_2 \delta(c_{\mathrm{ctx}}) + \frac{2 \varepsilon U}{(N / |\Omega|) \bar{\kappa}_\ell(0)}.$$
  2. Bounded-bandwidth Proposition A.4 (`Papers.arxiv_2609_35531.prop_quadrature_bounded_bandwidth` in `Papers/arxiv-2609.35531/Quadrature.lean`): restricting to $0 < \ell \le \ell_0$ and $\varepsilon \le (\delta / \ell)(N / |\Omega|)\bar{\kappa}_\ell(0)$ recovers the exact $O(\delta / \ell)$ bound with an explicit constant depending on $D, L, M, U, \ell_0$.
- **Downstream impact**:
  **None.** Theorem 2.3 (`thm:eps-disc`), Corollary 2.4 (`cor:optimized-disc`), and Corollary 2.5 (`cor:disc-invariance`) all hold **verbatim for every $\ell > 0$** without any upper bound on $\ell$: in `Papers.arxiv_2609_35531.thm_explicit_discretization_error`, the small-bandwidth regime $\ell \le \ell_0 := \sqrt{\sum_i L_i^2 / (2D)}$ uses the quadrature + smoothing decomposition, while for $\ell > \ell_0$ the unconditional oscillation bound $\|\hat{u}_{c_{\mathrm{ctx}}, 0}(x; u) - u(x)\| \le \mathrm{osc}(u) \le \frac{1}{2} D M \ell^2$ already dominates the right-hand side.

## Source & Attribution

- **Title**: *Latent Twin Operator*
- **Author(s)**: Deepanshu Verma, Riley Chen, Matthias Chung
- **Copyright**: Copyright © 2026 Deepanshu Verma, Riley Chen, Matthias Chung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.35531 (`arXiv:2609.35531v1`); arXiv cs.CE (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, and remarks in Verma, Chen, and Chung, *Latent Twin Operator* (`arXiv:2609.35531v1`, Sections 2 and Appendix A). All declarations reside strictly in `namespace Papers.arxiv_2609_35531` and are proved exclusively under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.

- **Periodic domain & canonical carriers**: The periodic torus $\Omega = \prod_{i=1}^D (\mathbb{R} / L_i \mathbb{Z})$ is modeled as `PiLp 2 (fun i : Fin D ↦ AddCircle (L i))` equipped with the pushed-forward product Haar volume measure `torusVolume` (`Measure.pi` on `AddCircle (L i)`), bounded continuous vector fields `PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)` with the supremum norm, `Metric.fillDistance` from `PaperLib.NumericalAnalysis.Approximation.Kernel`, and a formal equivalence bridge to `ProbabilityTheory.nadarayaWatsonDenom` and `ProbabilityTheory.nadarayaWatsonEstimator` from `PaperLib.Statistics.Nonparametric.Regression`.
- **Formalization note & adjusted formulation (Proposition A.4)**: Proposition A.4 (`prop:quadrature`, `main.tex:613-619`) omits the small-bandwidth hypothesis $\ell \le \ell_0$ implicitly used in its proof (`main.tex:657`). We formalize a counterexample to the literal $\ell$-uniform statement (`prop_quadrature_counterexample_unbounded_bandwidth`), prove sharp all-bandwidth and bounded-bandwidth repairs (`quadrature_error_bound_zero_eps`, `quadrature_error_bound_regularized`, `prop_quadrature_bounded_bandwidth`), and verify that Theorem 2.3, Corollary 2.4, and Corollary 2.5 all hold verbatim for every $\ell > 0$. See `## Formalization Notes` for full details.
- **Non-theorem & empirical sections**: Section 3 (`main.tex:301`) surveys related work; Section 4 (`main.tex:313–498`) presents numerical experiments (2D Heat Equation, Burgers' equation, 2D Navier–Stokes, and Darcy Flow) with tables and plots; Sections 5–6 (`main.tex:499–527`) cover discussion, limitations, and conclusions; and Appendices A.2–A.3 (`main.tex:666–731`) provide extended related work and additional Darcy Flow attention/native LNO results. Those sections contain no mathematical theorems and are outside the theorem inventory below.

## Module Map

- `Papers/arxiv-2609.35531.lean`: umbrella module re-exporting all six formalization modules.
- `Papers/arxiv-2609.35531/Defs.lean`: periodic torus carrier (`PeriodicTorus`, `torusVolume`), Gaussian kernel (`gaussianKernel`), SetConv channels (`densityChannel`, `rawSignalChannel`, `normalizedSignalChannel`), sampling/lifting operators (`samplingOp`, `liftingOp`, `setConvRecon`), Latent Twin Operator (`latentTwinOperator`, `liftedLatentTwinOperator`), discretization error (`discretizationError`), continuous kernel average (`continuousSmooth`, `kernelIntegral`), and Assumption 2.2 (`IsC2WithHessianBound`, `HasEqualVolumePartition`).
- `Papers/arxiv-2609.35531/EncoderStability.lean`: Nadaraya–Watson equivalence lemmas, Lemma A.2 (`norm_rawSignalChannel_sub_le`, `norm_normalizedSignalChannel_sub_le`, `rawSignalChannel_not_uniformly_lipschitz`), and Corollary A.3 (`encoder_lipschitz_of_network_lipschitz`, `encoder_lipschitz_setConvRecon`, `raw_encoder_not_uniformly_lipschitz`).
- `Papers/arxiv-2609.35531/TorusCalculus.lean`: torus Haar-volume integration (`torusVolume_univ`, `integral_torusVolume_add_left`, `integral_torusVolume_eq_box`), Lemma A.1 (`kernelIntegral_eq_zero`, `kernelIntegral_zero_eq_prod`, `kernelIntegral_zero_ge_of_le`), periodic $C^2$ Taylor remainder and oscillation/Lipschitz bounds, and the smoothing-bias bound (6) (`smoothing_bias_bound`, `smoothing_bias_sup_bound`).
- `Papers/arxiv-2609.35531/Quadrature.lean`: kernel scaling (`kernelIntegral_two_mul_le`), Gaussian perturbation (`abs_gaussianKernel_sub_le`), density-channel quadrature (`abs_densityChannel_quadrature_sub_le`, `densityChannel_ge_half_kernelIntegral`), unconditional oscillation bounds, all-bandwidth quadrature bounds (`quadrature_error_bound_zero_eps`, `quadrature_error_bound_regularized`), and amended Proposition A.4 (`prop_quadrature_bounded_bandwidth`).
- `Papers/arxiv-2609.35531/QuadratureCounterexample.lean`: $1$-dimensional cosine counterexample (`cosField`, `cosField_isC2WithHessianBound`, `prop_quadrature_counterexample_unbounded_bandwidth`) demonstrating the necessity of $\ell \le \ell_0$ in Proposition A.4.
- `Papers/arxiv-2609.35531/MainTheorems.lean`: Theorem 2.3 (`thm_explicit_discretization_error`), Corollary 2.4 (`optimalBandwidth_isMin`, `cor_optimized_discretization_rate`), Corollary 2.5 (`cor_discretization_invariance`, `cor_discretization_invariance_sup`), the i.i.d. uniform context-point rate remark (`cor_iid_uniform_rate`, `cor_iid_uniform_rate_prob`), and a joint non-vacuity witness (`nonvacuity_assumption_and_main_theorems`).

## Paper-to-Lean Fidelity Map

| Paper item | Source location (`main.tex`) | Lean declaration (`Papers.arxiv_2609_35531.*`) | Module | Faithful? | Notes / Discrepancies | Axioms |
| --- | --- | --- | --- | --- | --- | --- |
| Definition 2.1 (`def:lto`), Eq. (1)–(4) | `135–199` | `latentTwinOperator`, `liftedLatentTwinOperator`, `normalizedSignalChannel`, `densityChannel`, `rawSignalChannel`, `setConvRecon` | `Defs.lean` | Yes | Exact SetConv channels, sampling/lifting maps, and lifted Latent Twin Operator. | Standard |
| Assumption 2.2 (`assum:reg`) | `229–246` | `PeriodicTorus`, `IsC2WithHessianBound`, `HasEqualVolumePartition` | `Defs.lean` | Yes | Canonical periodic torus $\prod_i (\mathbb{R}/L_i\mathbb{Z})$, $C^2$ Hessian bound $M$, and equal-volume partition with `Metric.fillDistance`. | Standard |
| Lemma A.1 (`lem:kbar-constant`) | `553–567` | `kernelIntegral_eq_zero`, `kernelIntegral_zero_eq_prod`, `kernelIntegral_zero_ge_of_le` | `TorusCalculus.lean` | Yes | Translation invariance of $\bar\kappa_\ell(x)$, product factorization, and $\ge c_D \ell^D$ lower bound for $0 < \ell \le \ell_0$. | Standard |
| Lemma A.2 (`lem:encoder-stability`) | `569–582` | `sSup_norm_rawSignalChannel_sub_le`, `sSup_norm_normalizedSignalChannel_sub_le`, `rawSignalChannel_not_uniformly_lipschitz` | `EncoderStability.lean` | Yes | Proves both the normalized $1$-Lipschitz bound (also in vector norm) and the $\Omega(N)$ blow-up for the unnormalized channel. | Standard |
| Corollary A.3 (`cor:Le`) | `584–592` | `encoder_lipschitz_of_network_lipschitz`, `encoder_lipschitz_setConvRecon`, `raw_encoder_not_uniformly_lipschitz` | `EncoderStability.lean` | Yes | Resolution-independent encoder Lipschitz constant $L_e = L_g$ and unboundedness without normalization. | Standard |
| Smoothing-bias bound Eq. (6) (`eq:bias-bound`) | `261–266`, `662–664` | `smoothing_bias_bound`, `smoothing_bias_sup_bound` | `TorusCalculus.lean` | Yes | Exact $\frac{1}{2} D M \ell^2$ bound for every $\ell > 0$ via periodic $C^2$ Taylor expansion and kernel symmetry. | Standard |
| Proposition A.4 (`prop:quadrature`) | `613–658` | `prop_quadrature_counterexample_unbounded_bandwidth`, `quadrature_error_bound_regularized`, `prop_quadrature_bounded_bandwidth` | `QuadratureCounterexample.lean`, `Quadrature.lean` | Repaired (Case 1) | Literal statement omits $\ell \le \ell_0$ (shown not to hold as stated via counterexample); sharp all-bandwidth and bounded-bandwidth repairs proved. See `## Formalization Notes`. | Standard |
| Theorem 2.3 (`thm:eps-disc`) | `270–276`, `659–660` | `thm_explicit_discretization_error`, `discErrorConst` | `MainTheorems.lean` | Yes | Holds verbatim for every $\ell > 0$ with explicit $C_{\mathcal{K}} > 0$ independent of $N, \ell, c_{\mathrm{ctx}}$. | Standard |
| Corollary 2.4 (`cor:optimized-disc`) | `278–285`, `660` | `optimalBandwidth`, `optimalBandwidth_isMin`, `cor_optimized_discretization_rate` | `MainTheorems.lean` | Yes | Proves both optimality of $\ell^\star$ and the $C\,\delta(c_{\mathrm{ctx}})^{2/3}$ rate. | Standard |
| Corollary 2.5 (`cor:disc-invariance`) | `287–295` | `cor_discretization_invariance`, `cor_discretization_invariance_sup` | `MainTheorems.lean` | Yes | Substitutes the $\mathcal{O}(N^{-2/(3D)})$ rate into the base approximation bound (5). | Standard |
| Remark (i.i.d. uniform context rate) | `296–299` | `cor_iid_uniform_rate`, `cor_iid_uniform_rate_prob` | `MainTheorems.lean` | Yes | Deterministic and high-probability event transfer from the Penrose fill-distance rate to $\mathcal{O}((\log N / N)^{2/(3D)})$. | Standard |
| Joint non-vacuity witness | — | `nonvacuity_assumption_and_main_theorems` | `MainTheorems.lean` | Yes | Exhibits non-constant $u(x) = \cos(x)$ and $N = 2k$ equal-volume partitions simultaneously satisfying Assumption 2.2 and Corollaries 2.4–2.5. | Standard |
