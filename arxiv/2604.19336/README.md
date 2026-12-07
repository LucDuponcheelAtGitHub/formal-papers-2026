# Formalization of *FedSEA: Achieving Benefit of Parallelization in Federated Online Learning*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies observed in `main.tex` (`arXiv:2604.19336v1`) together with compiling Lean counterexamples in [ErrataExamples.lean](Papers/arxiv_2604_19336/ErrataExamples.lean) and the sharp amended statements proved in the formalization.

### 1. Omitted $T^{1/3}$ spatial-drift term in Theorem 1, Equation `(10)` (`main.tex:262`)

- **Source location**: `main.tex:260–263`, Theorem 1 (`\label{theorem 1}`, Equation `(10)`).
- **Note**: Equation `(9)` (`main.tex:256`) retains the client-drift term $T\eta^2 L (\tau - 1)^2 \bar{\zeta}^2$ from spatial heterogeneity $\bar{\zeta}^2$. When tuning $\eta$ to obtain Equation `(10)`, that spatial-heterogeneity drift term is dropped from $\mathcal{O}\big(D \sqrt{T(\bar{\sigma}^2/M + L\bar{K}^2)}\big) + \mathcal{O}(M\tau^2)$. However, if $\bar{\sigma}^2 = 0$, $\bar{K}^2 = 0$, $\tau \ge 2$, and $\bar{\zeta}^2 > 0$, then for every constant step size $\eta$ the expected regret has an $\Omega(T^{1/3})$ lower bound arising from balancing the initial-distance term $D^2/\eta$ against the drift term $T \eta^2 L (\tau - 1)^2 \bar{\zeta}^2$.
- **Compiling counterexample**: `erratum1_eq10_spatial_drift_counterexample` in [ErrataExamples.lean](Papers/arxiv_2604_19336/ErrataExamples.lean) constructs a deterministic 2-client `FedSEA` instance ($f_0(x) = x^2/2 + x$, $f_1(x) = x^2/2 - x$, $\tau = 2$, $L = 1$, $\mathcal{X} = [-10, 10]$, $x_1 = 1$, $x^* = 0$, $\bar{\sigma}^2 = 0$, $\bar{K}^2 = 0$, $\bar{\zeta}^2 = 1$) in which every constant $\eta \in \mathbb{R}$ yields $\mathbb{E}[R_T] > C$ for sufficiently large $T$.
- **Formalized statement**: `regret_bound_convex_tuned` and `linear_speedup_convex` in [ConvexRegret.lean](Papers/arxiv_2604_19336/ConvexRegret.lean) retain the sharp spatial-drift term $2 \big(D_X^4 T L (\tau - 1)^2 \bar{\zeta}^2\big)^{1/3}$; `communication_period_tradeoff` absorbs this term unconditionally into $\mathcal{O}(\sqrt{T/M})$ under $M\tau^2 \le \sqrt{T/M}$, and `regret_bound_convex_tuned_no_spatial_drift` recovers the two-term bound when $\bar{\zeta}^2 = 0$ or $\tau = 1$.

### 2. Distance normalization $\|x_1 - x^*\|^2 \le D$ vs. $D^2/\eta$ in Theorem 1 (`main.tex:253–262`)

- **Source location**: `main.tex:253–262`, Theorem 1.
- **Note**: Line 253 assumes $\|x_1 - x^*\|^2 \le D$, whereas Equations `(9)` and `(10)` (`main.tex:256, 262`) write $D^2 / \eta$ and $D\sqrt{\cdots}$ in place of $D / \eta$ and $\sqrt{D}\sqrt{\cdots}$ (corresponding to the norm convention $\|x_1 - x^*\| \le D$, as in Lemma 4, `main.tex:468`, where the numerator is $\|x_1 - x^*\|^2 / \eta$, and Remark 6, `main.tex:310–313`, where $D$ is the diameter in norm). When $0 < D < 1$, literally assuming $\|x_1 - x^*\|^2 \le D$ allows $D^2 \ll \|x_1 - x^*\|^2$, so the upper bound $C \cdot D^2 / \eta$ does not hold for any universal numerical constant $C > 0$.
- **Compiling counterexample**: `erratum2_theorem1_distance_scaling_counterexample` in [ErrataExamples.lean](Papers/arxiv_2604_19336/ErrataExamples.lean) quantifies over every universal constant $C > 0$ on a deterministic 1-client, 1-round `FedSEA` instance ($f(x) = x^2/2$, $\mathcal{X} = [-1, 1]$, $L = 1$, $\tau = 1$, $\eta = 1/8$, satisfying $8L\eta \le 1$, $4\sqrt{6}\,L(\tau-1)\eta \le 1$, and global iterate invariance inside $\mathcal{X}$), choosing $x_1 = \min(1, 1/(32\max(C, 1)))$ and $D = x_1^2 > 0$ so that $\|x_1 - 0\|^2 \le D$ while $C (D^2 / \eta) \le D / 4 < D / 2 = \mathbb{E}[R_1]$.
- **Formalized statement**: `regret_bound_convex` and `regret_bound_convex_tuned` formulate the bound directly under $\|x_1 - x^*\| \le D_X$, while `regret_bound_convex_of_sq_le` and `regret_bound_convex_tuned_of_sq_le` formulate the exact scaling $D / \eta$ and $\sqrt{D}$ under $\|x_1 - x^*\|^2 \le D$.

### 3. Unshifted decaying step size $\eta_t = \frac{2}{\mu t}$ vs. $\eta_t \le \frac{1}{4L(\tau - 1)}$ in Lemmas 5–6 (`main.tex:523–526, 564`)

- **Source location**: `main.tex:523–526` (Lemma 5) and `main.tex:564, 571` (Lemma 6).
- **Note**: Lemma 5 requires $\eta_t \le \frac{1}{4L(\tau - 1)}$ for all rounds $t$, and the proof of Lemma 6 invokes Lemma 5 with the unshifted schedule $\eta_t = \frac{2}{\mu t}$. When $\tau \ge 2$ and $8L(\tau - 1) > \mu$ (in fact whenever $\tau \ge 2$ and $L \ge \mu$), the initial step size $\eta_1 = \frac{2}{\mu}$ exceeds $\frac{1}{4L(\tau - 1)}$, violating the hypothesis of Lemma 5 and allowing early-round local-drift amplification before $t \ge \lceil 8L(\tau-1)/\mu \rceil$.
- **Compiling counterexamples**: `erratum3_unshifted_step_violates_drift_hypothesis` checks $\neg(4 L (\tau - 1) \eta_1 \le 1)$ at $L = 1, \mu = 1, \tau = 2$, and `erratum3_lemma5_literal_inequality_counterexample` in [ErrataExamples.lean](Papers/arxiv_2604_19336/ErrataExamples.lean) constructs a 2-client instance ($L = 1000, \mu = 1, \tau = 3$, $\mathcal{X} = [-2000000, 2000000]$ with all horizon iterates verified inside $\mathcal{X}$ for every sample path) over $4$ rounds under $\eta_t = 2 / (t + 1)$ where Lemma 5's literal right-hand side is $< 300$ while $\sum_{t=0}^3 \mathbb{E}[V_t] \ge 442225$.
- **Formalized statement**: `consensus_error_var_step` in [StronglyConvexVirtualRegret.lean](Papers/arxiv_2604_19336/StronglyConvexVirtualRegret.lean) enforces $4 L (\tau - 1) \eta_t \le 1$ explicitly, and `sum_consensusError_shifted_le`, `virtual_regret_stronglyConvex`, and `regret_bound_stronglyConvex` use the shifted schedule $\eta_t = \frac{2}{\mu (t + s + 1)}$ with $8 L (\tau - 1) \le \mu (s + 1)$, which satisfies $4 L (\tau - 1) \eta_t \le 1$ from round $0$ while preserving the $(\mu s / 2)\|x_1 - x^*\|^2$ initial penalty.

### 4. Unconstrained vs. constrained time-$t$ minimizer $x_t^*$ in Lemma 2 (`main.tex:373, 394`)

- **Source location**: `main.tex:190` vs. `main.tex:373, 394` (Lemma 2).
- **Note**: Section 2 (`main.tex:190`) defines $x_t^* \triangleq \arg\min_{x \in \mathcal{X}} f_t(x)$ over the constrained set $\mathcal{X}$, whereas the proof of Lemma 2 (`main.tex:394`) applies the unconstrained smoothness bound $\|\nabla f_t(x_t)\|^2 \le 2L(f_t(x_t) - f_t(x_t^*))$ (consistent with `main.tex:247` assuming iterates remain in the interior of $\mathcal{X}$). For a boundary minimizer on $\mathcal{X}$, $\nabla f_t(x_t^*)$ need not vanish, causing Lemma 2's inequality itself to fail even when the `FedSEA` iterates remain strictly inside $\mathcal{X}$.
- **Compiling counterexample**: `erratum4_constrained_minimizer_nonzero_grad_counterexample` in [ErrataExamples.lean](Papers/arxiv_2604_19336/ErrataExamples.lean) instantiates a deterministic 1-client `FedSEA` run on $\mathcal{X} = [0, 1]$ with $L = 1$, $\mu = 1$, $\tau = 1$, $\eta = 1/8$, $f(x) = (x + 1)^2 / 2$, and interior initial point $x_1 = 1/4 \in \mathcal{X}$ (so $x_{0,0} = 1/4 \in \mathcal{X}$ and $x_{1,0} = 3/32 \in \mathcal{X}$), showing that with the constrained minimizer $x_0^* = 0 \in \mathcal{X}$, $4 L \mathbb{E}[f_0(x_0) - f_0(x_0^*)] = 9/8 < 25/16 = \mathbb{E}[\|g_0\|^2]$.
- **Formalized statement**: `progress_per_iteration_condExp`, `progress_per_iteration`, `tight_progress_per_iteration`, and downstream regret bounds state `IsMinOn (fGlobal t) Set.univ (xTimeStar t)` for the global unconstrained minimizer, matching `main.tex:373`.

## Source & Attribution

- **Title**: *FedSEA: Achieving Benefit of Parallelization in Federated Online Learning*
- **Author(s)**: Harekrushna Sahu, Pratik Jawanpuria, Pranay Sharma
- **Copyright**: Copyright © 2026 Harekrushna Sahu, Pratik Jawanpuria, Pranay Sharma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.19336 (`arXiv:2604.19336v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.

The formalization covers the full analytical core of `main.tex` (`arXiv:2604.19336v1`), Sections 2–4:
- **OFL-SEA problem setup and `FedSEA` algorithm** (`Algorithm.lean`, `StochasticPreliminaries.lean`): unprojected client iterates `fedSeaClientIter`, virtual average iterates `fedSeaVirtualIter`, consensus error `consensusError`, expected local/global losses and gradients, spatial heterogeneity $\zeta_t^2$ / $\bar{\zeta}^2$ / $\zeta_{\max}^2$, temporal heterogeneity $K_t^2$ / $\bar{K}^2$ / $K_{\max}^2$, gradient variance bounds $\bar{\sigma}^2$ / $\sigma_{\max}^2$, and the canonical infinite-product probability space `seaProductMeasure` / natural filtration `seaFiltration` over arbitrary client distributions $\{D_{t,m}\}_{t,m}$.
- **Unprojected update model**: Following Section 3 (`main.tex:247`, where the theoretical analysis assumes the iterates remain inside $\mathcal{X}$ and therefore analyzes the unprojected updates), every horizon-$T$ regret theorem takes iterate membership $x_{t,m}(\omega) \in \mathcal{X}$ for all rounds $t < T$ directly with `fedSeaClientIter`.
- **Smooth convex and smooth strongly convex guarantees**: All intermediate decomposition, second-moment progress, and client-drift lemmas (Lemmas 1–6), Theorem 1 (constant-step and tuned bounds in Equations `(9)`–`(10)`), Theorem 2 (Equation `(11)`), Remarks 1–4 and 6 (stationary distributions, linear speedup via parallelization, $\tau = \mathcal{O}(T^{1/4}/M^{3/4})$ communication tradeoff, and bounded-domain initial-phase error), plus compiling formalization notes counterexamples and joint non-vacuity checks in `EuclideanSpace ℝ (Fin 2)` (including a genuinely non-strongly-convex smooth convex witness).
- **Illustrative figure**: `figures/power_eg.png` is an empirical US smart-grid electricity load plot used solely to motivate spatial/temporal variation in Section 1 and contains no mathematical definitions or theorems.

## Canonical Upstream Carriers

- Smoothness (`TauCeti.HasLipschitzGrad`, `.apply_le_add_inner_add_div_norm_sq`, `.norm_grad_sq_le_two_mul_sub_of_isMin`, `.sub_le_half_mul_norm_sub_sq_of_isMin`, `TauCeti.hasLipschitzGrad_half_norm_sq`): `PaperLib.Analysis.Optimization.Smoothness`
- Convexity and strong convexity (`ConvexOn`, `StrongConvexOn`, `StrongConvexOn.add_add_le_of_hasFDerivWithinAt`, `TauCeti.strongConvexOn_half_mul_norm_sq`): `Mathlib.Analysis.Convex.Strong`, `TauCeti.Analysis.Convex.Strong`, `PaperLib.Analysis.Optimization.StrongSmooth`
- Product probability spaces, filtration, and conditional expectation (`Measure.infinitePi`, `TauCeti.Probability.blockSigma`, `TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep`, `TauCeti.Probability.rademacherMeasure`): `TauCeti.Probability.Independence.{InfinitePi,DisjointBlocks,CondExp}`, `TauCeti.Probability.Distributions.Rademacher.Basic`

## Section-to-Module Mapping

| Paper Section / Result | Source Labels / Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 2–3.1: OFL-SEA setup, Algorithm 1, metrics | `O_FedAvg`, Eq. `(1)`–`(8)` | [Algorithm.lean](Papers/arxiv_2604_19336/Algorithm.lean) | `fedSeaClientIter`, `fedSeaVirtualIter`, `consensusError`, `expectedRegret`, `spatialHeterogeneitySq`, `temporalHeterogeneitySq`, `seaProductMeasure`, `seaFiltration` |
| Sec. 4: Filtrations, $L^2$ moments, orthogonality | Conditional expectations | [StochasticPreliminaries.lean](Papers/arxiv_2604_19336/StochasticPreliminaries.lean) | `stronglyMeasurable_fedSeaClientIter`, `memLp_fedSeaClientIter`, `condExp_norm_sum_pi_ae_eq`, `integral_inner_stochGradNoise_eq_zero` |
| Sec. 4.1–4.2: Lemmas 1–3 & virtual identities | `lemma: regret decomposition`, `lemma:gradient_bound`, `lemma:bound of V_t`, Eq. `(14)`–`(18)`, `(20)` | [IntermediateLemmas.lean](Papers/arxiv_2604_19336/IntermediateLemmas.lean) | `regret_decomposition`, `progress_per_iteration`, `sum_consensusError_step_seq_le`, `consensus_error_const_step`, `one_step_virtual_dist_sq_eq` |
| Sec. 4.1 (refined): Explicit tuned drift bounds | Refinements of Lemmas 2–3 | [ConvexDriftBounds.lean](Papers/arxiv_2604_19336/ConvexDriftBounds.lean) | `tight_progress_per_iteration`, `tight_sum_consensusError_le` |
| Sec. 3.2 & 4.2: Lemma 4 & Thm. 1 (constant $\eta$) | `lemma:regret bound of x_t`, Eq. `(19)`, `theorem 1` Eq. `(9)` | [ConvexVirtualRegret.lean](Papers/arxiv_2604_19336/ConvexVirtualRegret.lean) | `virtual_regret_convex`, `regret_bound_convex`, `regret_bound_convex_of_sq_le` |
| Sec. 3.2: Step tuning for Theorem 1 | `theorem 1` Eq. `(10)` tuning | [ConvexStepTuning.lean](Papers/arxiv_2604_19336/ConvexStepTuning.lean) | `tunedConvexStepSize`, `tunedConvexStepSize_algebra_bound` |
| Sec. 3.2: Theorem 1 (tuned) & Remarks 1–3 | `theorem 1` Eq. `(10)`, `rem:linear_speedup`, Remarks 1–3 | [ConvexRegret.lean](Papers/arxiv_2604_19336/ConvexRegret.lean) | `regret_bound_convex_tuned`, `regret_bound_convex_static_dist`, `linear_speedup_convex`, `communication_period_tradeoff` |
| Sec. 4.3: Lemmas 5–6 (strongly convex) | `lemma:bound of V_t with eta_t`, `lemma:optimization error with strong convex`, Eq. `(21)`–`(23)` | [StronglyConvexVirtualRegret.lean](Papers/arxiv_2604_19336/StronglyConvexVirtualRegret.lean) | `thresholdTimeStronglyConvex`, `earlyRoundPenaltyStronglyConvex`, `consensus_error_var_step`, `virtual_regret_stronglyConvex` |
| Sec. 3.3 & 4.3: Theorem 2 & Remarks 1, 4, 6 | `theorem 2` Eq. `(11)`, Remarks 1, 4, 6 | [StronglyConvexRegret.lean](Papers/arxiv_2604_19336/StronglyConvexRegret.lean) | `initial_error_bounded_domain`, `regret_bound_stronglyConvex`, `regret_bound_stronglyConvex_bounded_domain`, `linear_speedup_stronglyConvex_bounded_domain` |
| Compiled-source discrepancy counterexamples | `main.tex:253–262, 373, 523, 564` | [ErrataExamples.lean](Papers/arxiv_2604_19336/ErrataExamples.lean) | `erratum1_eq10_spatial_drift_counterexample`, `erratum2_theorem1_distance_scaling_counterexample`, `erratum3_lemma5_literal_inequality_counterexample`, `erratum4_constrained_minimizer_nonzero_grad_counterexample` |
| Intended-domain non-vacuity checks | `theorem 1`, `theorem 2` on `EuclideanSpace ℝ (Fin 2)` | [NonVacuityChecks.lean](Papers/arxiv_2604_19336/NonVacuityChecks.lean) | `nonvacuity_convex_fedsea_euclid2`, `nonvacuity_stronglyConvex_fedsea_euclid2` |
