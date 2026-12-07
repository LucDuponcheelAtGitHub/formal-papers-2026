# The Tractability Landscape of Sampling with Inexact Scores (`arXiv:2607.19004v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of **Anming Gu, Kevin Tian, Hubert Yang, and Yusong
Zhu**, *"The Tractability Landscape of Sampling with Inexact Scores"*, `arXiv:2607.19004v1`
(<https://arxiv.org/abs/2607.19004>).

All declarations live in `namespace Papers.arxiv_2607_19004` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Overview & Scope

The paper studies sampling from a target probability distribution $\pi$ on $\mathbb{R}^d$ that is
$1$-log-smooth (i.e. $-\log \pi$ has $1$-Lipschitz gradient) and satisfies a $1$-logarithmic
Sobolev inequality ($1$-LSI) given query access only to an inexact score oracle
$\mathbf{s} : \mathbb{R}^d \to \mathbb{R}^d$ approximating the true score
$\mathbf{s}_\pi := \nabla \log \pi$.

1. **Score error models and moment-MGF reduction (Section 1)**:
   - **Definition 1 ($L^p$ error)**: $(\mathbf{s}, \pi)$ satisfies an
     $\varepsilon$-$L^p$ error (`SatisfiesLpError`) if
     $\mathbb{E}_\pi[\|\mathbf{s} - \mathbf{s}_\pi\|_2^p]^{1/p} \le \varepsilon$.
   - **Definition 2 (MGF error)**: $(\mathbf{s}, \pi)$ satisfies an
     $\varepsilon$-$(\beta, r)$-MGF error (`SatisfiesMGFError`) if
     $(\frac{1}{r} \log \mathbb{E}_\pi[\exp(r \|\mathbf{s} - \mathbf{s}_\pi\|_2^\beta)])^{1/\beta}
     \le \varepsilon$.
   - **Lemma 1**: for any $\varepsilon > 0$ and $p > 0$, taking
     $\beta = 1 \in (0, 2)$ and $r = p / \varepsilon > 0$, any pair $(\mathbf{s}, \pi)$ satisfying
     an $\varepsilon$-$(\beta, r)$-MGF error also satisfies an $\varepsilon$-$L^p$ error
     (`lem_mgf_to_lp`, `satisfiesLpError_of_satisfiesMGFError_one`), via the pointwise inequality
     $x^p \le \exp(-p + p x)$ (`rpow_le_exp_neg_add_mul`).
   - **Jensen monotonicity (Section 1, line 93)**: $\varepsilon$-$L^p$ error is monotone in $p$
     (`SatisfiesLpError.of_le_exponent`) and $\varepsilon$-$(\beta, r)$-MGF error is monotone in $r$
     (`SatisfiesMGFError.of_le_rate`).
2. **Smooth score interpolation and lower bounds (Section 2)**:
   - **Smooth cutoff and $5$-Lipschitz approximate score (eq. (2))**: using Mathlib's
     $C^\infty$ transition function $\theta = \mathrm{Real.smoothTransition}$ (which satisfies
     $\theta'(t) \in [0, 2]$ globally, attaining $\theta'(1/2) = 2$) and the rescaled cutoff
     $\chi(u) = \theta(3u - 1)$ (`scoreCutoff`), the approximate score
     $s_R(x) := -x + R \chi(x / R)$ (`approxScore1D`) and its $d$-dimensional extension
     $\mathbf{s}_R(\mathbf{x}) := -\mathbf{x} + (R \chi(x_0 / R)) \mathbf{e}_0$ (`approxScore`) are
     $5$-Lipschitz (`lipschitzWith_approxScore1D`, `lipschitzWith_approxScore`) and agree with the
     true score of $\pi_1 = \mathcal{N}(\mathbf{0}, I_d)$ on $x_0 \le R / 3$ and with the true score
     of $\pi_2 = \mathcal{N}(R \mathbf{e}_0, I_d)$ on $x_0 \ge 2R / 3$.
   - **Proposition 1 & Corollary 1**: for any
     $\varepsilon > 0$, $r > 0$, and either $\beta \in (0, 2)$ or ($\beta = 2$ and $r < 1 / 18$),
     choosing $R > 2$ satisfying equation (1) (`exists_radius_bound_eps`)
     yields two $1$-log-smooth, $1$-strongly log-concave, $1$-LSI Gaussian distributions
     $\pi_{1,\varepsilon}, \pi_{2,\varepsilon}$ and a $5$-Lipschitz score field
     $\mathbf{s}_\varepsilon$ such that both $(\mathbf{s}_\varepsilon, \pi_{1,\varepsilon})$ and
     $(\mathbf{s}_\varepsilon, \pi_{2,\varepsilon})$ satisfy an $\varepsilon$-$(\beta, r)$-MGF error
     while $\mathsf{TV}(\pi_{1,\varepsilon}, \pi_{2,\varepsilon}) > 2 / 3$ (`prop_main_full_1d`,
     `prop_main_full`, `cor_small_r_1d`, `cor_small_r`).
   - **Theorem 2 & Theorem 1**: no algorithm making
     queries only to $\mathbf{s}$ can sample to within total variation distance $1 / 3$ of every
     $1$-log-smooth, $1$-LSI target $\pi$ under either $\varepsilon$-$(\beta, r)$-MGF error (for any
     $\varepsilon > 0$, $r > 0$ with $\beta \in (0, 2)$ or $\beta = 2, r < 1 / 18$) or
     $\varepsilon$-$L^p$ error (for any $\varepsilon > 0, p > 0$) (`thm_main_full_mgf`,
     `thm_main_full_lp`, `thm_main_full`, `thm_main`).
   - **Remark 1 (Section 2, lines 405–411)**: taking $R = C \sqrt{\log(1 / \varepsilon)}$ suffices
     for Proposition 1 and Corollary 1 as $\varepsilon \to 0$ (`remark_radius_sqrt_log`), whereas
     for any fixed separation $R$, the sum of $L^2$ score errors against $\mathcal{N}(0, 1)$ and
     $\mathcal{N}(R, 1)$ is bounded below by
     $(1 - \mathsf{TV}(\mathcal{N}(0, 1), \mathcal{N}(R, 1))) R^2 / 2 > 0$ (for $R \ne 0$), so the
     separation $R$ cannot remain independent of $\varepsilon$ as $\varepsilon \to 0$
     (`remark_pointwise_sq_sum_ge`, `remark_l2_error_sum_ge`,
     `remark_one_sub_totalVariation_pos`, `remark_no_fixed_radius_vanishing_l2`).

## Section-to-Module Mapping

| Paper Section | Module | Contents |
|:--- |:--- |:--- |
| Section 1 (*Introduction* & *Preliminaries*) | `Papers/arxiv-2607.19004/Preliminaries.lean` | `densityOf`, `negLogDensity`, `trueScore`, `IsLogSmooth`, `IsStronglyLogConcave`, `totalVariation`, Definition 1 (`SatisfiesLpError`), Definition 2 (`SatisfiesMGFError`), Lemma 1 (`lem_mgf_to_lp`), Jensen monotonicity, and univariate/multivariate Gaussian instances |
| Section 2 (*Lower Bounds*, eq. (2) & Lipschitz bounds) | `Papers/arxiv-2607.19004/ScoreConstruction.lean` | Smooth transition derivative bound $\theta'(t) \in [0, 2]$, cutoff $\chi(u) = \theta(3u - 1)$ (`scoreCutoff`), approximate scores `approxScore1D` and `approxScore`, $5$-Lipschitz continuity, and score-error support/magnitude bounds |
| Section 2 (*Lower Bounds*, Prop. 1, Cor. 1, Thms. 1–2, Remark 1) | `Papers/arxiv-2607.19004/LowerBounds.lean` | Gaussian tail bound $Q(1) < 1 / 6$, TV separation $> 2 / 3$, constructive radius choice for eq. (1), Proposition 1, Corollary 1, Theorem 2, Theorem 1, and Remark 1 |
| Root export | `Papers/arxiv-2607.19004.lean` | Public re-export of all paper modules |

## Fidelity Table

| Paper Item | Source Location | Lean Declaration | Module | Status | Carriers & Hypotheses | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| True score $\mathbf{s}_\pi := \nabla \log \pi$ | Sec. 1, lines 35 & 62 | `Papers.arxiv_2607_19004.trueScore` | `Preliminaries.lean` | Formalized | `Measure E` on any inner product space $E$ via `gradient` of `Real.log ∘ densityOf` | Closed-form evaluations proved for `gaussianReal m 1` and `multivariateGaussian m 1` |
| $L$-log-smoothness & $\mu$-strong log-concavity | Sec. 1, lines 39 & 63 | `Papers.arxiv_2607_19004.IsLogSmooth`, `Papers.arxiv_2607_19004.IsLogSmooth.lipschitzWith_trueScore`, `Papers.arxiv_2607_19004.IsStronglyLogConcave` | `Preliminaries.lean` | Formalized | `Measure E`, `LipschitzWith L (gradient (negLogDensity π))`, `StrongConvexOn Set.univ μ (negLogDensity π)` | Instantiated on $\mathcal{N}(m, 1)$ and $\mathcal{N}(\mathbf{m}, I_d)$ together with `Measure.LogSobolevInequality 1` |
| Total variation distance $\mathsf{TV}(\mu, \pi)$ | Sec. 1, line 61 | `Papers.arxiv_2607_19004.totalVariation` | `Preliminaries.lean` | Formalized | `tvDist μ π / 2` on `Measure α` | Includes $L^1$ density identity `totalVariation_withDensity_eq_half_integral_abs` and overlap identity `integral_min_withDensity_eq_one_sub_totalVariation` |
| Definition 1 ($L^p$ error) | Sec. 1, lines 66–70 | `Papers.arxiv_2607_19004.SatisfiesLpError` | `Preliminaries.lean` | Formalized | `s : E → E`, `π : Measure E`, `ε p : ℝ` | Pairs integrability of $\|\mathbf{s} - \mathbf{s}_\pi\|^p$ with $(\int \|\mathbf{s} - \mathbf{s}_\pi\|^p\,\mathrm{d}\pi)^{1/p} \le \varepsilon$ |
| Definition 2 (MGF error) | Sec. 1, lines 72–77 | `Papers.arxiv_2607_19004.SatisfiesMGFError` | `Preliminaries.lean` | Formalized | `s : E → E`, `π : Measure E`, `ε β r : ℝ` | Pairs integrability of $\exp(r \|\mathbf{s} - \mathbf{s}_\pi\|^\beta)$ with $(\frac{1}{r} \log \int \exp(r \|\mathbf{s} - \mathbf{s}_\pi\|^\beta)\,\mathrm{d}\pi)^{1/\beta} \le \varepsilon$ |
| Lemma 1 | Sec. 1, lines 82–91 | `Papers.arxiv_2607_19004.lem_mgf_to_lp`, `Papers.arxiv_2607_19004.satisfiesLpError_of_satisfiesMGFError_one` | `Preliminaries.lean` | Proved | `0 < ε`, `0 < p`, `[IsProbabilityMeasure π]` | Witnesses $\beta = 1 \in (0, 2)$ and $r = p / \varepsilon > 0$ via $x^p \le e^{-p + px}$ (`rpow_le_exp_neg_add_mul`) |
| Monotonicity of Definitions 1 & 2 in $p$ and $r$ | Sec. 1, line 93 | `Papers.arxiv_2607_19004.SatisfiesLpError.of_le_exponent`, `Papers.arxiv_2607_19004.SatisfiesMGFError.of_le_rate` | `Preliminaries.lean` | Proved | `0 < p ≤ q` (resp. `0 < β`, `0 < r₁ ≤ r₂`), `[IsProbabilityMeasure π]` | Proved via Jensen's inequality (`ConvexOn.map_integral_le`) on $[0, \infty)$ |
| Smooth cutoff $\chi(u) = \theta(3u - 1)$ and score $s_\varepsilon(x) = -x + R \chi(x / R)$ (eq. (2)) | Sec. 2, lines 328–340 | `Papers.arxiv_2607_19004.scoreCutoff`, `Papers.arxiv_2607_19004.approxScore1D`, `Papers.arxiv_2607_19004.approxScore`, `Papers.arxiv_2607_19004.lipschitzWith_approxScore1D`, `Papers.arxiv_2607_19004.lipschitzWith_approxScore` | `ScoreConstruction.lean` | Proved | Built on `Real.smoothTransition`; $R \ne 0$, `[NeZero d]` | Proves $\theta'(t) \in [0, 2]$, $s'_R(x) \in [-1, 5]$, global $5$-Lipschitz continuity, and exact score agreement on $(-\infty, R/3]$ and $[2R/3, \infty)$ |
| Radius choice for eq. (1) | Sec. 2, lines 323–325 & 389 | `Papers.arxiv_2607_19004.mgfErrorUpperBound`, `Papers.arxiv_2607_19004.exists_radius_bound_eps` | `LowerBounds.lean` | Proved | `0 < r`, `0 < ε`, `β ∈ Ioo 0 2 ∨ (β = 2 ∧ r < 1 / 18)` | Explicit constructive witness $R \ge 3 > 2$ satisfying eq. (1) |
| Proposition 1 | Sec. 2, lines 307–349 | `Papers.arxiv_2607_19004.prop_main_full_1d`, `Papers.arxiv_2607_19004.prop_main_full` | `LowerBounds.lean` | Proved | `β ∈ Ioo 0 2`, `0 < r`, `0 < ε`, `[NeZero d]` | Exhibits $\mathcal{N}(\mathbf{0}, I_d)$ and $\mathcal{N}(R \mathbf{e}_0, I_d)$ ($1$-log-smooth, $1$-strongly log-concave, $1$-LSI) and $5$-Lipschitz $\mathbf{s}_R$ with TV $> 2 / 3$ |
| Corollary 1 | Sec. 2, lines 385–390 | `Papers.arxiv_2607_19004.cor_small_r_1d`, `Papers.arxiv_2607_19004.cor_small_r` | `LowerBounds.lean` | Proved | `0 < r`, `r < 1 / 18`, `0 < ε`, `[NeZero d]` | Sub-Gaussian ($\beta = 2$) small-rate ($r < 1 / 18$) hard instance with TV $> 2 / 3$ |
| Theorem 2 & Theorem 1 | Sec. 1, lines 46–48 & Sec. 2, lines 392–401 | `Papers.arxiv_2607_19004.thm_main_full_mgf`, `Papers.arxiv_2607_19004.thm_main_full_lp`, `Papers.arxiv_2607_19004.thm_main_full`, `Papers.arxiv_2607_19004.thm_main` | `LowerBounds.lean` | Proved | `[NeZero d]`, score-oracle sampling map `A : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d))` | Rules out any score-oracle algorithm achieving $\mathsf{TV}(\mathcal{A}(\mathbf{s}), \pi) \le 1 / 3$ across $1$-log-smooth, $1$-LSI targets under MGF or $L^p$ error |
| Remark 1 ($R \approx \sqrt{\log(1/\varepsilon)}$ and fixed-radius $L^2$ lower bound) | Sec. 2, lines 405–411 | `Papers.arxiv_2607_19004.remark_radius_sqrt_log`, `Papers.arxiv_2607_19004.remark_pointwise_sq_sum_ge`, `Papers.arxiv_2607_19004.remark_l2_error_sum_ge`, `Papers.arxiv_2607_19004.remark_one_sub_totalVariation_pos`, `Papers.arxiv_2607_19004.remark_no_fixed_radius_vanishing_l2` | `LowerBounds.lean` | Proved | `0 < r`, `β ∈ Ioo 0 2 ∨ (β = 2 ∧ r < 1/18)`; `R : ℝ`, `s : ℝ → ℝ` with square-integrable score errors | Proves $R = C\sqrt{\log(1/\varepsilon)}$ suffices for eq. (1), $|s + x|^2 + |s + x - R|^2 \ge R^2 / 2$, the integrated lower bound $(1 - \mathsf{TV}(\mathcal{N}(0, 1), \mathcal{N}(R, 1))) R^2 / 2$, and impossibility of vanishing $L^2$ error at fixed $R \ne 0$ |

## Source & Attribution

- **Title**: *The Tractability Landscape of Sampling with Inexact Scores*
- **Authors**: Anming Gu, Kevin Tian, Hubert Yang, Yusong Zhu
- **Source**: [https://arxiv.org/abs/2607.19004](https://arxiv.org/abs/2607.19004) (`arXiv:2607.19004v1`); arXiv stat.ML (2026)
- **Copyright**: Copyright © 2026 Anming Gu, Kevin Tian, Hubert Yang, Yusong Zhu. Retained under the license below.
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license, the original work is provided "as-is" and "as-available", without representations or warranties of any kind.
- **Modification / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv-2607.19004.lean` and `Papers/arxiv-2607.19004/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint `arXiv:2607.19004v1`, translating its definitions, lemmas, propositions, corollaries, theorems, remarks, and proofs into Lean 4.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies permission to assert or imply that the original authors or attribution parties endorse this adaptation or its use.
