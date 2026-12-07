# Formalization of *Aggregation with Exponential Weights is Optimal in Expectation* (`arXiv:2607.02247v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Paper**: Mikael Møller Høgsgaard, Patrick Rebeschini, and Tobias Wegel, *"Aggregation with Exponential Weights is Optimal in Expectation"*, `arXiv:2607.02247v1` (https://arxiv.org/abs/2607.02247).

None.

## Source & Attribution

- **Title**: *Aggregation with Exponential Weights is Optimal in Expectation*
- **Author(s)**: Mikael Møller Høgsgaard, Patrick Rebeschini, and Tobias Wegel
- **Source**: https://arxiv.org/abs/2607.02247 (`arXiv:2607.02247v1`, July 2, 2026)
- **Copyright**: Copyright © 2026 Mikael Møller Høgsgaard, Patrick Rebeschini, and Tobias Wegel, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2607_02247/` (re-exported by `Papers/arxiv_2607_02247.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from `arXiv:2607.02247v1`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, assumption, lemma, proposition, and theorem in `arXiv:2607.02247v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero open-conjecture hypotheses.

Given an abstract measurable space $(\mathcal{X}, \Sigma)$, a convex label set $\mathcal{Y} \subset \mathbb{R}$, an arbitrary Borel probability distribution $P$ on $(\mathcal{X} \times \mathcal{Y}, \Sigma \otimes \mathcal{B}(\mathcal{Y}))$, an i.i.d. sample $\mathbf{S} = (X_i, Y_i)_{i=1}^n \sim P^n$, and a finite dictionary $\mathcal{F} = \{f_1, \dots, f_M\}$ of measurable predictors $f_k : \mathcal{X} \to \mathcal{Y}$, the aggregation with exponential weights (AEW) estimator at temperature $T > 0$ achieves expected excess risk at most $T \log(M) / (n + 1)$ without any Bernstein condition whenever either:

1. $\ell : \mathcal{Y}^2 \to [0, \infty)$ is Borel-measurable, bounded by $B > 0$, $L$-Lipschitz in its first argument, and $\mu$-strongly convex in its first argument on $\mathcal{Y}$, and $(L^2 / T) \exp(B / T) \le \mu / 2$; or
2. $\ell(\widehat{y}, y) = (\widehat{y} - y)^2$ is squared loss on $\mathcal{Y} = [0, b]$ ($b > 0$) and $T \ge 4 b^2$ (yielding $4 \log(M) / (n + 1)$ at $T = 4$ on $[0, 1]$).

Matching lower bounds for squared loss on $[0, 1]$ establish first-order tightness as $M \to \infty$, minimax-rate suboptimality in expectation along any diverging temperature schedule $T_{n, M_n} \to \infty$ when $\log(M_n) / n \to 0$, and probability-one suboptimality at super-high temperatures $T \ge c_2 \sqrt{n} / \log n$.

## Section-to-Module Mapping

| Paper Section / Result (`EW_main.tex`, `arXiv:2607.02247v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2607_02247`) |
|:--- |:--- |:--- |
| §1 Setup, Assumption 1, AEW definition, & Lemma 3 | `Papers/arxiv_2607_02247/Defs.lean` | `sqLoss`, `IsBoundedLipStrongConvexLoss`, `isBoundedLipStrongConvexLoss_sqLoss`, `expectedRisk`, `sampleLaw`, `empiricalRisk`, `aewWeight`, `aewEstimator`, `tiltedWeight`, `aewWeight_removeNth_eq_tiltedWeight`, `sum_exp_neg_div_mul_le_inf'_add` |
| §2.1–§2.3 Exponential Tilting Inequalities: Lemma 1, Lemma 2, & §4 Discussion bound | `Papers/arxiv_2607_02247/Tilting.lean` | `loss_sum_le_sum_sub_variance_of_strongConvex`, `abs_exp_div_sub_exp_div_le`, `tiltedWeight_loss_le`, `sub_mul_exp_sq_div_le`, `tiltedWeight_sqLoss_le`, `tiltedWeight_sqLoss_le_of_nonneg`, `tiltedWeight_loss_le_exp_mul` |
| §1 & §2 Main Optimality Results: Proposition 3 & Theorem 1 | `Papers/arxiv_2607_02247/Optimality.lean` | `aew_leave_one_out_le`, `aew_sqLoss_leave_one_out_le`, `integral_expectedRisk_aewEstimator_eq_removeNth`, `integral_expectedRisk_aewEstimator_eq_avg_removeNth`, `aew_expected_risk_le`, `aew_sqLoss_expected_risk_le`, `aew_sqLoss_unit_expected_risk_le_four`, `exists_nontrivial_aew_intended_domain` |
| §1 & §3 Suboptimality Lower Bounds: Proposition 1 & Proposition 2 | `Papers/arxiv_2607_02247/LowerBounds.lean` | `aewLowerBoundFactor`, `aewLowerBoundFactor_mem_Icc`, `tendsto_aewLowerBoundFactor_atTop`, `exists_dict_prob_aew_excess_risk_ge`, `exists_gamma_aew_suboptimal_growing_temp`, `exists_seq_aew_suboptimal_in_expectation`, `exists_seq_aew_lower_bound_tendsto_one`, `exists_dict_prob_aew_suboptimal_super_high_temp` |
| Paper Umbrella | `Papers/arxiv_2607_02247.lean` | Public re-export of all four modules |
