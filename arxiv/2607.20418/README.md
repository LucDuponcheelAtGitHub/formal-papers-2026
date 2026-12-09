# Pure-DP Statistical Query Release at the Conjectured Square-Root Rate

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jack Fitzsimons, *Pure-DP Statistical Query Release at the Conjectured
Square-Root Rate* (`arXiv:2607.20418`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Pure-DP Statistical Query Release at the Conjectured Square-Root Rate*
- **Author(s)**: Jack Fitzsimons
- **Copyright**: Copyright © 2026 Jack Fitzsimons (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.20418 (`arXiv:2607.20418`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all 12 numbered theorems, propositions, and lemmas of `arXiv:2607.20418`
in `namespace Papers.arxiv_2607_20418`, exported through `Papers/arxiv_2607_20418.lean`:

- **Theorem 1.1 (`pureDP_statistical_query_release_linf`, `pureDP_statistical_query_release_linf_sup`)**:
  For every finite nonempty universe `D`, finite nonempty query family `Q` with
  `q : Q → D → [-1, 1]`, database size `n ≥ 1`, and privacy parameter `ε > 0`, there exists a
  finite-support pure `ε`-differentially private mechanism `M : (Fin n → D) → PMF (Q → ℝ)`
  satisfying
  $$\sup_{x \in D^n} \mathbb{E}\bigl[\|M(x) - F(x)\|_\infty\bigr] \le 129\, e \min\Bigl\{1, \sqrt{\frac{\log(2|D|)\log(2|Q|)}{\varepsilon n}}\Bigr\}.$$
- **Theorem 1.2 (`pureDP_statistical_query_release_l2`, `pureDP_statistical_query_release_l2_sup`)**:
  Under the same hypotheses, there exists a finite-support pure `ε`-differentially private
  mechanism `M₂ : (Fin n → D) → PMF (Q → ℝ)` achieving the normalized Euclidean rate
  $$\sup_{x \in D^n} \frac{1}{\sqrt{|Q|}}\,\mathbb{E}\bigl[\|M_2(x) - F(x)\|_2\bigr] \le 62\, e \min\Bigl\{1, \sqrt{\frac{\log(2|D|)}{\varepsilon n}}\Bigr\}.$$

Both mechanisms are proved pure `ε`-differentially private against `Cslib.Privacy.DifferentiallyPrivate`
with `Cslib.Privacy.HammingAdjacent` and accompanied by concrete non-vacuity witnesses
(`pureDP_statistical_query_release_linf_nonvacuous`,
`pureDP_statistical_query_release_l2_nonvacuous`).

## Module Map

| Module | Paper Section | Contents |
| --- | --- | --- |
| `Papers/arxiv_2607_20418.lean` | Umbrella | Publicly re-exports all six submodules |
| `Papers/arxiv_2607_20418/AnalyticTools.lean` | Section 2, Appendix A | Finite-space expectation / `L_p` norms, Jensen / Hölder / Hoeffding helpers, Lemmas A.1–A.4 |
| `Papers/arxiv_2607_20418/PMWTranscript.lean` | Section 3 | Signed selection-only PMW transcript, Propositions 3.1 and 3.2, base error bound `α₀` |
| `Papers/arxiv_2607_20418/Envelope.lean` | Sections 4 & 7 | Transcript-envelope mechanism, pure `ε`-DP (Proposition 4.1), dyadic blocking (Lemma 7.1) |
| `Papers/arxiv_2607_20418/MaureyBall.lean` | Sections 5 & 6 | Row-move Maurey family, likelihood Maurey bound (Lemma 5.1), integer moments (Lemma 6.1), ball bounds |
| `Papers/arxiv_2607_20418/MainLInf.lean` | Section 8, Section 1 | `ℓ_∞` parameter selection, nontrivial-regime utility, Theorem 1.1 and non-vacuity witness |
| `Papers/arxiv_2607_20418/EuclideanRate.lean` | Section 9, Section 1 | Uniform-query privately signed PMW transcript, `tanh` inequality, Theorem 1.2 and witness |

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2607_20418.*`) | Module |
| --- | --- | --- | --- |
| Theorem 1.1 (`thm:main`) | `main.tex:266–279` | `pureDP_statistical_query_release_linf`, `pureDP_statistical_query_release_linf_sup` | `MainLInf.lean` |
| Theorem 1.2 (`thm:main-l2`) | `main.tex:281–293` | `pureDP_statistical_query_release_l2`, `pureDP_statistical_query_release_l2_sup` | `EuclideanRate.lean` |
| Proposition 3.1 (`prop:transcript-renyi`) | `main.tex:727–740` | `pmw_transcript_renyiDiv_le` | `PMWTranscript.lean` |
| Proposition 3.2 (`prop:robust-utility`) | `main.tex:784–799` | `pmw_robust_utility_l2_le`, `pmw_center_l2_le`, `pmw_surrogate_expect_le` | `PMWTranscript.lean` |
| Proposition 4.1 (`prop:envelope-privacy`) | `main.tex:901–905` | `envelopePMF_differentiallyPrivate`, `envelopeMechanism_differentiallyPrivate` | `Envelope.lean` |
| Lemma 5.1 (`lem:likelihood-maurey`) | `main.tex:969–979` | `pmw_likelihood_maurey_le` | `MaureyBall.lean` |
| Lemma 6.1 (`lem:integer-likelihood-moment`) | `main.tex:1088–1098` | `pmw_integer_likelihood_moment_le`, `pmw_ball_mass_le`, `pmw_ball_loss_le` | `MaureyBall.lean` |
| Lemma 7.1 (`lem:blocked-shell-sum`) | `main.tex:1370–1387` | `blockWeight_le`, `sum_blockWeight_le`, `sum_mul_blockWeight_le`, `envelopePMF_expect_le_of_ball_bound` | `Envelope.lean` |
| Section 9 (`sec:l2`, eqs. (9.2)–(9.14)) | `main.tex:1528–1701` | `sum_l2SignProb_mul_signVal`, `sq_div_24_sub_le_mul_tanh`, `l2_robust_utility_sq_le`, `l2_integer_likelihood_moment_le`, `l2_likelihood_maurey_le`, `l2_ball_mass_le`, `l2_ball_loss_le`, `l2_nontrivial_utility_le` | `EuclideanRate.lean` |
| Lemma A.1 (`lem:bounded-lr`) | `main.tex:1817–1832` | `bounded_lr_renyiDiv_le`, `bounded_lr_adaptiveComposition_renyiDiv_le` | `AnalyticTools.lean` |
| Lemma A.2 (`lem:hedge`) | `main.tex:1864–1875` | `hedge_regret_le` | `AnalyticTools.lean` |
| Lemma A.3 (`lem:softmax-gap`) | `main.tex:1893–1904` | `softmax_gap_tail_le`, `softmax_gap_l2_le` | `AnalyticTools.lean` |
| Lemma A.4 (`lem:renyi-max`) | `main.tex:1922–1938` | `renyi_max_sum_le` | `AnalyticTools.lean` |

## Upstream Declarations Reused

- **Differential privacy & Rényi divergence (`CslibFrontier`)**:
  - `Cslib.Privacy.DifferentiallyPrivate` (`CslibFrontier.Privacy.DifferentialPrivacy.Basic`)
  - `Cslib.Privacy.HammingAdjacent` (`CslibFrontier.Privacy.DifferentialPrivacy.Hamming`)
  - `Cslib.Probability.PMF.renyiDiv`, `Cslib.Probability.PMF.renyiMoment` (`CslibFrontier.Probability.Renyi`)
  - `Cslib.Privacy.renyiDiv_le_of_le_mul` (`CslibFrontier.Privacy.DifferentialPrivacy.PrivacyLoss`)
  - `Cslib.Privacy.adaptiveComposition` (`CslibFrontier.Privacy.DifferentialPrivacy.Composition`)
  - `Cslib.Privacy.RenyiDifferentiallyPrivate.adaptiveComposition` (`CslibFrontier.Privacy.DifferentialPrivacy.Renyi`)
  - `Cslib.Probability.PMF.sum_mul_exp_sub_mean_le` (`CslibFrontier.Probability.HoeffdingStep`)
  - `Real.tanh_le_self`, `Real.tanh_half_eq_exp_sub_one_div` (`CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic`)
- **Probability, Hamming distance & analysis (`Mathlib`)**:
  - `PMF`, `PMF.ofFintype`, `PMF.map`, `PMF.pure`, `hammingDist`, `Real.inner_le_Lp_mul_Lq_of_nonneg`, `convexOn_rpow`, `strictConcaveOn_log_Ioi`, `Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`, `Real.log_two_gt_d9`.

## Related formalizations

- [https://doi.org/10.5281/zenodo.21836931](https://doi.org/10.5281/zenodo.21836931) — Independent Lean artifact on Zenodo (Lean 4 Artifact for Pure-DP Statistical Query Release at the Conjectured Square-Root Rate) related to arXiv:2607.20418.
