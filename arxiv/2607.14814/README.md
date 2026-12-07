# Post Hoc Inference for Component Attribution in Multivariate Change-Point Detection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, attribution procedures, nonparametric MMD two-sample tests, and calibration lemmas from `arXiv:2607.14814v1`.

## Formalization Notes

### 1. Remark 7 (, Section 3.2, `03_methodes_noproof.tex:904–907`, `arXiv:2607.14814v1`)

#### Statement in source

In `arXiv:2607.14814v1` (`03_methodes_noproof.tex:904–907`), Remark 7 (*Practical behavior with multiple change-points*) states for $\kappa^\star > 2$:

> If a severe spacing violation occurs (i.e., $n_{\mathrm{det}} \cdot \underline{\Lambda}^{\mathrm{det}}_{\tau^{\star}} \leq \delta_{n_{\mathrm{det}}}$), one of the resulting test segments is mechanically left empty. As a natural consequence, the two-sample test cannot be executed, and the procedure defaults to retaining $H_0^{\phi}$.

#### Note

The global condition $n_{\mathrm{det}} \cdot \underline{\Lambda}^{\mathrm{det}}_{\tau^{\star}} \le \delta_{n_{\mathrm{det}}}$ on the true projected detection segmentation $\tau^{\star,\mathrm{det}}$ does not in general force either $S_{i_0}^{-,\mathrm{inf}}$ or $S_{i_0}^{+,\mathrm{inf}}$ to be empty, even when all standing assumptions as well as Assumption 3 (minimal coverage) and Assumption 4 ($d_\infty^{(1)}(\tau^{\star,\mathrm{det}}, \hat{\tau}^{\mathrm{det}}) \le \delta_{n_{\mathrm{det}}}$, $\widehat{\kappa}^{\mathrm{det}} = \kappa^\star > 2$) hold. Two distinct mechanisms prevent mechanical emptiness:

1. **Dependence on $\hat{\tau}^{\mathrm{det}}$ rather than $\tau^{\star,\mathrm{det}}$**: the hold-out test segments $S_{i_0}^{-,\mathrm{inf}}$ and $S_{i_0}^{+,\mathrm{inf}}$ are constructed from the estimated detection segmentation $\hat{\tau}^{\mathrm{det}}$, whose interior segment can be strictly longer than $n_{\mathrm{det}} \cdot \underline{\Lambda}^{\mathrm{det}}_{\tau^{\star}}$ while remaining within distance $\delta_{n_{\mathrm{det}}}$ of $\tau^{\star,\mathrm{det}}$.
2. **Boundary exclusion indicators**: when $i_0 - 1 = 0$ (respectively $i_0 + 1 = \kappa^\star$), the indicator $\mathbf{1}_{\{i_0 - 1 \neq 0\}}$ (respectively $\mathbf{1}_{\{i_0 + 1 \neq \kappa^\star\}}$) vanishes, so no exclusion margin is subtracted from a boundary segment even if that boundary segment attains $n_{\mathrm{det}} \cdot \underline{\Lambda}^{\mathrm{det}}_{\tau^{\star}} \le \delta_{n_{\mathrm{det}}}$ and $\hat{\tau}^{\mathrm{det}} = \tau^{\star,\mathrm{det}}$ exactly.

#### Lean counterexamples

Both mechanisms are formalized as compiling counterexamples on genuine `HoldoutSplit` and `Segmentation` carriers (`oddEvenSplit24` with $n = 24$, $n_{\mathrm{det}} = 12$, $q_{\mathrm{det}} = 1$, $\kappa = 3 > 2$) in [`Witnesses.lean`](Papers/arxiv_2607_14814/Witnesses.lean):

- `Papers.arxiv_2607_14814.holdout_remark7_counterexample_all_interior`: for $\tau^\star = (0, 8, 16, 24)$ (`witnessSeg`), $\tau^{\star,\mathrm{det}} = (0, 4, 8, 12)$ has $n_{\mathrm{det}} \cdot \underline{\Lambda}^{\mathrm{det}}_{\tau^{\star}} = 4 \le 4 = \delta_{n_{\mathrm{det}}}$, and $\hat{\tau}^{\mathrm{det}} = (0, 3, 9, 12)$ satisfies $d_\infty^{(1)}(\tau^{\star,\mathrm{det}}, \hat{\tau}^{\mathrm{det}}) = 1 \le 4$, yet **both** $S_{i_0}^{-,\mathrm{inf}}$ and $S_{i_0}^{+,\mathrm{inf}}$ are nonempty for **every** interior change-point $i_0 \in \{1, 2\}$ ($S_1^{-,\mathrm{inf}} = \{2, 4, 6\}$, $S_1^{+,\mathrm{inf}} = \{8\}$, $S_2^{-,\mathrm{inf}} = \{16, 18\}$, $S_2^{+,\mathrm{inf}} = \{20, 22\}$).
- `Papers.arxiv_2607_14814.holdout_remark7_counterexample_exact_est`: even under exact detection ($\hat{\tau}^{\mathrm{det}} = \tau^{\star,\mathrm{det}}$, $d_\infty^{(1)} = 0 \le 3 = \delta_{n_{\mathrm{det}}}$) on $\tau^\star = (0, 4, 20, 24)$ ($\tau^{\star,\mathrm{det}} = (0, 2, 10, 12)$, $n_{\mathrm{det}} \cdot \underline{\Lambda}^{\mathrm{det}}_{\tau^{\star}} = 2 \le 3$), at $i_0 = 1$ both $S_1^{-,\mathrm{inf}} = \{2, 4\}$ and $S_1^{+,\mathrm{inf}} = \{6, 8, 10, 12\}$ are nonempty.

#### Sharp amended statements

Mechanical emptiness holds when the spacing violation occurs on an **estimated, interior-adjacent** detection segment around the tested change-point $i_0$. These sharp sufficient conditions and the resulting conservative retention $T_{\alpha_1}^{\mathcal{Z},\mathrm{holdout}} = 0$ are proved in [`Holdout.lean`](Papers/arxiv_2607_14814/Holdout.lean):

- `Papers.arxiv_2607_14814.HoldoutSplit.holdoutLeftSegment_eq_empty_of_spacing_violation` and `Papers.arxiv_2607_14814.holdoutStat_eq_zero_of_left_spacing_violation`: if $1 < i_0 < \kappa$ and $\hat{\tau}^{\mathrm{det}}_{i_0} - \hat{\tau}^{\mathrm{det}}_{i_0 - 1} \le \delta_{n_{\mathrm{det}}}$, then $S_{i_0}^{-,\mathrm{inf}} = \emptyset$ and `holdoutStat = 0`.
- `Papers.arxiv_2607_14814.HoldoutSplit.holdoutRightSegment_eq_empty_of_spacing_violation` and `Papers.arxiv_2607_14814.holdoutStat_eq_zero_of_right_spacing_violation`: if $i_0 + 1 < \kappa$ and $\hat{\tau}^{\mathrm{det}}_{i_0 + 1} - \hat{\tau}^{\mathrm{det}}_{i_0} \le \delta_{n_{\mathrm{det}}}$, then $S_{i_0}^{+,\mathrm{inf}} = \emptyset$ and `holdoutStat = 0`.

## Source & Attribution

- **Title**: *Post Hoc Inference for Component Attribution in Multivariate Change-Point Detection*
- **Author(s)**: Dhia-Elhaq Ouerfelli, Sylvain Arlot, Kevin Bleakley, Patrick Pamphile
- **Copyright**: Copyright © 2026 Dhia-Elhaq Ouerfelli, Sylvain Arlot, Kevin Bleakley, Patrick Pamphile (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14814 (`arXiv:2607.14814v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms**: Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.
- **Formalized content**: All theoretical definitions, assumptions, lemmas, theorems, algorithms, and mathematical remarks of `arXiv:2607.14814v1`:
  - Section 2 & Appendices A.1, B.1: segmentation distances, minimal spacing, localization confidence intervals (Lemma 1), floor-difference bounds (Lemma 10), multivariate segmented time series, and generic level-`α₁` local two-sample tests.
  - Section 3.1 & Appendix A.2: Grid-based Two-Sample Testing (GTST), projected oracle grid containment (Lemma 2), computable length-threshold variant (Remark 3), grid cardinality bounds (Remark 4), Algorithm 1, and Type I error control at level `α₀ + α₁` (Theorem 3).
  - Section 3.2 & Appendices A.3–A.7: hold-out data-splitting attribution, minimal coverage (Assumption 3), detection projection operators `π⁻`/`π⁺` and projected true segmentation (Lemmas 4–6), total-series localization error bounds (Lemma 7), inference segment containment (Lemma 8), Algorithm 2, Type I error control at level `α₀ + α₁` (Theorem 9), single change-point level `α₁` (Remark 6), and sharp amended conditions for mechanical segment emptiness under severe spacing violations (Remark 7; see `## Formalization Notes`).
  - Section 3.3: shared-localization block-wise FWER bounds `α₀ + 2α₁` and `α₀ + Lα₁` for GTST (exact and computable) and hold-out, Bonferroni scaling, and a bivariate dependence-shift witness whose coordinate marginals are both invariant (Remarks 8–9).
  - Section 4.1: oracle baseline test (level `α₁`) and naive baseline test together with a concrete counterexample exhibiting post-detection Type I error strictly exceeding `α₁` (`7/16 > 1/4`).
  - Section 4.2 & Appendix A.8: population and biased empirical MMD in the canonical Kolmogorov RKHS, a first-principles proof of Gretton et al. (2012) Theorem 7 via bounded-differences concentration, validity of the theoretical-threshold MMD test (Section 4.2.1), and finite-sample validity of exact and Monte Carlo permutation MMD tests (Section 4.2.2, Remark 10, Romano and Wolf 2005).
  - Section 4.3 & Appendix C: infimum-of-implications equals supremum-of-minima characterization of `C_{0,\sup}` (Lemma 12, Appendix C.4), KCP penalty and Garreau–Arlot constant equivalences, `C_{0,\sup} ≤ 148`, plug-in calibration formulas (`\widehat{\underline{\Delta}}^2`, `\delta_n`, `\eta`), and positive-semidefiniteness of the Gaussian RBF, Laplace, linear, and degree-2 polynomial kernels.
  - Non-degenerate 5-dimensional multivariate Gaussian witnesses (`κ = 3`, `n = 24`, odd/even split `n_det = 12`, Gaussian RBF kernel) instantiating all custom structures and headline theorems, plus counterexamples to the literal global condition stated in Remark 7.
- **Explicit scope boundaries**: The numerical Monte Carlo simulation experiments, plots, and tables (Sections 4.3.2–4.3.3, Appendix C.2–C.3, Appendix D) and the household electricity consumption case study (Section 4.4) are empirical studies outside the scope of theorem proving. Likewise, the externally cited kernel change-point detection theorem of Garreau and Arlot (2018, Theorem 3.1, quoted as Theorem 11 in Appendix C.1 to motivate the constant `148`) is not reproved; all algebraic equivalences, quantile inequalities, and the bound `C_{0,\sup} ≤ 148` conditioned on that theorem's tail bound are formalized in `Calibration.lean`.

## Module Structure

| Paper Section / Appendix | Formalized Results | Lean Module |
|---|---|---|
| Sec. 2, App. A.1, App. B.1 | Assumptions 1–2, Lemma 1 (`lem:IC`), Lemma 10 (`lem:partentiere`), `SegmentedTimeSeries`, `IsLevelTwoSampleTest` | [`Background.lean`](Papers/arxiv_2607_14814/Background.lean) |
| Sec. 3.1, App. A.2 | Lemma 2 (`lem:theorM1_bis`), Remarks 3–4, Algorithm 1 (`algo:gtst`), Theorem 3 (`thm:GTST`) | [`GTST.lean`](Papers/arxiv_2607_14814/GTST.lean) |
| Sec. 3.2, App. A.3–A.7 | Assumptions 3–5, Lemmas 4–8, Algorithm 2 (`algo:holdout`), Theorem 9 (`thm:Hold-out`), Remarks 6–7 (repaired) | [`Holdout.lean`](Papers/arxiv_2607_14814/Holdout.lean) |
| Sec. 4.2, App. A.8 | Population & empirical MMD, Gretton et al. (2012) Thm. 7 tail bound, theoretical-threshold MMD test, exact & Monte Carlo permutation MMD tests (Remark 10) | [`MMD.lean`](Papers/arxiv_2607_14814/MMD.lean) |
| Sec. 3.3, Sec. 4.1 | Shared-localization block-wise FWER (`α₀ + 2α₁`, `α₀ + Lα₁`), joint-shift witness (Remarks 8–9), oracle test (`≤ α₁`), naive test failure counterexample (`7/16 > 1/4`) | [`Experiments.lean`](Papers/arxiv_2607_14814/Experiments.lean) |
| Sec. 4.3, App. C | Lemma 12 (`lem:C_0_sup`, App. C.4), KCP penalty & Garreau–Arlot SNR equivalence, `C_{0,\sup} ≤ 148`, plug-in calibration formulas, Gaussian/Laplace/linear/poly-2 kernels | [`Calibration.lean`](Papers/arxiv_2607_14814/Calibration.lean) |
| Intended-domain witnesses & formalization notes counterexamples | 5D multivariate Gaussian model (`κ = 3, n = 24`, odd/even split `n_det = 12`, Gaussian RBF MMD tests) instantiating all headline theorems, plus Remark 7 counterexamples | [`Witnesses.lean`](Papers/arxiv_2607_14814/Witnesses.lean) |
| Umbrella export | Public re-export of all modules | [`../arxiv-2607.14814.lean`](Papers/arxiv_2607_14814/) |
