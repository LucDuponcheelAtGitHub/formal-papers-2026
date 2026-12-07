# A Sharp Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hubeyb Gurdogan** and **Georg Menz**, *A Sharp Signal-to-Noise Threshold
for Quasi-Maximum Likelihood Breakpoint Estimation* (`arXiv:2609.12271`), inside
`namespace Papers.arxiv_2609_12271`.

## Formalization Notes

Source: Hubeyb Gurdogan, Georg Menz, *A Sharp Signal-to-Noise Threshold for Quasi-Maximum
Likelihood Breakpoint Estimation*, `arXiv:2609.12271`, `main.tex`.

### 1. Boundary Equality in the Ridge Calibration Displays of Remark `rem:ridge_regularization_and_SNR` (`main.tex` L508–511 and L525–528)

#### Compiled Source Statement
In Remark `rem:ridge_regularization_and_SNR` (`main.tex`,
lines 508–511 and lines 525–528), the manuscript states:

1. Under `(A3*)` ($\Delta_{\mathrm{between}} > \Delta_{\mathrm{within}}$), Assumption `(A3)`
   ($\Delta_{\mathrm{between}} > \frac{M + \varepsilon}{m + \varepsilon}\,\Delta_{\mathrm{within}}$)
   holds for
   $$\varepsilon \ge \max\left\{0,\,
     \frac{M\,\Delta_{\mathrm{within}} - m\,\Delta_{\mathrm{between}}}
          {\Delta_{\mathrm{between}} - \Delta_{\mathrm{within}}}\right\}.$$
2. Under `(A4*)`
   ($\Delta_{\mathrm{between}} > \frac{1}{2\sqrt{\theta(1-\theta)}}\,\Delta_{\mathrm{within}}$),
   Assumption `(A4)`
   ($\Delta_{\mathrm{between}} > \frac{1}{2\sqrt{\theta(1-\theta)}}\,
     \frac{M + \varepsilon}{m + \varepsilon}\,\Delta_{\mathrm{within}}$)
   holds for
   $$\varepsilon \ge \max\left\{0,\,
     \frac{M\,\Delta_{\mathrm{within}} - 2\sqrt{\theta(1-\theta)}\,m\,\Delta_{\mathrm{between}}}
          {2\sqrt{\theta(1-\theta)}\,\Delta_{\mathrm{between}} - \Delta_{\mathrm{within}}}\right\}.$$

#### Mathematical Note and Counterexample
Assumptions `(A3)` (`main.tex` L418–420) and `(A4)` (`main.tex` L422–425) are strict inequalities.
Whenever the fraction inside $\max\{0, \dots\}$ is nonnegative, setting $\varepsilon$ equal to that
fraction clears the denominator to give exact equality between the two sides rather than the strict
inequality required by `(A3)` or `(A4)`.

Concretely, consider the deterministic three-level scalar time series `sharpSeries (1 / 5) 1 2` from
Proposition `prop:sharp-A4-fixed-theta` (`main.tex` L738–746) at $\theta = \frac{1}{5}$, $K = 1$,
and $r = 2$. Here $2\sqrt{\theta(1-\theta)} = \frac{4}{5}$, $M = 1 + K + r = 4$, $m = 1$,
$\Delta_{\mathrm{within}}(\theta) = 1$, and $\Delta_{\mathrm{between}}(\theta) = 2$, so `(A1)`,
`(PD)`, `(A3*)` ($2 > 1$), and `(A4*)` ($2 > \frac{5}{4}$) all hold simultaneously:

- For `(A3*)` $\implies$ `(A3)`, the displayed threshold is
  $\max\left\{0, \frac{4 \cdot 1 - 1 \cdot 2}{2 - 1}\right\} = 2$, and at $\varepsilon = 2$ one has
  $\frac{M + \varepsilon}{m + \varepsilon}\,\Delta_{\mathrm{within}} = \frac{6}{3}\cdot 1 = 2 =
  \Delta_{\mathrm{between}}$, so `(A3)` does not hold (`not_hasWeakSignalSep_at_ridge_threshold` in
  `Papers/arxiv_2609_12271/Sharpness.lean`, paired with
  `hasOptWeakSignalSep_counterexample_series`).
- For `(A4*)` $\implies$ `(A4)`, the displayed threshold is
  $\max\left\{0, \frac{4 \cdot 1 - (4/5)\cdot 1 \cdot 2}{(4/5)\cdot 2 - 1}\right\} = 4$, and at
  $\varepsilon = 4$ one has
  $\frac{1}{2\sqrt{\theta(1-\theta)}}\,\frac{M + \varepsilon}{m + \varepsilon}\,
  \Delta_{\mathrm{within}} = \frac{5}{4}\cdot\frac{8}{5}\cdot 1 = 2 = \Delta_{\mathrm{between}}$,
  so `(A4)` does not hold (`not_hasAposterioriSignalSep_at_ridge_threshold` in
  `Papers/arxiv_2609_12271/Sharpness.lean`, paired with
  `hasOptAposterioriSignalSep_counterexample_series`).

#### Sharp Amended Statement
In `Papers/arxiv_2609_12271/Assumptions.lean`, both implications are proved in their exact sharp
forms:

- Strict inequality $\varepsilon > \max\{0, \dots\}$ always suffices under `(A1)` and `(A3*)` /
  `(A4*)` (`hasWeakSignalSep_of_hasOptWeakSignalSep_of_lt` and
  `hasAposterioriSignalSep_of_hasOptAposterioriSignalSep_of_lt`).
- When the numerator is strictly negative ($M\,\Delta_{\mathrm{within}} - m\,\Delta_{\mathrm{between}} < 0$,
  respectively $M\,\Delta_{\mathrm{within}} - 2\sqrt{\theta(1-\theta)}\,m\,\Delta_{\mathrm{between}} < 0$),
  every $\varepsilon \ge 0$ (including $\varepsilon = 0$) suffices
  (`hasWeakSignalSep_of_hasOptWeakSignalSep_of_neg` and
  `hasAposterioriSignalSep_of_hasOptAposterioriSignalSep_of_neg`).

## Source & Attribution

- **Title**: *A Sharp Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation*
- **Author(s)**: Hubeyb Gurdogan, Georg Menz
- **Copyright**: Copyright © 2026 Hubeyb Gurdogan, Georg Menz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12271 (`arXiv:2609.12271v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Every mathematical definition, assumption, lemma, proposition, theorem, corollary,
  and analytical remark in `main.tex` (`arXiv:2609.12271`) is
  formalized, including the exact parameters of the inline TikZ optimality plot
  (`fig:illustration_optimality`). Empirical simulation/equity figures (`fig:intro_qml_demo`,
  `fig:intro_inhomogeneous_lln`, `fig:boundary_ridge`, `fig:gfc_smoothness`) and the ancillary
  Python script map in Appendix `sec:code` are non-theorem illustrations outside mathematical scope.
- **Statement discrepancies**: One boundary-equality note in the displayed ridge thresholds of
  Remark `rem:ridge_regularization_and_SNR` (`main.tex` L508–511 and L525–528) is documented in
  `## Formalization Notes` alongside compiling counterexamples and sharp repaired implications.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2609_12271/Defs.lean` | Straddling observation window (`ass:generating_data`), linear signal space (`def:signal_separation_space`, `rem:data_driven_signal_space`), macroscopic blocks and block additivity (`lem:block_additivity`), empirical block second moments, spectral ceiling/floor and separation invariants (`def_singal_and_noise`), dominant breakpoint uniqueness (`def:pathwise_breakpoint`, `lem:unique_breakpoint`), regularized QML objective and candidate grids (`def:qml_objective_function`), and population targets (`def:population_targets`). |
| `Papers/arxiv_2609_12271/Assumptions.lean` | Signal-to-noise assumptions `(A1)`–`(A5)`, `(PD)`, `(A3*)`, `(A4*)`, empirical block spectral-norm bounds (`lem:opnorm_Sigma_ab`), SLLN identities and implication chain (`rem:assumptions_as_signal_to_noise_ratios`), and sharp ridge calibration (`rem:ridge_regularization_and_SNR`). |
| `Papers/arxiv_2609_12271/LogDetGap.lean` | Quantitative two-sided Jensen gap for `log det` on SPD matrices (`lem:jensen_gap_logdet`), Lipschitz bound for `log det` (`lem:lipischitz_log_det`), and exact Gaussian block-model profile log-likelihood (`rem:interpretation_qml_objective_function`). |
| `Papers/arxiv_2609_12271/Sharpness.lean` | Deterministic three-level series and exact block limits, global threshold optimality (`prop:sharp-A4-fixed-theta`, `rem:sharp-A4-fixed-theta`), verification of `fig:illustration_optimality` at `(θ, K, r, ε) = (3/10, 1, 21/20, 1/10)`, boundary-equality counterexamples for `rem:ridge_regularization_and_SNR`, and a non-SLLN finite-SNR witness. |
| `Papers/arxiv_2609_12271/WindowStability.lean` | Modulus of continuity for empirical block second moments (`lem:modcont_cov`), short-window vanishing boundary energy (`lem:boundary_energy`), ridge endpoint log-det control (`lem:boundary_logdet`), sequential stability of `J_n` (`lem:seq_continuity_J`), and macroscopic endpoint block stability (`lem:endpoint_large_block`). |
| `Papers/arxiv_2609_12271/QmlLipschitz.lean` | Quantitative interior Lipschitz bounds for `J_n` and `J_∞`, uniform Lipschitz defect decay, and sequential Lipschitz stability (`lem:Lipschitz_J`). |
| `Papers/arxiv_2609_12271/ClassicalConsistency.lean` | Piecewise strict concavity and cusp separation of `J_∞`, uniform convergence of `J_n` to `J_∞` on `fullGrid n` (`ε > 0`) and `trimmedGrid n δ` (`ε = 0`), and consistency of trimmed and untrimmed QML estimators under `(A2)` (`thm:classical_QML_consistency`). |
| `Papers/arxiv_2609_12271/RobustConsistency.lean` | Left/right cusp contrast functions and geometric centering factor (`subsec:heuristic-eps`, `rem:centering_bias`), two-Jensen-gap decomposition of `J_n(ν) - J_n(θ)`, explicit local and global asymptotic cusps under `(A3)` and `(A4)`, and trimmed/untrimmed QML consistency under finite SNR (`thm:QML-robust`). |
| `Papers/arxiv_2609_12271/NoRateCounterexample.lean` | Centered empirical covariance rank-one and Huygens–Steiner identities (`rem:second_moment_vs_covariance`), three-segment series with genuine breaks but no dominant breakpoint, shifting-jump counterexample ruling out convergence rates under qualitative `(A2)` (`rem:no_rate`), and a 2D non-commuting straddling-window SLLN witness (`ass:generating_data`). |
| `Papers/arxiv_2609_12271/FactorModel.lean` | Regime-switching pervasive factor model (`def:pervasive_factor_model`), leading-eigenframe PCA score extraction, assumptions `(F1)`–`(F4)` (`ass:assumptions_factor`), automatic positivity of pervasive rank `q`, financial all-ones pervasive scaling (`rem:pervasive_scale`), operator Cauchy–Schwarz, and macroscopic signal/cross-moment estimates. |
| `Papers/arxiv_2609_12271/FactorProjection.lean` | Order-`p` global signal eigengap, Yu–Wang–Samworth Davis–Kahan projection consistency, pervasive projection tail vanishing, and projected signal separation (`prop:projected_slln_factor`). |
| `Papers/arxiv_2609_12271/FactorConsistency.lean` | HDHSS consistency of untrimmed QML breakpoint estimation in pervasive factor models (`thm:qml_consistency_factor`), working-rank overestimation consistency and underestimation regime collapse (`rem:estimating_rank`), and an HDHSS factor-correlated error non-vacuity witness. |
