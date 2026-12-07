# Top Singular Value in Sum-Products of Random Matrices (`arXiv:2607.04047v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kevin Han Huang and Boris Hanin, *"Top Singular Value in Sum-Products of
Random Matrices"*, `arXiv:2607.04047v1`.

## Source & Attribution

- **Title**: *Top Singular Value in Sum-Products of Random Matrices*
- **Author(s)**: Kevin Han Huang, Boris Hanin
- **Copyright**: Copyright © 2026 Kevin Han Huang, Boris Hanin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.04047v1 (`arXiv:2607.04047v1`);
  arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, proposition, lemma, and corollary in `arXiv:2607.04047v1` (Sections 1–6) is
  formalized inside `namespace Papers.arxiv_2607_04047` and proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.
- One discrepancy in the literal first display of Proposition 10 is documented in
  [Formalization Notes](#formalization-notes), accompanied by a compiling Lean counterexample
  (`prop_nonuniform_CLT_crude_literal_counterexample`) and the repaired statement
  (`prop_nonuniform_CLT_crude_repaired_pos`, `prop_nonuniform_CLT_crude_repaired_neg`). All
  downstream results, including the second display of Proposition 10, Proposition 8, and
  Theorems 1 and 2, hold unconditionally as stated.

## Module & Section Mapping

| Paper Section / Result | Source Labels | Lean Module | Key Declarations (`Papers.arxiv_2607_04047`) |
| --- | --- | --- | --- |
| §1, §3 Model, top singular value, REM, phase transition, Derrida limit | `eq:model`, `eq:top:Lyapunov`, `eq:expression:beta`, `eq:limit`, `eq:REM:energy:defn`, `eq:REM:conj`, `eq:limit:Derrida` | `Defs.lean` | `IsSumProductModel`, `sumProductMeasure`, `sumProductMatrix`, `topSingularValue`, `topLyapunovExp`, `IsIIDLogChiSq`, `remBeta`, `remEnergy`, `remLogPartition`, `remLimitZ`, `remBarE`, `derridaLimit_consistency` |
| §2 Orthogonal invariance & product-norm chi-squared law (Lemma 3, eq. (7)) | `lem:vector:norm:to:chi:sq`, `eq:REM:first:derivation` | `OrthogonalInvariance.lean` | `measurePreserving_mul_right_sumProduct`, `identDistrib_sumProductMatrix_mul_right`, `ae_isUnit_det_truncProductMatrix`, `ae_isUnit_det_sumProductMatrix`, `lem_vector_norm_to_chi_sq`, `eq_REM_first_derivation` |
| §2 Reduction to REM (Lemmas 4–5, Corollary 6) | `lem:sup:to:pointwise`, `lem:Hanson:Wright`, `cor:log:Hanson:Wright` | `ReductionToREM.lean` | `lem_sup_to_pointwise_unnormalized`, `lem_sup_to_pointwise_linear`, `lem_sup_to_pointwise`, `lem_Hanson_Wright`, `cor_log_Hanson_Wright` |
| §4 Log-chi-squared moments & asymptotics (Lemma 9) | `lem:log:chi:sq` | `LogChiSqMoments.lean` | `lem_log_chi_sq`, `exists_integral_exp_abs_sub_div_sqrt_variance_logScaledChiSqLaw_le` |
| §3–4 Ultra-high temperature REM (Proposition 7) | `prop:ultrahot` | `UltrahighRegime.lean` | `prop_ultrahot_nonasymptotic`, `prop_ultrahot` |
| §5.1 Gaussian tail & Cramér moderate deviations | `sec:proof:moderate:cold` | `StdNormalTails.lean`, `CramerModerate.lean` | `stdNormalTail`, `cramer_moderate_deviation`, `cramer_moderate_deviation_iid_pos`, `cramer_moderate_deviation_iid_neg` |
| §5.1 Log-chi-squared moderate deviations (Proposition 10) | `prop:nonuniform:CLT:crude` | `LogChiSqModerateDev.lean` | `prop_nonuniform_CLT_crude_exp`, `prop_nonuniform_CLT_crude_repaired_pos`, `prop_nonuniform_CLT_crude_repaired_neg`, `prop_nonuniform_CLT_crude_literal_counterexample`, `prop_nonuniform_CLT_crude_pos_omega`, `prop_nonuniform_CLT_crude_neg_omega`, `prop_nonuniform_CLT_crude_bounded` |
| §5.2 Covering grid and deterministic Laplace sums | `sec:proof:moderate:cold` | `CoveringGrid.lean` | `remBinEndpointNeg`, `remBinEndpointPos`, `remBin`, `remEmpMeasure`, `remBinProb`, `remEventAEps`, `remLowerSum`, `remUpperSum` |
| §5.2 Bin concentration & exponent asymptotics (Lemmas 11–13) | `lem:ignore:I:plus`, `lem:conc:I:minus`, `lem:compute:P:e` | `ModerateColdBins.lean` | `lem_ignore_I_plus`, `lem_conc_I_minus`, `remDomIdx`, `remDeltaSharp`, `lem_compute_P_e` |
| §5.2, §3 Moderate-to-cold REM (Lemmas 14–15, Proposition 8) | `lem:I:minus:beta:smaller`, `lem:I:minus:beta:larger`, `prop:moderate:cold` | `ModerateColdRegime.lean` | `lem_I_minus_beta_smaller`, `lem_I_minus_beta_larger`, `prop_moderate_cold` |
| §6, §1 Main theorems (Theorems 1–2) & non-vacuity witnesses | `eq:final:ultrahot`, `eq:final:moderate:cold`, `thm:pointwise`, `thm:top:Lyapunov` | `MainResults.lean` | `eq_final_ultrahot`, `eq_final_moderate_cold`, `thm_pointwise`, `thm_top_Lyapunov`, `exists_ultrahot_sumProduct_witness`, `exists_high_temp_sumProduct_witness`, `exists_low_temp_sumProduct_witness` |

## Building

```bash
lake build
```

## Formalization Notes

Notes on discrepancies encountered during the Lean 4 formalization of Kevin Han Huang and Boris
Hanin, *"Top Singular Value in Sum-Products of Random Matrices"* (`arXiv:2607.04047v1`).

### 1. Missing $(1 + |x|)$ Factors in the First Display of Proposition 10

- **Source location**: `5_REM_moderate_proof.tex`, lines 17–37 (Proposition 10), and its proof in
  `51_REM_CLT_proof.tex`, lines 175–200 (`arXiv:2607.04047v1`).
- **Discrepancy**: The first two equations of Proposition 10 state that for some universal constant
  $a > 0$,
  $$\mathbb{P}(E_1 > x) = \Phi^c(x)\left(1 + O\!\left(\frac{1}{n} + \frac{N^{1/2}}{n^{3/2}} +
    \frac{1 + |x|^3}{\sqrt{N}}\right)\right) \qquad (0 \le x \le a N^{1/6}),$$
  and symmetrically for $\mathbb{P}(E_1 < x)$ with $\Phi(x)$ on $-a N^{1/6} \le x \le 0$.
  In the proof (`51_REM_CLT_proof.tex:166-190`), substituting
  $$\tilde{x} = \frac{1}{\sqrt{2n\,\mathrm{Var}[Y_{11}]}}\left(x + \sqrt{2n(N-1)}\left(
    \mathbb{E}[Y_{11}] + \frac{1}{2n}\right)\right)$$
  gives a shift $\tilde{x} - x = -\Theta(x / n) - \Theta(N^{1/2} / n^{3/2})$ (rather than
  $O(1/n + N^{1/2}/n^{3/2})$), and expanding $\Phi^c(\tilde{x}) / \Phi^c(x)$ multiplies this shift
  by the inverse Mills ratio $\phi(x) / \Phi^c(x) \asymp 1 + x$. Consequently, the log-ratio
  $\log(\Phi^c(\tilde{x}) / \Phi^c(x))$ is of order
  $x(1 + x)/n + (1 + x) N^{1/2} / n^{3/2}$, which can diverge even while
  $1/n + N^{1/2}/n^{3/2} + (1 + |x|^3)/\sqrt{N} \to 0$.
- **Lean counterexample**: `Papers.arxiv_2607_04047.prop_nonuniform_CLT_crude_literal_counterexample`
  in `Papers/arxiv_2607_04047/LogChiSqModerateDev.lean`. On the canonical ensemble
  `iidLogChiSqMeasure 1 (N k - 1) (n k)` with $n_k = k^6$, $N_k = k^{16} + 1$, and $x_k = k^2$,
  all scaling hypotheses ($n_k, N_k \to \infty$, $N_k = o(n_k^3)$, $x_k = o(N_k^{1/6})$,
  $x_k \ge 0$) hold and the literal error term
  $\frac{1}{n_k} + \frac{N_k^{1/2}}{n_k^{3/2}} + \frac{1 + |x_k|^3}{\sqrt{N_k}} \to 0$,
  yet $\mathbb{P}(E_1 > x_k) / \Phi^c(x_k) \to +\infty$, refuting the literal first display for
  every $a, C > 0$.
- **Repaired statement and downstream impact**: Restoring the missing factors yields the exact
  multiplicative error bound
  $$\left|\frac{\mathbb{P}(E_1 > x)}{\Phi^c(x)} - 1\right| \le C\left(\frac{1 + x^2}{n} +
    \frac{(1 + x) N^{1/2}}{n^{3/2}} + \frac{1 + x^3}{\sqrt{N}}\right)$$
  whenever $0 \le x \le a' N^{1/6}$ and $x^2/n + (1 + x) N^{1/2}/n^{3/2} \le 1$, and
  symmetrically for $\mathbb{P}(E_1 < x) / \Phi(x)$ on $-a' N^{1/6} \le x \le 0$
  (`prop_nonuniform_CLT_crude_exp`, `prop_nonuniform_CLT_crude_repaired_pos`,
  `prop_nonuniform_CLT_crude_repaired_neg` in `LogChiSqModerateDev.lean`).
  Because $x^2 / n + (1 + |x|) N^{1/2} / n^{3/2} = o(|x|)$ whenever $|x| = o(N^{1/6})$ and
  $N = o(n^3)$, the second display of Proposition 10 (`5_REM_moderate_proof.tex:39-70`) and all
  downstream results (Lemmas 11–15, Proposition 8, Theorem 1, and Theorem 2) remain completely
  valid as stated.
