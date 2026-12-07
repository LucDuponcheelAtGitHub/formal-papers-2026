# Parametric ROC Analysis and Optimal Cutoff Selection under Scale Mixtures of Skew-Normal Distributions (`arXiv:2605.07829v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical framework, optimality criteria, and asymptotic inference results of Renato de Paula, Helena Mouriño, and Tiago Dias Domingues (*"Parametric ROC Analysis and Optimal Cutoff Selection under Scale Mixtures of Skew-Normal Distributions: A Decision-Theoretic Framework with Asymptotic Inference"*, `arXiv:2605.07829v1`).

## Formalization Notes

Source paper: Renato de Paula, Helena Mouriño, Tiago Dias Domingues, *"Parametric ROC Analysis and Optimal Cutoff Selection under Scale Mixtures of Skew-Normal Distributions: A Decision-Theoretic Framework with Asymptotic Inference"*, `arXiv:2605.07829v1` (`main.tex`).

None.

## Source & Attribution

- **Title**: *Parametric ROC Analysis and Optimal Cutoff Selection under Scale Mixtures of Skew-Normal Distributions: A Decision-Theoretic Framework with Asymptotic Inference*
- **Author(s)**: Renato de Paula, Helena Mouriño, Tiago Dias Domingues
- **Copyright**: Copyright © 2026 Renato de Paula, Helena Mouriño, Tiago Dias Domingues (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.07829 (`arXiv:2605.07829v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Scope**: All mathematical definitions, constructions, propositions, theorems, and proofs in Sections 2–5 (`\label{sec:smsn}`, and `\label{sec:cutoff}`) of `main.tex` (`arXiv:2605.07829v1`) are formalized. Reusable background on scale mixtures of skew-normal (SMSN) distributions, the Azzalini–Capitanio skew-$t$ distribution, and skew-normal location-shift monotone likelihood ratio (MLR) is placed in `PaperLib.Probability.Distributions.SkewNormalMixture`.
- **Non-Theorem Empirical Content**: Sections 6 and 7 present Monte Carlo simulation tables and an empirical SARS-CoV-2 serological data analysis in R. Those empirical studies are outside theorem formalization, while the underlying mathematical properties illustrated by them (such as admissible-interval sign-change bracketing, ROC tangent slopes equal to the cost-prevalence ratio in Figure `\ref{fig:rbd-roc-tangents}`, and scenario cutoff ordering under MLR) are proved in `RocAndCutoff.lean` and `SmsnModel.lean`.

## Module Map

| Module | Contents | Key Source Anchors |
|:--- |:--- |:--- |
| `PaperLib.Probability.Distributions.SkewNormalMixture` | SMSN densities/laws (`smsnPDFReal`, `smsnMeasure`), Azzalini–Capitanio skew-$t$ (`skewTMeasure`), stochastic representations, SN/Gaussian/Student-$t$ reductions, inverse Mills' ratio decrease, and skew-normal location-shift MLR | Section 2 (`\label{sec:smsn}`, `\eqref{eq:smsn_density}`), Remark `\ref{rem:mlr-sm-sn}` |
| `Papers.arxiv_2605_07829.Defs` | Joint parameter spaces (`joinParams`, `projGroup0`, `projGroup1`), `decisionRule`, `fpf`, `tpf`, `sensitivity`, `specificity`, `rocCurve`, `likelihoodRatio`, `youdenIndex`, `rocIntegralAuc`, `trapezoidalAucApprox`, `misclassificationRisk`, `optimalCutoffSet`, `estimatingFunction`, `asymptoticCutoffVariance`, `separateGroupCovMatrix`, `waldConfidenceInterval` | Sections 3–5 (`\eqref{eq:decision-rule}`, `\eqref{eq:fpf-tpf}`, `\eqref{eq:se-sp}`, `\eqref{eq:roc-smsn}`, `\eqref{eq:youden-index}`, `\eqref{eq:risk}`, `\eqref{eq:estimating-eq}`, `\eqref{eq:variance}`, `\eqref{eq:sigma-sep}`, `\eqref{eq:ci}`) |
| `Papers.arxiv_2605_07829.RocAndCutoff` | Quantile inversion, ROC tangent-slope identity, Youden optimality condition, Bamber's AUC theorem, $O(h^{-2})$ trapezoidal error bound, Propositions 5.2, 5.3, and 5.7, and cutoff monotonicity in `costPrevRatio` | Section 4 (`\eqref{eq:roc-slope}`, `\eqref{eq:youden-condition}`), Sections 5.1–5.4 (`\label{prop:existence}`, Remarks `\ref{rem:auc-connection}`, `\ref{rem:roc-geometry}`) |
| `Papers.arxiv_2605_07829.LocalRegularity` | Euclidean gradient `gradTheta`, local $C^1$ implicit cutoff branch and uniqueness on a connected open ball (Theorem 5.5), block gradient/variance expansion, and $O_p(a_n)$ / $o_p(a_n)$ stochastic order calculus | Section 5.4, Section 5.7 (`\label{rem:stochastic-order}`, `\eqref{eq:gradient-cstar}`), Prop. 5.14 block expansion |
| `Papers.arxiv_2605_07829.SmsnModel` | Unconstrained SN (`Fin 3`) and ST (`Fin 4`) parametrisations (`snParamEquiv`, `stParamEquiv`), SMSN/SN/ST ROC slope and AUC specializations, joint $C^\infty$/$C^1$ smoothness, non-Gaussian skew-normal MLR, and unbounded bracketing | Section 2.2 (`\eqref{eq:parametrisation}`), Sections 4–5 SMSN instantiations, Remark `\ref{rem:mlr-sm-sn}` |
| `Papers.arxiv_2605_07829.YoudenAndAsymptotics` | First-order departure from the Youden cutoff and log-likelihood ratio steepness (Proposition 5.10), plug-in cutoff consistency, $o_p(n^{-1/2})$ Taylor expansion, and asymptotic normality (Theorem 5.12), plug-in variance consistency, studentized limit, and asymptotic $(1-\alpha)$ Wald CI coverage | Section 5.5 (`\label{prop:youden-relationship}`, `\eqref{eq:youden-expansion}`, `\eqref{eq:dcg-formula}`), Sections 5.7–5.8 (`\label{thm:asymptotics}`, `\eqref{eq:V-hat}`, `\eqref{eq:ci}`) |
| `Papers.arxiv_2605_07829.CramerMLE` | Single-observation Cramér regularity (`IsRegularParametricModel`), KL strict identifiability, almost-sure and in-probability MLE consistency, Cramér MLE asymptotic normality (including `Measure.pi`), positive definiteness of `separateGroupCovMatrix`, and two-group rescaled joint asymptotic normality | Sections 5.6–5.7 (`\label{prop:separate-mle}` MLE prerequisites and `\eqref{eq:joint-an-separate}`) |
| `Papers.arxiv_2605_07829.SeparateMLE` | Separate-group joint parameter and plug-in cutoff asymptotic normality with expanded inverse-Fisher variance formula (Proposition 5.14) | Section 5.7 (`\label{prop:separate-mle}`, `\eqref{eq:joint-an-separate}`, `\eqref{eq:sigma-sep}`, `\eqref{eq:chat-an-separate}`, `\eqref{eq:v-sep}`, `\eqref{eq:v-sep-expanded}`) |
| `Papers.arxiv_2605_07829.Witnesses` | Non-vacuity witness for skewed ($\alpha = 1$) asymmetric cutoffs (Props 5.2, 5.3, 5.7, 5.10 and Thms 5.5, 5.12) and two-group Gaussian SMSN Cramér MLE witness with $0 < V_{\mathrm{sep}}$ (Prop 5.14) | Joint satisfiability of Sections 4–5 hypotheses |
| `## Formalization Notes` | Formalization notes and formalization notes (`None.`) | `main.tex` |

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2605_07829'
```
