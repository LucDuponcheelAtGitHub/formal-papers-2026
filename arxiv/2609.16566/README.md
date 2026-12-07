# Lean 4 Formalization of *On Completion Times under Memoryless Catastrophe* (`arXiv:2609.16566`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Completion Times under Memoryless Catastrophe*
- **Author(s)**: Sichen Wang, Zhipeng Lu
- **Copyright**: Copyright © 2026 Sichen Wang, Zhipeng Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.16566 (`arXiv:2609.16566v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, constructions, intermediate lemmas, propositions, theorems, corollaries, examples, and analytical remarks of `arXiv:2609.16566` (*On Completion Times under Memoryless Catastrophe*, 2026-09-15, `main.tex`) in Lean 4 (module system) under `Papers.arxiv_2609_16566`, exported via `Papers/arxiv_2609_16566.lean`. Both Lorden's renewal excess inequality and Brown's (1990) quantitative Rényi theorem (`Theorem 4.12`) are proved from Mathlib and TauCeti foundations in `PaperLib/`.

- **Statement discrepancy repaired**: In §5.5 Theorem 5.9 (`\label{thm:ct-laplace}`, `main.tex:1309–1318`), the continuous-time Laplace expansion is stated without an upper bound $p \leq p_0(r)$ on $p = \hat{f}_0(r)$. This unbounded-$p$ statement fails for every $r > 0$ along $\mu_0 = \mathrm{Exp}(M)$ as $M \to \infty$, as formally proved in `Papers.arxiv_2609_16566.not_unbounded_p_cont_laplace_expansion` (`BrownianReset.lean`). Adding $p \leq p_0(r)$ restores validity and is proved in full in `Papers.arxiv_2609_16566.contLaplace_normalizedPoissonLaw_expansion` (`ContinuousApprox.lean`), supporting all downstream §5.5–§5.6 results. See [Formalization Notes](#formalization-notes).
- **Narrative sections (§§8–9)**: Sections 8 (*Related Work*, `main.tex:1750–1770`) and 9 (*Further Directions*, `main.tex:1771–1786`) contain historical literature discussion and open directions without numbered claims.

## Supporting Reusable Modules (`PaperLib/`)

Four paper-independent probability leaves were added to `PaperLib/` and imported directly:

- [`PaperLib/Probability/Distributions/LaplaceConvergence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/LaplaceConvergence.lean): Laplace-transform continuity theorem (`MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_laplace`) for probability measures on $[0, \infty)$ and specialization to `expMeasure`.
- [`PaperLib/Probability/Distributions/ExponentialPerturbation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/ExponentialPerturbation.lean): Kolmogorov–Smirnov stability bounds for positive rescalings and independent additive perturbations against `expMeasure`, plus the Laplace–Kolmogorov comparison inequality (`ProbabilityTheory.abs_integral_exp_neg_sub_le_kolmogorovSmirnovDist`).
- [`PaperLib/Probability/Renewal/LordenExcess.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Renewal/LordenExcess.lean): Gary Lorden's (1970) renewal excess inequality (`ProbabilityTheory.integral_renewalExcess_le`) and Mark Brown's (1990) integrated-tail renewal-convolution series bound (`ProbabilityTheory.tsum_setIntegral_excessTailIntegral_div_le`).
- [`PaperLib/Probability/Renewal/GeometricConvolution.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Renewal/GeometricConvolution.lean): Geometric measure convolutions (`MeasureTheory.Measure.geometricConvolution`) and Brown's (1990) Theorem 2.1(ii) quantitative Rényi theorem (`ProbabilityTheory.kolmogorovSmirnovDist_compoundRandomSum_geometricMeasure_le`).

## Paper Module Map (`Papers/arxiv_2609_16566/`)

| Module | Sections / Labels Covered | Key Declarations (`Papers.arxiv_2609_16566.*`) |
| :--- | :--- | :--- |
| `AttemptLaws.lean` | §§1.2, 2.1 | `memSuccessProb`, `memJet`, `geom1Law`, `succAttemptLaw`, `failedAttemptLaw`, `pgf_succAttemptLaw`, `pgf_failedAttemptLaw` |
| `CompletionTime.lean` | §§1.2, 2.1 (`\label{eq:decomp}`, Thm 2.2 `\label{thm:pgf}`, Cor 2.3 `\label{cor:ET}`) | `CatastropheDecompSpace`, `memorylessCompletionLaw`, `IsMemorylessCatastropheDecomp`, `pgf_memorylessCompletionLaw`, `integral_memorylessCompletionLaw` |
| `StepRealization.lean` | §2.1 step-by-step trial equivalence | `stepTrialMeasure`, `firstSuccessAttempt`, `stepCompletionTime`, `hasLaw_stepCompletionTime` |
| `AffineStructure.lean` | §2.2 (`Def 2.4`, `Prop 2.5`, `Lem 2.7` `\label{lem:affine-ratio-rec}`) | `HasUniformAffinePGF`, `hasUniformAffinePGF_memorylessCompletionLaw`, `affinePGF_coeff_match_at_one`, `iteratedDeriv_affineRatio_recursion` |
| `MomentStaircase.lean` | §1.3 Thm 1.1, §2.2–2.3 (`Thm 2.6`, `Cor 2.8`, `Ex 2.9`, `Prop 2.10`) | `memDrpDelta_eq`, `memFactorialMoment_recursion`, `variance_memorylessCompletionLaw`, `staircaseMomentPoly`, `strict_staircase_of_unbounded_support` |
| `HazardFramework.lean` | §§3.1–3.2 (`Def 3.1`, `Lem 3.2`, `Prop 3.3`, `Def 3.4`, `Prop 3.5`) | `IsDiscreteHazardMech`, `discSurvival`, `discGenCompletionLaw`, `integral_discGenCompletionLaw`, `IsGeomTailHazard`, `pgf_discGenCompletionLaw_of_geomTail` |
| `Characterization.lean` | §1.3 Thm 1.2, §§3.3–3.4 (`Thm 3.6`, `Rem 3.7`, `Cor 3.8`, `Ex 3.9`, `Rem 3.10`) | `discreteHazardMech_geomTail_tfae`, `geomTail_full_memoryless_tfae`, `exampleGeomTailHazard_properties`, `affineSurvivalHazard_counterexample` |
| `PerturbationParams.lean` | §4.1 (`Def 4.1`, `Prop 4.2`, `Rem 4.3`, `Rem 4.5`), uniform jet bounds | `memMean`, `normalizedCompletionLaw`, `memAlpha`, `memBeta`, `memAlpha_fundamental_identity`, `succAttemptMean_div_memMean`, `abs_memAlpha_le_mul_log` |
| `LaplaceExpansion.lean` | §1.3 Thm 1.3, §4.2 (`Thm 4.4`, `Cor 4.6`) | `exists_laplace_expansion_normalizedCompletionLaw`, `tendsto_normalizedCompletionLaw_expMeasure`, `tendstoInDistribution_normalizedCompletionTime_expMeasure` |
| `BridgeTheorem.lean` | §4.2 `Rem 4.7`, §4.3 (`Lem 4.8–4.11`, `Thm 4.12`, `Thm 4.13` Bridge Thm) | `failedMomentRatio_le_failedMomentBound`, `kolmogorovSmirnovDist_normalizedCompletionLaw_le_failedSecondMomentRatio`, `tendsto_normalizedCompletionLaw_expMeasure_of_bdd` |
| `BridgeSharpBound.lean` | §1.3 Thm 1.4, §4.4 (`Thm 4.15`, `Prop 4.16` counterexample) | `div_le_kolmogorovSmirnovDist_normalizedCompletionLaw`, `exists_two_sided_kolmogorovSmirnovDist_normalizedCompletionLaw`, `exists_two_sided_kolmogorovSmirnovDist_counterexBaseLaw` |
| `ContinuousLaplace.lean` | §5.1 Laplace calculus, determinacy, boundary moments | `contLaplace`, `analyticOnNhd_contLaplace`, `ext_of_contLaplace_eq_on_Ici`, `moments_of_contLaplace_eq_contDiffAt` |
| `ContinuousHazard.lean` | §§5.1, 5.4 continuous age-based hazard mechanisms & Wald identity | `IsContHazardMech`, `contSurvival`, `contCumSurvival`, `contGenCompletionLaw`, `integral_id_contGenCompletionLaw` |
| `PoissonLaws.lean` | §5.1 constant-hazard Poisson resetting & canonical decomposition | `poissonHazard`, `poissonSuccessProb`, `poissonSuccLaw`, `poissonFailLaw`, `poissonCompletionLaw`, `nullSingletonClass_poissonCompletionLaw` |
| `ContinuousPoisson.lean` | §§5.1–5.2 (`Thm 5.1`, `Cor 5.2`, step realization) | `contLaplace_poissonCompletionLaw`, `integral_id_poissonCompletionLaw`, `hasLaw_poissonStepCompletionTime` |
| `ContinuousDRP.lean` | §§5.3–5.4 (`Thm 5.3`, `Rem 5.4`, `Def 5.5` `\label{def:ct-affine}`) | `contJet`, `contDrpDelta_eq`, `integral_pow_poissonCompletionLaw_eq_of_contJet_eq`, `HasUniformAffineLaplace`, `affineLaplace_coeff_match_at_zero` |
| `ContinuousCharacterization.lean` | §5.4 (`Rem 5.6`, `Thm 5.7` `\label{thm:ct-char}`, `Rem 5.8`) | `unit_slope_of_general_affineLaplace`, `contHazardMech_poisson_tfae`, `contHazardMech_ae_const_tfae` |
| `ContinuousApprox.lean` | §5.5 (`\label{eq:ct-alpha}`, repaired `Thm 5.9`, `Lem 5.10`) | `poissonMean`, `normalizedPoissonLaw`, `contAlpha`, `contBeta`, `contAlpha_fundamental_identity`, `abs_contAlpha_le`, `contLaplace_normalizedPoissonLaw_expansion`, `tendsto_normalizedPoissonLaw_expMeasure` |
| `ContinuousSharpBound.lean` | §5.5 (`Lem 5.11`, Continuous Bridge Thm, `Thm 5.12`, `Rem 5.13`) | `escape_and_poissonFailLaw_limits`, `kolmogorovSmirnovDist_normalizedPoissonLaw_le`, `eventually_kolmogorovSmirnovDist_normalizedPoissonLaw_bounds` |
| `BrownianReset.lean` | §§5.5–5.7 (Thm 5.9 counterexample, Brownian first passage, Table 1) | `not_unbounded_p_cont_laplace_expansion`, `brownianPassageLaw`, `exists_gluedWiener_brownianPassageLaw_witness`, `brownianPassageLaw_critical_point`, `brownianPassageLaw_asymptotic_sharp_bounds`, `discrete_continuous_correspondence_summary` |
| `CouponCollectorModel.lean` | §§6.1–6.3 (`Lem 6.1`, `Lem 6.2`, harmonic staircase, moments) | `ccpResetRate`, `ccpBaseLaw`, `ccpCompletionLaw`, `ccpDraw_step_reset_and_cond_standard`, `memSuccessProb_ccpBaseLaw`, `exists_poly_iteratedDeriv_log_pgf_ccpBaseLaw`, `variance_ccpCompletionLaw` |
| `CouponCollector.lean` | §§6.4.1–6.4.3 (`\label{eq:ccp-alpha}`, `Rem 6.3`, `m ≥ 1` limit & `m = 0` variance) | `memAlpha_ccpBaseLaw`, `tendsto_abs_memAlpha_ccpBaseLaw_div`, `eventually_failedSecondMomentRatio_ccpBaseLaw_le`, `tendsto_normalizedCompletionLaw_ccpBaseLaw_expMeasure`, `tendsto_coeffVar_ccpCompletionLaw_one`, `variance_ccpBaseLaw` |
| `CouponCollectorSharp.lean` | §6.4 (`m = 0` Gumbel limit, phase transition, `Thm 6.4` `\label{thm:ccp-sharp}`) | `standardizedCcpBaseLaw`, `tendsto_ccpBaseLaw_gumbelMeasure`, `ccp_gumbel_to_exponential_phase_transition`, `eventually_two_sided_kolmogorovSmirnovDist_ccpCompletionLaw` |
| `MultiPhaseBase.lean` | §7.1–7.2 (`\label{eq:mp-pgf}`, `Rem 7.1–7.2`) | `multiPhaseBaseLaw`, `pgf_multiPhaseBaseLaw`, `cvSq_multiPhaseBaseLaw_lt_one`, `iteratedDeriv_log_pgf_multiPhaseBaseLaw`, `memDrpDelta_multiPhaseBaseLaw` |
| `MultiPhase.lean` | §7.2 (`\label{eq:mp-alpha}`, Gaussian-to-Exponential transition, exponential rate) | `memAlpha_multiPhaseBaseLaw`, `tendsto_abs_memAlpha_multiPhaseBaseLaw_div`, `multiPhase_gaussian_to_exponential_phase_transition`, `exists_two_sided_kolmogorovSmirnovDist_multiPhaseBaseLaw` |

## Formalization Notes

Notes on statement discrepancies encountered when formalizing Sichen Wang and Zhipeng Lu, *On Completion Times under Memoryless Catastrophe* (`arXiv:2609.16566`, staged 2026-09-15 preprint, `main.tex`).

### 1. Missing `p ≤ p₀(r)` upper bound in §5.5 Theorem 5.9 (`\label{thm:ct-laplace}`, `main.tex:1309–1318`)

- **Compiled source statement (`main.tex:1309–1318`)**:
  Theorem 5.9 (*Continuous-time Laplace expansion*) states that under Poisson resetting at rate $r > 0$, for $W = T / E[T]$ and $\epsilon := \theta r p / (1 - p) \leq \epsilon_0$,
  $$E[e^{-\theta W}] - \frac{1}{1+\theta} = \frac{\alpha\,\theta^2}{(1+\theta)^2} + O\!\left(\frac{|\alpha|^2\,\theta^3}{(1+\theta)^3}\right) + O\!\left(\frac{p\,\theta^2}{1+\theta}\right),$$
  with implicit constants depending on $|D_1|$ and $|D_2|$ (uniformly bounded by $(k / (e r))^k$). Unlike its discrete-time counterpart in §4.2 Theorem 4.4 (`\label{thm:laplace}`, `main.tex:769–778`), which explicitly assumes $p \leq p_0(q)$, Theorem 5.9 omits a small-success-probability bound $p \leq p_0(r)$.
- **Why the literal unbounded-`p` statement does not hold**:
  The proof sketch (`main.tex:1321`) invokes the remainder analysis of Theorem 4.4 (`main.tex:807`), which requires $|\alpha| \leq 1/4$ so that the denominator factor $1 + \alpha\theta/(1+\theta) + R_D/(1+\theta)$ is bounded below by $1/2$. When $p = \hat{f}_0(r)$ is unrestricted in $(0, 1)$, $|\alpha|$ need not be small. Specifically, for every fixed $r > 0$, take the atomless positive base law $\mu_0 = \mathrm{Exp}(M)$ with $M > 0$ (satisfying $\mu_0((-\infty, 0]) = 0$, `NullSingletonClass μ₀`, and all uniform jet bounds $|D_k| \leq (k/(e r))^k$). Then:
  - $p = \frac{M}{M+r} \to 1$ as $M \to \infty$,
  - the completion-time law under Poisson resetting is the exact fixed point $T \sim \mathrm{Exp}(M)$, so $W = T / E[T] \sim \mathrm{Exp}(1)$ has $E[e^{-\theta W}] = \frac{1}{1+\theta}$, and
  - $\alpha = \frac{M^2}{r(M+r)} \to \infty$ as $M \to \infty$.
  Consequently, the left-hand side of `\eqref{eq:ct-laplace}` equals $\frac{\alpha \theta^2}{(1+\theta)^2}$ identically. Choosing $\theta = \delta r / M$ with $\delta = \min(\epsilon_0 / r, 1 / (4 C_1))$ and $M = r\delta + 8 C_2 r + 1$ ensures $\epsilon = r\delta \leq \epsilon_0$ while both remainder terms $C_1 |\alpha|^2 \theta^3 / (1+\theta)^3$ and $C_2 p \theta^2 / (1+\theta)$ are strictly less than $\frac{1}{4}\frac{\alpha\theta^2}{(1+\theta)^2}$, contradicting `\eqref{eq:ct-laplace}` for any choice of uniform constants $\epsilon_0, C_1, C_2 > 0$.
- **Formal counterexample (under standard Lean axioms)**:
  `Papers.arxiv_2609_16566.not_unbounded_p_cont_laplace_expansion` in `Papers/arxiv_2609_16566/BrownianReset.lean` proves the negation of the unbounded-$p$ uniform expansion for every $r > 0$ under all §5.1 and §5.5 standing hypotheses.
- **Resolution and repair**:
  Adding the hypothesis $p =$ `poissonSuccessProb μ₀ r` $\leq p_0$ for a constant $p_0(r) \in (0, 1)$ depending only on $r$ (such that $|\alpha| \leq 1/4$ whenever $p \leq p_0$, paralleling Theorem 4.4) completely repairs Theorem 5.9. The repaired theorem is proved in `Papers.arxiv_2609_16566.contLaplace_normalizedPoissonLaw_expansion` (`Papers/arxiv_2609_16566/ContinuousApprox.lean`), and all downstream results (`Lemma 5.10`, `Lemma 5.11`, `Theorem 5.12`, and the §5.6 Brownian first-passage asymptotics, which all operate in the $p \to 0$ regime) hold without further modification.
