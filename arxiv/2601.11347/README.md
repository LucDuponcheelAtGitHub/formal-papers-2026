# Optimal E-Values for Testing the Mean of a Bounded Random Variable (`arXiv:2601.11347`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sebastian Arnold and Eugenio Clerico, *"Optimal e-values for testing the mean of a bounded random variable against a composite alternative"*, `arXiv:2601.11347` (v2, `arXiv.tex`).

## Scope

All definitions, intermediate lemmas, examples, propositions, corollaries, and main theorems in the compiled source paper (`arXiv:2601.11347` v2, `arXiv.tex`, Sections 1–4 and Supplement Appendices A–F) are formalized inside `namespace Papers.arxiv_2601_11347` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). One open-vs-closed interval boundary clarification in Theorem 1(c) (`\label{thm:master_thm}`) is documented in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv-2601.11347.lean`: Top-level umbrella importing all modules below.
- `Papers/arxiv-2601.11347/Preliminaries.lean`: Borel probability measures on $[a, b]$, mixtures and Dirac measures, mean-testing hypotheses (`pointMeanHyp`, `leMeanHyp`, `geMeanHyp`, `gtMeanHyp`, `ltMeanHyp`, `neMeanHyp`, `meanInSetHyp`), e-variables (`IsEVariableFor`) with Markov calibration, and failure of the absolute continuity (AC) assumption (`not_isDominatedPair_pointMeanHyp`).
- `Papers/arxiv-2601.11347/ConvexEnvelope.lean`: Real-valued c-envelope `cEnvelope`, monotonicity, convex/concave specializations, and the two-point support characterization (`cEnvelope_eq_twoPoint_sInf`, Appendix C, Lemma 1 `\label{lemma:fc}`).
- `Papers/arxiv-2601.11347/ExtendedEPower.lean`: Extended-real logarithm `erealLog`, extended expectation `eExpectation`, and e-power `ePower` with $-\infty$ convention (Section 2).
- `Papers/arxiv-2601.11347/ERealConvexEnvelope.lean`: Extended-real c-envelope `erealCEnvelope` for functions taking $-\infty$ values (Appendix C, Lemma 1 `\label{lemma:fc}` in the extended-real setting).
- `Papers/arxiv-2601.11347/CoinBettingClass.lean`: Coin-betting e-variables $E_\alpha(x) = 1 + \alpha(x - \mu_0)$ on $I_{\mu_0} = [\alpha_{\min}, \alpha_{\max}]$ (Section 2) and admissibility/completeness for point-null (`prop_coin_betting_optimal_class`, Appendix B, Proposition 1 `\label{prop:coin_betting_is_an_optimal_class}`) and one-sided (`cor_onesided`, `cor_onesided_ge`, Appendix B, Corollary 1 `\label{cor:onesided}`) mean testing.
- `Papers/arxiv-2601.11347/LogLikelihoodFunctions.lean`: Log-likelihood functions $f_\alpha$, $F_{\alpha,\beta}$, linear interpolation $G_{\alpha,\beta}$, monotonicity properties, and explicit formulas for `erealCEnvelope` of $f_\alpha$ and $F_{\alpha,\beta}$ (Section 3 and Appendix D).
- `Papers/arxiv-2601.11347/OptimalityCriteria.lean`: Definitions and domination/duality characterizations of `gro`, `grow`, `regrow`, `IsGROEVar`, `IsGROWEVar`, and `IsREGROWEVar` (Section 2 `\label{sec:(RE)GRO(W)}`).
- `Papers/arxiv-2601.11347/BernoulliExample.lean`: Bernoulli null and alternatives, GRO e-variables, binary KL divergence formulas, and triviality of GROW (`bern_grow_oneSided`, `bern_grow_agnostic`, Section 2, Example 1 `\label{ex:bern}`).
- `Papers/arxiv-2601.11347/BernoulliRegrow.lean`: Closed-form REGROW parameters $\varepsilon^\star_1$ and $\varepsilon^\star_2 = 1/2$, optimality (`bern_regrow_oneSided`, `bern_regrow_agnostic`, Section 2, Example 1 `\label{ex:bern}`), and affine-tangent geometry (`bern_fig1_affine_tangent`, `bern_gro_hasDerivAt`, Appendix A, Figure 2 `\label{fig:example}`).
- `Papers/arxiv-2601.11347/ObjectiveReductions.lean`: Reduction of `gro`, worst-case e-power, and worst-case relative e-power over point-mean classes to `erealCEnvelope` optimizations over $I_{\mu_0}$ (Section 3 and Appendix D).
- `Papers/arxiv-2601.11347/PointMeanOptimal.lean`: Existence, characterization, and uniqueness of GROW (`isGROWEVar_pointMeanHyp`, `isGROWEVar_pointMeanHyp_unique`) and REGROW (`alphaStarRGWPoint_spec_gt`, `alphaStarRGWPoint_spec_lt`, `isREGROWEVar_pointMeanHyp`, `isREGROWEVar_pointMeanHyp_unique`) e-variables for testing $\mathbb{E}_P[X] = \mu_0$ against $\mathbb{E}_Q[X] = \mu_1$ (Section 3, Theorem 1(a) `\label{thm:master_thm}`; Appendix D; Appendix E, Theorem 2(a) `\label{thm:master_thm_reversed}`).
- `Papers/arxiv-2601.11347/OneSidedOptimal.lean`: Existence, closed-form expression (`\label{eq:alphaexplicit}`), and uniqueness of GROW (`isGROWEVar_oneSided`) and REGROW (`alphaStarRGWOneSided_eq`, `isREGROWEVar_oneSided`) e-variables for one-sided testing $\mathbb{E}_P[X] \le \mu_0$ against $\mathbb{E}_Q[X] > \mu_1$ (Section 3, Theorem 1(b) `\label{thm:master_thm}`; Appendix D), together with the symmetric lower-bounded case (Appendix E, Theorem 2(b) `\label{thm:master_thm_reversed}`).
- `Papers/arxiv-2601.11347/AgnosticAndWorstCase.lean`: Triviality of GROW and closed-form REGROW optimality (`isREGROWEVar_agnostic`) for agnostic alternatives $\mathbb{E}_Q[X] \neq \mu_0$ and minimal-effect-size alternatives $|\mathbb{E}_Q[X] - \mu_0| > \delta$ (Section 3, Theorem 1(c) `\label{thm:master_thm}`; Appendix D), plus characterization of the two-point worst-case distributions and specialization to Bernoulli on $[0, 1]$ (Section 3).

## Formalization Notes

1. **Open-vs-closed interval boundary in minimal-effect-size testing** (`arXiv.tex`, `arXiv:2601.11347` v2, Section 3, Theorem 1(c) `\label{thm:master_thm}`):
   - **Original statement**: For $\mu_0 \in (A, B)$ and $\delta > 0$, Theorem 1(c) assumes $(\mu_0 - \delta, \mu_0 + \delta) \subseteq (A, B)$ and states that for $\mathcal{P} = \{P \in \mathscr{P} \mid \mathbb{E}_P[X] = \mu_0\}$ against $\hat{\mathcal{Q}}_\delta = \{Q \in \mathscr{P} \mid |\mathbb{E}_Q[X] - \mu_0| > \delta\}$, $\GROW(\hat{\mathcal{Q}}_\delta) = 0$ (with $E^{\GW}_{\hat{\mathcal{Q}}_\delta} \equiv 1$) and $E^{\RGW}_{\hat{\mathcal{Q}}_\delta} = E_{\hat{\alpha}^\star_{\RGW}}$.
   - **Boundary subtlety**: The open-interval condition $(\mu_0 - \delta, \mu_0 + \delta) \subseteq (A, B)$ allows the boundary case $\delta = \min(B - \mu_0, \mu_0 - A)$, where one or both endpoints of $[A, B]$ are excluded from $\{\mu \in [A, B] \mid |\mu - \mu_0| > \delta\}$. For instance, when $A = 0$, $B = 1$, $\mu_0 = 1/4$, and $\delta = 1/4$, we have $(0, 1/2) \subseteq (0, 1)$, yet $\hat{\mathcal{Q}}_\delta = \{Q \in \mathscr{P} \mid \mathbb{E}_Q[X] > 1/2\}$ has strictly positive $\GROW$; when $A = 0$, $B = 1$, $\mu_0 = 1/2$, and $\delta = 1/2$, $\hat{\mathcal{Q}}_\delta = \emptyset$.
   - **Resolution**: In `Papers/arxiv-2601.11347/AgnosticAndWorstCase.lean` (`grow_minimalEffect`, `isGROWEVar_minimalEffect_one`, `regrow_minimalEffect`, `isREGROWEVar_minimalEffect`), we require the strict inequality $\delta < \min(b - \mu_0, \mu_0 - a)$ (equivalently $[\mu_0 - \delta, \mu_0 + \delta] \subseteq (A, B)$), ensuring that both endpoints $A$ and $B$ belong to $\{\mu \in [A, B] \mid |\mu - \mu_0| > \delta\}$ so that the stated GROW and REGROW conclusions hold verbatim.

## Source & Attribution

- **Title**: *Optimal e-values for testing the mean of a bounded random variable against a composite alternative*
- **Author(s)**: Sebastian Arnold, Eugenio Clerico
- **Copyright**: Copyright © 2026 Sebastian Arnold, Eugenio Clerico (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.11347 (`arXiv:2601.11347v2`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
