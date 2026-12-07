# Do Deep Networks Forget Initialization? A Forgetting-Time View of Practical Inductive Bias

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, and analytical derivations of
`arXiv:2605.29152v1` inside `namespace Papers.arxiv_2605_29152`.

## Source & Attribution

- **Title**: *Do Deep Networks Forget Initialization? A Forgetting-Time View of Practical Inductive Bias*
- **Author(s)**: Mohua Das, Pierfrancesco Beneventano, Shibshankar Dey, Gareth H. McKinley (listed as Gareth H. McKinkey in arXiv metadata), Tomaso Poggio
- **Copyright**: Copyright © 2026 Mohua Das, Pierfrancesco Beneventano, Shibshankar Dey, Gareth H. McKinley, Tomaso Poggio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.29152 (`arXiv:2605.29152v1`); arXiv cs.LG / math.OC / stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions and theorems are verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero conditional open-conjecture
hypotheses.

The source preprint (`arXiv:2605.29152v1`) combines an empirical CIFAR-10 ResNet study (Sections 1,
3, 5 and Appendices A–F, H) with quantitative diagnostic definitions and forgetting-clock formulas
(Sections 2 and 4, Appendices A–B) and a self-contained mathematical theory of initialization
memory in two-factor and deep linear networks (Appendix G). This
formalization covers all mathematical definitions, metrics, schedules, estimators, propositions,
and analytical derivations in Sections 2 and 4 and Appendices A, B, and G, while the empirical
benchmark tables, neural-network training sweeps, and literature review prose in Sections 1, 3, 5
and Appendices A–F, H lie outside deductive formalization.

## Section-to-Module Mapping

| Source section (`arxiv.tex`) | Lean module | Formalized content |
|:--- |:--- |:--- |
| Section 2, Section 4, Appendices A–B | `Papers/arxiv_2605_29152/Defs.lean` | Returned-predictor initialization memory `expectedMetric` and `returnedInitMemory`; OLS initialization sensitivity `initSensitivity` via `ProbabilityTheory.olsSlope` and `ProbabilityTheory.olsTSS` bounded by `returnedInitMemory`; interpolation epoch `interpEpoch` (`WithTop ℕ`) and `interpEpochWithin`; checkpoint repair gap `repairGap` and monotonicity sign regimes; trainable-kernel Frobenius norm `networkFrobeniusNorm`; cumulative clocks `sgdClock`, `l2Clock`, `adaptClock`, their regime ordering, and cosine schedule `cosineSchedule`. |
| Appendix G, Propositions 1–5 | `Papers/arxiv_2605_29152/TwoFactorImbalance.lean` | Frobenius factor-gradient chain rules (`hasGradientAt_comp_mul_{left,right}`, `gradient_comp_mul_{left,right}`); two-factor imbalance `twoFactorImbalance`; Proposition 1 gradient-flow conservation (both trajectory and differentiable-loss `ϕ` forms); Proposition 2 scalar norm determination `scalar_norm_sq_eq_of_imbalance`, `scalar_euclidean_norm_sq_eq_of_imbalance`, `scalar_gradientFlow_norm_sq`, and strict monotonicity in `|D₀|`; Proposition 3 continuous-time $L_2$ exponential contraction; Proposition 4 coupled discrete weight-decay recurrence, rollout, and `l2Clock` exponential bound; Proposition 5 second-order finite-step Euclidean leakage. |
| Appendix G, Propositions 6–7 | `Papers/arxiv_2605_29152/DeepLinearImbalance.lean` | Prefix, suffix, and full deep linear products (`prefixProd`, `suffixProd`, `deepLinearProd`) bridged to `TauCeti.Neuromanifold.MLPSpec.linear` (`weightProduct`, `realizeWeights`); induced layer gradients `inducedLayerGrad` and Frobenius chain rule (`hasGradientAt_deepLinearProd_update`, `gradient_deepLinearProd_update`); adjacent-layer commutation identities; `adjacentImbalance` and Proposition 6 continuous-time conservation and $L_2$ decay (both general `G` and differentiable-loss `ϕ` forms); Proposition 7 discrete weight-decay and second-order finite-step leakage step and `K`-step rollout identities. |
| Appendix G (`\label{app:toy_model}`, lines 1627–1642 & 2310–2383), Section 4 | `Papers/arxiv_2605_29152/MinibatchLeakage.lean` | Linearity, continuous linear map structure `inducedLayerGradCLM`, and Frobenius norm bounds for layerwise perturbations; zero-mean preservation (`integral_inducedLayerGrad_eq_zero`, `condExp_inducedLayerGrad_eq_zero`); exact Bochner expectation and conditional expectation (`MeasureTheory.condExp`) decompositions of single-step imbalance leakage for deep linear and two-factor networks; layerwise variance bound `integral_norm_inducedLayerGrad_sq_le`; single-step and cumulative `K`-step Frobenius bounds via `sgdClock`; 3-layer width-2 `TauCeti.Probability.rademacherMeasure` non-vacuity witness. |
| Appendix G (`\label{app:toy_model}`, lines 2384–2579), Proposition 8 & Figure 9 | `Papers/arxiv_2605_29152/PreconditionedImbalance.lean` | Preconditioned two-factor and deep linear imbalance expansions (`precondFirstOrderBracket`, `precondSecondOrderTerm`, `adjacentImbalance_preconditioned_sub_eq`); vanishing of the first-order bracket on Euclidean induced gradients; step-size derivative at `η = 0`; `K`-step rollout and `adaptClock` bounds; scalar first-order conservation breaking, non-vanishing characterization, and depth-2 specialization; Figure 9 `(ab - 1)^2` landscape minimum-norm global minima `(±1, ±1)`, `(1, 6)` gradient-flow memory `√1229`, full-batch Adam stalling on `ab = 1`, cyclic `{0, 1, 2}` minibatch activity, and 3-layer rank-2 non-diagonal witness. |
| Root export | `Papers/arxiv_2605_29152.lean` | Publicly re-exports all five modules of `Papers.arxiv_2605_29152`. |
