# Timescale Separation Through the Lens of Operator Theory (`arXiv:2608.02443`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalized in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axioms or conjectures.

## Source & Attribution

- **Title**: *Timescale Separation Through the Lens of Operator Theory*
- **Author(s)**: Guido Carnevale, Nicola Bastianello, Luca Schenato, Giuseppe Notarstefano, Ruggero Carli
- **Copyright**: Copyright © 2026 Guido Carnevale, Nicola Bastianello, Luca Schenato, Giuseppe Notarstefano, Ruggero Carli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.02443 (`arXiv:2608.02443v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

This formalization covers all definitions, standing assumptions, lemmas, propositions, theorems, corollaries, remarks, appendix proofs, and analytical simulation benchmarks from *Timescale Separation Through the Lens of Operator Theory* (`arXiv:2608.02443`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Sections II–III & Appendix A (`sec:setup`, `sec:Contractive`, `sec:proof_th_contraction`)**: Interconnected discrete-time slow-fast operators equipped with custom inner-product norms $\|\cdot\|_S$, $\|\cdot\|_F$ (`WithInnerForm`), forward invariance, Lipschitz parametrized fast fixed-point manifolds, fast paracontractivity, reduced operators, Lipschitz couplings, reduced contractivity, the explicit timescale bound $\bar{\delta}$, M-matrix Schur characterization of the $2 \times 2$ comparison matrix, Theorem 1 (`contractive_timescale_separation`), and a non-degenerate coupled $\mathbb{R}^2 \times \mathbb{R}^2$ witness.
- **Section IV & Appendices B–C (`sec:AveReduced`, `lemma:linear_convergence_reduced_operator`, `th:linear_convergence_without_contraction`)**: Averaged and metrically subregular reduced operators (`ReducedAveragedSubregular`), Lemma 1 (`dist_add_reduced_le_of_averaged_subregular`, `infDist_add_reduced_le`), Theorem 2 (`averaged_timescale_separation`), and a non-contractive averaged-subregular witness (`exists_witness_averaged_not_contractive`).
- **Section V & Appendices D–F (`sec:stochastic_case`, `lemma:linear_convergence_reduced_operator_stoch`, `th:linear_convergence_without_contraction_stoch`, `cor:linear_convergence_stoch`)**: Stochastic slow-fast interconnections driven by i.i.d. innovations (`IsIIDSample`), Borel measurability bridges, Lemma 2 (`integral_dist_add_stochReduced_le_of_averaged_subregular`, `integral_infDist_add_stochReduced_le`), Theorem 3 (`stochastic_averaged_timescale_separation`), Corollary 1 (`stochastic_contractive_timescale_separation`), Remark 2 deterministic time-varying counterparts, Remark 3 almost sure convergence via Markov's inequality and the first Borel–Cantelli lemma, and an i.i.d. Rademacher witness.
- **Section VI (`sec:feedback_optimization`)**: Deterministic and stochastic feedback optimization (Propositions 1 and 2, Parts 1 and 2, covering both strongly convex and convex quadratic-growth regimes, automatic Borel measurability of sensitivity descent, and almost sure convergence), together with the three-dimensional positive-definite and rank-deficient positive-semidefinite quadratic-cost linear-plant and Bernoulli linear-plant simulation benchmarks, including an analytical instability proof at $\delta = 1$ (`unit_delta_instability_vs_reduced_contraction`, `exists_unbounded_trajectory_at_unit_delta`).

## Section-to-Module Mapping

| Paper Section / Labels | Formalized Content | Lean Module |
|---|---|---|
| Preliminary convex analysis & Section VI-C cost benchmarks | Adjoint Fréchet chain rule, Euclidean Jacobian transpose bridge, Ryu–Boyd strongly convex gradient contraction, quadratic-growth averagedness and metric subregularity, 3D PD & PSD quadratic costs | [`Papers.arxiv_2608_02443.FeedbackPrelims`](Papers/arxiv_2608_02443/FeedbackPrelims.lean) |
| Sections II–III & Appendix A (`th:contraction`) | `WithInnerForm`, deterministic standing assumptions, `comparisonMatrix` Schur stability, Theorem 1, coupled $\mathbb{R}^2 \times \mathbb{R}^2$ witness | [`Papers.arxiv_2608_02443.DeterministicContractive`](Papers/arxiv_2608_02443/DeterministicContractive.lean) |
| Section IV & Appendices B–C (`lemma:linear_convergence_reduced_operator`, `th:linear_convergence_without_contraction`) | `ReducedAveragedSubregular`, Lemma 1, Theorem 2, non-contractive averaged-subregular witness | [`Papers.arxiv_2608_02443.DeterministicAveraged`](Papers/arxiv_2608_02443/DeterministicAveraged.lean) |
| Section V & Appendix D (`sec:stochastic_case`, `lemma:linear_convergence_reduced_operator_stoch`) | Borel measurability of `WithInnerForm` and `infDist`, stochastic assumptions, Lemma 2, prefix independence, conditional expectation bounds | [`Papers.arxiv_2608_02443.StochasticSetup`](Papers/arxiv_2608_02443/StochasticSetup.lean) |
| Section V & Appendices E–F (`th:linear_convergence_without_contraction_stoch`, `cor:linear_convergence_stoch`, Remarks 2–3) | Theorem 3, Corollary 1, time-varying deterministic systems, almost sure convergence, i.i.d. Rademacher witness | [`Papers.arxiv_2608_02443.StochasticTimescale`](Papers/arxiv_2608_02443/StochasticTimescale.lean) |
| Section VI-A & VI-C (`prop:feedback_opt`, deterministic simulations) | Deterministic feedback optimization (strongly convex and convex quadratic growth), 3D deterministic linear-plant benchmarks, instability at $\delta = 1$ | [`Papers.arxiv_2608_02443.DeterministicFeedbackOpt`](Papers/arxiv_2608_02443/DeterministicFeedbackOpt.lean) |
| Section VI-B (`prop:feedback_opt_stoch`) | Stochastic feedback optimization closed-loop dynamics, automatic Borel measurability, marginal-vs-sample contraction equivalence, expected linear and almost sure convergence | [`Papers.arxiv_2608_02443.StochasticFeedbackOpt`](Papers/arxiv_2608_02443/StochasticFeedbackOpt.lean) |
| Section VI-C (`eq:stochastic_linear_plant`, stochastic simulations) | Stochastic linear plant, Bernoulli law $(1 - p)\delta_0 + p\delta_1$, canonical i.i.d. Bernoulli sequence, 3D PD and PSD stochastic benchmarks | [`Papers.arxiv_2608_02443.StochasticBernoulliBenchmarks`](Papers/arxiv_2608_02443/StochasticBernoulliBenchmarks.lean) |
| Umbrella export | Re-exports all modules of `arxiv-2608.02443` | [`Papers.arxiv_2608_02443`](Papers/arxiv_2608_02443/) |
