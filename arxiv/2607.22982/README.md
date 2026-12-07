# Finite-Time Analysis of the Natural Policy Gradient in Finite-Horizon Markov Decision Processes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2607.22982v1` inside `namespace Papers.arxiv_2607_22982`.

## Formalization Notes

**Paper**: Asha Barua and Sajad Khodadadian, *"Finite-Time Analysis of the Natural Policy Gradient in Finite-Horizon Markov Decision Processes"*, `arXiv:2607.22982v1` (2026).

None.

## Source & Attribution

- **Title**: *Finite-Time Analysis of the Natural Policy Gradient in Finite-Horizon Markov Decision Processes*
- **Author(s)**: Asha Barua, Sajad Khodadadian
- **Copyright**: Copyright © 2026 Asha Barua, Sajad Khodadadian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22982 (`arXiv:2607.22982v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, propositions, lemmas, corollaries, definitions, assumptions, and mathematical remarks
in Sections 2–4 and Appendices A–B of `arXiv:2607.22982v1` (together with the closed-form
doubly-stochastic cyclic MDP construction attaining $\vartheta_\rho = H$ in Section 5.2) are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms or external assumptions. Empirical CSV curves and random-seed simulation plots in
Section 5 and Appendix B.1 are numerical illustrations outside theorem scope.

## Module Map

- `Papers/arxiv_2607_22982.lean`: Root barrel re-exporting all modules of the formalization.
- `Papers/arxiv_2607_22982/Defs.lean`: Nonstationary finite-horizon MDPs (`NonstationaryMDP`),
  stationary `ProbabilityTheory.FiniteHorizonMDP` embedding, unit-interval rewards, randomized
  nonstationary policies (`PMF`), value/action-value/advantage functions, `[0, H - h + 1]` bounds,
  and backward dynamic-programming optimality (`optValue`, `IsOptimalPolicy`,
  `exists_isOptimalPolicy`).
- `Papers/arxiv_2607_22982/Visitation.lean`: Forward Markov state visitation distributions
  (`stateVisitation`, `stateVisitationLaw`), initialization and normalization properties, and the
  Performance Difference Lemma (`lem:PDL`).
- `Papers/arxiv_2607_22982/NPG.lean`: Extended `ℝ≥0∞` action-space KL divergence (`actionKL`,
  `lem:KL`) via `InformationTheory.klDiv` and `InformationTheory.discreteKLDiv`, multiplicative NPG
  updates (`npgStep`, `npgIterates`), variational KL-PMD equivalence (`isPMDStep_iff_eq_npgStep`),
  three-point KL mirror-descent inequalities, and suboptimality gap monotonicity (`lemma:Vk`).
- `Papers/arxiv_2607_22982/SublinearTabular.lean`: Partition-function and one-step improvement
  lower bounds (`lemma:logZi`, `lem:L`, `lem:ILB`), KL and value trajectory potentials (`lem:m_0`,
  `lem:nk`), and global $\mathcal{O}((H - h + 1)^2 / T)$ sublinear convergence of tabular NPG with
  constant step size (`thm:GC`, including step-size and $\varepsilon$-iteration complexity
  specializations).
- `Papers/arxiv_2607_22982/LinearMDP.lean`: Linear MDPs on `EuclideanSpace ℝ (Fin d)`
  (`ass:LinMDP`), tabular recovery, linear action-value realizability (`lem:Qlin`), softmax policy
  parametrization via `ProbabilityTheory.gibbsPMF`, population projection loss under full-support
  and positive-definite covariance conditions, linear NPG auxiliary lemmas (`lemma:logZilin`,
  `lem:Llin`, `lem:ILB_linear_oracle`), and Q-NPG sublinear convergence (`prop:linMDP`,
  `rem:linMDP`).
- `Papers/arxiv_2607_22982/MultiStart.lean`: Global multi-start objective (`def:global_multistart_J`),
  horizon-1 gap control (`lem:standard_gap_vs_J_gap`), multi-start visitation floor
  (`lem:global_floor`), multi-start performance difference and monotonicity (`lem:PDLJ`,
  `lem:global_multistart_monotone`), one-step KL potential inequality
  (`lem:onestep_multistart_potential`), per-iteration mismatch (`def:vartheta_k_multistart`), key
  recursion (`prop:key_multistart`), and weighted multi-start simplex maximin optimality.
- `Papers/arxiv_2607_22982/GeometricConvergence.lean`: Multi-start distribution mismatch
  coefficient $\vartheta_\rho$ (`eq:vartheta_def_repeat`, `lem:vartheta_t_le_vartheta_rho`),
  geometric convergence under increasing step sizes (`thm:geo_multistart`), horizon bounds on
  $\vartheta_\rho$ (`lem:vartheta_rho_ge_H`, `rem:vartheta_upper_bound`), horizon-only robust
  step-size schedule (`lem:horizon_only_growth_sufficient`, `cor:horizon_only_stepsize`),
  single-step $H = 1$ reduction, and the cyclic `0.7 / 0.3` doubly-stochastic MDP attaining
  $\vartheta_\rho = H$.
- `## Formalization Notes`: Formalization notes log (`None.`).
