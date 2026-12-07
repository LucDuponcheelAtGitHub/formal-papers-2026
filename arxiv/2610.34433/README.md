# Non-Ergodic Markovian Mirror Descent with Unbounded Noise (`arXiv:2610.34433`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Non-Ergodic Markovian Mirror Descent with Unbounded Noise*
- **Author(s)**: Yunus Alp Biyikoglu, R. Srikant
- **Copyright**: Copyright © 2026 Yunus Alp Biyikoglu, R. Srikant (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.34433 (`arXiv:2610.34433v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the compiled results and proofs in `main.tex` (`arXiv:2610.34433`), strictly inside `namespace Papers.arxiv_2610_34433`. All declarations in `Papers/arxiv_2610_34433/` and the supporting prerequisite module `PaperLib/Probability/MarkovChain/PoissonEquation.lean` depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or conjectures.

Non-theorem introductory prose and background citations in Sections 1 and 2 (such as general RL/MDP literature motivation and the external ML consistency theorem of Xie et al. 2021) are outside theorem-level claims, except that the paper's standalone ML consistency bridge (`isMinOn_fBarNode_of_ml_limit`) and unconditional KL-divergence uniqueness proof (`eq_of_fBarNode_le`) in Section 2.1 and Appendix A are formalized unconditionally.

## Module Map & Paper Correspondence

| Lean Module | Compiled Source Sections & Results |
|:--- |:--- |
| `Papers/arxiv_2610_34433.lean` | Umbrella module re-exporting all submodules below. |
| [`Defs.lean`](Papers/arxiv_2610_34433/Defs.lean) | Section 3 (Assumptions 3.1–3.5): dual norm, Bregman divergence `D_h`, mirror descent update `(eq1)` & iterates `θ_t`, ergodic average `θ̄_T`, regular/decomposable/Poisson/cross-moment structures, and iterate measurability. |
| [`Convergence.lean`](Papers/arxiv_2610_34433/Convergence.lean) | Section 4: `mmd_convergence_expectation` (Theorem 4.1), martingale difference decomposition & shift control, `mmd_unknownHorizon_bound` / `mmd_unknownHorizon_isBigO` (Corollary 4.2(i)), `mmd_knownHorizon_bound` / `mmd_knownHorizon_isBigO` (Corollary 4.2(ii)), and step-size optimality lemmas. |
| [`FinitePoisson.lean`](Papers/arxiv_2610_34433/FinitePoisson.lean) | Section 5.1, Section 5.3, and Appendix B: Lemma 5.1.1 (`isUnit_one_sub_add_stationaryMatrix_of_isIrreducible`, `poissonMatrix_eq_iff_fundamentalMatrix_mul`), Corollary 5.1.2 (`poissonMatrix_eq_iff_deviationMatrix_mul`), Theorem 5.1.3 (`finiteIrreducible_assumptions_3_4_3_5`), geometric mixing rate (`norm_deviationMatrix_le_of_geometricErgodicity`, `aperiodic_deviationMatrix_bound_of_geometricErgodicity`), and the concrete two-state witness `twoStateMatrix_aperiodic_mmd_witness` (Example 5.3.1 on `twoStateMatrix`). |
| [`PeriodicChains.lean`](Papers/arxiv_2610_34433/PeriodicChains.lean) | Section 5.2, Section 5.3, and Appendix B: Lemma 5.2.1 (`exists_cyclicPartition_of_isIrreducible`), cyclic blocks (`cyclicStepMatrix`, `cyclicReturnMatrix`, `oneStep_poisson_block`, `dStep_poisson_block`), Lemma 5.2.2 (`blockStationary_eq_nsmul_stationary`), Theorem 5.2.3 (`norm_deviationMatrix_le_periodic`), periodic block-wise mixing bound (`periodic_deviationMatrix_bound_of_geometricErgodicity`), and the period-2 finite witness `twoStateMatrix_one_period2_mmd_witness`. |
| [`CountableChains.lean`](Papers/arxiv_2610_34433/CountableChains.lean) | Section 6.1–6.5 and Appendix C: Assumption 6.1 (`IsFosterLyapunovDrift`), uniform `W` and `√W` moment bounds, stopping-time drift Lemma 6.2, finite hitting-time Corollary 6.3, direct excursion-set/strong-Markov visit bound Lemma 6.4 (`exists_mem_bound_sum_indicator_lt_hittingAfter`), and Theorem 6.5 (`hitting_sqrt_W_bounds`, `exists_hitting_sqrt_W_bounds`). |
| [`CountablePoisson.lean`](Papers/arxiv_2610_34433/CountablePoisson.lean) | Section 6.6–6.8 and Appendix C: Assumption 6.6 (`IsSqrtLyapunovSubgradBounded`), explicit Poisson bounds `B₁, B₂` and cross-moment bounds `C₁..C₄`, Theorem 6.7 (`isPoissonRegular_countable`, `exists_isPoissonRegular_countable`), Theorem 6.8 (`hasCrossMomentBounds_countable`, `exists_countable_assumptions_3_4_3_5`), and the countably infinite period-2 witness `reflectedNatWalk_period2_mmd_witness`. |
| [`SocialNetworkModel.lean`](Papers/arxiv_2610_34433/SocialNetworkModel.lean) | Section 2.1 and Appendix A.1: parameter sets `nodeParamSet`/`networkParamSet`, Bernoulli opinion chain (`opinionMatrix`), augmented pair chain (`pairMatrix`) with exact stationary law and trajectory prefix-law correspondence (`markovChainLaw_pair_eq`), finite irreducible Harris recurrence, simplex bijection `Φ`/`Φ⁻¹`, empirical discrepancy `(705)`–`(711)`, ML bridge `(713)`–`(722)`, and KL uniqueness `(724)`–`(730)`. |
| [`SocialNetworkConvergence.lean`](Papers/arxiv_2610_34433/SocialNetworkConvergence.lean) | Section 2.1, Appendix A.2, and concrete witness: `ℓ₁`/`ℓ∞` primal-dual norms, simplex relative interior, `Convex.negEntropy` and `Convex.simplexBarycenter`, discrete Pinsker & `1`-strong convexity (`isStronglyConvexWrt_negEntropy`), closed-form `entropicStep` `(136)`/`(738)`, reparameterized stochastic gradients `(745)`–`(750)`, Assumptions 3.1–3.5 verification, convergence in probability `(755)` (`tendsto_prob_dist_ge_knownHorizon`, `tendsto_prob_dist_ge_unknownHorizon`, `tendsto_prob_dist_ge_opinionChain`), and the concrete `p = 2, b_min = 1/3` witness `twoNodeNetwork_convergence`. |
| [`PaperLib/Probability/MarkovChain/PoissonEquation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MarkovChain/PoissonEquation.lean) | Paper-independent prerequisite: excursion measure and hitting-time solution to the Poisson equation (`Kernel.hittingPoissonSolution`) for positive-recurrent countable Markov chains in Banach spaces (Makowski–Shwartz 1994 Theorem 6.4 / Asmussen 2003). |
