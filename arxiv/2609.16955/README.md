# The Aldous Chain on Cladograms Mixes in Order $n^2$ Steps

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Valentin Féray and Lucas Teyssier, *"The Aldous chain on cladograms mixes in order $n^2$ steps"* (`arXiv:2609.16955v2`).

## Formalization Notes

Formalized source: Valentin Féray and Lucas Teyssier, *"The Aldous chain on cladograms mixes in order $n^2$ steps"* (`arXiv:2609.16955v2`).

None.

## Source & Attribution

- **Title**: *The Aldous chain on cladograms mixes in order $n^2$ steps*
- **Author(s)**: Valentin Féray, Lucas Teyssier
- **Copyright**: Copyright © 2026 Valentin Féray, Lucas Teyssier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.16955 (`arXiv:2609.16955v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, and theorem proved in `Papers.arxiv_2609_16955` — including the Aldous Markov chain on unrooted cladograms, its symmetry/irreducibility/aperiodicity and uniform stationary law, the quadratic mixing-time lower bound (citing Aldous 2000), the lifted colored Markov chain, the multicolor coupling and total-variation bound (Lemma 2.1), the quadratic drift estimate on $\varphi(X) = \sum_{i=1}^n F_i(X)^2$ (Lemma 3.1), the $1/\beta$ tail bound on the $3$-color hitting time $T$ (Lemma 3.2), the explicit upper bound $t_{\mathrm{mix}}^{(n)} \le 4n^2$, and the main theorem $t_{\mathrm{mix}}^{(n)} = \Theta(n^2)$ (Theorem 1.1) — is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

Heuristic remarks comparing the component-size chain to Petrov's up-down Markov chains and the continuous-time generator scaling-limit remark following Eq. `(3.4)` are non-claim discussion in the source preprint and are not stated as formal theorems.

## Module Overview

All paper-specific declarations live inside `namespace Papers.arxiv_2609_16955`, built atop the reusable cladogram carrier module `PaperLib.Combinatorics.PhylogeneticTree.Cladogram` and Markov-chain mixing modules from `PaperLib` and `TauCeti`:

- [`Papers/arxiv_2609_16955.lean`](Papers/arxiv_2609_16955/): Root umbrella exporting all modules below.
- [`Papers/arxiv_2609_16955/AldousChain.lean`](Papers/arxiv_2609_16955/AldousChain.lean): State space `CladogramN n`, Aldous transition matrix `aldousMatrix n`, stochasticity, symmetry, irreducibility, aperiodicity, primitivity, unique uniform stationary measure $\pi_n$, total-variation distance `aldousTvDist`, mixing time `aldousMixingTime`, and exact values at $n = 3, 4$.
- [`Papers/arxiv_2609_16955/LowerBound.lean`](Papers/arxiv_2609_16955/LowerBound.lean): Edge minor split size `edgeMinorSplitSize`, maximum minor split statistic `maxMinorSplit`, range bounds, and the $1$-Lipschitz sensitivity bound `abs_sub_maxMinorSplit_le_one`.
- [`Papers/arxiv_2609_16955/SplitVariance.lean`](Papers/arxiv_2609_16955/SplitVariance.lean): Three-branch centroid gluing `threeBranchGlue`, split evaluation `maxMinorSplit_threeBranchGlue`, and injectivity `threeBranchGlue_injective`.
- [`Papers/arxiv_2609_16955/SplitLowerBound.lean`](Papers/arxiv_2609_16955/SplitLowerBound.lean): Quadratic variance lower bound for `maxMinorSplit`, Dirichlet energy bound $\mathcal{E} \le 1/2$, spectral gap bound $\gamma(P_n) = O(n^{-2})$, and the $\Omega(n^2)$ mixing-time lower bound (`exists_pos_forall_four_le_mul_sq_le_aldousMixingTime`).
- [`Papers/arxiv_2609_16955/ColoredCladogram.lean`](Papers/arxiv_2609_16955/ColoredCladogram.lean): Colored cladograms `ColoredCladogram n`, color sizes `colorSize`, active color count `numColors`, quadratic statistic `phi`, invariant `SameColoredComponents`, $3$-color uniqueness, and `addColors`.
- [`Papers/arxiv_2609_16955/ColoredWalk.lean`](Papers/arxiv_2609_16955/ColoredWalk.lean): Internal skeleton edges `InternalSkeletonEdge`, tree grafting `graftCladogram`, color-forgetting map `ColoredCladogram.forgetColors`, and `forgetColors_addColors`.
- [`Papers/arxiv_2609_16955/ColoredDrift.lean`](Papers/arxiv_2609_16955/ColoredDrift.lean): Half-step states `HalfStepColoredState`, colored transitions `halfStep` / `insertColorLeaf` / `coloredMatrix`, expected drift identity `expectedPhiDrift_eq`, and **Lemma 3.1** (`one_le_expectedPhiDrift`).
- [`Papers/arxiv_2609_16955/ColoredCharacterization.lean`](Papers/arxiv_2609_16955/ColoredCharacterization.lean): Vertex-and-edge coloring characterization `IsValidCladogramColoring`, minimum $3$-color lower bound `three_le_card_active_of_isValidCladogramColoring`, and realization on every `ColoredCladogram n`.
- [`Papers/arxiv_2609_16955/CouplingTime.lean`](Papers/arxiv_2609_16955/CouplingTime.lean): Colored trajectory law `coloredChainLaw`, $3$-color stopping time `coloredStoppingTime`, component-size projection `ColorSizeVec` (proving the law of $T$ is independent of $x$), stopped process `stoppedColoredAt`, and **Lemma 3.2** (`coloredStoppingTime_tail_le_inv`).
- [`Papers/arxiv_2609_16955/ColoredLift.lean`](Papers/arxiv_2609_16955/ColoredLift.lean) & [`Papers/arxiv_2609_16955/ColoredLiftStep.lean`](Papers/arxiv_2609_16955/ColoredLiftStep.lean): Half-step commutation of `forgetColors` (`forgetColors_halfStep`, `forgetColors_insertColorLeaf`) and Markov-chain intertwining over `aldousMatrix` (`sum_coloredMatrix_forgetColors_eq_aldousMatrix`, `coloredKernel_map_forgetColors_of_four_le`).
- [`Papers/arxiv_2609_16955/CoupledHalfStep.lean`](Papers/arxiv_2609_16955/CoupledHalfStep.lean): Half-step component agreement `HalfStepColoredState.SameColoredComponents`, canonical colored-edge bijection `coupledColorEdgeEquiv`, and preservation across half-steps.
- [`Papers/arxiv_2609_16955/CoupledActiveProb.lean`](Papers/arxiv_2609_16955/CoupledActiveProb.lean): Coupled state space `CoupledState n`, invariant `IsCoupledInvariant`, $3$-color coalescence (`eq_of_isCoupledInvariant_of_numColors_eq_three`), initial state `initCoupledState`, and active-phase coupled transition probabilities `coupledActiveProb`.
- [`Papers/arxiv_2609_16955/CoupledMatrix.lean`](Papers/arxiv_2609_16955/CoupledMatrix.lean): Full coupled transition matrix `coupledMatrix n`, stochasticity, invariant preservation, and marginal projections onto `coloredMatrix` and `aldousMatrix`.
- [`Papers/arxiv_2609_16955/MulticolorCoupling.lean`](Papers/arxiv_2609_16955/MulticolorCoupling.lean): Coupled trajectory law `coupledChainLaw`, marginal laws, almost-sure coalescence at time $T$, and **Lemma 2.1** (`aldousTvDist_le_sup_coupledStoppingTime_tail`, `aldousTvDist_le_coloredStoppingTime_tail`).
- [`Papers/arxiv_2609_16955/MixingTime.lean`](Papers/arxiv_2609_16955/MixingTime.lean): Mixing-time upper bound `aldousMixingTime_le_four_mul_sq` ($t_{\mathrm{mix}}^{(n)} \le 4n^2$), **Theorem 1.1** (`aldousMixingTime_theta_sq`, `aldousMixingTime_isTheta_sq`), and non-vacuity checks on $\mathcal{C}_4$.
