# The Pile Process on a Cycle (`arXiv:2606.08581v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Pile Process on a Cycle* by Itai Benjamini and Eric Shellef (`arXiv:2606.08581v1`, `Pile2.tex`).

## Source & Attribution

- **Title**: *The Pile Process on a Cycle*
- **Author(s)**: Itai Benjamini, Eric Shellef
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.08581 (`arXiv:2606.08581v1`); arXiv math.PR (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, and main theorems in `Papers.arxiv_2606_08581` are formalized and verified for `arXiv:2606.08581v1`:

- **Section 1**: General finite-graph pile process transition kernel `pileKernel`, mass conservation `totalParticles_stepConfig`, closed communicating class of balanced configurations (`isBalancedConfig_step`, `isBalancedConfig_reachable`, unique absorbing constant state `isBalancedConfig_eq_const_of_dvd` when `|V| ∣ m`, and `pileKernel_const`), cycle specialization `cyclePileKernel` on `SimpleGraph.cycleGraph n` started from `initialPile o`, stabilization hitting time `stabilizationTime`, level sets `levelSet`, level counts `levelCount`, and hole counts `holeCount`.
- **Section 2**: Cyclic arc decomposition (`openFwdArc`, `closedFwdArc`), separation invariant along trajectories (`isValidPileState_initialPile`, `isValidPileState_step`), and level-set diameter bound `cor_diameter` (`diam(L_H(t)) < 2n / H` for `H ≥ 2`).
- **Section 3**: Finite real multiset moment of inertia `momentInertia`, parallel-axis identity `momentInertia_eq_sum_sq_sub`, translation invariance `momentInertia_map_add`, two-sided movement identity (`two_sided_movement`), single-point unit-step bound (`abs_momentInertia_sub_le_of_move_one`), point insertion monotonicity (`momentInertia_le_cons`), point removal bound (`momentInertia_sub_erase_le`), and cut-coordinate invariance for `levelMomentInertia` (`I_H`) and `holeMomentInertia` (`I_0`).
- **Section 4**: Potential function `potentialG`, uniform upper and lower bounds `[-128 n^3, 81 n^3]`, hole-coordinate accounting (`deltaZero_weighted_sum_ge`), high-level accounting (`deltaHigh_weighted_sum_ge`), one-step expected drift lower bound `drift_lemma` (`γ = 1 / 6`), single-hole birth-death Lyapunov bound `oneHole_expected_step_le`, almost-sure finiteness `stabilizationTime_ae_lt_top`, and the cubic expected stabilization time upper bound `stabilizationTime_lintegral_le` / `cubic_upper_bound` (`𝔼_o[τ_n] ≤ 1255 n^3`).
- **Section 5**: Deterministic and expected quadratic transportation lower bound `stabilizationTime_ge_of_isValidCyclePath`, `transport_lower_bound_ae`, `transport_lower_bound_lintegral`, `transport_lower_bound_integral` (`τ_n ≥ ∑_{v ∈ C_n} d(o, v) = ⌊n^2 / 4⌋`), asymptotic `transport_lower_bound_omega` (`𝔼_o[τ_n] = Ω(n^2)`), stopping-time identity `K_{T_2} = M_0(T_2) = M_2(T_2)` (`holeCount_eq_levelCount_two_of_le_two`), `T_2 ≤ τ_n` (`maxHeightTwoTime_le_stabilizationTime`), and the conditional cubic lower bounds `conditional_cubic_lower_bound` and `cycle_conditional_cubic_lower_bound` from `ℙ(K_{T_2} ≥ a n) ≥ p` and `𝔼[τ_n - T_2 | ℱ_{T_2}] ≥ c K_{T_2}^3` (Monte Carlo simulation tables are empirical remarks and are omitted).

## Formalization Notes

None.

## Module Map

- `Papers/arxiv_2606_08581.lean`: Public umbrella export for all modules of `Papers.arxiv_2606_08581`.
- `Papers/arxiv_2606_08581/Process.lean`: General graph pile Markov chain, balanced class, cycle specialization, hitting time, and level sets.
- `Papers/arxiv_2606_08581/MomentOfInertia.lean`: Multiset moment of inertia identities and discrete perturbation estimates.
- `Papers/arxiv_2606_08581/Geometry.lean`: Cycle arcs, separation invariant, high-arc diameter bound, and cut-coordinate moments `I_H` and `I_0`.
- `Papers/arxiv_2606_08581/LowerBound.lean`: Transportation potential, quadratic lower bound, valid-path `a.e.` invariance, and conditional cubic lower bound.
- `Papers/arxiv_2606_08581/Potential.lean`: Potential function `G`, global bounds `[-128 n^3, 81 n^3]`, and single-step increment decomposition.
- `Papers/arxiv_2606_08581/HoleDrift.lean`: Hole-coordinate drift accounting (`Δ_0`).
- `Papers/arxiv_2606_08581/HighDrift.lean`: High-level potential drift accounting (`Δ_high`) and the full Drift Lemma.
- `Papers/arxiv_2606_08581/OneHoleWalk.lean`: Single-hole (`M_0 = 1`) nearest-neighbor birth-death Lyapunov estimate `4 d (n - d)`.
- `Papers/arxiv_2606_08581/UpperBound.lean`: Composite superharmonic Lyapunov function and cubic expected stabilization time upper bound.
