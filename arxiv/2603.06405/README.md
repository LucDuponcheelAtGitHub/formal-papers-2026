# Tag-specific Regret Minimization Problem in Outdoor Advertising (`arXiv:2603.06405`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dildar Ali, Abishek Salaria, Ansh Jasrotia, and Suman Banerjee,
*Tag-specific Regret Minimization Problem in Outdoor Advertising* (`arXiv:2603.06405`).

All results are formalized completely and unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero
megatheorems.

## Source & Attribution

- **Title**: *Tag-specific Regret Minimization Problem in Outdoor Advertising*
- **Author(s)**: Dildar Ali, Abishek Salaria, Ansh Jasrotia, Suman Banerjee
- **Copyright**: Copyright © 2026 Dildar Ali, Abishek Salaria, Ansh Jasrotia, Suman Banerjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.06405 (`arXiv:2603.06405v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers.arxiv_2603_06405` (`Papers/arxiv_2603_06405.lean`): top-level umbrella importing all
  submodules below.
- `Papers.arxiv_2603_06405.Model` (`Papers/arxiv_2603_06405/Model.lean`): Section 3.1–3.3
  (trajectory/billboard/slot databases, Definitions 1–7, Lemma 1 on non-negativity, monotonicity,
  and submodularity of billboard slot influence via `Cslib.Algorithms.Lean.Submodular.IsSubmodular`
  and `TauCeti.IsSubmodular`, non-monotonicity and non-submodularity of regret from the Abstract,
  existence of optimal allocations) and exact verification of Example 1 (Section 1).
- `Papers.arxiv_2603_06405.ThreeDimMatching` (`Papers/arxiv_2603_06405/ThreeDimMatching.lean`):
  3-Dimensional Matching (`3DM`) and unconditional `NP`-hardness via a multi-tape polynomial-time
  reduction from `Cslib.Complexity.PositiveOneInExactThreeSATThree`.
- `Papers.arxiv_2603_06405.N3DM` (`Papers/arxiv_2603_06405/N3DM.lean`) and
  `Papers.arxiv_2603_06405.N3DMHardness` (`Papers/arxiv_2603_06405/N3DMHardness.lean`):
  Numerical 3-Dimensional Matching (`N3DM`) and unconditional `NP`-hardness via a 5-coordinate
  base-`R` polynomial-time reduction from `ThreeDimMatching`.
- `Papers.arxiv_2603_06405.Hardness` (`Papers/arxiv_2603_06405/Hardness.lean`): Theorem 1
  (`main.tex:333–346`) — computational `TRMOAInstance`, `minTRMOA : Cslib.Complexity.MinOptProblem`,
  base-3 dominance (`base3_matching_uniqueness`), polynomial-time reduction `n3dmToTRMOA`, and
  unconditional `NP`-hardness of `TRMOAZeroRegret`, `TRMOADecision`, and `trmoaZeroPosGap`.
- `Papers.arxiv_2603_06405.Inapproximability` (`Papers/arxiv_2603_06405/Inapproximability.lean`):
  Theorem 1 inapproximability (`P = NP` from any polynomial-time `τ`-approximation for `minTRMOA`,
  and impossibility under `P ≠ NP`), exact regret equivalence with the literal unscaled
  disjoint-user realization `n3dmUnscaledModel`, and concrete `n = 2` positive and negative
  non-vacuity witnesses.
- `Papers.arxiv_2603_06405.Algorithms` (`Papers/arxiv_2603_06405/Algorithms.lean`): Section 4
  (Algorithms 1–4: AITS, BG, RG, RLS — stopping condition, submodular AITS bound, disjointness,
  inter-tag round-robin fairness `|S_{i,t₁}| - |S_{i,t₂}| ≤ 1`, RLS monotone improvement over RG
  and all `N` iterations, and evaluation complexity bounds) and Section 5.2 parameter identities.

## Coverage Table

All declarations live in `namespace Papers.arxiv_2603_06405`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Abstract: regret is non-monotone and non-submodular (`main.tex:93`) | `advertiserRegret_not_monotone_antitone_submodular`, `advertiserRegret_not_supermodular` | `Model` |
| Example 1 (`Exalmpe:1`, Tables 1–4, `main.tex:113–188`) | `example1Model`, `example1Strategy1`, `example1Strategy2`, `example1Model_advInfluence`, `example1Strategy1_deviations`, `example1Strategy2_deviations`, `example1Strategy1_totalRegret`, `example1Strategy2_totalRegret`, `example1_strategy2_lt_strategy1_iff`, `example1_strategy2_lt_strategy1_default`, `example1_strategy1_lt_strategy2_at_one` | `Model` |
| Section 3.1: Trajectory, billboard, and slot databases (`main.tex:221–227`) | `TrajectoryRecord`, `BillboardRecord`, `trajectoryUsers`, `trajectoryLocations`, `SlotDatabase`, `SlotDatabase.slots`, `SlotDatabase.card_slots` | `Model` |
| Definition 1 (`Def:Inf_slot`, `Eq:inf`, `main.tex:231–236`) | `unionProb`, `slotInfluence`, `slotInfluence_eq` | `Model` |
| Lemma 1 (`lem:inf`, `main.tex:238–240`) | `slotInfluence_nonneg`, `slotInfluence_monotone`, `slotInfluence_submodular`, `slotInfluence_tauCetiSubmodular`, `lemma1_slotInfluence_properties` | `Model` |
| Definition 2 (`Def:Tagprobability`, `Eq:Tagspecificprobability`, `main.tex:247–252`) | `tagInfluenceProb`, `tagInfluenceProb_eq`, `tagInfluenceProb_nonneg`, `tagInfluenceProb_monotone`, `tagInfluenceProb_submodular`, `totalTagInfluence` | `Model` |
| Definition 3 (`Def:TSIBS`, `Eq:TSIBS`, `main.tex:256–262`) | `tagSlotInfluence`, `tagSlotInfluence_eq`, `tagSlotInfluence_nonneg`, `tagSlotInfluence_monotone`, `tagSlotInfluence_submodular`, `tagSlotInfluence_eq_sum_of_disjoint_users` | `Model` |
| Definition 4 (`Def:Regret-model`, `main.tex:276–286`) | `unsatisfiedRegret`, `excessiveRegret`, `advertiserRegret`, `advertiserRegret_eq_unsatisfied_add_excessive`, `advertiserRegret_nonneg`, `advertiserRegret_eq_zero_iff`, `advertiserRegret_scale`, `advertiserRegret_antitone_delta` | `Model` |
| Definition 5 (`Def:FA`, `main.tex:299–301`) | `TRMOAModel.IsDisjointAllocation`, `TRMOAModel.IsFeasibleAllocation`, `TRMOAModel.isFeasibleAllocation_of_totalRegret_eq_zero` | `Model` |
| Definition 6 (`Def:TR`, `Eq:Total_Regret`, `main.tex:305–310`) | `TRMOAModel.totalRegret`, `TRMOAModel.totalRegret_eq_unsatisfied_add_excessive`, `TRMOAModel.totalRegret_nonneg`, `TRMOAModel.totalRegret_eq_zero_iff`, `TRMOAModel.totalRegret_antitone_delta` | `Model` |
| Definition 7 (`Def:Problem`, `main.tex:314–320`) | `TRMOAModel`, `TRMOAModel.IsWellPosed`, `TRMOAModel.optRegret`, `TRMOAModel.optRegret_le`, `TRMOAModel.exists_optimal_allocation`, `TRMOAInstance`, `minTRMOA` | `Model`, `Hardness` |
| Theorem 1 background: `3DM` and `N3DM` `NP`-hardness (`main.tex:337`) | `ThreeDimMatching`, `threeDimMatching_npHard`, `N3DM`, `n3dm_npHard` | `ThreeDimMatching`, `N3DM`, `N3DMHardness` |
| Theorem 1 (`main.tex:333–346`): `NP`-hardness and inapproximability of TRMOA | `base3_matching_uniqueness`, `n3dmToTRMOA`, `computableInPolyTime_n3dmToTRMOA`, `n3dmToTRMOA_zeroRegret_iff`, `trmoaZeroRegret_npHard`, `trmoaDecision_npHard`, `trmoaZeroPosGap_npHard`, `P_eq_NP_of_trmoa_approx`, `no_polyTime_trmoa_approx_of_P_ne_NP`, `n3dmUnscaledModel`, `n3dmUnscaledModel_totalRegret_eq_scaled`, `n3dmYesWitness_trmoa_zeroRegret`, `n3dmNoWitness_trmoa_posRegret` | `Hardness`, `Inapproximability` |
| Algorithm 1 (`Algo:AITS`, `main.tex:353–376`) | `tagSetInfluence`, `aitsLoop`, `aitsRun`, `aits`, `aits_subset`, `aitsRun_steps_eq_card`, `aitsRun_stopping_condition`, `aitsRun_work_le`, `aits_submodular_approx_bound` | `Algorithms` |
| Algorithm 2 (`Algo:RR-Tag-Greedy`, BG, `main.tex:381–430`) | `budgetDemandRatio`, `sortAdvertisersByRatio`, `sortAdvertisersByRatio_pairwise`, `regretGainPerCost`, `roundRobinGreedy`, `roundRobinGreedy_isDisjointAllocation`, `roundRobinGreedy_tag_fairness`, `roundRobinGreedy_evals_le`, `example1_roundRobinGreedy_witness` | `Algorithms` |
| Algorithm 3 (`Algo:RR-Randomized-Greedy`, RG, `main.tex:433–485`) | `stochasticGreedySampleSize`, `stochasticGreedySampleSize_pos`, `randomizedRoundRobinGreedyFrom`, `randomizedRoundRobinGreedy`, `randomizedRoundRobinGreedy_isDisjointAllocation`, `randomizedRoundRobinGreedy_tag_fairness`, `randomizedRoundRobinGreedy_evals_le` | `Algorithms` |
| Algorithm 4 (`Algo:RLS`, RLS, `main.tex:490–542`) | `rlsRandomPass`, `rlsLoop`, `randomizedLocalSearch`, `rlsLoop_regret_le_init`, `rlsLoop_regret_le_iter`, `randomizedLocalSearch_isDisjointAllocation`, `randomizedLocalSearch_work_le` | `Algorithms` |
| Section 5.2: Experimental parameter relations (`main.tex:585–588`) | `totalDemand`, `totalSupply`, `demandSupplyRatio`, `avgIndivDemandRatio`, `avgIndivDemandRatio_eq_alpha_div_card` | `Algorithms` |

## Formalization Notes

- **Example 1 (`Exalmpe:1`, `main.tex:146`, `arXiv:2603.06405`)**: The text states without
  specifying a penalty ratio `δ` that Strategy II yields lower total regret than Strategy I.
  Evaluating Definition 4 (`Def:Regret-model`) on Tables 1–4 gives exact regrets
  `R(Strategy I) = 63 / 2 - (729 / 28) * δ` (`example1Strategy1_totalRegret`) and
  `R(Strategy II) = 138 / 7 - (27 / 2) * δ` (`example1Strategy2_totalRegret`), so Strategy II
  strictly outperforms Strategy I if and only if `δ < 110 / 117 ≈ 0.9402`
  (`example1_strategy2_lt_strategy1_iff`). This holds at the paper's default `δ = 0.5`
  (`example1_strategy2_lt_strategy1_default`), whereas at `δ = 1` Strategy I achieves strictly
  lower total regret (`153 / 28 < 87 / 14`, proved in `example1_strategy1_lt_strategy2_at_one`).

## Modeling Notes

- **Theorem 1 rational probability scaling (`main.tex:338`)**: In `n3dmToTRMOA`, slot weights and
  advertiser demands are scaled by `1 / (10 * c)` so every user-slot probability lies in
  `(0, 1) ∩ ℚ` while keeping the instance bit-length polynomial in the binary-encoded `N3DM` input.
  Because `advertiserRegret` is scale-invariant (`advertiserRegret_scale`), every allocation has
  identical total regret in `n3dmToTRMOA x` and in the literal unscaled disjoint-user realization
  `n3dmUnscaledModel x` (`n3dmUnscaledModel_totalRegret_eq_scaled`).
- **Definition 5 vs. Definition 7 search space**: TRMOA (`Def:Problem`) minimizes total regret over
  pairwise-disjoint allocations (`TRMOAModel.IsDisjointAllocation`), since unsatisfied advertisers
  incur unsatisfied regret under `Def:Regret-model` and negative `N3DM` instances admit no
  demand-satisfying allocation. `TRMOAModel.IsFeasibleAllocation` captures `Def:FA`, and every
  zero-regret allocation is feasible (`isFeasibleAllocation_of_totalRegret_eq_zero`).
- **Section 4 pseudocode guards**: `aitsLoop` terminates cleanly when `T \ T'` becomes empty, and
  the round-robin inner loop `rrAdvLoop` advances the tag pointer modulo `|T'_i|` (the refined tag
  list) with an explicit `T'_i ≠ []` guard.
