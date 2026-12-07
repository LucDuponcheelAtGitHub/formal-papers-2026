# Fast Makespan Minimization via Short ILPs (`arXiv:2602.06514`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Danny Hermelin and Dvir Shabtay, *"Fast Makespan Minimization via Short ILPs"* (`arXiv:2602.06514`).

## Source & Attribution

- **Title**: *Fast Makespan Minimization via Short ILPs*
- **Author(s)**: Danny Hermelin, Dvir Shabtay
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2602.06514 (`arXiv:2602.06514v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers the scheduling models, short-ILP formulations, sound structural lemmas, formal disproofs of the false short-ILP equivalence lemmas, and an unconditional transdichotomous Word-RAM proof of **Corollary 1** (`R2 || C_max`), all verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

During formalization, we found that the core short-ILP equivalence mechanism used in Sections 3–6 (`lem:ILP1`, `ILP_2`, `lem:ILP3`, `lem:ReleaseDates`, and `lem:Eligable`) does not hold as stated for `n ≥ 4` (while `lem:ILP1` does hold for `n ≤ 3`, proved in `lemma_ilp1_of_le_three`): the base-`n` objective `Z(x) ≥ 0` ensures only that the largest omitted job index `j₁` precedes the largest over-assigned job index `j₂`, and cannot prevent a single large over-assigned job from dominating smaller missing jobs in `Z(x)` while still leaving an infeasible schedule. Moreover, `no_linear_objective_for_ilp1` proves that no linear objective function can restore equivalence for `ILP_1` at `n = 4, m = 2`.

Accordingly:

- Every sound definition, forward soundness implication, `ILP_0` equivalence, `n ≤ 3` sharpness result, release-date Earliest-Release-Date characterization, eligible-machine type bound `≤ 2^m - 1`, and exact `ILP_6` equivalence / 2-constraint `ILP-bounded` reduction is proved unconditionally in `Papers.arxiv_2602_06514`.
- Each refuted key equivalence lemma (`lem:ILP1`, `ILP_2`, `lem:ILP3`, `lem:ReleaseDates` in both literal and speed-scaled forms, and `lem:Eligable`) is formally disproved under standard Lean axioms with explicit standing-hypothesis non-vacuity witnesses in `Refutations.lean`, and the five strictly dependent downstream complexity claims (Theorems 1, 4, 5, 6, and 7) are omitted.
- **Corollary 1** (`main.tex:510-512`: `R2 || C_max` in `Õ(p_max^6 · n)` time) is logically independent of the refuted lemmas and is proved unconditionally in the `Cslib.WordRAM` model (`corollary_r2_makespan_time` and `corollary_r2_makespan_p6_bound`), establishing a tighter `O(n + p_max^4 log(n p_max))` instruction bound and deriving the stated `Õ(p_max^6 · n)` bound as an immediate corollary.

## Formalization Notes

1. **Base-`n` objective exchange step (`main.tex:309-324`, `336`, `348-356`, `416-425`, `459-468`, `arXiv:2602.06514`)**:
   In the proof of Lemma 1 (`lem:ILP1`, `main.tex:309-312`), the objective condition `Z(x) = ∑_{j=1}^n n^j (∑_i x_{i,j} - 1) ≥ 0` correctly implies that the largest index `j₁` with `∑_i x_{i,j₁} = 0` is strictly smaller than the largest index `j₂` with `∑_i x_{i,j₂} > 1` (formalized in `Papers.arxiv_2602_06514.ilp1_largest_zero_lt_largest_gt_one`). However, performing one swap `x_{i,j₂} ← x_{i,j₂} - 1`, `x_{i,j₁} ← x_{i,j₁} + 1` decreases `Z(x)` and need not preserve `Z(x') ≥ 0` when another omitted job has index larger than all remaining over-assigned jobs. Concretely, `Papers.arxiv_2602_06514.exists_ilp1_counterexample` exhibits `m = 2`, `n = 4`, strictly increasing processing times `p = (1, 11, 12, 13)`, distinct speeds `q = (2, 3)`, and `C = 7`: total processing volume `37` exceeds total machine capacity `(2 + 3) · 7 = 35` so `ILP_0` is infeasible, yet assigning jobs `(0, 0, 3, 3)` (binary variables `x_{i,j} ∈ {0, 1}`) is feasible for `ILP_1` with `Z(x) = 180 > 0`.

   All refutations are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on instances satisfying every standing and local hypothesis of the paper (SPT ordering `p₁ ≤ ⋯ ≤ p_n`, positive integer processing times and machine speeds, `m ≥ 1`, `n ≥ 1`, etc.), each paired with an explicit standing-hypothesis non-vacuity theorem:
   - **Lemma 1** (`lem:ILP1`, `main.tex:309-312`): negated in `Papers.arxiv_2602_06514.not_lemma_ilp1` (witnessed by `Papers.arxiv_2602_06514.exists_ilp1_counterexample`, standing hypotheses witnessed by `Papers.arxiv_2602_06514.ilp1_standing_hyps_nonvacuous`). The threshold `n = 4` is sharp (`lemma_ilp1_of_le_three` proves Lemma 1 for `n ≤ 3`), and `Papers.arxiv_2602_06514.no_linear_objective_for_ilp1` shows that at `n = 4, m = 2` no linear objective function can make the `ILP_1` feasible region equivalent to `ILP_0`. Downstream result not formalized: Theorem 1 (`thm:main`, `main.tex:135-138`, `Qm || C_max` in `Õ(p_max^{2m+2} + n)` via `ILP_1`).
   - **`ILP_2` equivalence** (`main.tex:336`): negated in `Papers.arxiv_2602_06514.not_ilp2_sound` (standing hypotheses witnessed by `Papers.arxiv_2602_06514.ilp2_standing_hyps_nonvacuous`). Downstream result not formalized (depends on `ILP_2` equivalence and Lemma 1): Theorem 4 (`main.tex:338-340`, `Qm | cap | C_max` in `Õ(p_max^{4m+2} + n)` via `ILP_2`).
   - **Lemma 2** (`lem:ILP3`, `main.tex:348-350`): negated in `Papers.arxiv_2602_06514.not_lemma_ilp3` (witnessed by `Papers.arxiv_2602_06514.exists_ilp3_counterexample`, standing hypotheses witnessed by `Papers.arxiv_2602_06514.ilp3_standing_hyps_nonvacuous`). Downstream result not formalized: Theorem 5 (`main.tex:363-365`, `Qm | rej | C_max` in `Õ((p_max + w_max)^{(m+2)(m+3)} · n)` via `ILP_3`).
   - **Lemma 4** (`lem:Eligable`, `main.tex:459-462`): negated in `Papers.arxiv_2602_06514.not_lemma_eligible` (witnessed by `Papers.arxiv_2602_06514.exists_ilp5_counterexample`, standing hypotheses witnessed by `Papers.arxiv_2602_06514.ilp5_standing_hyps_nonvacuous`). Downstream result not formalized: Theorem 7 (`main.tex:474-476`, `Rm | p_{i,j} ∈ {p_j, ∞} | C_max` in `Õ(p_max^{2^{m+1}+2m-2} + n)` via `ILP_5`).

2. **Release-date capacity bound scaling (`main.tex:380-419`, `arXiv:2602.06514`)**:
   In Section 5, `ILP_4` writes the suffix load bound on machine `i` starting at release date `r^{(k)}` as `q_i C - r^{(k)}`, omitting the speed factor `q_i` on `r^{(k)}` relative to the exact Earliest-Release-Date condition `∑_{j ∈ S_i, r_j ≥ r^{(k)}} p_j ≤ q_i (C - r^{(k)})` (`releaseSchedule_iff_suffix_bound`). `ilp4_literal_vs_scaled_discrepancy` exhibits an explicit instance where the literal bound `q_i C - r^{(k)}` admits a feasible `ILP_4` solution with `Z = 0` even though no valid release-date schedule exists. Lemma 3 (`lem:ReleaseDates`, `main.tex:416-419`) is negated under both the literal bound (`Papers.arxiv_2602_06514.not_lemma_releaseDates`) and the speed-scaled bound `q_i (C - r^{(k)})` (`Papers.arxiv_2602_06514.not_lemma_releaseDates_scaled`), witnessed by `Papers.arxiv_2602_06514.exists_ilp4_counterexample` and `Papers.arxiv_2602_06514.ilp4_standing_hyps_nonvacuous`. Downstream result not formalized: Theorem 6 (`main.tex:427-429`, `Qm | r_j ≥ 0 | C_max` via `ILP_4`).

3. **Binary constraint non-relaxability in `ILP_6` (`main.tex:501-509`, `arXiv:2602.06514`)**:
   After displaying `ILP_6`, the paper remarks that relaxing `x_j ∈ {0, 1}` to `x_j ∈ ℕ` fails by setting `x_j = 2` when `p_{2,j}` is sufficiently smaller than `p_{1,j}`. Because the second constraint is `∑_j p_{2,j} (1 - x_j) + s_2 = C` (with `s_2 ≥ 0`), setting `x_j = 2` subtracts `p_{2,j}` from the machine-2 sum while adding `2 p_{1,j}` to machine 1; thus non-relaxability actually occurs when `p_{1,j}` is smaller than `p_{2,j}` (formalized in `ilp6_binary_relaxation_unsound`).

4. **Unconditional Word-RAM formalization of Corollary 1 (`main.tex:510-512`, `arXiv:2602.06514`)**:
   The paper derives Corollary 1 (`R2 || C_max` in `Õ(p_max^6 · n)` time) by combining `ILP_6` with the bounded-ILP solver of Eisenbrand and Weismantel (Theorem 2, `thm:ILP-bounded`). To prove Corollary 1 unconditionally under standard Lean axioms without introducing any axiomatic black box for Theorem 2, we formalize an exact 36-register Word-RAM solver in `Cslib.WordRAM` using the bounded-knapsack reformulation of `R2 || C_max`, a 1D Steinitz proximity bound `‖x* - g‖₁ ≤ 2 p_max - 1` around the greedy fractional prefix (`R2Proximity.lean`), per-weight prefix-cap majorization and sentinel 1D dynamic programming (`R2DynamicProg.lean`), and binary search (`R2WordRAMPrep.lean`–`R2WordRAM.lean`), achieving `O(n + p_max^4 log(n p_max))` instructions (`corollary_r2_makespan_time`) and implying Corollary 1's `Õ(p_max^6 · n)` bound (`corollary_r2_makespan_p6_bound`).

## Upstream `Cslib` / `CslibFrontier` Reuse

- `Cslib.Algorithms.Lean.Scheduling.load`, `Cslib.Algorithms.Lean.Scheduling.makespan` (bridged in `Defs.lean` via `relatedLoad_eq_cslib_load` and `makespan_identical_eq_cslib`)
- `Cslib.GameTheory.UnrelatedLoadBalancingGame`, `Cslib.GameTheory.LoadBalancingGame` (bridged in `Defs.lean` via `makespan_cast_eq_unrelatedGame` and `relatedFeasible_iff_game_makespan_le`)
- `Cslib.WordRAM.Code`, `Cslib.WordRAM.ExecWithin`, `Cslib.WordRAM.InputFits`, `Cslib.WordRAM.logWidth`, `Cslib.WordRAM.UniformComputableInTimeLogWord` (`R2WordRAMPrep.lean`–`R2WordRAM.lean`)

## Module & Declaration Map

| Paper item (`main.tex`) | Status | Lean 4 declaration (`Papers.arxiv_2602_06514`) | Module |
| --- | --- | --- | --- |
| Scheduling models (`P`, `Q`, `cap`, `rej`, `r_j`, `M_j`, `R2`) | Formalized | `makespan`, `relatedFeasible`, `capFeasible`, `rejFeasible`, `ReleaseSchedule`, `eligibleFeasible`, `makespanR2`, `optMakespanR2` | `Defs.lean` |
| `ILP-bounded`, `ILP-unbounded`, `ILP_0`–`ILP_6` (`main.tex:250-508`) | Formalized | `ILPBoundedFeasible`, `ILPUnboundedFeasible`, `ILP0Feasible`–`ILP6Feasible`, `ilp0Feasible_iff_exists_schedule` | `Defs.lean` |
| Forward soundness of `ILP_1`–`ILP_5` & base-`n` zero characterization | Proved | `ilp1_of_ilp0Related`, `ilp2_of_capFeasible`, `ilp3_of_ilp0Rej`, `ilp4Scaled_of_releaseSchedule`, `ilp5_of_eligibleFeasible`, `ilpObjective_eq_zero_iff` | `ShortILPs.lean` |
| Lemma 1 (`lem:ILP1`, `main.tex:309-312`) | Refuted (`n ≥ 4`); proved (`n ≤ 3`) | `not_lemma_ilp1`, `exists_ilp1_counterexample`, `no_linear_objective_for_ilp1`, `ilp1_largest_zero_lt_largest_gt_one`, `lemma_ilp1_of_le_three` | `Refutations.lean`, `ShortILPs.lean` |
| `ILP_2` equivalence (`main.tex:336`) | Refuted | `not_ilp2_sound`, `ilp2_standing_hyps_nonvacuous` | `Refutations.lean` |
| Lemma 2 (`lem:ILP3`, `main.tex:348-350`) | Refuted | `not_lemma_ilp3`, `exists_ilp3_counterexample`, `ilp3_standing_hyps_nonvacuous` | `Refutations.lean` |
| Release-date ERD equivalence & scaling discrepancy (`main.tex:380-419`) | Proved | `releaseSchedule_iff_suffix_bound`, `ilp4_literal_vs_scaled_discrepancy` | `ShortILPs.lean` |
| Lemma 3 (`lem:ReleaseDates`, `main.tex:416-419`) | Refuted (literal & scaled) | `not_lemma_releaseDates`, `not_lemma_releaseDates_scaled`, `exists_ilp4_counterexample` | `Refutations.lean` |
| Eligible-machine type bound `≤ 2^m - 1` (`main.tex:470`) | Proved | `eligible_type_card_le` | `ShortILPs.lean` |
| Lemma 4 (`lem:Eligable`, `main.tex:459-462`) | Refuted | `not_lemma_eligible`, `exists_ilp5_counterexample`, `ilp5_standing_hyps_nonvacuous` | `Refutations.lean` |
| `ILP_6` equivalence, 2-row reduction & binary non-relaxability (`main.tex:501-509`) | Proved | `ilp6Feasible_iff_exists_schedule`, `ilp6_reduces_to_ilpBounded`, `ilp6_binary_relaxation_unsound` | `ShortILPs.lean` |
| Bounded-knapsack proximity & 1D Steinitz lemma | Proved | `r2_exists_schedule_iff_knapsack`, `exists_equal_sum_sublists`, `knapsack_proximity` | `R2Proximity.lean` |
| Prefix-cap majorization & sentinel 1D DP equivalence | Proved | `exists_capForward_ge_value`, `exists_capForward_le_value`, `dpAdd_spec`, `dpRemInf_spec`, `dpDecide_iff_exists_schedule` | `R2DynamicProg.lean` |
| Word-RAM solver stages (scan, type table, sort, greedy, DP, binary search) | Proved | `scanInput_exec`, `buildTypes_exec`, `sortTypes_exec`, `greedy_exec`, `dpAddRun_exec`, `dpRemRun_exec`, `combine_exec`, `decide_exec`, `r2Makespan_exec` | `R2WordRAMPrep.lean`–`R2WordRAM.lean` |
| Corollary 1 (`main.tex:510-512`: `R2 \|\| C_max` in `Õ(p_max^6 · n)`) | Proved | `corollary_r2_makespan_time`, `corollary_r2_makespan_p6_bound`, `r2_soundness_nonvacuous` | `R2WordRAM.lean` |
| Theorems 1, 4, 5, 6, 7 (`main.tex:135-138`, `338-340`, `363-365`, `427-429`, `474-476`) | Omitted (depend on refuted lemmas) | See `## Formalization Notes` | — |
