# Envy-Free School Redistricting Between Two Groups (`arXiv:2603.19701`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Daisuke Shibatani and Yutaro Yamaguchi, *"Envy-Free School Redistricting Between Two Groups"* (`arXiv:2603.19701`), establishing both the abstract existence and the multi-tape Turing machine polynomial-time constructibility of 1-relaxed envy-free allocations for arbitrary two-group school redistricting instances.

## Source & Attribution

- **Title**: *Envy-Free School Redistricting Between Two Groups*
- **Author(s)**: Daisuke Shibatani, Yutaro Yamaguchi
- **Copyright**: Copyright © 2026 Daisuke Shibatani, Yutaro Yamaguchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.19701 (`arXiv:2603.19701v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2603_19701` and are exported via `Papers/arxiv_2603_19701.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | `SchoolRedistrictingInstance`, `Allocation`, Definition 1 (`def:1-relax`), perfectly-swapped allocations, discrepancy `Δ`, balance, potential `Φ`, and directed graph `G_X` |
| `EasyAndSwapped.lean` | Lemma 1 (`lem:a`, unequal group sizes) and Lemma 2 (`lem:b`, no perfectly-swapped allocation) |
| `NetworkCirculation.lean` | General circulation integrality (Schrijver Thms 11.2–11.3 via Edmonds–Karp max-flow), Figure 1 network, and Lemma 3 (`lem:d`) |
| `Adjustment.lean` | Algorithm 1 (`alg:adjustment`), Lemmas 4–7 (`lem:e`–`lem:h`), and abstract existence for Theorem 1 (`thm:a`) |
| `PolyTimeCore.lean` | Concrete integer instances (`ConcreteInstance`), canonical binary bit-string encoding (`encInstance`), Word-RAM-to-Turing Hungarian bridge, and polynomial-time Lemma 1 (`solveUnequalList`) |
| `PolyTimeMatch.lean` | Polynomial-time perfectly-swapped allocation search (`findPerfectlySwappedList`, `main.tex:224-227`) |
| `PolyTimeBalance.lean` | Polynomial-time balancing subroutine (`computeBalancedList`, Lemma 3) |
| `PolyTime.lean` | Executable layered-BFS Algorithm 1 (`adjustLoopList`, Lemma 6) and complete polynomial-time solver `redistrictTwoGroups` (Theorem 1) |
| `Witnesses.lean` | Concrete non-degenerate joint-hypothesis non-vacuity witnesses (`witnessEqualInst`, `witnessEqualConcrete`, `witnessUnequalInst`, `witnessUnbalancedInst`) |

## Theorem Mapping

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2603_19701.*`) | Notes |
| :--- | :--- | :--- |
| Model & Definition 1 (`def:1-relax`, `main.tex:111-122`) | `SchoolRedistrictingInstance`, `Allocation`, `Allocation.Envies`, `Allocation.IsOneRelaxedEnvyFree` | Exact equations (a)–(d); self-envy automatically impossible (`Allocation.not_envies_self`) |
| Theorem 1 (`thm:a`, `main.tex:141-144`) — existence | `exists_oneRelaxedEnvyFree` | Holds for any `[AddCommMonoid R] [LinearOrder R]` (incl. `ℝ`, `ℚ`, `ℤ`) |
| Theorem 1 (`thm:a`, `main.tex:141-144`) — polytime | `redistrictTwoGroups`, `redistrictTwoGroups_spec`, `polyTime_redistrictTwoGroups`, `exists_polyTime_oneRelaxedEnvyFree` | Multi-tape Turing machine polynomial time (`Turing.MultiTapeTM.ComputableInPolyTime`) |
| Lemma 1 (`lem:a`, `main.tex:154-187`) | `isOneRelaxedEnvyFree_of_maximizes_smaller_group`, `exists_oneRelaxedEnvyFree_of_ne_card`, `solveUnequalList_spec`, `solveUnequalList_envyFree`, `polyTime_solveUnequalList` | Existence, maximizer characterization, and polynomial-time Hungarian reduction |
| Lemma 2 (`lem:b`, `main.tex:194-222`) | `isOneRelaxedEnvyFree_of_no_perfectlySwapped` | Equal group sizes; no perfectly-swapped allocation implies 1-relaxed envy-free |
| Perfectly-swapped finder (`main.tex:224-227`) | `findPerfectlySwappedList`, `findPerfectlySwappedList_some_spec`, `findPerfectlySwappedList_none_spec`, `polyTime_findPerfectlySwappedList` | Decides existence and constructs `B'` via two 0/1 Hungarian instances in polytime |
| Lemma 3 (`lem:d`, `main.tex:233-368`) | `exists_int_circulation_of_rat_circulation`, `balanceNetwork`, `exists_balanced_amountPreserving_of_perfectlySwapped`, `computeBalancedList_spec`, `polyTime_computeBalancedList` | Exact Fig. 1 half-integral circulation, circulation integrality, and polytime balancing |
| Lemma 4 (`lem:e`, `main.tex:375-416`) | `exists_adjusted_allocation`, `adjustLoopList_spec` | Balanced `A` + perfectly-swapped `A'` yields 1-relaxed envy-free `X` in polytime |
| Algorithm 1 (`alg:adjustment`, `main.tex:393-411`) | `SimpleStudentPath`, `updateAlongPath`, `updateAlongPath_spec`, `adjustStepList`, `adjustLoopList` | Both abstract path-update specification and executable BFS-based implementation |
| Lemma 5 (`lem:f`, `main.tex:419-462`) | `exists_deficient_reachable` | Every excess school in `A^+_X` reaches a deficient school in `A^-_X` in `G_X` |
| Lemma 6 (`lem:g`, `main.tex:464-475`) | `adjustment_terminates_and_spec`, `polyTime_adjustLoopList` | Exact iteration bound `Φ_A / 2 ≤ |M| / 2` and multi-tape TM polynomial time |
| Lemma 7 (`lem:h`, `main.tex:477-513`) | `isOneRelaxedEnvyFree_of_equal_group_counts`, `adjustment_terminates_and_spec` | Terminal allocation satisfies `|X⁻¹_0(k)| = |X⁻¹_1(k)|`, `maxCapacityDev ≤ 1`, and 1-relaxed envy-freeness |

## Upstream Library Reuse

- `CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp` (`Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense_correct`): proves general circulation integrality (`exists_int_circulation_of_rat_circulation`) via an auxiliary `s`-`t` flow reduction.
- `CslibFrontier.Algorithms.WordRAM.Hungarian.{Instance,Programs}` (`Cslib.Algorithms.WordRAM.Hungarian.assignmentProgram`, `computesListInTime_assignment`, `Instance.isMinCostPerfectMatching_assignment`): provides the verified minimum-cost perfect matching Word-RAM solver.
- `CslibFrontier.Computability.WordRAM.Turing.ListOutput` (`Cslib.WordRAM.Program.ComputesListInTime.turingComputableInPolyTime_of_width`) and `CslibFrontier.Computability.Machines.Turing.MultiTape.*`: lift the Word-RAM Hungarian solver and list/BFS loops to multi-tape Turing machine polynomial time (`Turing.MultiTapeTM.ComputableInPolyTime`).

## Scope & Encoding Notes

- **General value codomain vs. concrete Turing-machine encoding**: The abstract existence results (`Defs.lean`, `EasyAndSwapped.lean`, `NetworkCirculation.lean`, `Adjustment.lean`) are proved for any linearly ordered additive commutative monoid `R` of school values (`[AddCommMonoid R] [LinearOrder R]`), directly covering `ℝ`, `ℚ`, and `ℤ`. For the multi-tape Turing machine polynomial-time theorems (`PolyTimeCore.lean`, `PolyTimeMatch.lean`, `PolyTimeBalance.lean`, `PolyTime.lean`), concrete finite instances (`ConcreteInstance`) use binary-encoded integer school values `value : Fin m → ℤ` (equivalently cleared-denominator rational weights) under the canonical bit-string encoding `encInstance`.
- **Source fidelity**: Every definition, lemma, algorithm, and theorem in `main.tex` (`arXiv:2603.19701`) is formalized faithfully as stated under standard Lean axioms.
