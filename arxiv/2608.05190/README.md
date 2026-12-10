# Some Generalizations of the Bridge and Torch Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Some Generalizations of the Bridge and Torch Problem"* by Pang Ern Thang and Gerard Sayson (`arXiv:2608.05190v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2608_05190`.

## Formalization Notes

### 1. Existential Quantifier in Section 3, Lemma 6

- **Source location**: `for_jis.tex`, lines 404–410 (`arXiv:2608.05190v1`), citing Sniedovich (2002).
- **Source statement**: *"Only the fastest person on $\mathsf{R}$ makes a return trip to $\mathsf{L}$."*
- **Mathematical note**: Interpreted universally across all optimal schedules, this property does not hold whenever two fast support movers cross together to the right bank and return in either order at the same total cost:
  - For capacity $c = 2$ and $n = 4$ ($T_2(4) = 11$), the schedule $\{1, 2\} \to \mathsf{R}$ (cost $2$), $\{2\} \to \mathsf{L}$ (cost $2$), $\{3, 4\} \to \mathsf{R}$ (cost $4$), $\{1\} \to \mathsf{L}$ (cost $1$), $\{1, 2\} \to \mathsf{R}$ (cost $2$) achieves the minimum total crossing time $11$ (matching the block reduction in Section 2, line 229 of `for_jis.tex`), yet on step 2 person $2$ returns from $\mathsf{R} = \{1, 2\}$ while the strictly faster person $1$ is also present on $\mathsf{R}$.
  - Similarly, for capacity $c = 3$ and $n = 6$ ($T_3(6) = 14$), the schedule $\{1, 2, 3\} \to \mathsf{R}$ (cost $3$), $\{2\} \to \mathsf{L}$ (cost $2$), $\{4, 5, 6\} \to \mathsf{R}$ (cost $6$), $\{1\} \to \mathsf{L}$ (cost $1$), $\{1, 2\} \to \mathsf{R}$ (cost $2$) achieves the minimum total crossing time $14$, while on step 2 person $2$ returns from $\mathsf{R} = \{1, 2, 3\}$ instead of person $1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2608_05190.lemma6_counterexample_c2` (`Papers/arxiv_2608_05190/ReturnOrder.lean`) exhibits `lemma6CounterexampleC2 : BridgeSchedule 2 4 (initialState 4) (terminalState 4)` satisfying `lemma6CounterexampleC2.cost = minCrossingTime 2 4` and `¬ AllReturnsFastestOnRight lemma6CounterexampleC2`.
  - `Papers.arxiv_2608_05190.lemma6_counterexample_c3` (`Papers/arxiv_2608_05190/CapacityThree.lean`) exhibits `lemma6CounterexampleC3 : BridgeSchedule 3 6 (initialState 6) (terminalState 6)` satisfying `lemma6CounterexampleC3.cost = minCrossingTime 3 6` and `¬ AllReturnsFastestOnRight lemma6CounterexampleC3`.
- **Amended statement and downstream impact**: Replacing any multi-person or slower return move by the single fastest person currently on $\mathsf{R}$ (and swapping roles on subsequent crossings) never increases total crossing time, so **there exists** an optimal schedule in which every return move is made solely by the fastest person on $\mathsf{R}$. This existential refinement is formalized for all capacities $c$ and all $n$ as `Papers.arxiv_2608_05190.exists_schedule_allReturnsFastestOnRight_le` and `Papers.arxiv_2608_05190.exists_optSchedule_fastest_returns` (`Papers/arxiv_2608_05190/ReturnOrder.lean`). Moreover, Lemma 7, Proposition 8, and Theorem 4 hold unconditionally for **every** optimal capacity-$3$ schedule via the strict `+1` dynamic-programming potential gap (`Papers.arxiv_2608_05190.optSchedule_three_no_slow_return` and `Papers.arxiv_2608_05190.optSchedule_three_allReturnsLeFour` in `Papers/arxiv_2608_05190/CapacityThree.lean`).

## Source & Attribution

- **Title**: *Some Generalizations of the Bridge and Torch Problem*
- **Author(s)**: Pang Ern Thang, Gerard Sayson
- **Copyright**: Copyright © 2026 Pang Ern Thang, Gerard Sayson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05190 (`arXiv:2608.05190v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, propositions, lemmas, theorems, examples, and tables from Sections 2–4 of `arXiv:2608.05190v1` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Capacity-two case)**:
  - Parity-interpolation identity (`oddEvenSeq_eq`, Lemma 2).
  - Canonical-state order-2 recurrence $T(k) = T(k - 2) + k + 5$ for $k \ge 4$ (`minCrossingTime_two_recurrence`, `optCost_two_canonicalState`) and closed-form formulas $T(n) = \frac{n^2}{4} + 3n - 5 + \frac{(-1)^n - 1}{8} = \lfloor \frac{n^2 + 12n - 20}{4} \rfloor$ for $n \ge 2$ (`minCrossingTime_two_eq`, `minCrossingTime_two_eq_floor`, `minCrossingTime_two_eq_real`, Theorem 1; OEIS `A078476`).
  - Non-uniqueness of optimal schedules at $n = 4$ (`fig2_nonuniqueness_n4`, Figure 2), minimum crossings $a(n) = 2\lfloor(n-1)/2\rfloor + 1$ made by person 1 across optimal schedules (`minOptPerson1Trips_eq`, Proposition 3; OEIS `A109613`), and multigraph move-count benchmarks for $n = 5, 8$ (`fig3_fig4_benchmarks`, Figures 3–4).
- **Section 3 (Capacity-three and capacity-four cases)**:
  - Initial values $T_3(1), \dots, T_3(6) = 1, 2, 3, 7, 9, 14$ (`minCrossingTime_three_init`, Proposition 5) and base block $T_3(7), \dots, T_3(12) = 17, 22, 26, 32, 37, 43$ (`minCrossingTime_three_base_seven_to_twelve`).
  - Return-order analysis for Lemma 6 (`AllReturnsFastestOnRight`): optimal counterexamples at $c = 2, n = 4$ and $c = 3, n = 6$ to the literal universal reading (`lemma6_counterexample_c2`, `lemma6_counterexample_c3`) alongside the existential optimal-schedule theorem for arbitrary capacity $c$ (`exists_schedule_allReturnsFastestOnRight_le`, `exists_optSchedule_fastest_returns`; see `## Formalization Notes`).
  - Fast-return bound for every optimal capacity-3 schedule (`optSchedule_three_no_slow_return`, `optSchedule_three_allReturnsLeFour`, Lemma 7), explicit 6-step reduction block of cost $2k + 6$ (`reduceThreeBlock`, `reduceThreeBlock_cost`, Figure 5), order-6 recurrence $T_3(n) = T_3(n - 6) + 2n + 6$ for $n \ge 13$ (`minCrossingTime_three_recurrence`, Proposition 8), trigonometric closed form $T_3(n) = \frac{n^2}{6} + 2n - \frac{181}{36} + \frac{(-1)^n}{4} - \frac{2}{9}\cos(\frac{2n\pi}{3})$ for $n \ge 7$ (`minCrossingTime_three_eq`, `minCrossingTime_three_eq_real`, Theorem 4), exact tables for $T_3(1..20)$ (`example_c3_table`, Example 9; OEIS `A392834`) and $T_4(1..20)$ (`example_c4_table`, Example 10), and weak-capacity identity $T_c(n) = n$ for $1 \le n \le c$ (`minCrossingTime_eq_self_of_le`).
- **Section 4 (Generalization to star graphs)**:
  - Star graph $\mathcal{S}(k)$ on `SimpleGraph.starGraph none` (`StarGraph`), degree characterization, and uniqueness up to graph isomorphism (`card_starGraph_vertices`, `degree_starCenter`, `degree_starLeaf`, `card_starGraph_edges`, `starGraph_unique_iso`, Definition 11).
  - Simultaneous person- and edge-disjoint parallel torch movements (`StarParallelStep`, `StarSchedule`, `starMinTime`, Definition 12), exact lower bound $T(n, k, t) \ge sn - ms(s - 1)$ with $m = \min\{k, t\}$ and $s = \lceil n / (2m) \rceil$ (`starMinTime_lower_bound`), shuttle upper bound $\frac{n^2 + 3n - 4}{2}$ (`starMinTime_upper_bound`), asymptotic bounds $\frac{n^2}{4\min\{k, t\}} + O(n) \le T(n, k, t) \le \frac{n^2}{2} + O(n)$ (`starMinTime_real_lower_bound`, `starMinTime_isBigO_lower`, `starMinTime_isBigO_upper`), and exact equality when $t \ge \lceil n / 2 \rceil$ and $t \ge 1$ (`starMinTime_eq_of_ceil_le`, Theorem 13).
  - Specializations to $\min\{k, t\} \ge \lceil n / 2 \rceil$ and $k = 1$ (`starMinTime_eq_self_of_ceil_le_min`, `starMinTime_one_eq_floor`, `starMinTime_one_le_floor`, `starMinTime_one_le_minCrossingTime_two`), partial floor-sum identities (`sum_floor_div_two_mul`, `sum_floor_div_four_add_three`, `sum_floor_div_four`, `sum_floor_div_four_int`), and exact verification of the $5 \times 20$ table in Figure 7 (`fig7_star_table`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_05190/Defs.lean` | Canonical state, step, schedule, and optimal crossing-time definitions for single-bridge capacity-$c$ schedules (`BridgeState`, `BridgeStep`, `BridgeSchedule`, `optCost`, `minCrossingTime`) and multi-torch parallel schedules on star graphs (`StarGraph`, `StarParallelStep`, `StarSchedule`, `starMinTime`). |
| `Papers/arxiv_2608_05190/OrderCounting.lean` | Ceiling division (`ceilDiv`), decreasing finite-set enumerations (`descList`), stride sums (`strideSum`, `strideNth`, `normStride`), and order-statistic removal/insertion inequalities (`normStride_sdiff_le`, `normStride_insert_le`, `normStride_subset_le`). |
| `Papers/arxiv_2608_05190/CapacityTwo.lean` | Section 2: Lemma 2 (`oddEvenSeq_eq`), exact capacity-2 cost and lexicographic DP potentials, canonical recurrence, Theorem 1 (`minCrossingTime_two_eq`, `minCrossingTime_two_eq_floor`, `minCrossingTime_two_eq_real`), Figure 2, Proposition 3 (`minOptPerson1Trips_eq`), and Figures 3–4. |
| `Papers/arxiv_2608_05190/ReturnOrder.lean` | Section 3, Lemma 6: return-order predicate (`AllReturnsFastestOnRight`), computable schedule builder (`checkScheduleLists`), optimal counterexamples (`lemma6_counterexample_c2`, `lemma6CounterexampleC3`), and existential repair (`exists_optSchedule_fastest_returns`). |
| `Papers/arxiv_2608_05190/CapacityThreePotential.lean` | Section 3: exact periodic dynamic-programming potential (`pot3Cost`) for capacity $c = 3$, strict `+1` gap on slow backward crossings (`pot3_schedule_of_hasSlowReturn`), and closed-form canonical-state evaluation (`pot3Cost_canonicalState_eq`). |
| `Papers/arxiv_2608_05190/CapacityThree.lean` | Section 3: Proposition 5 (`minCrossingTime_three_init`), Lemma 6 capacity-3 optimality counterexample (`lemma6_counterexample_c3`), Lemma 7 (`optSchedule_three_no_slow_return`, `optSchedule_three_allReturnsLeFour`), Figure 5 (`reduceThreeBlock`), Proposition 8 (`minCrossingTime_three_recurrence`), Theorem 4 (`minCrossingTime_three_eq_real`), Example 9 (`example_c3_table`), and `minCrossingTime_eq_self_of_le`. |
| `Papers/arxiv_2608_05190/CapacityFourExample.lean` | Section 3: refined capacity-4 stride removal inequality, exact 128-row DP potential (`pot4Cost`), and optimal schedule certificates proving Example 10 (`example_c4_table`, $T_4(1..20)$). |
| `Papers/arxiv_2608_05190/StarGraphs.lean` | Section 4: star-graph degree and isomorphism uniqueness (`starGraph_unique_iso`, Definition 11), lower bound, shuttle upper bound, asymptotic `IsBigO` bounds, and exact equality for $t \ge \lceil n / 2 \rceil$ (Theorem 13). |
| `Papers/arxiv_2608_05190/StarGraphsFloorSums.lean` | Section 4: specializations of Theorem 13 (`starMinTime_one_le_minCrossingTime_two`), partial floor-sum identities (`sum_floor_div_two_mul`, `sum_floor_div_four`), and Figure 7 table (`fig7_star_table`). |
| `Papers/arxiv_2608_05190.lean` | Top-level umbrella re-exporting all modules of the formalization. |

## Related formalizations

- [https://github.com/WenVil/bridge-and-torch-generalizations](https://github.com/WenVil/bridge-and-torch-generalizations) — Independent Lean 4 formalization referencing arXiv:2608.05190.
