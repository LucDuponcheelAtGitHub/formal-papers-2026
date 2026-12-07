# Claw-Free Cubic Graphs and Zero Forcing (`arXiv:2607.12890v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Claw-free cubic graphs and zero forcing* by **Jorge Lozano**,
**Shahla Nasserasr**, and **Thomas Wall** (`arXiv:2607.12890v1`, July 2026).

All declarations live strictly in `namespace Papers.arxiv_2607_12890` and are exported via
`Papers/arxiv_2607_12890.lean`.

## Source & Attribution

- **Title:** Claw-free cubic graphs and zero forcing
- **Authors:** Jorge Lozano, Shahla Nasserasr, Thomas Wall
- **Original work copyright:** Copyright © 2026 the author(s)
- **Source identifier:** [https://arxiv.org/abs/2607.12890](https://arxiv.org/abs/2607.12890)
  (`arXiv:2607.12890v1`, math.CO, 2026-07-14)
- **License:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
  In accordance with Section 5 of CC BY 4.0, the licensed material is provided as-is without
  warranties or representations of any kind.
- **Adaptation notice:** This directory is an AI-generated Lean 4 formalization adapted from the
  source paper above, translating its definitions, graph constructions, statements, and proofs into
  machine-checked Lean 4. No endorsement by the original authors is implied.

## Summary of Formalized Results

Every compiled definition, proposition, remark, lemma, theorem, and counterexample family in
`ClawFreeCubic-Lozano-Nasserasr-Wall.tex` is formalized in
`Papers.arxiv_2607_12890`:

| Paper Item | TeX Location | Lean Declaration (`Papers.arxiv_2607_12890.*`) | Module |
| :--- | :--- | :--- | :--- |
| Zero forcing, claw-free, cubic, $M(G)$ | §1, L102–121 | `SimpleGraph.zeroForcingNumber`, `SimpleGraph.IsClawFree`, `SimpleGraph.IsRegularOfDegree`, `maxNullity` | `Defs.lean` |
| Unique unit partition ($K_3$ & $K_4 \setminus e$) | §1, L118–119 | `exists_unique_unit_mem`, `pairwiseDisjoint_units`, `biUnion_units_eq_univ`, `card_eq_three_mul_add_four_mul` | `UnitPartition.lean` |
| Theorem 1.1: $M(G) \le Z(G)$ | §1, L125–127 | `maxNullity_le_zeroForcingNumber` | `BasicBounds.lean` |
| Definition (Diamond Necklace $N_m$) | §1, L129–131 | `diamondNecklace` | `Defs.lean` |
| Lemma 1.3: $Z(N_m), \alpha(N_m)$ | §1, L133–138 | `diamondNecklace_zeroForcingNumber`, `diamondNecklace_indepNum`, `diamondNecklace_zeroForcingNumber_card`, `diamondNecklace_indepNum_card` | `DiamondNecklace.lean`, `QuestionOneNoBracelet.lean` |
| Definitions (Diamond Bracelet $B_m$, Chain $L_m$) | §1, L140–146 | `diamondBracelet`, `HasDiamondBracelet`, `diamondChain` | `Defs.lean` |
| Triangle Rule (Cases A & B) & Diamond Rule | §1, L322–335 | `triangleRule_caseA`, `triangleRule_caseB`, `diamondRule` | `BasicBounds.lean` |
| Davila–Henning bound $Z(G) \le \alpha(G) + 1$ ($G \not\cong K_4$) | §1, L336 | `zeroForcingNumber_le_indepNum_add_one` | `QuestionOneMain.lean` |
| Question 1 / Eq. `(2.1)`: $Z(G) = \alpha(G) + 1 \iff G \in \{C_3 \Box K_2, N_2, N_3\}$ | §2.1, L348–655 | `zeroForcingNumber_eq_indepNum_add_one_iff`, `zeroForcingNumber_le_indepNum_of_not_iso_exceptional` | `QuestionOneMain.lean` |
| Case 1 ($T = 0$, necklaces $N_m$) | §2.1.1, L450–454 | `zeroForcingNumber_eq_indepNum_add_one_of_triangleUnitCount_eq_zero_of_mem_two_three`, `zeroForcingNumber_eq_indepNum_of_triangleUnitCount_eq_zero_of_mem_four_five`, `zeroForcingNumber_lt_indepNum_of_triangleUnitCount_eq_zero_of_six_le` | `QuestionOne.lean` |
| Proposition 2.1: even number of triangle units | §2.1.2, L462–466 | `even_triangleUnitCount_all`, `even_triangleUnitCount` | `QuestionOneNoBracelet.lean`, `UnitPartition.lean` |
| Remark 2.2: 12-vertex classification | §2.1.2, L468–548 | `diamondFreeTwelveA`, `diamondFreeTwelveB`, `exists_iso_diamondFreeTwelve_of_card_eq_twelve` | `DiamondFreeTwelve.lean` |
| Lemma 2.3: $\alpha(G) = T = n/3$ | §2.1.2, L550–558 | `indepNum_eq_triangleUnitCount_of_isDiamondFree`, `indepNum_eq_card_div_three_of_isDiamondFree` | `DiamondFreeTwelve.lean` |
| Theorem 2.4: $Z(G) \le \alpha(G) = n/3$ ($n \ge 12$) | §2.1.2, L559–582 | `zeroForcingNumber_le_indepNum_of_isDiamondFree`, `zeroForcingNumber_le_card_div_three_of_isDiamondFree` | `DiamondFreeInduction.lean` |
| Case 3 ($T > 0, D > 0$): no-bracelet & bracelet subcases | §2.1.3, L584–655 | `zeroForcingNumber_le_indepNum_of_pos_of_not_hasDiamondBracelet`, `zeroForcingNumber_le_indepNum_of_hasDiamondBracelet` | `QuestionOneNoBracelet.lean`, `QuestionOne.lean` |
| Lemma 2.5: $Z(F_1) = 5$ | §2.2.1, L674–779 | `graphF1`, `matrixF1_mem_symmPattern`, `matrixF1_rank_le_nine`, `graphF1_zeroForcingNumber_eq_five` | `CounterexampleGk.lean` |
| Lemma 2.6: $|Z(G) - Z(G - e)| \le 1$ | §2.2.1, L938–940 | `zeroForcingNumber_deleteEdge_le_add_one`, `zeroForcingNumber_le_zeroForcingNumber_deleteEdge_add_one` | `BasicBounds.lean` |
| Lemma 2.7: $Z(G_k) = 4k$, $\alpha(G_k) = 5k > \frac{4}{3} Z(G_k)$ | §2.2.1, L781–951 | `graphGk`, `graphGk_zeroForcingNumber`, `graphGk_indepNum`, `graphGk_counterexample_three_fourths` | `CounterexampleGk.lean` |
| Lemma 2.8: $Z(F_2) = 3$ | §2.2.2, L954–990 | `graphF2`, `graphF2_zeroForcingNumber_eq_three` | `CounterexampleHk.lean` |
| Lemma 2.9: $Z(H_k) = 3k + 5 > \frac{3}{10} n$ | §2.2.2, L993–1124 | `graphHk`, `graphHk_zeroForcingNumber`, `graphHk_counterexample_three_tenths` | `CounterexampleHk.lean` |
| Contraction multigraph $M_{G'}$ | §2.3, L1133 | `contractionMultigraph`, `contractionMultigraph_isRegularOfDegree_three`, `IsHamiltonianMultigraph` | `ContractionMultigraph.lean`, `HamiltonianBound.lean` |
| Lemma 2.10: $Z(G) \le \frac{T}{2} + D + 2$ | §2.3, L1137–1156 | `zeroForcingNumber_le_of_isHamiltonian_contractionMultigraph`, `zeroForcingNumber_le_of_triangleUnitCount_eq_zero_or_isHamiltonian`, `isHamiltonian_contractionMultigraph_of_isHamiltonian`, `zeroForcingNumber_le_of_isHamiltonian` | `HamiltonianBound.lean` |

## Module Structure

- `Papers/arxiv_2607_12890.lean` — top-level barrel importing all 17 submodules.
- `Papers/arxiv_2607_12890/Defs.lean` — structural unit predicates, `maxNullity`, and canonical graph families.
- `Papers/arxiv_2607_12890/BasicBounds.lean` — $M(G) \le Z(G)$, edge-deletion spread, disjoint-union additivity, triangle/diamond forcing rules, and $C_3 \Box K_2$ invariants.
- `Papers/arxiv_2607_12890/UnitPartition.lean` — unique triangle/diamond unit partition and extremal classifications ($G \not\cong K_4$).
- `Papers/arxiv_2607_12890/DiamondNecklace.lean` — exact $Z(N_m)$ and $\alpha(N_m)$ for diamond necklaces $N_m$ ($m \ge 2$).
- `Papers/arxiv_2607_12890/DiamondFree.lean`, `DiamondFreeTwelve.lean`, `DiamondFreeConfigI.lean`, `DiamondFreeConfigII.lean`, `DiamondFreeInduction.lean` — 12-vertex diamond-free classification, $\alpha(G) = n/3$, and inductive proof of Theorem 2.4.
- `Papers/arxiv_2607_12890/QuestionOne.lean`, `QuestionOneNoBracelet.lean`, `QuestionOneMain.lean` — complete synthesis of Equation `(2.1)` across all three structural cases.
- `Papers/arxiv_2607_12890/CounterexampleGk.lean`, `CounterexampleHk.lean` — infinite counterexample families $G_k$ ($k \ge 2$) and $H_k$ ($k \ge 1$) for Questions 2 and 3.
- `Papers/arxiv_2607_12890/ContractionMultigraph.lean`, `HamiltonianBound.lean` — contraction multigraph $M_{G'}$ and the Hamiltonian upper bound $Z(G) \le \frac{T}{2} + D + 2$.
- `Papers/arxiv_2607_12890/K4Counterexample.lean` — explicit counterexample theorems on $K_4$ documenting the $G \not\cong K_4$ side condition.

## Formalization Notes

In `ClawFreeCubic-Lozano-Nasserasr-Wall.tex` (`arXiv:2607.12890v1`), three statements omit the
standard side condition $G \not\cong K_4$ (which is present in the cited references [HL, DH]).
Because the complete graph $K_4 = (\top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ 4))$ is finite,
connected, claw-free, cubic, and diamond-free (no induced $K_4 \setminus e$), it provides a
concrete exception to the literal unguarded wording in each case:

1. **Lemma 2.3 (`\label{triangleonly}`, `ClawFreeCubic-Lozano-Nasserasr-Wall.tex:550–558`, `arXiv:2607.12890v1`):**
   States $\alpha(G) = n/3 = T$ for every connected claw-free cubic diamond-free graph $G$, and
   applies Brooks' theorem asserting that $G$ is not a complete graph. On $G = K_4$, all stated
   hypotheses hold (`top_fin4_connected`, `top_fin4_isClawFree`,
   `top_fin4_isRegularOfDegree_three`, `top_fin4_isDiamondFree`), yet $\alpha(K_4) = 1$,
   $|V(K_4)| = 4$, and $T(K_4) = 4$, as formally verified in
   `Papers.arxiv_2607_12890.top_fin4_not_indepNum_mul_three_eq_card` and
   `Papers.arxiv_2607_12890.top_fin4_indepNum_ne_triangleUnitCount`. Adding $G \not\cong K_4$
   repairs the statement (`indepNum_eq_triangleUnitCount_of_isDiamondFree`,
   `indepNum_eq_card_div_three_of_isDiamondFree`), and Theorem 2.4 (`n ≥ 12`) holds verbatim since
   $n \ge 12$ excludes $K_4$.
2. **Section 1, line 336 (`ClawFreeCubic-Lozano-Nasserasr-Wall.tex:336`, `arXiv:2607.12890v1`):**
   Quotes Davila–Henning's bound $Z(G) \le \alpha(G) + 1$ for every connected claw-free cubic graph.
   On $G = K_4$, $Z(K_4) = 3 > 2 = \alpha(K_4) + 1$, proved in
   `Papers.arxiv_2607_12890.top_fin4_not_zeroForcingNumber_le_indepNum_add_one`. Adding
   $G \not\cong K_4$ repairs the bound (`zeroForcingNumber_le_indepNum_add_one`), while the
   Equation `(2.1)` characterization $Z(G) = \alpha(G) + 1 \iff G \in \{C_3 \Box K_2, N_2, N_3\}$
   holds unconditionally for all finite connected claw-free cubic graphs including $K_4$
   (`zeroForcingNumber_eq_indepNum_add_one_iff`).
3. **Section 1, line 118 (`ClawFreeCubic-Lozano-Nasserasr-Wall.tex:118`, `arXiv:2607.12890v1`):**
   States that the vertex set of any connected claw-free cubic graph admits a unique partition into
   triangle and diamond units. On $G = K_4$, there are no diamond units and every triangle unit has
   size $3 \nmid 4$, so no such partition exists
   (`Papers.arxiv_2607_12890.top_fin4_not_unit_partition`). Adding $G \not\cong K_4$ repairs the
   decomposition (`exists_unique_unit_mem`, `pairwiseDisjoint_units`, `biUnion_units_eq_univ`).
