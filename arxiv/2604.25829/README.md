# Formalization of *Induced planar Turán numbers* (`arXiv:2604.25829v1`)

## Formalization Notes

- **Theorem/Lemma numbering convention in `main.tex`**: The source file declares `\newtheorem{theorem}{Theorem}[section]` independently of `\newtheorem{thm}{Theorem}[section]` (which governs `proposition`, `lemma`, `defn`, `conj`, `claim`), so the compiled numbering is: Propositions 1.1–1.2, Theorems 1.1 ($\Theta_4$), 1.2 ($P_3$), 1.3 ($P_4$), 1.4 ($P_5$), Lemma 2.1, Definition 2.2, Proposition 2.3, Lemma 4.1, Lemma 4.2 ($\ge 9$-vertex triangulations), Observations 1–6, Lemma 4.3 (separating 3-cut), Proposition 4.4, Claim 4.5, and Conjecture 5.1.
- **Proposition 1.2(i) (`main.tex:247-255`, `arXiv:2604.25829v1`)**: states $\mathrm{ex}_{\mathcal{P}}(n, F^{\mathrm{ind}}) = 3n - 6$ for every $n \ge 3$ when $K_4 \subseteq F$, which fails at $n = 4$ ($\mathrm{ex}_{\mathcal{P}}(4, K_4^{\mathrm{ind}}) = 5 < 6$) and at $n = 5$ ($\mathrm{ex}_{\mathcal{P}}(5, K_4^{\mathrm{ind}}) \le 8 < 9$ and $\mathrm{ex}_{\mathcal{P}}(5, (K_5 - e)^{\mathrm{ind}}) \le 8 < 9$). Refuted on unrestricted $n \ge 3$ in `Papers.arxiv_2604_25829.not_proposition_suffconditions_part_i_unrestricted` (with non-vacuity witness `Papers.arxiv_2604_25829.exists_nonvacuous_suffconditions_part_i`) and proved sharply for `n = 3 ∨ 6 ≤ n` in part (i) and `3 ≤ n` in parts (ii)–(iv) in `Papers.arxiv_2604_25829.inducedPlanarExtremalNumber_eq_three_mul_sub_six_of_sufficient`.
- **$3n - 6$ converse conjecture (`main.tex:257, 1245`, `arXiv:2604.25829v1`)**: conjectures that $\mathrm{ex}_{\mathcal{P}}(n, F^{\mathrm{ind}}) = 3n - 6$ holds if and only if $F$ satisfies one of conditions (i)–(iv) of Proposition 1.2 (`SimpleGraph.InducedPlanarTuranThreeMulSubSixConjecture` in `Papers/arxiv_2604_25829/InducedPlanarTuran.lean`). On disconnected graphs, $F = K_3 \sqcup K_1$ (`k3UnionK1Graph`) contains no $K_4$, is chordal, is claw-free, and contains no induced $2K_3$ ($4 < 6$ vertices), yet $K_2 + P_{n-2}$ (`joinK2Path (n - 2)`) is planar with $3n - 6$ edges and avoids induced $K_3 \sqcup K_1$ for every $n \ge 3$ (`inducedPlanarExtremalNumber_k3UnionK1Graph`). Formalized as a refutation in `Papers.arxiv_2604_25829.not_inducedPlanarTuranThreeMulSubSixConjecture` and `Papers.arxiv_2604_25829.not_threeMulSubSixConjecture_converse` (with joint non-vacuity witness `Papers.arxiv_2604_25829.exists_nonvacuous_threeMulSubSix_forward`).
- **Triangulated pentagon $C_{5,2}^{\mathrm{ind}}$ conjecture (`main.tex:1245`, `arXiv:2604.25829v1`)**: conjectures that $\mathrm{ex}_{\mathcal{P}}(n, C_{5,2}^{\mathrm{ind}}) \le \frac{48}{17}(n - 2)$ for every $n \ge 5$ (`SimpleGraph.TriangulatedPentagonPlanarTuranConjecture` in `Papers/arxiv_2604_25829/InducedPlanarTuran.lean`). This small-$n$ bound fails at $n = 5$ (`joinBarK2Cycle 3` = $K_5 - e$, $9 > \frac{144}{17}$ edges), $n = 6$ (`joinBarK2Cycle 4` = $\overline{K}_2 + C_4$, $12 > \frac{192}{17}$ edges), and $n = 8$ (`twoK5SubEdgeGraph`, two copies of $K_5 - e$ glued along an edge, $17 > \frac{288}{17}$ edges). Formalized as a refutation in `Papers.arxiv_2604_25829.not_triangulatedPentagonPlanarTuranConjecture`, `not_triangulatedPentagonConjecture_rat`, and `not_triangulatedPentagonConjecture_real` (with counterexamples `not_triangulatedPentagon_bound_five`, `not_triangulatedPentagon_bound_six`, `not_triangulatedPentagon_bound_eight`, and joint witness `exists_nonvacuous_triangulatedPentagon_construction`). The unconditional $68k + 36$ lower bound `le_inducedPlanarExtremalNumber_triangulatedPentagon_sharp_mod_68` is proved without the vacuous conditional equality implication from `TriangulatedPentagonPlanarTuranConjecture`.
- **Proposition 2.3 (`main.tex:357-396`)**: `Papers.arxiv_2604_25829.triangularBlock_classification` classifies every triangular block of any $\Theta_4^{\mathrm{ind}}$-free planar graph without requiring finiteness, `5 ≤ |V|`, or `2`-vertex-connectivity; those hypotheses are retained strictly on the discharging inequality `eight_mul_faceContribution_sub_five_mul_edgeCount_le_zero`.

Minor prose notes in proofs and figures where all theorem/lemma/proposition statements hold as written:

1. **`main.tex:231`**: mentions $K_2 + P_{n-2}$ alongside $K_4$-freeness in introductory prose; $K_2 + P_{n-2}$ contains $K_4$ for $n \ge 4$, whereas $\overline{K}_2 + C_{n-2}$ (`BarK2Cycle.lean`, used by the paper at `main.tex:603, 1205`) provides the $K_4$-free planar triangulation for $n \ge 6$.
2. **Figure 4 (`main.tex:844-976`)**: the second drawn $8$-vertex triangulation (`triangulation8B`) is isomorphic to the first (`triangulation8A`, via `triangulation8BIsoA`), leaving five pairwise non-isomorphic $8$-vertex $P_5^{\mathrm{ind}}$-free planar triangulations (`fig4Triangulation`, `nonempty_iso_fig4Triangulation_iff`, `exists_iso_fig4Triangulation_of_eight`).
3. **Proof of Proposition 4.4, Subcase 2.2 (`main.tex:1191`)**: states that $u$ is adjacent to $x_3$ because otherwise $x_3 b a u$ would be an induced $P_4$, overlooking the edge $bu$; `subcase22_branchB_directed` in `P5ThreeConnected.lean` handles both `G.Adj (x 2) u` and `¬ G.Adj (x 2) u` uniformly.
4. **Proof of Theorem 1.4, $|Y| = 1$ (`main.tex:1230`)**: states that if $y_1$ has a neighbor $c_1$ in a $P_3$ component $K_1$ of $G[C]$, then $c_1$ must be an endpoint of $K_1$; if $c_1$ is the middle vertex of $P_3$, then $|C| \ge 5$ forces $|K_2| \ge 2$, yielding an induced $P_5$ across $K_1 - y_1 - K_2$ (`two_cut_exists_apex_path_subset` in `P5TwoConnected.lean`).

- **Title**: *Induced planar Turán numbers*
- **Authors**: Ervin Győri, Hilal Hama Karim
- **Source**: `arXiv:2604.25829v1` (`main.tex`, 2026-04-28)

---

### 1. Small-Order Boundary in Proposition 1.2(i) (`main.tex:247-255`)

### Source statement

In Section 1 (`main.tex:247-255`), Proposition 1.2 states:

> As a direct consequence of Proposition 1.1 and monotonicity, for every $n \ge 3$ we have
> $\mathrm{ex}_{\mathcal{P}}(n, F^{\mathrm{ind}}) = 3n - 6$ if at least one of the following holds:
> (i) $F$ contains $K_4$ as a subgraph;
> (ii) $F$ contains an induced $C_k$ for some $k \ge 4$;
> (iii) $F$ contains an induced $S_3$;
> (iv) $F$ contains an induced $2K_3$.

Note that Proposition 1.1 (`main.tex:239-243`) is stated under $n \ge 6$ because the
$K_4$-free planar triangulation $\overline{K}_2 + C_{n-2}$ requires a cycle of length $n - 2 \ge 4$
(otherwise $\overline{K}_2 + C_3$ contains $K_4$ at $n = 5$, and at $n = 4$ the unique $6$-edge
graph is $K_4$ itself).

### Discrepancy at $n = 4$ and $n = 5$

While parts (ii), (iii), and (iv) hold for every $n \ge 3$ (witnessed by the planar triangulations
$K_2 + P_{n-2}$ and $P_n^3$, which exist for all $n \ge 3$), part (i) does not hold at $n = 4$ or
$n = 5$:

1. **$n = 4$, $F = K_4$**: the unique graph on $4$ vertices with $3 \cdot 4 - 6 = 6$ edges is $K_4$,
   which contains $K_4$ as an induced subgraph; the diamond graph $\Theta_4 = K_4 - e$ attains
   $\mathrm{ex}_{\mathcal{P}}(4, K_4^{\mathrm{ind}}) = 5 \ne 6$.
2. **$n = 5$, $F = K_4$ or $F = K_5 - e$**: every $5$-vertex graph with $3 \cdot 5 - 6 = 9$ edges is
   isomorphic to $K_5 - e$, which contains both $K_4$ and $K_5 - e$ as induced subgraphs; thus
   $\mathrm{ex}_{\mathcal{P}}(5, K_4^{\mathrm{ind}}) \le 8 \ne 9$ and
   $\mathrm{ex}_{\mathcal{P}}(5, (K_5 - e)^{\mathrm{ind}}) \le 8 \ne 9$.

### Formalized counterexamples, non-vacuity witness, and adjusted formulation

All declarations below are proved from standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `Papers/arxiv_2604_25829/SuffConditions.lean`:

- **Direct refutation of unrestricted $n \ge 3$ in part (i)**:
  `Papers.arxiv_2604_25829.not_proposition_suffconditions_part_i_unrestricted`
- **Explicit small-order counterexamples**:
  - `Papers.arxiv_2604_25829.not_suffconditions_four_complete_four` ($n = 4$, $F = K_4$:
    $\mathrm{ex}_{\mathcal{P}}(4, K_4^{\mathrm{ind}}) = 5 \ne 6$)
  - `Papers.arxiv_2604_25829.not_suffconditions_five_complete_four` ($n = 5$, $F = K_4$:
    $\mathrm{ex}_{\mathcal{P}}(5, K_4^{\mathrm{ind}}) \le 8 \ne 9$)
  - `Papers.arxiv_2604_25829.not_suffconditions_five_complete_five_sub_edge` ($n = 5$,
    $F = K_5 - e$: $K_4 \subseteq K_5 - e$ and
    $\mathrm{ex}_{\mathcal{P}}(5, (K_5 - e)^{\mathrm{ind}}) \le 8 \ne 9$)
- **Joint non-vacuity witness**:
  `Papers.arxiv_2604_25829.exists_nonvacuous_suffconditions_part_i`
- **Sharp amended Proposition 1.2**:
  `Papers.arxiv_2604_25829.inducedPlanarExtremalNumber_eq_three_mul_sub_six_of_sufficient`
  proves $\mathrm{ex}_{\mathcal{P}}(n, F^{\mathrm{ind}}) = 3n - 6$ for `n = 3 ∨ 6 ≤ n` in part (i)
  ($K_4 \subseteq F$, since at $n = 3$ any graph on $3$ vertices avoids every $\ge 4$-vertex graph
  and $K_3$ has $3 = 3 \cdot 3 - 6$ edges, and for $n \ge 6$ monotonicity from Proposition 1.1
  applies) and for all `3 ≤ n` in parts (ii), (iii), and (iv).

No downstream theorem, proposition, or lemma in `arXiv:2604.25829v1` is affected: the complete
bipartite corollary (`main.tex:261`) and the $\Theta_k$ ($k \ge 5$) corollary (`main.tex:272`) both
invoke parts (ii) and (iii), which hold for all $n \ge 3$.

## Refuted Key Results

- **Proposition 1.2(i) (`main.tex:247-255`, `arXiv:2604.25829v1`)**: Unrestricted $n \ge 3$ claim refuted under standard Lean axioms in `Papers.arxiv_2604_25829.not_proposition_suffconditions_part_i_unrestricted` (and `Papers.arxiv_2604_25829.not_suffconditions_four_complete_four`, `Papers.arxiv_2604_25829.not_suffconditions_five_complete_four`, `Papers.arxiv_2604_25829.not_suffconditions_five_complete_five_sub_edge`, with non-vacuity witness `Papers.arxiv_2604_25829.exists_nonvacuous_suffconditions_part_i`) and sharply proved for `n = 3 ∨ 6 ≤ n` in `Papers.arxiv_2604_25829.inducedPlanarExtremalNumber_eq_three_mul_sub_six_of_sufficient`. All downstream corollaries in `main.tex` invoke parts (ii)–(iii) and are formalized.
- **Section 1 / Section 5 $3n - 6$ Converse Conjecture (`main.tex:257, 1245`, `arXiv:2604.25829v1`)**: Refuted under standard Lean axioms via $K_3 \sqcup K_1$ in `Papers.arxiv_2604_25829.not_inducedPlanarTuranThreeMulSubSixConjecture` and `Papers.arxiv_2604_25829.not_threeMulSubSixConjecture_converse` (with joint non-vacuity witness `Papers.arxiv_2604_25829.exists_nonvacuous_threeMulSubSix_forward`). No downstream compiled results in `main.tex` depend on this prose conjecture (the degenerate equivalence wrapper `threeMulSubSixConjecture_iff_converse` is removed).
- **Section 5 $C_{5,2}^{\mathrm{ind}}$ Upper-Bound Conjecture (`main.tex:1245`, `arXiv:2604.25829v1`)**: Refuted under standard Lean axioms at $n = 5, 6, 8$ in `Papers.arxiv_2604_25829.not_triangulatedPentagonPlanarTuranConjecture`, `Papers.arxiv_2604_25829.not_triangulatedPentagonConjecture_rat`, and `Papers.arxiv_2604_25829.not_triangulatedPentagonConjecture_real` (with counterexamples `Papers.arxiv_2604_25829.not_triangulatedPentagon_bound_five`, `Papers.arxiv_2604_25829.not_triangulatedPentagon_bound_six`, `Papers.arxiv_2604_25829.not_triangulatedPentagon_bound_eight`, and joint witness `Papers.arxiv_2604_25829.exists_nonvacuous_triangulatedPentagon_construction`). No downstream compiled results in `main.tex` depend on this prose conjecture (`ConjecturesC52.lean` proves the unconditional $68k + 36$ lower bound without the degenerate equivalence wrappers or the vacuous conditional equality conjunct).

## Source & Attribution

- **Title**: *Induced planar Turán numbers*
- **Author(s)**: Ervin Győri, Hilal Hama Karim
- **Copyright**: Copyright © 2026 Ervin Győri, Hilal Hama Karim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25829 (`arXiv:2604.25829`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the definitions, constructions, lemmas, propositions, theorems, figures,
refutations, and Conjecture 5.1 of Ervin Győri and Hilal Hama Karim, *Induced planar Turán numbers*
(`arXiv:2604.25829v1`), in Lean 4 (`namespace Papers.arxiv_2604_25829`).

- **Canonical carriers**: Planar graphs are formalized on `Mathlib`'s `SimpleGraph V` using
  `SimpleGraph.IsTopologicallyPlanar` (and `SimpleGraph.IsPlanarDrawing` in `ℂ`), induced subgraph
  containment `⊴` / `SimpleGraph.IsInducedSubgraphFree`, and the induced planar Turán extremal
  function `SimpleGraph.inducedPlanarExtremalNumber` in
  `Papers/arxiv_2604_25829/InducedPlanarTuran.lean`.
- **Section 1 / Section 5 `Prop` statements**: The three statements from Sections 1 and 5 are
  formalized as `Prop` definitions in
  `Papers/arxiv_2604_25829/InducedPlanarTuran.lean`:
  - `SimpleGraph.InducedPlanarTuranThreeMulSubSixConjecture`: characterization of graphs $F$ with
    $\mathrm{ex}_{\mathcal{P}}(n, F^{\mathrm{ind}}) = 3n - 6$ for all $n \ge 6$ (`main.tex:257,
    1245`), refuted via $K_3 \sqcup K_1$ in `ConjecturesDisproofs.lean`.
  - `SimpleGraph.TriangulatedPentagonPlanarTuranConjecture`: conjectured bound
    $\mathrm{ex}_{\mathcal{P}}(n, C_{5,2}^{\mathrm{ind}}) \le \frac{48}{17}(n - 2)$ for $n \ge 5$
    (`main.tex:1245`), refuted at $n = 5, 6, 8$ in `ConjecturesDisproofs.lean`, while the
    unconditional $68k + 36$ lower bound is proved in `ConjecturesC52.lean`.
  - `SimpleGraph.InducedPathSixPlanarTuranConjecture`: open Conjecture 5.1
    (`main.tex:1248-1255`) on $\mathrm{ex}_{\mathcal{P}}(n, P_6^{\mathrm{ind}})$, with exact small
    values, lower-bound constructions, and reduction equivalence in `ConjecturesP6.lean`.

---

## Source Correspondence & Module Map

Module directory: `Papers/arxiv_2604_25829/`.

| Paper Section / Item | Submodule(s) | Key Declarations |
|:--- |:--- |:--- |
| Canonical $\mathrm{ex}_{\mathcal{P}}(n, H^{\mathrm{ind}})$, $C_{5,2}$, Section 5 `Prop`s | `InducedPlanarTuran.lean` | `SimpleGraph.inducedPlanarExtremalNumber`, `SimpleGraph.IsInducedPlanarExtremal`, `SimpleGraph.triangulatedPentagonGraph` |
| Section 1: $\mathrm{ex}_{\mathcal{P}}(n, H) \le \mathrm{ex}_{\mathcal{P}}(n, H^{\mathrm{ind}})$, $\Theta_k$, $\Theta_4$, $H_{n,4}$ (`main.tex:220-306`) | `Defs.lean` | `planarExtremalNumber_le_inducedPlanarExtremalNumber`, `thetaGraph`, `IsThetaGraph`, `thetaFourGraph`, `pathFourExtremalGraph` |
| Section 1: Triangulation families $K_2 + P_{n-2}$, $\overline{K}_2 + C_{n-2}$, $P_n^3$ (`main.tex:231-235`) | `Triangulations.lean`, `BarK2Cycle.lean`, `ThirdPowerPath.lean` | `joinK2Path`, `joinBarK2Cycle`, `thirdPowerPathGraph` |
| Section 1: $K_3^{\mathrm{ind}}$, Proposition 1.1, Proposition 1.2, $K_{a,b}$, $\Theta_k$ ($k \ge 5$) (`main.tex:231-272`) | `SuffConditions.lean` | `inducedPlanarExtremalNumber_completeThree`, `inducedPlanarExtremalNumber_eq_three_mul_sub_six`, `inducedPlanarExtremalNumber_eq_three_mul_sub_six_of_sufficient`, `inducedPlanarExtremalNumber_completeBipartiteGraph`, `inducedPlanarExtremalNumber_thetaGraph_ge_five` |
| Section 2: Lemma 2.1, Proposition 2.3, Theorem 1.1 upper bound $\le \frac{8}{3}(n-2)$ (`main.tex:268-270, 326-410, 540-566`) | `Theta4CommonNeighbors.lean`, `Theta4Blocks.lean`, `Theta4TwoFaceBlock.lean`, `Theta4BlockClass.lean`, `Theta4Bound.lean` | `ncard_commonNeighbors_le_two`, `triangularBlock_classification`, `ncard_edgeSet_thetaFour_free_le`, `inducedPlanarExtremalNumber_thetaFour_le` |
| Section 2: Figure 1 & Theorem 1.1 sharpness on $n \equiv 20 \pmod{36}$ (`main.tex:411-538, 567-569`) | `Theta4SharpnessGraph.lean`, `Theta4Sharpness.lean` | `thetaFourExtremalGraph`, `isTopologicallyPlanar_thetaFourExtremalGraph`, `inducedPlanarExtremalNumber_thetaFour_sharp`, `inducedPlanarExtremalNumber_thetaFour_mod_36` |
| Section 3: Theorem 1.2 for $P_3^{\mathrm{ind}}$ (`main.tex:285-296, 576-578`) | `PathThree.lean` | `pathThreeExtremalGraph`, `inducedPlanarExtremalNumber_pathThree`, `isInducedPlanarExtremal_pathThree_iff_iso` |
| Section 3: Theorem 1.3 & Figure 2 for $P_4^{\mathrm{ind}}$ (`main.tex:298-310, 580-767`) | `PathFourSeven.lean`, `PathFour.lean` | `inducedPlanarExtremalNumber_pathFour_of_seven_le`, `inducedPlanarExtremalNumber_pathFour` |
| Section 4: Edge amalgamation & 2-cut completion helpers | `EdgeAmalgam.lean` | `isTopologicallyPlanar_of_binary_edge_cover`, `addCliqueOn_two_cut_isTopologicallyPlanar`, `petalAmalgam`, `isInducedSubgraphFree_pathGraph_petalAmalgam` |
| Section 4: Operations $D_4, D_5$ & Lemma 4.1 (`main.tex:725-842`) | `P5Operations.lean`, `P5TriangulationDegrees.lean` | `operationDFour`, `operationDFive`, `operationDFour_isInducedSubgraphFree_pathFive`, `operationDFive_isInducedSubgraphFree_pathFive` |
| Section 4: Figure 4 & Lemma 4.2 (`main.tex:844-983`) | `P5EightVertexTriangulations.lean`, `P5Triangulations.lean` | `fig4Triangulation`, `exists_iso_fig4Triangulation_of_eight`, `triangulation_ge_nine_not_isInducedSubgraphFree_pathFive`, `ncard_edgeSet_le_three_mul_sub_seven_of_ge_nine` |
| Section 4: Cut Observations 1–6 & Lemma 4.3 (`main.tex:985-1051`) | `P5Cuts.lean`, `P5SeparatingTriangle.lean` | `obs1_cut_mem_exists_adj_component`–`obs6_exists_indPathThree_of_nonadj_component`, `addCliqueOn_cut_isTopologicallyPlanar_and_pathFiveFree` |
| Section 4: Proposition 4.4 & Claim 4.5 (`main.tex:1053-1201`) | `P5ThreeConnectedCut.lean`, `P5ThreeConnectedCases.lean`, `P5Subcase22.lean`, `P5ThreeConnected.lean` | `not_three_cut_of_eleven_le`, `isVertexConnected_four_of_three_of_eleven_le`, `threeConnected_ge_thirteen_not_isInducedSubgraphFree_pathFive` |
| Section 4: Theorem 1.4 (`main.tex:314-321, 1204-1237`) | `P5ApexPath.lean`, `P5TwoConnected.lean`, `P5Main.lean` | `p5ExtremalGraph`, `ncard_edgeSet_le_p5_bound`, `inducedPlanarExtremalNumber_pathFive` |
| Section 5: $\Theta_k$ ($k \ge 5$) remark & $C_{5,2}$ $68k + 36$ lower bound (`main.tex:1244-1245`) | `ConjecturesC52.lean` | `thetaGraph_ge_five_three_mul_sub_six`, `c52ExtremalGraph`, `le_inducedPlanarExtremalNumber_triangulatedPentagon_sharp`, `le_inducedPlanarExtremalNumber_triangulatedPentagon_sharp_mod_68` |
| Section 5: Refutations of $3n - 6$ converse & $C_{5,2}$ conjectures (`main.tex:257, 1245`) | `ConjecturesDisproofs.lean` | `k3UnionK1Graph`, `not_inducedPlanarTuranThreeMulSubSixConjecture`, `twoK5SubEdgeGraph`, `not_triangulatedPentagonPlanarTuranConjecture` |
| Section 5: Conjecture 5.1 & Figure 5 (`main.tex:1247-1299`) | `ConjecturesP6.lean` | `g19Graph`, `p6ExtremalGraph`, `inducedPlanarExtremalNumber_pathSix_of_le_nineteen`, `le_inducedPlanarExtremalNumber_pathSix` |

---
