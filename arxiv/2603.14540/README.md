# Combinatorial Approximations of Dynamical Systems: A Separated Graph Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joan Claramunt, *Combinatorial approximations of dynamical systems: a separated graph approach* (`arXiv:2603.14540v1`, `2026-03-15`), compiled source `sep_graphs_dynam_syst.tex`.

## Formalization Notes

Source: Joan Claramunt, *Combinatorial approximations of dynamical systems: a separated graph approach* (`arXiv:2603.14540v1`), compiled file `sep_graphs_dynam_syst.tex`.

### 1. Red-edge index bounds in Section 3.3 (`L1472`, `L1474`)

In Section 3.3, the displayed case distinctions for the red edges at level `n ≥ 1` omit the upper bound $l \le n - 1$ (`l < n`) in Case 2 ($l \ge 1$) and write $i \in \{0, \dots, n\}$ instead of $i \in \{0, \dots, n - 1\}$ in Case 3:

- **Even `n` (`sep_graphs_dynam_syst.tex:1472`)**: Case 2 triggers whenever $\epsilon_0 = \cdots = \epsilon_{l-1} = 0$ and $\epsilon_l = 1$, and Case 3 requires $\epsilon_i = 0$ for all $i \in \{0, \dots, n\}$. For `n = 2` and the level-3 block $[\underline{0}01] \in \mathcal{P}_3$ ($\epsilon = (0, 0, 1)$), literal Case 2 triggers at `l = 2` (referencing a block $[\underline{1}10\cdots]$ of length at least `3`, which is not in $\mathcal{P}_2$), while literal Case 3 fails because $\epsilon_2 = 1 \neq 0$. Yet the explicit $n = 2$ computation immediately below (`L1475`) gives $[\underline{0}0\epsilon_2] \subseteq \operatorname{ad}([\underline{1}1])$, corresponding to $[\underline{0}01] \textcolor{red}{\to} [\underline{1}1]$.
  - **Lean counterexample**: `Papers.arxiv_2603_14540.odometer_red_even_literal_counterexample` in [`CantorOdometerExample.lean`](Papers/arxiv_2603_14540/CantorOdometerExample.lean).
  - **Formalization**: require `1 ≤ l` and `l < n` in Case 2, and $\epsilon_i = 0$ for all `i < n` in Case 3 (`Papers.arxiv_2603_14540.uniqueRedOutgoing_odometer_even_cases`).

- **Odd `n` (`sep_graphs_dynam_syst.tex:1474`)**: By the same index-bound omission, for `n = 1` and $[\underline{1}0] \in \mathcal{P}_2$ ($\epsilon = (1, 0)$), literal Case 2 triggers at `l = 1` (referencing a cylinder of length at least `2`, outside $\mathcal{P}_1$), while literal Case 3 fails because $\epsilon_1 = 0 \neq 1$. Under the intended range `i < n`, $[\underline{1}0] \subseteq \operatorname{ad}^{-1}([\underline{0}])$, giving $[\underline{1}0] \textcolor{red}{\to} [\underline{0}]$ (consistent with the level-1 red edges in `figure:odometer_Cantor`).
  - **Lean counterexample**: `Papers.arxiv_2603_14540.odometer_red_odd_literal_counterexample` in [`CantorOdometerExample.lean`](Papers/arxiv_2603_14540/CantorOdometerExample.lean).
  - **Formalization**: require `1 ≤ l` and `l < n` in Case 2, and $\epsilon_i = 1$ for all `i < n` in Case 3 (`Papers.arxiv_2603_14540.uniqueRedOutgoing_odometer_odd_cases`).

### 2. TikZ diagram and label discrepancies

- **`figure:odometer_Cantor` (`sep_graphs_dynam_syst.tex:1486–1525`)**: At level `n = 2`, the nodes `C3` and `C4` are labeled $[\underline{1}1]$ (`L1486`) and $[\underline{1}0]$ (`L1487`), respectively. The red arrows drawn at `L1518–1521` match those labels (`[000], [001] → [11]` and `[010], [011] → [10]`), whereas the blue arrows at `L1507–1510` connect `D5`/`D6` ($[\underline{1}00], [\underline{1}01]$) to `C3` and `D7`/`D8` ($[\underline{1}10], [\underline{1}11]$) to `C4`, swapping the two targets relative to the blue inclusions in `L1470`. Verified in `Papers.arxiv_2603_14540.odometer_level2_figure_blue_mismatch` and `Papers.arxiv_2603_14540.odometer_level2_transitions` in [`CantorOdometerExample.lean`](Papers/arxiv_2603_14540/CantorOdometerExample.lean).

- **`figure-separated.graph.2` (`sep_graphs_dynam_syst.tex:1054` vs `L1068–1069`, `L1082`)**: In `examples-separated.graphs`.2 (`L1054`), the prose specifies that $C_{v_1}$ consists of one block containing the single blue edge and a second block containing three red edges, whereas the TikZ code in `figure-separated.graph.2` (`L1068–1069`) draws only two red arrows from `A2` ($w_2$) to `B1` ($v_1$). In addition, `L1082` writes `$v_3$` where the vertex `$w_3$` of $\{w_1, w_2, w_3, v_1, v_2\}$ is intended. The formalization (`Papers.arxiv_2603_14540.FiveVertexSeparatedGraph`, `FiveVertexArrow.v₁Red (i : Fin 3)` in [`SeparatedBratteli.lean`](Papers/arxiv_2603_14540/SeparatedBratteli.lean)) follows the prose specification.

## Source & Attribution

- **Title**: *Combinatorial approximations of dynamical systems: a separated graph approach*
- **Author(s)**: Joan Claramunt
- **Copyright**: Copyright © 2026 Joan Claramunt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.14540 (`arXiv:2603.14540v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, constructions, observations, lemmas, propositions, theorems, corollaries, and the four worked dynamical-system examples in `sep_graphs_dynam_syst.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, no unproved hypotheses, and zero `sorry`s.

- **Root module**: [`Papers/arxiv_2603_14540.lean`](Papers/arxiv_2603_14540/Umbrella.lean) (`Papers.arxiv_2603_14540`), re-exporting all nine submodules and proving `main_hDiagram_characterization` (the main equivalence theorem from the Introduction).
- **Formalization notes**: `## Formalization Notes` documents minor index-bound omissions in the Section 3.3 Cantor odometer red-edge routing formulas (`L1472`, `L1474`), together with compiling counterexamples and amended statements in `CantorOdometerExample.lean`, plus minor TikZ diagram discrepancies in `figure-separated.graph.2` and `figure:odometer_Cantor`.

## Module Overview

| Module | Source sections | Main formalized content |
|:--- |:--- |:--- |
| [`Papers.arxiv_2603_14540`](Papers/arxiv_2603_14540/Umbrella.lean) | Introduction | Root umbrella re-export and `main_hDiagram_characterization` combining essential minimality and global periodicity. |
| [`ClopenPartitions.lean`](Papers/arxiv_2603_14540/ClopenPartitions.lean) | §2.1 | Clopen partition refinement (`Clopens.wedge`), refined and $h$-refined sequences (`Clopens.IsRefinedPartitionSeq`, `IsHRefinedPartitionSeq`), and existence theorems (`exists_finpartition_diam_lt`, `exists_isRefinedPartitionSeq`, `exists_isHRefinedPartitionSeq`). |
| [`SeparatedBratteli.lean`](Papers/arxiv_2603_14540/SeparatedBratteli.lean) | §2.2 | Quiver-based separated graphs (`Separation`), bipartiteness (`IsBipartiteSeparated`), model and five-vertex examples (`ModelSeparatedGraph`, `FiveVertexSeparatedGraph`), separated Bratteli gradings (`BratteliGrading`), infinite paths (`InfPath`), and two-color telescoping (`TelescopedTwoColorGraph`). |
| [`HDiagram.lean`](Papers/arxiv_2603_14540/HDiagram.lean) | §3 | Construction of the two-colored $h$-diagram (`HDiagramVertex`, `HDiagramHom`), separation (`hDiagramSeparation`), Bratteli grading (`hDiagramBratteliGrading`), unique outgoing blue and red edges (`uniqueBlueOutgoing`, `uniqueRedOutgoing`), and exact level cardinalities. |
| [`HDiagramPaths.lean`](Papers/arxiv_2603_14540/HDiagramPaths.lean) | §3 | Unique red and blue rhombi (`IsRhombus`), finite blue, red, and alternating paths, action bounds (`part_le_zpow_of_isAlternatingPath`), and the canonical homeomorphism `rootedBlueInfPathEquiv` between infinite blue paths and $X$. |
| [`GlobalPeriodicity.lean`](Papers/arxiv_2603_14540/GlobalPeriodicity.lean) | §4.1 | Diagrammatic global periodicity (`HasGlobalPeriodicity`), alternating path length bounds ($2m - 1$, $2m$, $2m + 1$), reduction to length $2m - 1$, and `pow_eq_one_iff_hasGlobalPeriodicity` ($h^m = 1 \iff \mathrm{HasGlobalPeriodicity}(h, P, m)$). |
| [`EssentialMinimality.lean`](Papers/arxiv_2603_14540/EssentialMinimality.lean) | §4.2 | Minimal closed invariant sets (`IsMinimalInvariantSet`), `IsEssentiallyMinimal`, `IsMinimalSystem`, property `(EM)` (`HasPropertyEM`, `IsEssentiallyMinimalDiagram`), `connected_translates_tfae`, `reachableBlockUnion_eq_biUnion`, `isEssentiallyMinimal_iff_isEssentiallyMinimalDiagram`, `uniqueMinimalSet_eq_closure_orbit_of_hasPropertyEM`, and `isMinimalSystem_iff_forall_hasPropertyEM`. |
| [`ShiftAndBitwiseNotExamples.lean`](Papers/arxiv_2603_14540/ShiftAndBitwiseNotExamples.lean) | §2.1, §3.1–3.2, §4.1 | Examples 1 and 2 on $\{0,1\}^{\mathbb{Z}}$: two-sided full shift (`SymbolicDynamics.FullShift.shift`), diameters, $h$-diagram transitions and fixed points ($0^{\mathbb{Z}}, 1^{\mathbb{Z}}$), bit-wise NOT homeomorphism, and global periodicity `2` (`hasGlobalPeriodicity_bitwiseNot_two`). |
| [`CantorOdometerExample.lean`](Papers/arxiv_2603_14540/CantorOdometerExample.lean) | §2.1, §3.3, §4.2 (Example 4.11) | Example 3 on $\{0,1\}^{\mathbb{N}_0}$: Cantor odometer `PiNat.odometer`, dyadic cylinder partitions, carry-rule $h$-diagram routing, proof of property `(EM)` on every infinite blue path (`hasPropertyEM_odometer`), and minimality (`isMinimalSystem_odometer`). |
| [`CompactifiedOdometerExample.lean`](Papers/arxiv_2603_14540/CompactifiedOdometerExample.lean) | §2.1, §3.4, §4.2 (Example 4.12) | Example 4 on `OnePoint ℤ`: explicit metric (`compactifiedOdometerMetric`), shift homeomorphism, $\mathrm{diam}(V_n) = (2n + 2)/(2 + n)^2 \to 0$, $h$-diagram routing, proof of `hasPropertyEM_inftyBlueInfPath` via $n_i = 3i + 3$, essential minimality (`isEssentiallyMinimal_compactifiedShift`), unique minimal set $\{\infty\}$, and non-minimality (`not_isMinimalSystem_compactifiedShift`). |
