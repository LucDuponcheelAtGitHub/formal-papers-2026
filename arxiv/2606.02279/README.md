# Counting Hamiltonian paths between prescribed vertices in traceable graphs with a forbidden induced subgraph (`arXiv:2606.02279`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line references below refer to the compiled manuscript `main__3_.tex`
(ending at `\end{document}`, line 925) of `arXiv:2606.02279`.

### 1. Missing $n' \ge 2$ precondition in `\label{lem:pathToCycles}` (`main__3_.tex:243-246`)

- **Compiled source statement**: Lemma `\label{lem:pathToCycles}` states: *"If there exist integers $n'$ and $c$ such that every graph $G' \in \mathcal{G}$ on $n'$ vertices having a Hamiltonian path between two distinct vertices $a, b \in V(G')$ has in fact at least $c$ Hamiltonian $ab$-paths, then $G$ has at least $c^{\lfloor n/n' \rfloor}$ distinct Hamiltonian $v_1 v_n$-paths."*
- **Note**: No lower bound $n' \ge 2$ is written in the lemma statement, even though the proof (`main__3_.tex:248`) constructs the $n'$-vertex induced subgraph $G' := G[\{v_1, \dots, v_{n'}\}]$ on distinct endpoints $v_1 \ne v_{n'}$. When $n' = 1$ (and likewise when $n' \le 0$), no $n'$-vertex graph admits two distinct vertices $a \ne b$, so the hypothesis over $n'$-vertex graphs holds vacuously for any $c$ (for example $c = 2$). Taking $\mathcal{G}$ to be the hereditary class of all finite graphs and $G = K_2$ ($n = 2$, $v_1 = 0 \ne 1 = v_2$), $G$ satisfies the stated hypotheses while having only $1 < 2^{\lfloor 2/1 \rfloor} = 4$ Hamiltonian $v_1 v_2$-paths.
- **Formalization & compiling counterexample**:
  - `Papers.arxiv_2606_02279.lem_pathToCycles` ([`CrudeBound.lean`](Papers/arxiv_2606_02279/CrudeBound.lean)) includes the explicit precondition `(hn' : 2 ≤ n')`.
  - `Papers.arxiv_2606_02279.lem_pathToCycles_nPrime_one_counterexample` ([`CrudeBound.lean`](Papers/arxiv_2606_02279/CrudeBound.lean)) gives a self-contained compiling proof that for $n' = 1$, $c = 2$, $\mathcal{G}$ = all finite graphs, and $G = K_2$, all unguarded hypotheses of `\label{lem:pathToCycles}` hold while $2^{\lfloor 2/1 \rfloor} \le h_{K_2}(0, 1)$ is false.

## Source & Attribution

- **Title**: *Counting Hamiltonian paths between prescribed vertices in traceable graphs with a forbidden induced subgraph*
- **Author(s)**: Jorik Jooken, Carol T. Zamfirescu
- **Copyright**: Copyright © 2026 Jorik Jooken, Carol T. Zamfirescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02279 (`arXiv:2606.02279v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, observations, lemmas, theorems, propositions, corollaries, and future-work statements in the compiled manuscript `main__3_.tex` (up to `\end{document}`, excluding `%`-comments and `\begin{comment}` blocks).

- Every proved mathematical claim in Sections 1–5 (as well as all cited prerequisites, including Thomassen's red-green lemma and the Abbasi–Jamshed minimum-degree theorem) is proved with zero `sorry`s in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The open future-work items of Section 6 (`Problem` on the asymptotic growth of $m_F(n)$, `Question` on forbidden families $\mathcal{F}$, and `Conjecture` on Hamiltonian $P_4 + sP_1$-free graphs for $s \ge 1$) are faithfully stated as predicates alongside their proved partial bounds, the complete $|\mathcal{F}| = 1$ dichotomy, and the unconditional $s = 0$ case; the open mathematical problems themselves are neither assumed as axioms nor claimed proved.

## Reusable Graph-Theoretic Infrastructure

General results developed alongside this formalization live in three leaf modules under `PaperLib/Combinatorics/SimpleGraph/UniquelyHamiltonian/`:

- `PaperLib.Combinatorics.SimpleGraph.UniquelyHamiltonian.Basic`: Hamiltonian cycle and path edge-set counts (`SimpleGraph.hamCycleCount`, `SimpleGraph.hamPathCount`, `SimpleGraph.IsUniquelyHamiltonian`), isomorphism transfer, `C_n` unique Hamiltonicity, and the twin-swap obstruction (`SimpleGraph.HasTwinPair.not_isUniquelyHamiltonian`).
- `PaperLib.Combinatorics.SimpleGraph.UniquelyHamiltonian.Thomassen`: Thomassen's red-independent weakly green-dominating lemma in both cycle and path forms.
- `PaperLib.Combinatorics.SimpleGraph.UniquelyHamiltonian.AbbasiJamshed`: the Abbasi–Jamshed minimum-degree bound $\lambda \log_2 n + 4$ for uniquely Hamiltonian graphs.

## Module Map & Source Correspondence

| Source section / label (`main__3_.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (`P_3+sP_1`, `P_4+sP_1`, `[s,t]`-graphs) & block splicing | `Defs.lean` | `p3PlusSP1`, `p4PlusSP1`, `IsSTGraph`, `exists_interval_partition_sdiff`, `spliceSubwalk`, `spliceBlocks`, `walkOfHamList` |
| Section 2 (`obs:infFam1`, `obs:infFam2`, `obs:infFam3`) | `Families.lean` | `exists_unique_hamPath_of_isUniquelyHamiltonian`, `obs_infFam1`, `sunGraph`, `obs_infFam2`, `splitUniquePathGraph`, `obs_infFam3` |
| Section 3 (`lem:pathToCycles`, `th:lowDegreeVertexForUniqueHamCycle`, `lem:lowDegreeVertexForUniqueHamPath`, $M_s$ theorem, `cor:countingsP4PlussP1`, `prop:growthOfMs`) | `CrudeBound.lean` | `lem_pathToCycles`, `lem_pathToCycles_nPrime_one_counterexample`, `lem_lowDegreeVertexForUniqueHamPath`, `seqM`, `crudeBoundM`, `th_crudeBoundM`, `cor_countingsP3PlussP1_crude`, `seqA`, `prop_growthOfMs`, `seqM_growth`, `crudeBoundM_growth` |
| Section 4 ($2$-switches, `th:sP1`, `cor:countingsP1`, `cor:stGraphs`) | `TwoSwitch.lean` | `twoSwitchWalk`, `IsTwoSwitch`, `two_le_hamPathCount_of_isTwoSwitch`, `th_sP1`, `cor_countingsP1`, `cor_stGraphs` |
| Section 4 (`lem:CycleRedGreen`, `lem:PathRedGreen`, `th:mainTheorem`, `cor:P3PlussP12Switch`, `cor:countingsP3PlussP1`, `obs:Ramsey2ThetaS`) | `MainAlphaBound.lean` | `th_mainTheorem`, `cor_P3PlussP12Switch`, `cor_countingsP3PlussP1`, `two_pow_le_ramsey_5s7`, `ramsey_5s7_le_two_pow`, `obs_Ramsey2ThetaS` |
| Section 5 (linear-time second Hamiltonian cycle algorithm) | `SecondHamCycleAlgo.lean` | `cliqueRamsey_lt_four_pow`, `IsHamCycleList`, `findSecondHamCycle`, `findSecondHamCycle_sound`, `findSecondHamCycle_complete`, `findSecondHamCycle_steps_le` |
| Section 5 (cycle dichotomy, $P_4$-free observation, algorithmic proposition) | `CyclesAndAlgo.lean` | `not_isIndContained_p4PlusSP1_iff`, `cor_countingCycles_of_p3PlusSP1`, `cor_countingCycles`, `obs_p4Free_not_isUniquelyHamiltonian`, `c4_p4Free_isUniquelyHamiltonian`, `prop_secondHamCycle_linearTime` |
| Sections 1 & 4 (`th:summary`) and Section 6 (`Problem`, `Question`, `Conjecture`) | `SummaryAndFuture.lean` | `not_isIndContained_p3PlusSP1_iff`, `th_summary`, `admissibleHamPathCounts`, `minHamPathCount`, `IsThetaMinHamPathCount`, `HasInfiniteUniqueHamPathFamily`, `hasInfiniteUniqueHamPathFamily_unique_iff`, `ConjectureP4PlusSP1NotUniquelyHamiltonian`, `p4PlusZeroP1_not_isUniquelyHamiltonian` |
| Top-level umbrella | `Papers/arxiv_2606_02279.lean` | Re-exports all eight paper modules |
