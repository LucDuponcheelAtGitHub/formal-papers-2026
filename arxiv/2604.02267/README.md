# S-Packing Chromatic Critical Paths and Cycles (`arXiv:2604.02267v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, observation, lemmas, proposition, remark, theorems, corollaries, and computational table entries in *S-packing chromatic critical paths and cycles* (`arXiv:2604.02267v1`).

## Source & Attribution

- **Title**: *S-packing chromatic critical paths and cycles*
- **Author(s)**: Gülnaz Boruzanlı Ekinci, Csilla Bujtás, Didem Gözüpek, Aslıhan Gür
- **Copyright**: Copyright © 2026 Gülnaz Boruzanlı Ekinci, Csilla Bujtás, Didem Gözüpek, Aslıhan Gür (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.02267 (`arXiv:2604.02267v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Reusable `PaperLib` Graph-Theory Foundations

- `PaperLib.Combinatorics.SimpleGraph.PathCycleSubgraph` (`PaperLib/Combinatorics/SimpleGraph/PathCycleSubgraph.lean`):
  subgraph containment and deletion/induced-subgraph isomorphisms for finite paths `SimpleGraph.pathGraph n` and cycles `SimpleGraph.cycleGraph n` (`subgraph_cycleGraph_isContained_pathGraph`, `subgraph_pathGraph_isContained_sum`, `cycleGraph_deleteEdges_singleton_iso_pathGraph`, `cycleGraph_induce_compl_singleton_iso_pathGraph`).
- `PaperLib.Combinatorics.SimpleGraph.SPackingColoring` (`PaperLib/Combinatorics/SimpleGraph/SPackingColoring.lean`):
  universe-polymorphic definitions and API for non-decreasing positive packing sequences `SimpleGraph.PackingSequence`, $S$-packing $k$-colorings `SimpleGraph.IsSPackingColoring`, $S$-packing chromatic number `SimpleGraph.spackingChromaticNumber` (in `ℕ∞`), $\chi_S$-criticality `SimpleGraph.IsSPackingCritical`, $\chi_S$-vertex-criticality `SimpleGraph.IsSPackingVertexCritical`, and cycle criticality characterizations `SimpleGraph.isSPackingCritical_cycleGraph_iff` and `SimpleGraph.isSPackingVertexCritical_cycleGraph_iff`.

### Paper Formalization (`namespace Papers.arxiv_2604_02267`)

- `Papers.arxiv_2604_02267.Defs` (`Papers/arxiv_2604_02267/Defs.lean`):
  packing-sequence subclasses $\mathcal{S}_1$, $\mathcal{S}(k)$ (Eq. (1)), $\mathcal{S}_{a_1,a_2}$, $\mathcal{S}_{a_1,a_2,a_3}$, $\mathcal{S}_{a_1,\overline{a_2},a_3}$, $\mathcal{S}_{a_1,a_2,a_3,a_4}$, $\mathcal{S}_{a_1,a_2,\overline{a_3},a_4}$, sequence halving `halveSeq`, odd-ceiling threshold `oddCeilThreshold`, binary-ruler coloring `rulerColor`, and monotonicity observation `obs_basic`.
- `Papers.arxiv_2604_02267.Preliminaries` (`Papers/arxiv_2604_02267/Preliminaries.lean`):
  Theorem 1.2 (`thm1`, characterizing $\chi_S$-critical cycles over $\mathcal{S}(2) \cup \mathcal{S}(3)$), Lemma 2.1 (`lem_path1_i`, `lem_path1_ii`, including Eq. (2)), Lemma 2.2 (`lem_path2_i`, `lem_path2_ii`), and Lemma 2.3 (`lem_cycle_i`, `lem_cycle_ii`).
- `Papers.arxiv_2604_02267.PathColoring` (`Papers/arxiv_2604_02267/PathColoring.lean`):
  Theorem 3.1 (`thm_path`), Remark 3.2 and Eq. (3) binary-ruler optimality (`eq_coloring`), Theorem 3.3 (`cor_path_lower_bound`), Theorem 3.4 (`thm_critical_path`), Proposition 3.5 (`prop_critical_path`), and Corollary 3.6 (`cor_vertex_crit_path`).
- `Papers.arxiv_2604_02267.CycleBlocks` (`Papers/arxiv_2604_02267/CycleBlocks.lean`):
  periodic block-concatenation verification for cyclic $S$-packing colorings (`isSPackingColoring_cycleGraph_of_blocks`, `isSPackingColoring_cycleGraph_of_list_le`).
- `Papers.arxiv_2604_02267.CycleSmallCases` (`Papers/arxiv_2604_02267/CycleSmallCases.lean`):
  exact $\chi_S(C_n)$ and $\chi_S(P_n)$ evaluations for the small orders and boundary sequences in Table 1 and Table 2.
- `Papers.arxiv_2604_02267.CycleGapBounds` (`Papers/arxiv_2604_02267/CycleGapBounds.lean`):
  gap-structure lower bounds for $4$-colorings of cycles (`gap_structure_of_isSPackingColorable_four`, `cycleGraph_colorable_four_sum_gaps`, `no_seven_gap_flanked_by_eight`) and impossibility proofs for $C_{15}$ and $C_{23}$ under $\mathcal{S}_{1,3,4,5}$.
- `Papers.arxiv_2604_02267.CycleCritical41` (`Papers/arxiv_2604_02267/CycleCritical41.lean`):
  Theorem 4.1 (`thm_4_1`, `thm_4_1_i`, `thm_4_1_ii`, `thm_4_1_iii`) characterizing $\chi_S$-critical cycles for $S \in \mathcal{S}_{1,2,s_3,s_4}$ with $s_3, s_4 \in \{4, 5, 6\}$.
- `Papers.arxiv_2604_02267.CycleCritical42` (`Papers/arxiv_2604_02267/CycleCritical42.lean`):
  Theorem 4.2 (`thm_4_2`, `thm_4_2_i`, `thm_4_2_ii`, `thm_4_2_iii`) and Claims 1–4 characterizing $\chi_S$-critical cycles for $S \in \mathcal{S}_{1,3,s_3,s_4}$ with $s_3, s_4 \in \{4, 5\}$.
- `Papers.arxiv_2604_02267.CycleCritical43` (`Papers/arxiv_2604_02267/CycleCritical43.lean`):
  Theorem 4.3 (`thm_4_3`) and Claims 1–5 characterizing $\chi_S$-critical cycles for $S \in \mathcal{S}_{1,2,\overline{4},7} \cup \mathcal{S}_{1,3,\overline{4},7} \cup \mathcal{S}_{1,3,\overline{5},6}$.
- `Papers.arxiv_2604_02267.CycleVertexCritical` (`Papers/arxiv_2604_02267/CycleVertexCritical.lean`):
  Theorem 5.1 (`thm_vertexcritical`, `thm_vertexcritical_i`–`thm_vertexcritical_vi`) characterizing $\chi_S$-vertex-critical cycles for every packing sequence $S \in \mathcal{S}(4)$.
- `Papers.arxiv_2604_02267` (`Papers/arxiv_2604_02267.lean`):
  top-level umbrella importing all modules of the paper formalization.

## Source-to-Lean Correspondence

| Paper Item | Source Reference | Lean Declaration (`Papers.arxiv_2604_02267.*`) |
| --- | --- | --- |
| Eq. (1) | Section 1.1 (definition of $\mathcal{S}(k)$) | `InSClass` (`Defs.lean`) |
| Observation 1.1 | Section 1.1 | `obs_basic` (`Defs.lean`) |
| Theorem 1.2 | Section 1.2 | `thm1`, `thm1_i`–`thm1_iii` (`Preliminaries.lean`) |
| Lemma 2.1 & Eq. (2) | Section 2 (halving identity Eq. (2) in part (ii)) | `lem_path1_i`, `lem_path1_ii`, `lem_path1_ii_halveSeq` (`Preliminaries.lean`) |
| Lemma 2.2 | Section 2 | `lem_path2_i`, `lem_path2_ii` (`Preliminaries.lean`) |
| Lemma 2.3 | Section 2 | `lem_cycle_i`, `lem_cycle_ii` (`Preliminaries.lean`) |
| Theorem 3.1 | Section 3 | `thm_path`, `thm_path_of_le` (`PathColoring.lean`) |
| Remark 3.2 & Eq. (3) | Section 3 (binary-ruler coloring Eq. (3) inside Remark 3.2) | `eq_coloring` (`PathColoring.lean`) |
| Theorem 3.3 | Section 3 | `cor_path_lower_bound`, `cor_path_lower_bound_i`–`cor_path_lower_bound_iii` (`PathColoring.lean`) |
| Theorem 3.4 | Section 3 | `thm_critical_path`, `thm_critical_path_i`–`thm_critical_path_ii` (`PathColoring.lean`) |
| Proposition 3.5 | Section 3 | `prop_critical_path` (`PathColoring.lean`) |
| Corollary 3.6 | Section 3 | `cor_vertex_crit_path`, `cor_vertex_crit_path_i`–`cor_vertex_crit_path_ii` (`PathColoring.lean`) |
| Theorem 4.1 & Table 1 | Section 4 (small-case values in Table 1) | `thm_4_1`, `thm_4_1_i`–`thm_4_1_iii` (`CycleCritical41.lean`, `CycleSmallCases.lean`) |
| Theorem 4.2 & Table 2 | Section 4 (small-case values in Table 2 and Claims 1–4) | `thm_4_2`, `thm_4_2_i`–`thm_4_2_iii` (`CycleCritical42.lean`, `CycleSmallCases.lean`) |
| Theorem 4.3 | Section 4 (Claims 1–5) | `thm_4_3` (`CycleCritical43.lean`) |
| Theorem 5.1 & Eq. (4) | Section 5 (path formula Eq. (4) in proof) | `thm_vertexcritical`, `thm_vertexcritical_i`–`thm_vertexcritical_vi` (`CycleVertexCritical.lean`) |

## Formalization Notes

- **Scope & Verification**: All mathematical statements in *S-packing chromatic critical paths and cycles* (`arXiv:2604.02267v1`)—including Observation 1.1, Theorem 1.2, Lemmas 2.1–2.3, Theorems 3.1, 3.3, 3.4, Remark 3.2 (Eq. (3)), Proposition 3.5, Corollary 3.6, Theorems 4.1–4.3, Theorem 5.1, and all computational values in Tables 1 and 2—are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In particular, every small-order evaluation attributed to an external computational tool in Tables 1 and 2 is proved directly inside Lean (`CycleSmallCases.lean` and `CycleGapBounds.lean`).
- **Indexing Convention**: Packing sequences `S : PackingSequence`, color classes `Fin k`, and vertices of `pathGraph n` and `cycleGraph n` (`Fin n`) are `0`-indexed in Lean, corresponding to `1`-indexed entries $s_{i+1}$, colors $c+1$, and vertices $v_{j+1}$ in the paper (`S 0 = s_1`, color `0` = color `1`).
