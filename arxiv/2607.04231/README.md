# Ordered Alternating Paths and the Depth of Symbolic Powers of Cover Ideals of Graphs (`arXiv:2607.04231v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Ordered alternating paths and the depth of symbolic powers of cover ideals of graphs* by Nguyen Thu Hang, Nguyen Thi Thanh Tam, and Thanh Vu (`Depth_Powers_Cover_Tree.tex`, `arXiv:2607.04231v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for *Ordered alternating paths and the depth of symbolic powers of cover ideals of graphs* by Nguyen Thu Hang, Nguyen Thi Thanh Tam, and Thanh Vu (`Depth_Powers_Cover_Tree.tex`, `arXiv:2607.04231v1`).

### 1. End-Edge Condition in the Definition of $M$-Alternating Paths (Section 1, Definition 1.2)

- **Source location**: `Depth_Powers_Cover_Tree.tex`, Section 1, Definition 1.2 (lines 146–157), `arXiv:2607.04231v1`.
- **Note**: Definition 1.2 describes an $M$-alternating path as "a path whose edges alternately belong to $M$ and $E(G) \setminus M$" and defines $\ell(M)$ as the maximum length of such a path, without explicitly stating that the first and last edges must belong to $M$. Under that literal phrasing, an alternating walk can start or end with an edge in $E(G) \setminus M$ and have even length.
- **Counterexample in Lean**: For the path graph $P_3$ on three vertices (`SimpleGraph.pathGraph 3`, which has no isolated vertices and satisfies all standing assumptions of the paper) and the ordered matching $M = \{\{0, 1\}\}$, the walk $0 - 1 - 2$ has first edge $\{0, 1\} \in M$ and second edge $\{1, 2\} \in E(P_3) \setminus M$, so it is a literal alternating path of length $2$. Thus the literal maximum length is $2$, whereas Lemma 2.5 gives $\max\{\ell_0(M), \ell_1(M)\} = \max\{1, 0\} = 1$, and Definition 1.2 would yield $\alpha_1(P_3) = 0$ instead of $\alpha_1(P_3) = 1$. Formalized in `Papers.arxiv_2607_04231.exists_literalAlternatingWalk_length_two_pathGraph_three` (`Papers/arxiv_2607_04231/OrderedAlternatingPaths.lean`).
- **Resolution**: Following the standard convention cited by the authors in `[BHHT, Lemma 1.11]` (and matching Definition 2.3 for $M$-admissible paths), requiring both the first and last edges of an $M$-alternating path to belong to $M$ (`Papers.arxiv_2607_04231.IsAlternatingWalk` in `Papers/arxiv_2607_04231/AlternatingWalks.lean`) forces every $M$-alternating path to have odd length and restores Lemma 2.5, Lemma 2.9, Lemma 2.10, Theorem 1.3, and Corollary 2.12.

### 2. Edge-Nonemptiness and Positive Power Hypotheses (Sections 1–2, Theorems 1.3 and 2.7, Corollary 2.12, Conjecture 2.13)

- **Source location**: `Depth_Powers_Cover_Tree.tex`, Section 1, Theorem 1.3 (lines 162–168); Section 2.1–2.2 (lines 181, 192); Section 2.4, Theorem 2.7 (lines 266–278); Section 2.5, Corollary 2.12 (lines 357–362) and Conjecture 2.13 (lines 370–374), `arXiv:2607.04231v1`.
- **Note**: Section 2.2 (line 192) states as a standing convention *"Throughout, we assume that $G$ has no isolated vertices"* (alongside $V(G) = \{1, \ldots, n\}$ and nonzero quotient modules $S / J(G)^{(t)}$ in Section 2.1, line 181), while $t \ge 1$ is stated explicitly in Definition 1.2, Theorem 1.3, and Conjecture 2.13 and applies implicitly to Theorem 2.7 and Corollary 2.12.
- **Adjustment**: In Lean (`Papers/arxiv_2607_04231/AdmissibleSubgraphRegularity.lean` and `Papers/arxiv_2607_04231/CoverIdealDepth.lean`), the theorems and `WeaklyChordalCoverDepthConjecture` replace "no isolated vertices" with the strictly weaker sharp hypothesis `G.edgeSet.Nonempty` (which holds automatically for every nonempty graph with no isolated vertices, extends the theorems to graphs with isolated vertices whenever $E(G) \neq \emptyset$, and excludes only the degenerate edge-empty case $E(G) = \emptyset$ where $J(G) = S$ and $S / J(G)^{(t)} = 0$, as well as $V = \emptyset$). Additionally, `1 ≤ t` is stated explicitly in Theorem 2.7 (`depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq`) and Corollary 2.12 (`depth_quotientIdealObj_coverIdeal_pow_eq_of_isAcyclic`) to avoid the degenerate `t = 0` case where $J(G)^{(0)} = S$.

## Source & Attribution

- **Title**: *Ordered alternating paths and the depth of symbolic powers of cover ideals of graphs*
- **Author(s)**: Nguyen Thu Hang, Nguyen Thi Thanh Tam, Thanh Vu
- **Copyright**: Copyright © 2026 Nguyen Thu Hang, Nguyen Thi Thanh Tam, Thanh Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.04231 (`arXiv:2607.04231v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, intermediate lemma, theorem, and corollary in `Depth_Powers_Cover_Tree.tex` (`arXiv:2607.04231v1`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- All cited external theorems used in the proofs — Dung–Hang–Vu (`[DHV, Lemma 2.11]`, Theorem 2.7), Binh–Hang–Hien–Trung (`[BHHT, Lemma 1.11]`, Lemma 2.5), Zheng (`[Z, Theorem 2.18]`), and Herzog–Hibi–Trung (`[HHT, Theorem 5.1]`) — are proved from first principles under standard Lean axioms rather than assumed as axioms.
- Conjecture 2.13 (proposed in the paper for weakly chordal graphs) is formalized as an explicit `Prop` definition (`Papers.arxiv_2607_04231.WeaklyChordalCoverDepthConjecture`) on `Papers.arxiv_2607_04231.IsWeaklyChordal`.
- See `## Formalization Notes` for the end-edge clarification in Definition 1.2 (`IsAlternatingWalk` vs. `IsLiteralAlternatingWalk`) and the sharp `G.edgeSet.Nonempty` / `1 ≤ t` hypotheses.

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Definitions 1.1–1.2 | `Papers/arxiv_2607_04231/AlternatingWalks.lean` | `IsOrderedMatchingTuple`, `OrderedMatchingPresentation`, `IsOrderedMatching`, `orderedMatchingNumber`, `IsLiteralAlternatingWalk`, `IsAlternatingWalk`, `alternatingLength`, `orderedAlternatingNumber` |
| Section 2.3–2.5, Definitions 2.3–2.6, Lemmas 2.5, 2.8–2.11 | `Papers/arxiv_2607_04231/OrderedAlternatingPaths.lean` | `IsAdmissibleWalk`, `orderedL0`, `orderedL1`, `alternatingLength_eq_max_orderedL0_orderedL1`, `admissibleGraph`, `IsAdmissibleSubgraph`, `IsInducedMatching.isOrderedMatching_of_isAdmissibleSubgraph`, `IsInducedMatching.alternatingLength_le_of_isAdmissibleSubgraph`, `isAdmissibleSubgraph_of_isOrderedMatching_alternatingLength_le`, `IsAcyclic.isOrderedMatching_of_isMatchingSet` |
| Section 2.1, Koszul strand Betti foundation | `Papers/arxiv_2607_04231/ChainComplexKoszul.lean` | `koszulStrand`, `polyBetti_eq_finrank_koszulStrand_homology` |
| Section 2.1, Multidegree Koszul strand decomposition | `Papers/arxiv_2607_04231/MultidegreeKoszul.lean` | `indicatorFinsupp`, `koszulSign`, `multidegKoszulStrand`, `polyBetti_quotientIdealObj_ne_zero_iff_exists_multideg` |
| Section 2.2, Squarefree Koszul strand vanishing | `Papers/arxiv_2607_04231/SquarefreeAlexanderDuality.lean` | `multidegKoszulStrand_coverIdeal_homology_subsingleton_of_not_squarefree`, `multidegKoszulStrand_coverIdeal_indicator_homology_subsingleton_of_not_isVertexCover` |
| Section 2.2, Alexander duality connecting isomorphism | `Papers/arxiv_2607_04231/TeraiDuality.lean` | `coverIdeal_colon_singleton_X`, `polyPd_quotientIdealObj_coverIdeal_induce_le`, `invalidKoszulStrand`, `validHomologySuccEquivInvalidHomology` |
| Section 2.2, Boolean cube complement duality | `Papers/arxiv_2607_04231/BooleanCubeDuality.lean` | `interiorVertexCover`, `invalidCoverEquivValidEdge`, `orientSign_koszulSign_compl`, `finrank_invalidKoszulStrand_homology_eq`, `nontrivial_coverIdeal_indicator_homology_iff` |
| Section 2.2, Terai's identity & induced-subgraph regularity monotonicity | `Papers/arxiv_2607_04231/TeraiIdentity.lean` | `nontrivial_multidegKoszulStrand_edgeIdeal_mapDomain_iff`, `polyReg_ofIdealObj_edgeIdeal_induce_le`, `polyPd_quotientIdealObj_coverIdeal_eq_polyReg_edgeIdeal` |
| Section 2.2, Cover ideal symbolic powers | `Papers/arxiv_2607_04231/CoverSymbolicPowers.lean` | `minimalPrimes_coverIdeal`, `coverIdeal_minimalSymbolicPow_eq_iInf`, `mem_coverIdeal_minimalSymbolicPow_iff`, `isMonomialIdeal_coverIdeal_minimalSymbolicPow` |
| Section 2.5, Zheng & Herzog–Hibi–Trung forest theorems | `Papers/arxiv_2607_04231/ForestRegularity.lean` | `inducedMatchingNumber`, `polyReg_ofIdealObj_edgeIdeal_of_isAcyclic`, `coverIdeal_minimalSymbolicPow_eq_pow_of_isAcyclic` |
| Section 2.4, Polarization of symbolic cover powers | `Papers/arxiv_2607_04231/KoszulCubeDuality.lean` | `polarizedCoverGraph`, `map_rename_polarizeIdeal_coverIdeal_minimalSymbolicPow`, `polyPd_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_polyReg_polarizedCoverGraph` |
| Section 2.4, Admissible-subgraph regularity & Theorem 2.7 | `Papers/arxiv_2607_04231/AdmissibleSubgraphRegularity.lean` | `polyReg_ofIdealObj_edgeIdeal_polarizedCoverGraph_eq_sSup`, `polyPd_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_sSup`, `coe_sSup_polyReg_isAdmissibleSubgraph_eq`, `sSup_polyReg_isAdmissibleSubgraph_le_card`, `depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq`, `depth_quotientIdealObj_coverIdeal_minimalSymbolicPow` |
| Section 1 & 2.5, Theorem 1.3, Corollary 2.12, Conjecture 2.13 | `Papers/arxiv_2607_04231/CoverIdealDepth.lean` | `depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_le`, `depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_of_isAcyclic`, `orderedAlternatingNumber_eq_sSup_isMatchingSet_of_isAcyclic`, `depth_quotientIdealObj_coverIdeal_pow_eq_of_isAcyclic`, `IsWeaklyChordal`, `IsChordal.isWeaklyChordal`, `IsAcyclic.isWeaklyChordal`, `WeaklyChordalCoverDepthConjecture` |
