# Formalization of `arXiv:2601.02746v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of S. Akansha and K. C. Sivakumar, *"Affirmative Results
on a Conjecture on the Column Space of the Adjacency Matrix"* (`arXiv:2601.02746v1`).

## Source & Attribution

- **Title**: *Affirmative Results on a Conjecture on the Column Space of the Adjacency Matrix*
- **Author(s)**: S. Akansha, K. C. Sivakumar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2601.02746 (`arXiv:2601.02746v1`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This project formalizes the definitions, constructions, lemmas, propositions, theorems,
corollaries, explicit graph examples, and repaired statements from all sections (`§1`–`§6`) of
`arXiv:2601.02746v1`, working inside `namespace Papers.arxiv_2601_02746` on canonical
`SimpleGraph`, adjacency matrix, Cartesian product (`boxProd`), cycle/path/complete graph, and
row-space/spectral carriers from `Mathlib` and `PaperLib`.

All proofs in this formalization are verified **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero axiomatized external theorems.
The underlying Akbari–Cameron–Khosrovshahi (ACK) conjecture is defined as a reusable `Prop`
in [`PaperLib/Combinatorics/SimpleGraph/AdjacencyRowSpace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/AdjacencyRowSpace.lean)
(`SimpleGraph.AkbariCameronKhosrovshahiConjecture`), and each studied family and concrete witness
in the paper is proved unconditionally to satisfy `SimpleGraph.HasAckRowSpaceVec`.

## Module Map

### Shared `PaperLib` Module

- [`PaperLib/Combinatorics/SimpleGraph/AdjacencyRowSpace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/AdjacencyRowSpace.lean):
  Paper-independent foundations for real adjacency nullity (`SimpleGraph.adjNullity`), real
  adjacency row space (`SimpleGraph.adjRowSpace`) and orthogonal duality with `ker A_G`, core
  vertices/graphs (`SimpleGraph.IsCoreVertex`, `SimpleGraph.IsCoreGraph`), nut graphs
  (`SimpleGraph.IsNutGraph`, full adjugate and invertible vertex-deleted minor properties),
  the ACK row-space property (`SimpleGraph.HasAckRowSpaceVec`), and
  `SimpleGraph.AkbariCameronKhosrovshahiConjecture`.

### Paper Modules (`Papers/arxiv_2601_02746/`)

- [`Papers/arxiv_2601_02746.lean`](Papers/arxiv_2601_02746/): Umbrella export module for all ten
  paper leaves below.
- [`Defs.lean`](Papers/arxiv_2601_02746/Defs.lean): Section 2 preliminaries (`IsFullVector`, `IsFullMatrix`,
  `isMainEigenvalue_zero_iff` on `SimpleGraph.IsMainEigenvalue`, `charVec`, `addVertex`,
  `addVertices`, `IsParterVertex`), Lemma 1 (`lem:nul1`), Theorem 1 (`parterchar`), Item 2(b)
  (`isNutGraph_addVertex_two_iff`), and Theorem 2 (`neccon`, `SatisfiesCounterexampleConds`).
- [`PrelimGraphs.lean`](Papers/arxiv_2601_02746/PrelimGraphs.lean): Section 2 Figure 1 (`prismCoreGraph`, `6`-vertex
  core non-nut triangular prism) and Figure 2 (`nutFig2`, `7`-vertex nut graph via Item 2(b)).
- [`Reformulation.lean`](Papers/arxiv_2601_02746/Reformulation.lean): Section 3 zero-sum subset theory (`IsZeroSumSubset`,
  `IsNonDuplicateSubset`), Lemma 2, Proposition 3.1, Remark 3.1, Corollary 3.1, and Remark 3.2
  (`rem32MatrixGraph`, `rem32TikzGraph`, and verified erratum counterexamples).
- [`SatelliteGraphs.lean`](Papers/arxiv_2601_02746/SatelliteGraphs.lean): Section 4.1 cyclic satellite graphs
  (`SatelliteVertex`, `satelliteGraph`, `IsSatelliteGraph`), Theorem 3 (`sat_nut`), Theorems 4–5
  (`S_{2k+1} ∈ 𝒞` and ACK), Remark 4.1 invariants, and `satelliteGraph 3` counterexample to the
  converse of Corollary 3.1.
- [`EvenOrderGraphs.lean`](Papers/arxiv_2601_02746/EvenOrderGraphs.lean): Section 4 even-order graphs (`IsEvenOrderDesign`,
  Figure 5 graphs `evenGraph8`, `evenGraph10`, `evenGraph12`), Theorem 6 (including the nullity-2
  refutation of `E₁₂` being a nut graph), Theorem 7 (`E_{2k} ∈ 𝒞`), and Corollary 4.1 (`acknut`).
- [`EvenOrderWitnesses.lean`](Papers/arxiv_2601_02746/EvenOrderWitnesses.lean): Section 4 Remark 4.2 (`rem32_remark42`),
  Figure 6 graphs (`fig6F16a`, `fig6F16b`, `fig6F18b`, `fig6F18c`, including the nonsingularity
  refutation `det = 15`), and Remark 4.3 (`evenGraphs_remark43`).
- [`CartesianProducts.lean`](Papers/arxiv_2601_02746/CartesianProducts.lean): Section 5 Cartesian products `K₂ □ H`,
  Theorem 8 (`thm:concart`), Remark 5.1 (`-1` simple and diameter `≤ 3` iff), Remark 5.2 (cycle
  spectra, multiplicity-2 refutation for `3 ∣ n`, and `3`-regular ACK proof for `K₂ □ Cₙ`),
  Example 5.1 (`ex51Graph`), Corollary 5.1, and non-vacuity witness `K₂ □ K₃`.
- [`VertexAddition.lean`](Papers/arxiv_2601_02746/VertexAddition.lean): Section 5 dominating-vertex kernel vanishing
  equivalences, Theorem 9 (`single_vertex_addition_repaired` plus nullity-jump, diameter-`1`,
  and duplicate-row counterexamples), Remark 5.3 (`multi_vertex_addition_repaired_of_schur` and
  decoupling counterexample), and Example 5.2 (`ex52Graph`).
- [`CoreAdjunction.lean`](Papers/arxiv_2601_02746/CoreAdjunction.lean): Section 6 multi-vertex adjunction to nonsingular
  graphs, Theorem 10(a) (`isCoreGraph_addVertices_and_le_adjNullity_iff`, `k = 0, 2`
  counterexamples), Theorem 10(b) (duplicate-row refutation, nut-graph reduction, and disjoint /
  Gram-nonsingular repairs), and Example 6.1 (`ex61Graph`, including `det A_H = 4`).
- [`VertexDuplication.lean`](Papers/arxiv_2601_02746/VertexDuplication.lean): Section 6 vertex duplication via canonical
  `SimpleGraph.blowup`, Theorem 11 parts (a)–(b) (`secondcore`) with full proofs, and
  Example 6.2 (`ex62Graph`, plus unscaled kernel-vector refutation and corrected lift).

## Formalization Notes

Below we record factual mathematical discrepancies identified in the compiled source preprint
S. Akansha and K. C. Sivakumar, *"Affirmative Results on a Conjecture on the Column Space of the
Adjacency Matrix"* (`arXiv:2601.02746v1`)—affecting Remark 3.2, Theorem 6 (`E₁₂`), Figure 6
(`F₁₈ᶜ`), Remark 5.2 (`C_{2k+1}`), Theorem 9, Remark 5.3, Example 5.2, Theorem 10(a)–(b),
Example 6.1, and Example 6.2—together with the corresponding Lean 4 counterexample theorems and
sharp repaired results in `Papers/arxiv_2601_02746/`.

---

### 1. Remark 3.2: Edge-List vs. TikZ Figure & Size-Avoiding Zero-Sum Subsets

- **Compiled location (`arXiv:2601.02746v1`)**: Section 3, Remark 3.2 (`fig:custom_graph_labeled_14`,
  explicit edge set `E(H)`, matrix `A_G`, and Figure 3 caption).
- **Discrepancy A (edge `{1, 5}`)**: The explicit edge list `E(H)` and printed adjacency matrix
  `A_G` omit edge `{1, 5}` (yielding degrees `12` and `3` at vertices `1` and `5`), whereas Figure 3
  draws `{1, 5}` (yielding degrees `13` and `4`, matching the caption's degree sequence
  `{2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 5, 6, 13}`).
- **Discrepancy B (existence of degree-avoiding zero-sum subsets)**: Remark 3.2 asserts that `G`
  satisfies ACK without admitting a zero-sum subset of size different from any vertex degree,
  exhibiting `{v₇, v₁₀, v₁₁, v₁₃}` of size `4`. In fact, for every kernel vector `y` of either graph,
  both `{v₁}` (0-indexed `{0}`, size `1`) and `V` (`Finset.univ`, size `14`) are nonempty zero-sum
  subsets whose cardinalities differ from every vertex degree.
- **Formalized witnesses (`Reformulation.lean`)**: Both `rem32MatrixGraph` and `rem32TikzGraph` are
  formalized, have nullity `1` spanned by `rem32NullVec`, and satisfy ACK
  (`rem32MatrixGraph_hasAckRowSpaceVec`, `rem32TikzGraph_hasAckRowSpaceVec`); the size-`1` and
  size-`14` counterexamples are proved in `rem32MatrixGraph_erratum_zeroSumSubsets` and
  `rem32TikzGraph_erratum_zeroSumSubsets`.

---

### 2. Theorem 6: `E₁₂` Is Not a Nut Graph

- **Compiled location (`arXiv:2601.02746v1`)**: Section 4, Theorem 6 (`subsec:Ennutgraphs`,
  graph `E₁₂`).
- **Discrepancy**: The paper exhibits the nowhere-zero kernel vector
  `x = (1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 2, 1)ᵀ` (`evenGraph12KerVec`) and concludes that
  `E₁₂` is a nut graph. While `evenGraph12KerVec` establishes that `E₁₂` is a core graph
  (`evenGraph12_isCoreGraph`), `evenGraph12` has adjacency rank `10`
  (`evenGraph12_adjMatrix_rank`) and nullity `2` (`evenGraph12_adjNullity_eq_two`), admitting a
  second linearly independent kernel vector `(1, -1, -2, -1, -1, -1, 1, 1, 0, 1, 3, 0)ᵀ`
  (`evenGraph12KerVecAlt`) vanishing at vertices `9` and `12` (`8` and `11` in 0-indexed coordinates).
  Hence `¬ evenGraph12.IsNutGraph` (`evenGraph12_not_isNutGraph`).
- **Repair (`EvenOrderGraphs.lean`)**: `evenGraph8` and `evenGraph10` are confirmed nut graphs
  (`evenGraph8_isNutGraph`, `evenGraph10_isNutGraph`), Theorem 7 (`E₁₂ ∈ 𝒞`,
  `evenGraph12_satisfiesCounterexampleConds`) remains valid via `evenGraph12_isCoreGraph`, and
  Corollary 4.1 (`evenGraph12_hasAckRowSpaceVec`) holds unconditionally via Proposition 3.1 on the
  size-`3` subset `{1, 2, 10}` (1-indexed `{2, 3, 11}`), which is orthogonal to the entire
  `2`-dimensional kernel and avoids every vertex degree (`≠ 3`).

---

### 3. Figure 6 (`F₁₈ᶜ`): Nonsingularity and Claimed Row Dependence

- **Compiled location (`arXiv:2601.02746v1`)**: Section 4, Figure 6 (fourth graph `F₁₈ᶜ`) and
  Remark 4.2.
- **Discrepancy**: The caption of Figure 6 claims that `F₁₈ᶜ` satisfies the row linear dependence
  `a⁴ - a⁵ + a⁶ - a⁸ + a⁹ - 2a³ + a¹² - a¹⁴ - a¹⁵ - a¹⁶ + 2a¹⁸ = 0`. In reality,
  `(fig6F18c.adjMatrix ℝ).det = 15 ≠ 0` (`fig6F18c_det_adjMatrix`), so `fig6F18c.adjNullity = 0`
  (`fig6F18c_adjNullity`), and the claimed combination evaluates to `-1 ≠ 0` at vertex `1`
  (0-indexed `0`) (`fig6F18c_claimedVec_mulVec_ne_zero`, `fig6F18c_claimed_row_comb_ne_zero`).
- **Preserved conclusions (`EvenOrderWitnesses.lean`)**: Remark 4.2's conclusions for `fig6F18c`
  (`¬ fig6F18c.IsCoreGraph`, `¬ fig6F18c.IsNutGraph`, `¬ fig6F18c.IsMainEigenvalue 0`,
  `¬ SatisfiesCounterexampleConds fig6F18c`, and `fig6F18c.HasAckRowSpaceVec`) remain valid.

---

### 4. Remark 5.2: Multiplicity of Eigenvalue `-1` in Odd Cycles `C_{2k+1}`

- **Compiled location (`arXiv:2601.02746v1`)**: Section 5, Remark 5.2.
- **Discrepancy**: Remark 5.2 states that for odd cycles `C_{2k+1}` with `k ≥ 4` and
  `2k + 1 ≡ 0 (mod 3)`, `-1` is a *simple* eigenvalue of `A_{C_{2k+1}}`. Whenever `n ≥ 3` and
  `3 ∣ n`, both frequencies `j = n / 3` and `j = 2 * (n / 3)` give `2 cos(2πj/n) = -1`, so `-1`
  always has multiplicity `2` (`eigenvalueMultiplicity_cycleGraph_neg_one_of_dvd`, specialized to
  `n = 9` in `cycleGraph_nine_erratum`, and `eigenvalueMultiplicity_cycleGraph_neg_one_ne_one`).
- **Repair (`CartesianProducts.lean`)**: Since `K₂ □ Cₙ` is `3`-regular for every `n ≥ 3`
  (`isRegularOfDegree_boxProd_completeGraph_fin_two_cycleGraph`), it still satisfies
  `HasAckRowSpaceVec` (`hasAckRowSpaceVec_boxProd_completeGraph_fin_two_cycleGraph`).

---

### 5. Theorem 9 (`thm:single_vertex_addition`): `r ∉ S`, `G ≠ ⊤`, and Schur Non-Vanishing

- **Compiled location (`arXiv:2601.02746v1`)**: Section 5, Theorem 9 (`thm:single_vertex_addition`).
- **Discrepancy A (`diam = 1` and duplicate row for `G = K_n`, `r ∈ S`)**: The compiled statement
  calls `H := G + v_a` `"the diameter two graph"` and claims it satisfies ACK whenever `r` is
  dominating, `x_r = 0` on `ker A_G`, and `S` is nonempty, non-duplicate, with `χ_S ⊥ ker A_G`.
  When `G = K₃` (`⊤ : SimpleGraph (Fin 3)`), `r = 0`, and `S = Finset.univ`, `G` is invertible,
  `0` is universal, and `S` is non-duplicate in `G`, yet `H ≅ K₄` has `H.diam = 1 ≠ 2` and
  `S.map .some = H.neighborFinset none` (`single_vertex_addition_complete_diam_one_and_dup`).
- **Discrepancy B (nullity jump and nut-graph scope without Schur hypothesis)**: Theorem 9's proof
  is deferred in `arXiv:2601.02746v1`. In fact, `nutGraph_universal_vertex_reduction` proves that
  deleting any non-universal vertex `v_a ≠ r` from any nut graph `H` with a universal vertex `r`
  yields a base graph `G` and subset `S` satisfying all unguarded hypotheses of Theorem 9 (even
  with `r' ∉ S` and `G ≠ ⊤`). Furthermore, on the `6`-vertex invertible graph `thm9CtrexGraph` with
  universal vertex `0` and `S = {1, 2, 5}` (`single_vertex_addition_nullity_jump_counterexample`),
  all stated hypotheses hold with `0 ∉ S`, yet `H = addVertex G (insert 0 S)` has nullity `1 > 0`
  and kernel vector `(1, -1, -1, 1, 1, 1; -1)` with `y none = -1 ≠ 0` and
  `charVec (S.map .some) ⬝ᵥ y = -1 ≠ 0` because the Schur scalar `χ_{S ∪ {r}} ⬝ᵥ u` vanishes.
- **Repair (`VertexAddition.lean`)**: Adding `r ∉ S`, `G ≠ ⊤` (for `diam = 2`), and the Schur
  non-vanishing hypothesis `charVec (insert r S) ⬝ᵥ u ≠ 0` (`single_vertex_addition_repaired`,
  `single_vertex_addition_repaired_of_schur_witness`, or directly `y none = 0` in
  `single_vertex_addition_repaired_of_ker_none_eq_zero`) preserves nullity, keeps `S.map .some`
  non-duplicate and orthogonal to `ker A_H`, establishes `HasAckRowSpaceVec`, and gives `diam H = 2`.

---

### 6. Remark 5.3: Simultaneous Vertex Addition Does Not Decouple via Disjointness Alone

- **Compiled location (`arXiv:2601.02746v1`)**: Section 5, Remark 5.3.
- **Discrepancy**: Remark 5.3 asserts that taking pairwise disjoint sets `S₁, …, Sₖ` decouples the
  equations for adjoining `k` vertices simultaneously with neighborhoods `{r} ∪ Sᵢ` and forces all
  new kernel coordinates to vanish. On the `5`-vertex invertible graph `rem53Graph` with universal
  vertex `0`, the disjoint subsets `S₀ = {1}` and `S₁ = {2}` satisfy all stated assumptions, yet
  `F = addVertices G (fun i ↦ insert 0 (S i))` admits kernel vector
  `Sum.elim ![0, 0, 0, -1, -1] ![1, 1]` with `z (.inr 0) = z (.inr 1) = 1 ≠ 0`
  (`remark53_decoupling_counterexample`).
- **Repair (`VertexAddition.lean`)**: Assuming trivial kernel for the `k × k` Schur matrix
  `M_{ij} = χ_{S_i ∪ {r}} ⬝ᵥ u_j` where `A_G u_j = χ_{S_j ∪ {r}}` forces all new kernel coordinates
  to vanish and establishes nullity preservation and `HasAckRowSpaceVec`
  (`multi_vertex_addition_repaired_of_schur`, `multi_vertex_addition_repaired_of_schur_witness`).

---

### 7. Example 5.2 (`fig:F18a`): Vertex Count and Neighborhood Typos

- **Compiled location (`arXiv:2601.02746v1`)**: Section 5, Example 5.2 (`fig:F18a`).
- **Discrepancy**: The prose describes the base graph as having `"16 vertices"` and states
  `N(20) = N(5) = {1, 13, 15}`. In fact the base graph is the `18`-vertex graph `fig6F18b`
  (`fig6F18b_card_eq_eighteen`), and in `fig6F18b` vertex `5` (`4` in 0-indexed coordinates) has
  neighborhood `{1, 4, 6}` (`{0, 3, 5}`), not `{1, 13, 15}` (`ex52Graph_neighborFinset_inr_one_ne_inl`).
- **Repair (`VertexAddition.lean`)**: With the intended attachments `N(19) = {1, 3, 5}` (`{0, 2, 4}`)
  and `N(20) = {1, 13, 15}` (`{0, 12, 14}`), `ex52Graph` has nullity `1`, diameter `2`, and
  satisfies ACK (`ex52Graph_adjNullity`, `ex52Graph_diam`, `ex52Graph_hasAckRowSpaceVec`).

---

### 8. Theorem 10(a) and Theorem 10(b) (`firstcore`)

- **Compiled location (`arXiv:2601.02746v1`)**: Section 6, Theorem 10 (`firstcore`).
- **Discrepancy A (Theorem 10(a))**: Theorem 10(a) asserts that `G = addVertices H S` is a core
  graph (with nullity at least `k`) iff `B C` is a full matrix (every entry nonzero) and
  `Cᵀ B C = 0`.
  - For `k = 2` (`0 < k`, `S₀, S₁` nonempty), on `pathGraph 4` with `S = ![{0, 2, 3}, {0, 1, 3}]`
    (`firstcore_part_a_k_two_counterexample`), `addVertices H S` is a connected core graph of nullity
    `2` with `Cᵀ B C = 0`, even though `B C` has zero entries at `(3, 0)` and `(0, 1)`.
  - At the degenerate boundary `k = 0`, both conditions hold vacuously on `K₂`
    (`firstcore_part_a_k_zero_counterexample`), yet `addVertices H S` has nullity `0` and is not
    a core graph.
- **Repair A (`CoreAdjunction.lean`)**: Under `0 < k` and `Cᵀ B C = 0`, `addVertices H S` is a core
  graph of nullity `k` iff every row of `B C` has at least one nonzero entry
  (`isCoreGraph_addVertices_and_le_adjNullity_iff`), giving sufficiency of full `B C`
  (`firstcore_part_a_sufficient`) and full equivalence when `k = 1` (`firstcore_part_a_fin_one_iff`).
- **Discrepancy B (Theorem 10(b))**: Theorem 10(b) asserts `G = addVertices H S` satisfies ACK
  whenever there exists an index `i` for which `Sᵢ` is not the neighborhood of any vertex in `H`
  (with proof deferred in `arXiv:2601.02746v1`). However:
  - Extending `Sᵢ` by `0` gives `charVec ((S i).map .inl)`, which always equals row `.inr i` of
    `A_G` (`adjMatrix_addVertices_inr_eq_charVec`, `not_isNonDuplicateSubset_addVertices_map_inl`),
    so `Sᵢ` itself is always duplicate in `G`.
  - Avoiding `H`-neighborhoods does not make `G` singular or a core graph
    (`firstcore_part_b_non_core_counterexample` on `pathGraph 4`).
  - Every nut graph `G` decomposes at any vertex `v` as `addVertices (G - v) ![N_G(v)]` satisfying
    all unguarded hypotheses of Theorem 10(b) (`nutGraph_as_addVertices_non_neighbor`), so Theorem
    10(b) as stated would already imply ACK for every nut graph.
- **Repair B (`CoreAdjunction.lean`)**: `addVertices H S` satisfies ACK under any of: a nonempty
  non-duplicate subset `T` orthogonal to `(-B cⱼ, eⱼ)` (`firstcore_part_b_of_nondup_orth`,
  `firstcore_part_b_of_nondup_orth_inl`); an invertible Gram matrix `adjInvGram H S`
  (`firstcore_part_b_of_isUnit_gram`); or a disjoint nonempty union `Sᵢ ∪ Sⱼ` avoiding neighborhoods
  in `H` and each `Sᵣ` (`firstcore_part_b_repaired_disjoint`,
  `firstcore_part_b_repaired_disjoint_two`).

---

### 9. Example 6.1: Base Graph Order and Determinant

- **Compiled location (`arXiv:2601.02746v1`)**: Section 6, Example 6.1 (`fig:multi-example`).
- **Discrepancy**: The paper writes `"on six vertices {1,...,8}"` and `"det A_H = -1"` for the
  `8`-vertex base graph `H`. In fact `H` has `8` vertices and `(ex61BaseGraph.adjMatrix ℝ).det = 4`
  (`ex61BaseGraph_det_eq_four`).
- **Preserved conclusions (`CoreAdjunction.lean`)**: Since `4 ≠ 0`, `A_H` is invertible, the
  inverse `ex61Inv` (`(1/2) * ex61InvTwoInt`) matches the paper's explicit formula, `Cᵀ B C = 0`,
  `B C` is full, `ex61Graph` is a core non-nut graph of nullity `2`, and `ex61Graph` satisfies ACK
  via `{1, 2, 6, 8}` (`ex61Graph_isCoreGraph_and_adjNullity`, `ex61Graph_hasAckRowSpaceVec`).

---

### 10. Example 6.2: Unscaled Kernel Lift After Vertex Duplication

- **Compiled location (`arXiv:2601.02746v1`)**: Section 6, Example 6.2 (`fig:nuttocore_example`,
  `arxivsub.tex` lines 1658 and 1702–1703).
- **Discrepancy**: For the blowup `ex62Graph` of the `7`-vertex nut graph `nutFig2` duplicating
  vertex `1` once and vertex `5` twice, the text forms `y = (1, 1, 1, -1, -1, -1, -1, -1, 1, -1)ᵀ`
  (`ex62PaperVec`) by repeating `x₁` and `x₅` without scaling by multiplicity, and states `A_F y = 0`.
  In reality `(ex62Graph.adjMatrix ℝ *ᵥ ex62PaperVec) ⟨some 1, 0⟩ = -1 ≠ 0`, so `ex62PaperVec` is
  not in `ker A_F` (`ex62Graph_adjMatrix_mulVec_paperVec_eval`,
  `ex62Graph_adjMatrix_mulVec_paperVec_ne_zero`).
- **Repair (`VertexDuplication.lean`)**: Dividing each coordinate block by its multiplicity `mult v`
  (as in Theorem 11's `liftDupKer`) gives the true kernel vector
  `ex62KerLift = (1/2, 1/2, 1, -1, -1, -1/3, -1/3, -1/3, 1, -1)ᵀ`, which together with
  `ex62Diff11`, `ex62Diff51`, `ex62Diff52` spans the `4`-dimensional kernel of `A_F`
  (`ex62KerVecs_mulVec_and_linearIndependent`), and `ex62Graph` is a nullity-`4` core graph
  satisfying ACK (`ex62Graph_isCoreGraph`, `ex62Graph_adjNullity`, `ex62Graph_hasAckRowSpaceVec`).
