# Canonical $m$-Atomic Decomposition of Bipartite Graphs via a Grid Model (`arXiv:2608.20051`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Béla Jónás, *"A Canonical $m$-Atomic Decomposition of
Bipartite Graphs via a Grid Model"* (`arXiv:2608.20051`, compiled source
`GridModelFinal_rev.tex`, 1,962 lines), organized under
[`Papers/arxiv_2608_20051/`](Papers/arxiv_2608_20051/). All declarations reside strictly
within `namespace Papers.arxiv_2608_20051` and build directly on canonical bipartite-matching
and digraph-connectivity foundations in `Mathlib`, `TauCeti`, and `PaperLib` without
introducing any custom axioms or unproved external pillars.

## Source & Attribution

- **Title**: *A Canonical $m$-Atomic Decomposition of Bipartite Graphs via a Grid Model*
- **Author(s)**: Béla Jónás
- **Copyright**: Copyright © 2026 Béla Jónás (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.20051 (`arXiv:2608.20051v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, constructions, algorithms, lemmas, propositions, theorems,
  corollaries, and structural remarks across Sections 3–9 of `arXiv:2608.20051`, including the
  grid model (`Brick`, holes, PIS/MPIS/PCS/MPCS, characteristic $m$, deficit $\delta$), Hall and
  grid König–Gallai theory, $m$-expansion vs. $m$-excessiveness, Strong Marriage Condition,
  $m$-extendability, disconnected excessive component arithmetic, MPIS-driven `BTF_decomp`,
  excessive decomposition `(D, C₁, …, Cₖ, E)`, embedded digraphs and SCC invariance, the
  $C$-block poset and distributive lattice of MPISs/MISs, core intersection formulas,
  Dulmage–Mendelsohn equivalence, the 11-class structural classification with concrete realizations
  on `Fin 4`–`Fin 11`, and the canonical $m$-atomic decomposition (`AtomicDecomp`). Ten statement
  and proof boundary discrepancies in the source preprint are cataloged with compiling Lean
  counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes).
- **Canonical Foundations**: Reuses `PaperLib.Combinatorics.Hall.BipartiteMatching`,
  `PaperLib.Combinatorics.Digraph.Acyclic`, and
  `PaperLib.Combinatorics.Digraph.Connectivity`, together with `Mathlib` simple graphs,
  finsets, order ideals/lattices, and quiver strong connectivity.

## Module Map

| Module | Sections Covered | Key Declarations |
| :--- | :--- | :--- |
| [`GridModel.lean`](Papers/arxiv_2608_20051/GridModel.lean) | Sec 3, Sec 5.1–5.4 | `Brick`, `IsHole`, `IsMaxHole`, `IsProperIndepSet`, `pisEquivHole`, `mpisEquivMaxHole`, `characteristic`, `deficit`, `IsExcessive`, `IsLiminal`, `IsDeficient`, `characteristic_trichotomy` |
| [`HallAndKonig.lean`](Papers/arxiv_2608_20051/HallAndKonig.lean) | Sec 5.3–5.4 | `SatisfiesHall`, `satisfiesHall_iff_satisfiesHoleCondition`, `holeHallCounterexampleSubBrick_counterexample`, `tauP`, `IsMinCoveringBrick`, `tauP_eq_maxMatchingSize`, `IsMaxGridMatching.union_aux_parts`, `IsMinCoveringBrick.konig_matching_partition` |
| [`ExcessiveAtomic.lean`](Papers/arxiv_2608_20051/ExcessiveAtomic.lean) | Sec 3, Sec 5.4–5.5 | `IsMExpanding`, `IsMExcessive.isMExpanding_min`, `threeExcessiveNonExpandingBrick_properties`, `SatisfiesSMC`, `satisfiesSMC_iff_isExcessive`, `IsMAtomic`, `IsAtomic`, `IsMExtendable`, `IsExactMExtendable`, `IsMExcessive.isMExtendable`, `isAtomic_iff_connected_and_exists_isMExtendable`, `p4Brick_counterexample`, `IsExcessive.isAtomic_of_isBalanced` |
| [`ExcessiveComponents.lean`](Papers/arxiv_2608_20051/ExcessiveComponents.lean) | Sec 5.5 | `IsComponentBrickPartition`, `exists_isComponentBrickPartition`, `IsComponentBrickPartition.unbalanced_and_atomic_of_disconnected`, `IsComponentBrickPartition.characteristic_and_imb_of_disconnected`, `IsExcessive.connected_of_imb_eq_one` |
| [`BlockTriangularForm.lean`](Papers/arxiv_2608_20051/BlockTriangularForm.lean) | Sec 3, Sec 6.1 | `IsBrickSeqPartition`, `IsBTF`, `MaxHoleAlg`, `classicalMaxHoleAlg`, `btfDecompWith`, `btfDecomp`, `btfDecompSteps` |
| [`ExcessiveDecomposition.lean`](Papers/arxiv_2608_20051/ExcessiveDecomposition.lean) | Sec 6.2 | `ExcessiveDecomp`, `excessiveDecompWith`, `excessiveDecomp`, `ExcessiveDecomp.unique_dBlock_vstrip`, `ExcessiveDecomp.unique_eBlock_hstrip`, `ExcessiveDecomp.isBTF_perm_cBlocks_iff` |
| [`EmbeddedDigraphs.lean`](Papers/arxiv_2608_20051/EmbeddedDigraphs.lean) | Sec 5.6 | `embeddedDigraph`, `isAtomic_iff_isStronglyConnected_embeddedDigraph`, `isBTF_perm_iff_condensation`, `IsExcessive.isStronglyConnected_embeddedDigraph`, `k33MinusEdge_embeddedDigraph_noninjective` |
| [`CBlockPoset.lean`](Papers/arxiv_2608_20051/CBlockPoset.lean) | Sec 8 | `CBlockPoset`, `GreenEdge`, `btf_swap_adjacent_cBlocks_iff`, `btf_swap_cBlocks_iff`, `ExcessiveDecomp.hall_deficiency_occurrences`, `idealColSet`, `ExcessiveDecomp.eq_idealColSet_of_hall_deficiency` |
| [`PosetAndLattice.lean`](Papers/arxiv_2608_20051/PosetAndLattice.lean) | Sec 8 | `IsAdmissibleIdeal`, `idealHoleEquiv`, `idealMPISEquiv`, `IsMaxProperIndepSet.ideal_decomposition`, `MaxIndepSetPoset`, `idealIndepSetOrderIso`, `MaxProperIndepSetPoset`, `idealProperMPISOrderIso` |
| [`CoreIntersections.lean`](Papers/arxiv_2608_20051/CoreIntersections.lean) | Sec 8 | `ExcessiveDecomp.iInter_maxHole_eq`, `ExcessiveDecomp.iInter_minCoveringBrick_eq`, `ExcessiveDecomp.iInter_mpis_and_mpcs_eq`, `ExcessiveDecomp.brick_eRow_dCol_isHole`, `IsMaxHole.aux_partition_of_ideal`, `liminalPoset_counterexample`, `dRowECol_counterexample` |
| [`CanonicityAndMatching.lean`](Papers/arxiv_2608_20051/CanonicityAndMatching.lean) | Sec 6.2, Sec 8, Sec 9 | `ExcessiveDecomp.maxMatchingSize_eq_sum`, `ExcessiveDecomp.isMaxGridMatching_iff`, `ExcessiveDecomp.core_scc_eq_cBlocks`, `ExcessiveDecomp.core_scc_invariant`, `ExcessiveDecomp.canonical_unique`, `excessiveDecompWith_canonical_unique` |
| [`DMAndSymmetry.lean`](Papers/arxiv_2608_20051/DMAndSymmetry.lean) | Sec 3, Sec 8 | `dm_eq_excessiveDecomp`, `dm_to_excessiveDecomp`, `dBlock_eBlock_structural_symmetry`, `IsDMIrreducible`, `isDMIrreducible_iff_isAtomic` |
| [`ClassificationAndExamples.lean`](Papers/arxiv_2608_20051/ClassificationAndExamples.lean) | Sec 7 | `ImbalanceClass`, `CharClass`, `CCountClass`, `IsValidClass`, `card_validClass`, `card_invalidClass`, `main_classification_valid`, `excluded_classes_obstructions`, `class_realizable`, `isValidClass_iff_realizable` |
| [`AtomicDecomposition.lean`](Papers/arxiv_2608_20051/AtomicDecomposition.lean) | Sec 3, Sec 8, Sec 9 | `AtomicDecomp`, `atomicDecompWith`, `atomicDecomp`, `AtomicDecomp.isBTF`, `AtomicDecomp.blocks_atomic_and_arithmetic`, `AtomicDecomp.no_intra_region_edges`, `AtomicDecomp.inter_block_isForbiddenDot`, `AtomicDecomp.canonical_unique`, `isAtomic_iff_no_edgeFree_excessive_partition`, `c6Brick_propAtomicMinimal_counterexample`, `AtomicDecomp.partition_principles`, `p4Brick_no_single_equiv`, `AtomicDecomp.coincides_with_dm_regions_iff`, `k33MinusEdge_coincides_without_DE` |
| [`MainResults.lean`](Papers/arxiv_2608_20051/MainResults.lean) | Sec 4, Sec 8 | `fundamental_excessiveness_properties`, `thm_excess_fundamental_literal_boundary`, `NoIsolated.of_isAmbientGraph_connected`, `canonical_atomic_decomposition`, `canonical_atomic_decomposition_connected`, `de_structural_symmetry`, `mpis_distribLattice_of_isDeficient`, `maxIndepSet_distribLattice_of_not_isExcessive`, `structural_classification`, `cBlock_swap_in_place_counterexample` |

## Verification Commands

All modules compile under standard Lean axioms and pass linter, module-system, and static checks:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_20051'
lake exe axioms --root Papers
```

## Formalization Notes

### Summary of Statement Clarifications and Boundary Witnesses (`arXiv:2608.20051`)

All entries below refer to the compiled preprint `GridModelFinal_rev.tex`
(`arXiv:2608.20051`, *A Canonical $m$-Atomic Decomposition of Bipartite Graphs via a Grid Model*
by Béla Jónás). Each discrepancy is witnessed by an explicit compiling Lean counterexample inside
`namespace Papers.arxiv_2608_20051` satisfying all standing assumptions of the paper, together
with the sharp repaired Lean theorem.

1. **Section 4, Theorem 4.1(i) (`GridModelFinal_rev.tex:418`) — omitted `X` nonemptiness and `k > 0` hypotheses.**
   - *Source text*: States "$|N(X)| \ge |X| + k$ for all $X \subseteq A$, then $G$ is at least $m$-excessive with $m \ge k$."
   - *Discrepancy*: Unlike Definition 5.22 (`GridModelFinal_rev.tex:850`), "nonempty" on $X \subseteq A$ is omitted here; testing $X = \emptyset$ forces $|N(\emptyset)| = 0 \ge k$, hence $k = 0$. Moreover, even when $X$ is required to be nonempty, at $k = 0$ a $0$-expanding graph need not have positive excess $m > 0$ (e.g., balanced Hall graphs can be liminal with $m = 0$).
   - *Lean witness*: [`thm_excess_fundamental_literal_boundary`](Papers/arxiv_2608_20051/MainResults.lean) proves both `k = 0` from the unrestricted quantifier and that the $4$-vertex path `p4Graph` / `p4Brick` (`Fin 4`) satisfies `IsAmbientGraph`, `IsBalanced`, `Connected`, `NoIsolated`, and `IsMExpanding p4Graph p4Brick 0` while remaining liminal (`¬ IsExcessive p4Graph p4Brick`).
   - *Sharp formalization*: `IsMExpanding` requires `X.Nonempty`, giving `(k : ℤ) ≤ characteristic G T₀` for all `k : ℕ` (`IsMExpanding.le_characteristic`) and excessiveness when `0 < k` (`IsMExpanding.exists_isMExcessive`, `fundamental_excessiveness_properties`).

2. **Section 5.4, Corollary 5.17 (`GridModelFinal_rev.tex:763-765`) — missing `NoIsolated` condition for sub-bricks.**
   - *Source text*: States unconditionally for any brick $W$ that $W$ contains a matching of size $\mathrm{small}(W)$ iff $W$ contains no hole of $\mathrm{vcount}$ greater than $\mathrm{long}(W)$.
   - *Discrepancy*: While Section 3 assumes the ambient graph $G_0$ has no isolated vertices, proper sub-bricks $W$ of an isolated-free ambient brick need not inherit `NoIsolated`. If $W$ has an isolated vertex, the Hall condition can fail at $X = W.\mathrm{col}$ even when every proper hole has $\mathrm{vcount} \le W.\mathrm{long}$.
   - *Lean witness*: [`holeHallCounterexampleSubBrick_counterexample`](Papers/arxiv_2608_20051/HallAndKonig.lean) constructs an isolated-free, connected, ambient bipartite brick `holeHallSubBrickAmbientBrick` on `Fin 6` containing a $2 \times 2$ sub-brick `holeHallCounterexampleSubBrick` that satisfies `SatisfiesHoleCondition` yet fails `SatisfiesHall` (`maxMatchingSize = 1 < 2 = small`).
   - *Sharp formalization*: [`satisfiesHall_iff_satisfiesHoleCondition`](Papers/arxiv_2608_20051/HallAndKonig.lean) and [`exists_isGridMatching_card_small_iff_satisfiesHoleCondition`](Papers/arxiv_2608_20051/HallAndKonig.lean) assume `NoIsolated G T`, while [`satisfiesHall_iff_satisfiesHoleCondition_and_total`](Papers/arxiv_2608_20051/HallAndKonig.lean) characterizes `SatisfiesHall` unconditionally.

3. **Section 5.4, Corollary 5.23 (`GridModelFinal_rev.tex:853-855`) — reversed inequality direction.**
   - *Source text*: Writes "In particular, $m$-excessiveness does not imply $m$-expanding whenever $m < \mathrm{imb}(T_0)$."
   - *Discrepancy*: By Proposition 5.24 (`GridModelFinal_rev.tex:863-869`), an unbalanced $m$-excessive brick is $\min(m, \mathrm{imb}(T_0))$-expanding; hence when $m \le \mathrm{imb}(T_0)$ (in particular $m < \mathrm{imb}(T_0)$), $m$-excessiveness *always* implies $m$-expansion, and failure can occur only when $\mathrm{imb}(T_0) < m$.
   - *Lean witness*: [`threeExcessiveNonExpandingBrick_properties`](Papers/arxiv_2608_20051/ExcessiveAtomic.lean) constructs a connected, isolated-free, vertical ambient brick on `Fin 8` with $m = 3 > 2 = \mathrm{imb}$ that is $3$-excessive (`IsMExcessive ... 3`) yet not $3$-expanding (`¬ IsMExpanding ... 3`).
   - *Sharp formalization*: [`IsMExcessive.isMExpanding_min`](Papers/arxiv_2608_20051/ExcessiveAtomic.lean) and [`IsMExcessive.isMExpanding_of_le_imb`](Papers/arxiv_2608_20051/ExcessiveAtomic.lean).

4. **Section 5.5, Definition 5.36 and Proposition 5.39 (`GridModelFinal_rev.tex:1038-1040,1073-1085`) — boundary case $m = a$ under exact-size extendability.**
   - *Source text*: Defines $T_0$ ($b \times a$, $a \le b$) to be $m$-extendable if every matching of size $m$ extends to a matching of size $a$, and characterizes atomicity as connected plus $m$-extendable for some $m > 0$.
   - *Discrepancy*: Under a literal exact-size reading of $m$-extendability (`IsExactMExtendable`), any brick admitting a matching of size $a$ (such as a liminal connected brick) tautologically satisfies exact $a$-extendability at $m = a$ (and $m > a$ vacuously), whereas the proof applies $1$-extendability of single edges (reflecting the upward-closed convention noted in Remark 5.38).
   - *Lean witness*: [`p4Brick_counterexample`](Papers/arxiv_2608_20051/ExcessiveAtomic.lean) proves that `p4Brick` ($P_4$ on `Fin 4`, $a = b = 2$) is ambient, balanced, connected, isolated-free, and satisfies `IsExactMExtendable p4Graph p4Brick 2`, yet is liminal and not atomic.
   - *Sharp formalization*: Both [`isAtomic_iff_connected_and_exists_isMExtendable`](Papers/arxiv_2608_20051/ExcessiveAtomic.lean) (upward-closed `IsMExtendable`, all $m > 0$) and [`isAtomic_iff_connected_and_exists_isExactMExtendable`](Papers/arxiv_2608_20051/ExcessiveAtomic.lean) (exact-size `IsExactMExtendable` on Plummer's range $0 < m < \mathrm{small}(T_0)$ together with existence of a matching of size $\mathrm{small}(T_0)$).

5. **Section 5.6, Remark 5.47 and Corollary 5.50 (`GridModelFinal_rev.tex:1236-1238,1279-1281`) — non-injectivity of the matching-to-digraph map.**
   - *Source text*: Remark 5.47 writes that a different maximum matching represents a different directed graph, and Corollary 5.50 states a "one-to-one correspondence" between maximum matchings of size $n$ and strongly connected simple directed graphs embeddable in $T_0$.
   - *Discrepancy*: Two distinct perfect matchings $M_1 \ne M_2$ in an atomic $n \times n$ brick can induce identical vertex adjacencies in `embeddedDigraph` (on the same column vertex set, and hence even up to digraph isomorphism), so the map is generally many-to-one rather than injective.
   - *Lean witness*: [`k33MinusEdge_embeddedDigraph_noninjective`](Papers/arxiv_2608_20051/EmbeddedDigraphs.lean) constructs $K_{3,3} - e$ on `Fin 6` (`k33MinusEdgeBrick`, balanced, ambient, connected, isolated-free, $1$-excessive) together with distinct size-$3$ maximum matchings $M_1 \ne M_2$ yielding equal `embeddedDigraph`s.
   - *Sharp formalization*: [`IsExcessive.isStronglyConnected_embeddedDigraph`](Papers/arxiv_2608_20051/EmbeddedDigraphs.lean) and [`IsExcessive.exists_perfectGridMatching_isStronglyConnected`](Papers/arxiv_2608_20051/EmbeddedDigraphs.lean).

6. **Section 8, Lemma 8.4 Step 4, Definition 8.5, and Remark 8.13 (`GridModelFinal_rev.tex:1623-1634,1794-1797`) — green-edge orientation and in-place block swapping.**
   - *Source text*: Lines 1623 and 1629 describe forward green edges between $C$-blocks with $i < j$ as running "from $\mathrm{col}(C_i)$ to $\mathrm{row}(C_j)$", and lines 1796–1797 state that two blocks $C_i$ and $C_j$ can be swapped to yield another valid BTF iff there is no directed path of green edges from $C_i$ to $C_j$.
   - *Discrepancy*:
     1. In `IsBTF`, dots in $C_i.\mathrm{col} \times C_j.\mathrm{row}$ with $i < j$ are forbidden by definition; forward edges between $C_i$ and $C_j$ ($i < j$) lie in $C_i.\mathrm{row} \times C_j.\mathrm{col}$.
     2. Literally swapping two non-adjacent poset-incomparable blocks $C_i, C_j$ in place (or swapping based only on a single-direction path condition when $i < j$) can break `IsBTF` if an intermediate block lies between them in reachability order; rather, some valid BTF permutation places $C_q$ before $C_p$ iff $\neg (p \le q)$ in `CBlockPoset`.
   - *Lean witness*: [`cBlock_swap_in_place_counterexample`](Papers/arxiv_2608_20051/MainResults.lean) constructs a connected, balanced, isolated-free liminal brick `swapChainBrick` on `Fin 8` with four $1 \times 1$ $C$-blocks and green edges $C_0 \to C_1 \to C_3 \leftarrow C_2$: $C_0$ and $C_2$ are incomparable, yet `[C₂, C₁, C₀, C₃]` fails `IsBTF`, and `[C₁, C₀, C₂, C₃]` fails `IsBTF` (despite $\neg(C_1 \le C_0)$), whereas `[C₂, C₀, C₁, C₃]` is a valid BTF.
   - *Sharp formalization*: `GreenEdge` (`CBlockPoset.lean`), [`btf_swap_adjacent_cBlocks_iff`](Papers/arxiv_2608_20051/CBlockPoset.lean), and [`btf_swap_cBlocks_iff`](Papers/arxiv_2608_20051/CBlockPoset.lean).

7. **Section 4, Theorem 4.4 and Section 8, Propositions 8.7 and 8.8, Corollary 8.9, and Remark 8.10 (`GridModelFinal_rev.tex:459-461,1640-1710`) — omitted admissibility / $\delta > 0$ restriction.**
   - *Source text*: States an unrestricted bijection between ideals $J$ of the $C$-block poset and maximum holes / MPISs, concluding that MPISs form a distributive lattice (implicitly in the non-excessive regime $\delta \ge 0$).
   - *Discrepancy*: When $\delta = 0$ (the liminal case, where $D$ is absent), the trivial ideal $J = \emptyset$ ($\bot$)—and in balanced liminal bricks where both $D$ and $E$ are absent, also $J = \{1, \dots, k\}$ ($\top$)—maps to an improper hole/independent set (losing one side of the partition) rather than an MPIS, and the MPIS family itself need not be closed under joins or meets.
   - *Lean witness*: [`liminalPoset_counterexample`](Papers/arxiv_2608_20051/CoreIntersections.lean) constructs a balanced, connected, isolated-free liminal brick `liminalPosetBrick` on `Fin 6` whose $C$-block poset has $5$ ideals (`LowerSet`) whereas only $3$ maximum holes / MPISs exist, both $\bot$ and $\top$ are inadmissible, and the two MPISs `{0, 1, 5}` and `{0, 2, 4}` have no join among MPISs.
   - *Sharp formalization*: `IsAdmissibleIdeal`, [`idealHoleEquiv`](Papers/arxiv_2608_20051/PosetAndLattice.lean), [`idealMPISEquiv`](Papers/arxiv_2608_20051/PosetAndLattice.lean) (bijections for all non-excessive bricks), [`idealIndepSetOrderIso`](Papers/arxiv_2608_20051/PosetAndLattice.lean) (distributive lattice on `MaxIndepSetPoset` for all non-excessive bricks), and [`mpis_distribLattice_of_isDeficient`](Papers/arxiv_2608_20051/MainResults.lean) (distributive lattice on `MaxProperIndepSetPoset` when $\delta > 0$).

8. **Section 8, Theorem 8.11 and Remark 8.12(b) (`GridModelFinal_rev.tex:1787-1792`) — edges from `E.col` to `D.row`.**
   - *Source text*: Claims "Equivalently, *there is no edge in $G_0$ between any $E$-vertex and any $D$-vertex*."
   - *Discrepancy*: While $\mathrm{row}(E) \times \mathrm{col}(D)$ is indeed always dot-free (contained in every maximum hole), edges in $\mathrm{row}(D) \times \mathrm{col}(E)$ (between `E.col` and `D.row`) can exist in $G_0$.
   - *Lean witness*: [`dRowECol_counterexample`](Papers/arxiv_2608_20051/CoreIntersections.lean) constructs a connected, isolated-free deficient ambient brick `dRowEColBrick` on `Fin 6` in which `E.row × D.col` is a hole while `2 ∈ E.verts` (`E.col`) and `3 ∈ D.verts` (`D.row`) are adjacent in `dRowEColGraph`.
   - *Sharp formalization*: [`ExcessiveDecomp.brick_eRow_dCol_isHole`](Papers/arxiv_2608_20051/CoreIntersections.lean).

9. **Section 9, Proposition 9.4 (`GridModelFinal_rev.tex:1889-1897`) — arbitrary BTF partitions vs. forbidden-dot / decomposition minimality.**
   - *Source text*: Claims an atomic brick cannot be partitioned into $r \ge 2$ excessive sub-bricks arranged in BTF, arguing that any inter-block edge in a BTF of excessive bricks would be forbidden by Corollary 5.30.
   - *Discrepancy*: Corollary 5.30 requires the partition to arise along maximum holes of the brick itself (`IsForbiddenDot`); in an arbitrary BTF partition of an atomic brick, forward inter-block edges need not be forbidden dots, so connectivity need not be contradicted.
   - *Lean witness*: [`c6Brick_propAtomicMinimal_counterexample`](Papers/arxiv_2608_20051/AtomicDecomposition.lean) exhibits the $6$-cycle $C_6$ (`c6Graph`, `c6Brick` on `Fin 6`), which is ambient, balanced, connected, isolated-free, and $1$-atomic, yet `[c6W1, c6W2]` with `c6W1 = {3, 4} × {0}` ($2$-atomic) and `c6W2 = {5} × {1, 2}` ($2$-atomic) is a $2$-block BTF into $2$-atomic sub-bricks with non-forbidden forward dot `(3, 1)`.
   - *Sharp formalization*: [`isAtomic_iff_no_edgeFree_excessive_partition`](Papers/arxiv_2608_20051/AtomicDecomposition.lean), [`isAtomic_iff_no_forbiddenInterBlock_btf`](Papers/arxiv_2608_20051/AtomicDecomposition.lean), and [`isAtomic_iff_atomicDecompWith_eq_singleton`](Papers/arxiv_2608_20051/AtomicDecomposition.lean).

10. **Section 9, Remark 9.7 on relation to the DM decomposition (`GridModelFinal_rev.tex:1928-1931`) — empty-region coincidence condition.**
    - *Source text*: States that the atomic decomposition coincides with the DM decomposition if and only if $p = q = 1$ and $k = 1$.
    - *Discrepancy*: Each nonempty DM region already has at least one block, so coincidence holds whenever each region has at most one atomic block ($p \le 1$, $k \le 1$, and $q \le 1$), including graphs where $D$ or $E$ (or the core) is empty.
    - *Lean witness*: [`k33MinusEdge_coincides_without_DE`](Papers/arxiv_2608_20051/AtomicDecomposition.lean) shows that on $K_{3,3} - e$ (`k33MinusEdgeBrick`, `Fin 6`), the atomic and DM decompositions coincide with $p = 0, k = 1, q = 0$.
    - *Sharp formalization*: [`AtomicDecomp.coincides_with_dm_regions_iff`](Papers/arxiv_2608_20051/AtomicDecomposition.lean).
