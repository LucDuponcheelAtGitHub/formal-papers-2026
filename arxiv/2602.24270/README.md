# Tree decompositions whose trees are subgraphs: An application of Simon's factorization (`arXiv:2602.24270v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two intermediate proof discrepancies encountered when formalizing Lemma 8 (lines 547–965 of `main.tex`, `arXiv:2602.24270v1`) on canonical `SimpleGraph`, `SubInterfaceGraph`, and `InterfaceGraph` carriers. Both items affect only intermediate steps in the proof of Lemma 8; the statement of Lemma 8 itself (`complexity_induce_compl_le_of_represents`) and Theorem 1 (`exists_bound_forall_connected_pathwidth_lt`) hold as stated and are proved in full under standard Lean axioms.

---

### 1. Binary Factorization Case: Induced Edges Inside $X_2 = R_1 \cap L_2$

- **Source location**: `main.tex` (`arXiv:2602.24270v1`), Section 3.3, proof of Lemma 8, lines 640–676 (equations (1) and (2)).
- **Note**: Let $\mathbb{G}_1 = (G_1, \phi_1, L_1, R_1)$ and $\mathbb{G}_2 = (G_2, \phi_2, L_2, R_2)$ be compatible $k$-interface graphs, let $\mathbb{G} = \mathbb{G}_1 \oplus \mathbb{G}_2$, let $X \subseteq L_1$, and set $X_1 := X$ and $X_2 := R_1 \cap L_2$. The sets $\{V(G_1) - X_1, V(G_2) - X_2\}$ form a near partition of $V(G - X)$, and $N_{G - X}(V(G_2) - X_2) \subseteq X_2$ holds. However, the proof applies Lemma 5 to $G - X$ with this near partition and bounds $\operatorname{cmp}((G - X)[V(G_1) - X_1])$ by $\operatorname{cmp}(G_1 - X_1)$. Because the gluing definition explicitly allows $E(G_2)$ to contain edges between vertices of $X_2 = R_1 \cap L_2 = V(G_1) \cap V(G_2)$ that are absent from $E(G_1)$, the induced subgraph $(G - X)[V(G_1) - X_1]$ equals $(G_1 \cup G_2)[V(G_1) - X]$, which can strictly contain $G_1 - X$ via edges of $E(G_2)$ inside $X_2 \setminus X$. Consequently, the inequality

  $$
    \operatorname{cmp}(G - X) \leq \max\bigl(\operatorname{cmp}(G_1 - X_1), \operatorname{cmp}(G_2 - X_2)\bigr) + \lvert N_{G - X}(V(G_2) - X_2) \rvert
  $$

  written directly in terms of $\operatorname{cmp}(G_1 - X_1)$ and $\operatorname{cmp}(G_2 - X_2)$ need not hold.
- **Lean counterexample (`Papers/arxiv_2602_24270/Counterexamples.lean`)**:
  - `binaryLeftGraph`, `binaryRightGraph : SubInterfaceGraph 3 (Fin 3)` (both basic `3`-interface graphs; `G₁` is edgeless on `{0, 1, 2}` with `L₁ = {0}`, `R₁ = {1, 2}`, and `G₂` has vertex set `{1, 2}` with edge `1 -- 2`, `L₂ = {1, 2}`, `R₂ = ∅`, compatible via `areCompatible_binaryCounterexample`, representing `of A₁ * of A₂` of height `2`).
  - `not_complexity_glue_le_binaryCounterexample` and `exists_binary_gluing_complexity_counterexample` prove that for `X = ∅ ⊆ L₁`, `X₁ = ∅`, and `X₂ = R₁ ∩ L₂ = {1, 2}`: `cmp(G₁ - X₁) = 0`, `cmp(G₂ - X₂) = 0` (`V(G₂) - X₂ = ∅`), and `|N_{G - X}(V(G₂) - X₂)| = 0`, whereas `cmp((G₁ ⊕ G₂) - X) = 1 > 0`.
- **Amended argument (`Papers/arxiv_2602_24270/TechnicalLemma.lean`)**:
  - `binary_glue_complexity_le` starts directly from optimal suitable forest decompositions `(F_A, W_A)` of `G₁[V(G₁) - X]` (width `≤ cmp(G₁ - X)`) and `(F_B, W_B)` of `G₂[V(G₂) - X₂]` (width `≤ cmp(G₂ - X₂)`), takes a maximal acyclic extension `F` of `F_A ⊔ F_B` inside all of `(G₁ ⊕ G₂) - X` (which preserves reachability for edges of `G₂` on `X₂ \ X` as well as cross-edges), and adds `C_x = {z ∈ (X₂ \ X) : F.Reachable x z}` to every bag `W_x` (`|X₂ \ X| ≤ k`). This proves

    $$
      \operatorname{cmp}((G_1 \oplus G_2) - X) \leq \max\bigl(\operatorname{cmp}(G_1 - X), \operatorname{cmp}(G_2 - X_2)\bigr) + k,
    $$

    preserving the exact bound `3 k h - 1` of Lemma 8.

---

### 2. Unranked Idempotent Case: Induced Edges Inside $X_{i} \setminus L_1 \subseteq V_{i-1}$

- **Source location**: `main.tex` (`arXiv:2602.24270v1`), Section 3.3, proof of Lemma 8, lines 821–958 (Claims 12 and 13).
- **Note**: For an unranked factorization of length $n \ge 2$ with common idempotent abstraction $A \in \mathcal{A}_k$, let $(F_i, (W_{i,x})_{x \in V_i})$ be a suitable forest decomposition of $G_i - X_i = G_i[V_i]$ for each $i \in [n]$, where $V_i = V(G_i) \setminus X_i$ and $X_i = R_{i-1} \cap L_i$ ($i \ge 2$). In the construction of $F$ (lines 821–826), $M_i$ only adds $V_i$–$V_{i+1}$ edges between $F_i$ and $F_{i+1}$, and in the bag proof (lines 945–958) Case (1) argues that if an edge $uv \in E(G_i)$ ($i \ge 2$) has $u, v \in X_i$ (with $u, v \notin L_1$), then $u, v \in V_{i-1}$ by Claim 11(i), and concludes that there exists $x \in V_{i-1}$ with $u, v \in W_{i-1, x} \subseteq W_x$ because $(F_{i-1}, (W_{i-1, x}))$ is a forest decomposition of $G_{i-1} - X_{i-1}$. However, compatibility of $\mathbb{G}_{i-1}$ and $\mathbb{G}_i$ does not require $G_{i-1}[X_i] = G_i[X_i]$; thus an edge $uv \in E(G_i)$ with $u, v \in X_i \setminus L_1 \subseteq V_{i-1}$ need not be an edge of $G_{i-1}$. In that situation, $uv$ may fail to be covered by any bag $W_{i-1,x}$, and when $u, v \in R_{i-1}$ lie in distinct components of $F_{i-1} \cup F_i + M_{i-1}$, no new vertices are added to make $u, v$ share a bag $W_x$.
- **Lean counterexample (`Papers/arxiv_2602_24270/Counterexamples.lean`)**:
  - `unrankedSeq : Fin 2 → SubInterfaceGraph 2 (Fin 6)` (`unrankedFirstGraph` on `{0, 1, 2, 3}` with edge `0 -- 1`, `L₀ = {0, 1}`, `R₀ = {2, 3}`, and `unrankedSecondGraph` on `{2, 3, 4, 5}` with edge `2 -- 3`, `L₁ = {2, 3}`, `R₁ = {4, 5}`, parity-labeled in `Fin 2`), where both terms are basic and share the idempotent abstraction `unrankedAbstraction : Abstraction 2` (`isIdempotentElem_unrankedAbstraction`).
  - `isSuitableForestDecompositionOfWidthLe_unranked_factors` shows that `G₀ - L₀` and `G₁ - X₁` are both edgeless (`⊥`), with minimum-width (`0`) suitable forest decompositions `(⊥, x ↦ {x})`.
  - `unrankedCrossEdgeSet_eq_empty` shows there are no `V₀`–`V₁` edges (`M₀ = ∅` uniquely), and `adj_two_three_and_no_bag_covers_unranked`, `not_isForestDecomposition_unrankedClaimBag`, and `exists_unranked_gluing_decomposition_counterexample` prove that `2` and `3` are adjacent in `(G₀ ⊕ G₁) - L₀` yet no bag `unrankedClaimBag x = {x}` covers the edge `2 -- 3`.
- **Amended argument (`Papers/arxiv_2602_24270/TechnicalLemma.lean`)**:
  - `unrankedPairForest` defines $F_{j, j+1}$ as a maximal acyclic extension of $F_j \sqcup F_{j+1}$ inside all of $(F_j \sqcup F_{j+1}) \sqcup G_{j+1}[V_j \cup V_{j+1}]$ rather than adding only $V_j$–$V_{j+1}$ edges. This additionally spans any edges of $G_{j+1}$ inside $X_{j+1} \setminus L_0 \subseteq V_j \cap R_j$, keeping `unrankedForest` acyclic (`unrankedForest_isAcyclic`) while ensuring every edge of $G_{j+1}[V_j \cup V_{j+1}]$ connects two vertices in the same component of $F_{j, j+1}$, so `unrankedBag` covers all edges and yields `unranked_isSuitableForestDecompositionOfWidthLe` of width `≤ B + 2 k`, completing `complexity_induce_compl_le_of_represents` (Lemma 8).

## Source & Attribution

- **Title**: *Tree decompositions whose trees are subgraphs: An application of Simon's factorization*
- **Author(s)**: Romain Bourneuf, Gwenaël Joret, Piotr Micek, Martin Milanič, Michał Pilipczuk
- **Copyright**: Copyright © 2026 Romain Bourneuf, Gwenaël Joret, Piotr Micek, Martin Milanič, Michał Pilipczuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.24270 (`arXiv:2602.24270v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes every numbered definition, lemma, claim, appendix associativity/homomorphism proof, Simon's Factorization Forest Theorem, and the main theorem of `arXiv:2602.24270v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). There are zero `sorry`s and zero extra axioms or megatheorems.

Two intermediate boundary-gluing steps in the proof of Lemma 8 (regarding edges of $G_i$ inside $X_i = R_{i-1} \cap L_i$ absent from $G_{i-1}$) required a refined maximal-forest gluing construction; the statement of Lemma 8 itself, Theorem 1, and all surrounding lemmas hold unconditionally as stated. See `## Formalization Notes` for the exact analysis, Lean counterexamples, and repaired proofs.

## Canonical Upstream Carriers Reused

- `SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.IsAcyclic`, `SimpleGraph.IsTree` (`Mathlib.Combinatorics.SimpleGraph.*`)
- `SimpleGraph.IsTreeDecomposition`, `SimpleGraph.IsTreeDecompositionOfWidthLe`, `SimpleGraph.HasTreewidthLe` (`PaperLib.Combinatorics.GraphMinor.Treewidth`)
- `SimpleGraph.IsPathDecomposition`, `SimpleGraph.IsPathDecompositionOfWidthLe`, `SimpleGraph.HasPathwidthLe`, `SimpleGraph.pathwidth` (`PaperLib.Combinatorics.StructuralDecomposition.Pathwidth`)
- `SimpleGraph.IsClosedIntervalRepr`, `SimpleGraph.IsIntervalGraph`, `SimpleGraph.IsIntervalGraph.chromaticNumber_eq_cliqueNum` (`PaperLib.Combinatorics.IntervalGraph.Basic`)
- `Semigroup.GreenR`, `Semigroup.GreenL`, `Semigroup.GreenJ`, `Semigroup.GreenD`, `Semigroup.isStable_of_finite`, `Semigroup.greenRClassEquiv` (`PaperLib.GroupTheory.Semigroup.{FiniteStructure,Stability,GreenRelations}`)
- `FreeSemigroup.eval`, `FreeSemigroup.IsBinaryFactorization`, `FreeSemigroup.IsUnrankedFactorization`, `FreeSemigroup.factorizationHeight`, `FreeSemigroup.factorizationHeight_le_three_mul_card` (`PaperLib.GroupTheory.Semigroup.SimonFactorization`)

## Section-to-Module Mapping

| Paper Section / Result | Lean Module & Key Declarations |
|:--- |:--- |
| §1 Main Result (Theorem 1) | [`MainTheorem.lean`](Papers/arxiv_2602_24270/MainTheorem.lean): `mainWidthBound`, `exists_spanning_isTreeDecompositionOfWidthLe_of_hasPathwidthLe`, `exists_bound_forall_connected_pathwidth_lt`, `exists_intended_domain_witness_pathGraph_four` |
| §2.1 $k$-Interface Graphs, Gluing, $(\mathcal{I}_k, \oplus)$, Lemma 2 | [`InterfaceGraph.lean`](Papers/arxiv_2602_24270/InterfaceGraph.lean): `Separates`, `InterfaceGraph`, `InterfaceIso`, `SubInterfaceGraph`, `AreCompatible`, `SubInterfaceGraph.glue`, `IsCompatibleSeq`, `foldGlue`, `foldGlue_separates`, `InterfaceClass`, `instSemigroupInterfaceClass`, `exists_compatibleSeq_representing`, `foldGlue_represents` |
| §2.1 & Appendices A–B Torsos, $\mathcal{A}_k$, Associativity of $\boxplus$ (Appendix A), Abstraction Homomorphism (Appendix B) | [`Abstraction.lean`](Papers/arxiv_2602_24270/Abstraction.lean): `torsoGraph`, `ambientTorsoGraph`, `InterfaceGraph.torsoBasic`, `InterfaceClass.abstraction`, `Abstraction`, `instFintypeAbstraction`, `card_abstraction_le`, `Abstraction.boxplus`, `Abstraction.boxplus_assoc`, `instSemigroupAbstraction`, `abstractionHom`, `evalInterfaceWord`, `abstractionHom_evalInterfaceWord` |
| §2.2 Simon's Factorization Theorem (Theorem 3) | [`PaperLib/GroupTheory/Semigroup/SimonFactorization.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Semigroup/SimonFactorization.lean): `FreeSemigroup.factorizationHeight`, `FreeSemigroup.factorizationHeight_le_three_mul_card`, `FreeSemigroup.factorizationHeight_le_three_mul_natCard` |
| §3.1, §3.3 Forest Decompositions, Lemmas 4–6, Nice Path Decompositions & Bag Coloring | [`ForestDecomposition.lean`](Papers/arxiv_2602_24270/ForestDecomposition.lean): `IsForestDecomposition`, `IsSuitableForestDecomposition`, `complexity`, `IsSuitableForestDecomposition.connected`, `IsSuitableForestDecompositionOfWidthLe.isTreeDecompositionOfWidthLe`, `complexity_le_max_add_ncard_externalNeighborSet`, `complexity_le_complexity_induce_compl_add`, `IsNicePathDecomposition`, `exists_isNicePathDecomposition_of_hasPathwidthLe`, `bagCliqueSupergraph`, `isIntervalGraph_bagCliqueSupergraph`, `exists_injOn_bag_coloring_of_isPathDecomposition` |
| §3.3 Lemmas 7–8 & Claims 9–13 | [`TechnicalLemma.lean`](Papers/arxiv_2602_24270/TechnicalLemma.lean): `abstractionHom_evalInterfaceWord_eq_eval`, `binary_glue_complexity_le`, `unranked_abstraction_eq`, `unranked_prefix_abstraction_eq`, `unranked_mem_leftSet_inter_rightSet`, `unranked_isNearPartition`, `unranked_adj_mem_consecutive`, `unrankedForest_isAcyclic`, `unranked_isSuitableForestDecompositionOfWidthLe`, `complexity_induce_compl_le_of_represents` |
| §3.3 Boundary-Gluing Counterexamples | [`Counterexamples.lean`](Papers/arxiv_2602_24270/Counterexamples.lean): `exists_binary_gluing_complexity_counterexample`, `exists_unranked_gluing_decomposition_counterexample` |
| Umbrella Import | [`../arxiv_2602_24270.lean`](Papers/arxiv_2602_24270/) |
