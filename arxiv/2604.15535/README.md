# `arxiv-2604.15535` — A Proof of the Conjecture on Complemented Zero-Divisor Graphs of Semigroups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system, standard Lean axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`) of:

> **Anagha Khiste, Ganesh Tarte, and Vinayak Joshi**, *A Proof of the Conjecture on complemented zero-divisor graphs of semigroups*, `arXiv:2604.15535` (staged source `Proof_of_-_Conjucture_3_17_April-2026.tex`, dated `2026-04-16`, compiled lines 1–963 up to `\end{document}`).

All paper-specific declarations reside in `namespace Papers.arxiv_2604_15535` without finiteness assumptions on the ambient commutative semigroup with zero `S` (`[SemigroupWithZero S] [IsMulCommutative S]`).

## Formalization Notes

Source file: `Proof_of_-_Conjucture_3_17_April-2026.tex` (`arXiv:2604.15535`, dated `2026-04-16`, compiled lines 1–963 up to `\end{document}`; Anagha Khiste, Ganesh Tarte, and Vinayak Joshi, *A Proof of the Conjecture on complemented zero-divisor graphs of semigroups*).

None.

## Source & Attribution

- **Title**: *A Proof of the Conjecture on complemented zero-divisor graphs of semigroups*
- **Author(s)**: Anagha Khiste, Ganesh Tarte, Vinayak Joshi
- **Copyright**: Copyright © 2026 Anagha Khiste, Ganesh Tarte, Vinayak Joshi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15535 (`arXiv:2604.15535v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Covers every compiled definition, theorem, and structural proof step in Sections 1–2 of `Proof_of_-_Conjucture_3_17_April-2026.tex` (lines 1–963), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
  - Graph-theoretic foundations: closed neighborhoods, orthogonality $u \perp v$, complemented graphs, uniquely complemented graphs, the unique-complement involution $u \mapsto u^\perp$, and graph cycle cores.
  - Zero-divisor graphs of commutative semigroups with zero $G(S)$ (`Semigroup.zeroDivisorGraph S`), power-set intersection semigroups $\mathcal{P}(X) = \mathrm{InfSemigroup}(\mathcal{P}(X))$, DeMeyer–DeMeyer distance, connectedness, diameter $\le 3$, closed-neighborhood covering, and cycle-core decomposition (Theorem `\ref{2.1}`).
  - Resolution of Bender et al.'s Conjecture 3 (`\ref{c3}`) and Theorem `\ref{2.2}`: every commutative semigroup with zero $S$ whose zero-divisor graph $G(S)$ has unique complements and clique number $\omega(G(S)) = n \ge 3$ has $G(S) \simeq G(\mathcal{P}(n)) \simeq G(\mathcal{P}(X))$ for any finite set $X$ of cardinality $n$; furthermore, if $S = V(G(S)) \cup \{0, 1\}$, then $S \simeq \mathcal{P}(X)$ as semigroups.
  - Joint intended-domain witnesses for all $n \ge 3$ (unital $\mathcal{P}(\mathrm{Fin}\,n)$ and strictly non-unital `Semigroup.NonUnitalPowerset (Fin 3)`), plus a sharpness theorem proving that $S = V(G(S)) \cup \{0, 1\}$ is necessary for semigroup isomorphism.
- Section 1 also cites two earlier conjectures of Bender et al. (`\label{c1}` and `\label{c2}`) as already settled negatively in `[KTJ]`; those background conjectures are not asserted. Lines 964–1192 appear after `\end{document}` in the source file and are uncompiled scratch text excluded from formalization.

## Module Architecture

| Module | Lines | Mathematical Contents |
|:--- | ---: |:--- |
| `Papers/arxiv_2604_15535.lean` | 89 | Re-export umbrella and scope overview |
| `Papers/arxiv_2604_15535/Basic.lean` | 773 | Maximal $n$-clique extraction, induced $K_n$ and $I_n$, clique degrees $\ge n$, non-orthogonality inside $K_n$, complement disjointness and independence, degree-one neighborhoods $N(b_i) = \{a_i\}$, absorption $a_i b_j = a_i$, idempotence $b_i^2 = b_i$ and $a_i^2 = a_i$, $\prod b_i = 0$, and $a_i = \prod_{r \ne i} b_r$ |
| `Papers/arxiv_2604_15535/Neighborhoods.lean` | 1447 | Subset-product injectivity, strata $A_k$ (`Papers.arxiv_2604_15535.strataSet`), nonemptiness and disjointness, idempotence on $A_k$, complementary strata $x^\perp \in A_{n-p}$, layer neighborhoods $N_j(x)$ of size $\binom{k}{j}$, degree lower bounds $2^k - 1$, and exact neighborhood decompositions for $a_i$ and intermediate strata $2 \le k \le n - 2$ |
| `Papers/arxiv_2604_15535/Isomorphism.lean` | 1216 | Combined DeMeyer–DeMeyer properties, walk-connectivity closure of $\bigcup_{k=1}^{n-1} A_k = V(G(S))$, unique subset representation `Papers.arxiv_2604_15535.vertexFinset`, automatic finiteness and cardinality $2^n - 2$, graph isomorphisms $G(S) \simeq G(\mathcal{P}(X))$, semigroup isomorphisms $S \simeq \mathcal{P}(X)$, and non-vacuity / sharpness witnesses |

## Reusable Library Foundations

- `PaperLib.Combinatorics.Domination.Basic`: `SimpleGraph.closedNeighborSet`, `SimpleGraph.mem_closedNeighborSet`, and `SimpleGraph.neighborSet_subset_closedNeighborSet`.
- `PaperLib.Combinatorics.SimpleGraph.Complemented`: `SimpleGraph.IsOrthogonal`, `SimpleGraph.IsComplemented`, `SimpleGraph.IsUniquelyComplemented`, `SimpleGraph.HasUniqueComplement`, `HasUniqueComplement.complement`, `SimpleGraph.coreSet`, `SimpleGraph.core`, infinite-graph `IsClique.card_le_cliqueNum_of_ne_zero`, and small-graph separation witnesses ($K_2$, coronated $K_3$, $C_4$, $K_3$, $P_4$).
- `PaperLib.GroupTheory.Semigroup.ZeroDivisor`: `Semigroup.zeroDivisors`, `Semigroup.nonZeroZeroDivisors`, `Semigroup.zeroDivisorGraph`, `MulEquiv.semigroupZeroDivisorGraphIso`, `Semigroup.finsetProd`, zero/one/monoid instances on `Semigroup.InfSemigroup`, $\mathcal{P}(X)$ orthogonality and clique number, DeMeyer–DeMeyer distance, connectedness, diameter $\le 3$, closed-neighborhood covering, and `Semigroup.NonUnitalPowerset`.
- `PaperLib.GroupTheory.Semigroup.ZeroDivisorCore`: DeMeyer–DeMeyer cycle-edge and core-edge reduction to $3$- and $4$-cycles (`Semigroup.exists_triangle_or_fourCycle_of_core_adj`, `Semigroup.core_adj_iff_exists_triangle_or_fourCycle`) and degree-one pendant leaves outside the core without finiteness assumptions.

## Source Correspondence Table

All compiled items in `Proof_of_-_Conjucture_3_17_April-2026.tex` (lines 1–963):

| Source Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, graph & zero-divisor definitions (lines 73–81) | `Semigroup.zeroDivisors`, `Semigroup.nonZeroZeroDivisors`, `Semigroup.zeroDivisorGraph`, `SimpleGraph.closedNeighborSet`, `SimpleGraph.IsOrthogonal`, `SimpleGraph.IsComplemented`, `SimpleGraph.IsUniquelyComplemented`, `SimpleGraph.HasUniqueComplement`, `SimpleGraph.coreSet`, `SimpleGraph.core`, `Semigroup.InfSemigroup` | `Domination.Basic`, `ZeroDivisor`, `Complemented` |
| Section 1, Conjecture `\ref{c3}` (lines 88–90) | `Papers.arxiv_2604_15535.zeroDivisorGraph_iso_infSemigroup_cliqueNum` | `Isomorphism` |
| Section 2, Theorem `\ref{2.1}` (lines 97–103) | `Papers.arxiv_2604_15535.demeyer_zeroDivisorGraph_properties`, `Papers.arxiv_2604_15535.demeyer_zeroDivisorGraph_properties_connected`, `Papers.arxiv_2604_15535.neighborSet_union_subset_closedNeighborSet_of_not_adj`, `Semigroup.zeroDivisorGraph_connected`, `Semigroup.zeroDivisorGraph_diam_le_three`, `Semigroup.coreSet_eq_biUnion_triangle_or_fourCycle`, `Semigroup.exists_triangle_or_fourCycle_of_core_adj`, `Semigroup.core_adj_iff_exists_triangle_or_fourCycle`, `Semigroup.degree_eq_one_of_notMem_coreSet`, `Semigroup.exists_neighborSet_union_subset_closedNeighborSet` | `Isomorphism`, `ZeroDivisor`, `ZeroDivisorCore` |
| Section 2, Theorem `\ref{2.2}` — Observations `(1)`–`(4)` & Eqs. `(A)`–`(B)` (lines 285–400) | `Papers.arxiv_2604_15535.exists_nClique_zeroDivisorGraph`, `Papers.arxiv_2604_15535.nClique_not_isOrthogonal`, `Papers.arxiv_2604_15535.nClique_induce_iso_top`, `Papers.arxiv_2604_15535.nClique_complement_ne_and_not_adj`, `Papers.arxiv_2604_15535.nClique_complement_injective`, `Papers.arxiv_2604_15535.nClique_complement_independent`, `Papers.arxiv_2604_15535.nClique_complement_induce_iso_bot`, `Papers.arxiv_2604_15535.enatCard_neighborSet_clique_ge`, `Papers.arxiv_2604_15535.neighborSet_complement_of_nClique` | `Basic` |
| Section 2, Theorem `\ref{2.2}` — Observations `(5)`–`(6)` & Eqs. `(C)`–`(F)` (lines 403–496) | `Papers.arxiv_2604_15535.nClique_mul_complement_eq_self`, `Papers.arxiv_2604_15535.complement_mul_self_of_nClique`, `Papers.arxiv_2604_15535.finsetProd_univ_complement_eq_zero`, `Papers.arxiv_2604_15535.finsetProd_erase_complement_eq_clique`, `Papers.arxiv_2604_15535.nClique_mul_self_eq_self` | `Basic` |
| Section 2, Theorem `\ref{2.2}` — Observations `(7)`–`(9)` & Eqs. `(G)`–`(H)` (lines 498–592) | `Papers.arxiv_2604_15535.finsetProd_complement_injective`, `Papers.arxiv_2604_15535.strataSet`, `Papers.arxiv_2604_15535.strataSet_nonempty`, `Papers.arxiv_2604_15535.strataSet_disjoint`, `Papers.arxiv_2604_15535.mul_self_of_mem_strataSet`, `Papers.arxiv_2604_15535.strataSet_one_eq_range`, `Papers.arxiv_2604_15535.strataSet_pred_eq_range`, `Papers.arxiv_2604_15535.exists_isOrthogonal_mem_strataSet`, `Papers.arxiv_2604_15535.complement_mem_strataSet_of_mem_strataSet` | `Neighborhoods` |
| Section 2, Theorem `\ref{2.2}` — Observations `(10)`–`(12)` (lines 595–892) | `Papers.arxiv_2604_15535.layerNeighborSet`, `Papers.arxiv_2604_15535.natCard_layerNeighborSet`, `Papers.arxiv_2604_15535.natCard_biUnion_layerNeighborSet`, `Papers.arxiv_2604_15535.enatCard_neighborSet_ge_of_mem_strataSet`, `Papers.arxiv_2604_15535.neighborSet_clique_eq_biUnion_layerNeighborSet`, `Papers.arxiv_2604_15535.degree_clique_eq`, `Papers.arxiv_2604_15535.neighborSet_strata_eq_biUnion_layerNeighborSet`, `Papers.arxiv_2604_15535.degree_strata_eq`, `Papers.arxiv_2604_15535.neighborSet_mem_strataSet_eq_biUnion_layerNeighborSet`, `Papers.arxiv_2604_15535.natCard_neighborSet_mem_strataSet_eq` | `Neighborhoods` |
| Section 2, Theorem `\ref{2.2}` — Observation `(13)` & global partition (lines 893–899) | `Papers.arxiv_2604_15535.neighborSet_subset_biUnion_strataSet`, `Papers.arxiv_2604_15535.biUnion_strataSet_eq_univ`, `Papers.arxiv_2604_15535.exists_mem_strataSet_of_nonZeroZeroDivisors`, `Papers.arxiv_2604_15535.existsUnique_finset_of_nonZeroZeroDivisors`, `Papers.arxiv_2604_15535.mul_self_of_nonZeroZeroDivisors`, `Papers.arxiv_2604_15535.degree_mem_strataSet_eq`, `Papers.arxiv_2604_15535.natCard_strataSet_eq`, `Papers.arxiv_2604_15535.vertexFinset`, `Papers.arxiv_2604_15535.finite_nonZeroZeroDivisors`, `Papers.arxiv_2604_15535.natCard_nonZeroZeroDivisors_eq` | `Isomorphism` |
| Section 2, Theorem `\ref{2.2}` — Graph & semigroup isomorphisms (lines 105–107, 900–930) | `Papers.arxiv_2604_15535.powersetGraphIso`, `Papers.arxiv_2604_15535.zeroDivisorGraph_iso_infSemigroup_fin`, `Papers.arxiv_2604_15535.zeroDivisorGraph_iso_infSemigroup_of_card`, `Papers.arxiv_2604_15535.powersetMulEquiv`, `Papers.arxiv_2604_15535.mulEquiv_infSemigroup_fin_of_union`, `Papers.arxiv_2604_15535.mulEquiv_infSemigroup_of_card_of_union`, `Papers.arxiv_2604_15535.mulEquiv_infSemigroup_of_commMonoidWithZero` | `Isomorphism` |
| Joint intended-domain non-vacuity & sharpness witnesses | `Papers.arxiv_2604_15535.infSemigroup_fin_witness`, `Papers.arxiv_2604_15535.nonUnitalPowerset_fin_three_witness`, `Papers.arxiv_2604_15535.nonUnitalPowerset_not_mulEquiv_infSemigroup` | `Isomorphism` |
