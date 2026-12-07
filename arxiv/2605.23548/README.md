# Pfaffian Orientations on Punctured Polygonally Cellulated Surfaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The number of Pfaffian orientations on punctured polygonally cellulated surfaces* by Sajal Mukherjee, Pritam Chandra Pramanik, and Arundhati Rakshit (`arXiv:2605.23548`).

All declarations live in `namespace Papers.arxiv_2605_23548` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor statement discrepancies in the source preprint (`Observation 1(a)` and `Example 1`) are proved with explicit counterexamples and repaired cleanly so every main theorem holds in full; see `## Formalization Notes`.

## Formalization Notes

The notes below record two statement discrepancies found during the formalization of Sajal Mukherjee, Pritam Chandra Pramanik, and Arundhati Rakshit, *The number of Pfaffian orientations on punctured polygonally cellulated surfaces* (`arXiv:2605.23548v1`). Both discrepancies are local and repairable: all downstream arguments and main theorems in the paper remain valid and are proved in full under standard Lean axioms.

### 1. Observation 1(a): In-degree in $G_M$ on External Edges (`pfaff.tex:537`)

* **Compiled source statement** (`pfaff.tex:534-540`, `arXiv:2605.23548v1`):
  > Let $M$ be a perfect matching in $G$. Then,
  > (a) For each $v \in R$, $\mathrm{outdeg}_{G_M}(v) = \mathrm{indeg}_{G_M}(v) = 1$.
  > (b) For each $v \in \mathcal{F}$, $\mathrm{indeg}_{G_M}(v) = 1$.

* **Note**:
  While $\mathrm{outdeg}_{G_M}(v) = 1$ holds for every $v \in R$ (since $v$ is matched to a unique face $M(v) \in \mathcal{F}(K')$ whose arc is reversed to $(v, M(v))$), the claim $\mathrm{indeg}_{G_M}(v) = 1$ holds only when $v$ is an **internal** edge of $K'$. If $v \in R$ is an **external** edge (an edge lying on the boundary of the punctured face $f_0$), then $v$ belongs to only one unpunctured face in $\mathcal{F}(K')$, namely $M(v)$, so no unreversed arc $(f, v)$ remains in $G_M$ and therefore $\mathrm{indeg}_{G_M}(v) = 0$.

  Furthermore, *every* row basis $R$ of $[\partial(K')]$ must contain at least one external edge: each internal-edge row of $[\partial(K')]$ has entries $+1$ and $-1$ at its two incident faces and $0$ elsewhere, hence sums to $0$ over $\mathcal{F}(K')$, so internal-edge rows alone cannot span a space of dimension $|\mathcal{F}(K')| = p - 1$. Consequently, literal Observation 1(a) fails for every punctured closed orientable surface and every choice of row basis $R$ and perfect matching $M$.

* **Formal counterexamples (under standard Lean axioms)**:
  * `Papers.arxiv_2605_23548.obs_deg_a_counterexample_of_rowBasis` (`MainTheorems.lean`): proves that for *every* closed orientable cellulated surface `S` with distinct face edges, *every* row basis `R` of `[∂(K')]`, and *every* perfect matching `M`, there exists an external edge `v ∈ R` with `(modifiedDigraph S f₀ R M).inDegree (Sum.inl v) = 0` and `≠ 1`.
  * `Papers.arxiv_2605_23548.obs_deg_a_counterexample_k4` (`MainTheorems.lean`): instantiates a concrete witness on the tetrahedral $K_4$ sphere (`SimpleGraph.completeGraphFin4SurfaceEmbedding`), verifying all standing hypotheses (`IsClosed`, `HasDistinctFaceEdges`, `IsCoherentOrientation`, `IsOrientation`, linear independence and spanning over `ℚ`, basis cardinality, and nonsingularity of all basis submatrices) together with `∃ v ∈ R, inDegree (Sum.inl v) = 0 ∧ inDegree (Sum.inl v) ≠ 1`.

* **Adjusted formulation and downstream impact**:
  The sharp degree characterization proved in `BipartiteMatching.lean` is:
  * `modifiedDigraph_outDegree_inl`: $\mathrm{outdeg}_{G_M}(v) = 1$ for all $v \in R$;
  * `modifiedDigraph_inDegree_inr`: $\mathrm{indeg}_{G_M}(f) = 1$ for all $f \in \mathcal{F}(K')$;
  * `modifiedDigraph_inDegree_inl_of_internal`: $\mathrm{indeg}_{G_M}(v) = 1$ for every internal edge $v \in R$;
  * `modifiedDigraph_inDegree_inl_of_external`: $\mathrm{indeg}_{G_M}(v) = 0$ for every external edge $v \in R$;
  * `modifiedDigraph_inDegree_le_one`: $\mathrm{indeg}_{G_M}(u) \le 1$ for every vertex $u$ of $G_M$.

  All downstream uses of Observation 1 (disjointness of directed cycles in `sum_cyclic_matchingSign_eq_zero` for Lemma 5, `exists_acyclic_perfectMatching` for Corollary 2, `exists_pfaffianOrientation` for Theorem 2, and `card_pfaffianOrientations_eq` for Theorem 1) require only $\mathrm{indeg}_{G_M}(u) \le 1$ together with $\mathrm{indeg}_{G_M}(f) = 1$ for $f \in \mathcal{F}(K')$ and $\mathrm{outdeg}_{G_M}(v) = 1$ for $v \in R$, and hold without modification.

### 2. Example 1: Dimension of the Pfaffian Matrix for the $3 \times 3$ Punctured Torus (`pfaff.tex:354`)

* **Compiled source statement** (`pfaff.tex:354`, Figure 3, `arXiv:2605.23548v1`):
  > Next, we form the face equations and edge equations of $\mathbb{T}$ as explained above, and obtain a system of equations $AX = \mathbb{1}$, where the Pfaffian matrix is of dimension $14*32$ and given by, ...

* **Note**:
  The cellulated torus $\mathbb{T}$ shown in Figure 3 ($C_3 \square C_3$) has $9$ vertices, $18$ edges, and $9$ quadrilateral faces $f_1, \dots, f_9$, with $f_9$ punctured. The punctured surface $\mathbb{T}'$ therefore has:
  * $8$ unpunctured faces $f_1, \dots, f_8$, yielding $8$ face equations and $8 \times 4 = 32$ variables ($32$ columns);
  * $14$ internal edges ($18$ total edges minus the $4$ external boundary edges of $f_9$), yielding $14$ edge equations.

  The total number of rows of the Pfaffian matrix $A$ is $8 + 14 = 22$, so $A$ has dimension $22 \times 32$ rather than $14 \times 32$ (consistent with the paper's own displayed block schematic at `pfaff.tex:356-370`, which begins with the $8$ face-equation rows before the edge-equation rows).

* **Formal verification**:
  * `Papers.arxiv_2605_23548.torus3x3Embedding` (`MainTheorems.lean`) constructs the explicit $3 \times 3$ quadrilateral torus embedding (`genus = 1`, `eulerChar = 0`, `IsStrong`, `IsOrientable`).
  * `Papers.arxiv_2605_23548.torus3x3_pfaffianMatrix_dims` proves that for every punctured face `f₀`, `PuncturedFace` has cardinality `8`, `InternalEdge` has cardinality `14`, the Pfaffian matrix row index sum has cardinality `22` (`≠ 14`), and `PfaffianVar` has cardinality `32`.
  * `Papers.arxiv_2605_23548.torus3x3_card_pfaffianOrientations` verifies that $\mathbb{T}'$ admits $2^{9 - 1 + 2(1)} = 2^{10} = 1024$ Pfaffian orientations.

## Source & Attribution

- **Title**: *The number of Pfaffian orientations on punctured polygonally cellulated surfaces*
- **Author(s)**: Sajal Mukherjee, Pritam Chandra Pramanik, Arundhati Rakshit
- **Copyright**: Copyright © 2026 Sajal Mukherjee, Pritam Chandra Pramanik, Arundhati Rakshit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23548v1 (`arXiv:2605.23548v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Carrier Modeling

The paper studies punctured closed connected orientable polygonally cellulated surfaces $K' = K \setminus \{f_0\}$ and shows that the number of Pfaffian orientations on $K'$ is $2^{|V(K)| - 1 + 2g(K)}$, independently of the removed face $f_0$.

- **Cellulated surface model**: Modeled intrinsically via `TauCeti.SurfaceModel` (`IsClosed`, `IsOrientable`, `eulerChar`, `genus`) and `SimpleGraph.SurfaceEmbedding` (`IsStrong`, `IsOrientable`, `genus`) from `PaperLib.Combinatorics.SurfaceEmbedding`. The paper's implicit assumption that each geometric edge belongs to two distinct faces (so every face boundary traverses each edge at most once) is recorded by `HasDistinctFaceEdges`, which holds automatically for every strong surface embedding (`isStrong_hasDistinctFaceEdges`). Combinatorial orientability is expressed by `IsCoherentOrientation` (`isOrientable_iff_exists_coherent`), replacing the $\mathbb{R}^3$ outward-normal description.
- **Linear system over $\mathbb{F}_2$**: Face parity and internal-edge coherence form a matrix equation $A X = \mathbb{1}$ over `ZMod 2` (`pfaffianMatrix`), which reduces by explicit invertible row/column operations to block diagonal form `Matrix.fromBlocks (puncturedIncidenceMatrixᵀ mod 2) 0 0 1` (`pfaffianMatrix_equiv_fromBlocks`).
- **Acyclic matching & existence**: On the directed bipartite graph $G(K')$ between a row basis $R$ of $[\partial(K')]$ and $\mathcal{F}(K')$ (`bipartiteDigraph`), reversing the edges of a lexicographically first cycle yields a sign-reversing involution on cyclic matchings (`sum_cyclic_matchingSign_eq_zero`). Combined with $\det(\partial_R) \ne 0$ (`sum_matchingSign_ne_zero`), this produces an acyclic perfect matching (`exists_acyclic_perfectMatching`) and an explicit Pfaffian orientation (`exists_pfaffianOrientation`).

## Module Map

| File | Scope |
|:--- |:--- |
| [Papers/arxiv-2605.23548.lean](Papers/arxiv_2605_23548/) | Root module importing all four paper components |
| [CellulatedSurface.lean](Papers/arxiv_2605_23548/CellulatedSurface.lean) | Surface predicates, dual connectivity, incidence matrix, and column linear independence (Lemma 1) |
| [PfaffianMatrix.lean](Papers/arxiv_2605_23548/PfaffianMatrix.lean) | System `AX = 1` over `ZMod 2`, solution bijection (Lemma 2), block reduction (Proposition 2), and nullity (Lemma 3) |
| [BipartiteMatching.lean](Papers/arxiv_2605_23548/BipartiteMatching.lean) | DAG sink (Proposition 1), matching determinant (Lemma 4), repaired degree bounds (Observation 1), cyclic involution (Lemma 5), acyclic matching (Corollary 2), and Pfaffian existence (Theorem 2) |
| [MainTheorems.lean](Papers/arxiv_2605_23548/MainTheorems.lean) | Main formula (Theorem 1), sphere corollary (Corollary 1), `SurfaceEmbedding` specializations, discrepancy counterexamples, and concrete witnesses |

## Theorem & Definition Correspondence

| Source item (`pfaff.tex`) | Lean declaration(s) in `Papers.arxiv_2605_23548` | Notes |
|:--- |:--- |:--- |
| §1 Definition (`pfaff.tex:187-189`) | `IsPfaffianOrientation` | Parity of opposite-oriented boundary edges on each punctured face |
| §1 Theorem 1 (`pfaff.tex:198-201, 589-591`) | `card_pfaffianOrientations_eq`, `card_pfaffianOrientations_of_isOrientable`, `surfaceEmbedding_card_pfaffianOrientations`, `surfaceEmbedding_card_pfaffianOrientations_of_isOrientable` | Exact count `2 ^ (\|V\| - 1 + 2 * genus)` |
| §1 Corollary 1 (`pfaff.tex:203-205, 593`) | `card_pfaffianOrientations_genus_zero`, `card_pfaffianOrientations_sphere_of_eulerChar_eq_two`, `surfaceEmbedding_sphere_card_pfaffianOrientations` | Cellulated 2-sphere (`genus = 0` / `eulerChar = 2`) count `2 ^ (\|V\| - 1)` |
| §1 Independence remark (`pfaff.tex:207`) | `card_pfaffianOrientations_indep_face`, `card_pfaffianOrientations_indep` | Independence of removed face $f_0$ and coherent orientation $\sigma$ |
| §2 Property (a), (b) (`pfaff.tex:210-217`) | `two_distinct_faces_of_geomEdge`, `dualGraph`, `dualGraph_connected` | Two distinct faces per edge; dual face-edge walk connectivity |
| §2 Internal/external edges (`pfaff.tex:219`) | `IsInternalEdge`, `IsExternalEdge`, `InternalEdge`, `ExternalEdge` | Classification relative to the punctured face $f_0$ |
| §2 Incidence definitions (`pfaff.tex:221-237`) | `incidenceNumber`, `incidenceMatrix`, `puncturedIncidenceMatrix` | Integer incidence entries $\langle f, e \rangle \in \{-1, 0, 1\}$ |
| §2 Lemma 1 (`pfaff.tex:241-252`) | `linearIndependent_puncturedIncidenceMatrix`, `rank_puncturedIncidenceMatrix`, `exists_rowBasis_puncturedIncidenceMatrix` | Column linear independence over nontrivial commutative rings and rank $p - 1$ over fields |
| §2 / §3.2 Graph $G(K')$, $G_M$ (`pfaff.tex:253-256, 504-507`) | `bipartiteDigraph`, `IsPerfectMatching`, `PerfectMatching`, `modifiedDigraph`, `matchingPerm`, `matchingSign` | Balanced directed bipartite graph and reversed-matching digraph |
| §2.1 Proposition 1 (`pfaff.tex:260-262`) | `dag_exists_outDegree_zero` | Every finite nonempty DAG has a sink |
| §3.1 System `AX = 1` (`pfaff.tex:269-290`) | `PfaffianVar`, `orientationToVar`, `pfaffianMatrix`, `pfaffianVarEquiv`, `natCard_pfaffianVar_eq` | Equations (1) and (2) over `ZMod 2` |
| §3.1 Example 1 (`pfaff.tex:291-381`, Figure 3) | `torus3x3Graph`, `torus3x3Embedding`, `torus3x3_pfaffianMatrix_dims`, `torus3x3_card_pfaffianOrientations` | Corrects matrix dimension from `14*32` to `22 × 32`; count `2 ^ 10` |
| §3.1 Lemma 2 (`pfaff.tex:384-386`) | `pfaffianOrientationEquivSolution`, `natCard_pfaffianOrientation_eq_natCard_solution` | Bijection with binary solutions of `AX = 1` |
| §3.2 Proposition 2 (`pfaff.tex:393-474`) | `pfaffianMatrix_equiv_fromBlocks` | Equivalence to block matrix $\operatorname{diag}([\partial(K')]^T, I_l)$ over `ZMod 2` |
| §3.2 Lemma 3 (`pfaff.tex:478-498`) | `rank_pfaffianMatrix`, `finrank_ker_pfaffianMatrix`, `natCard_pfaffianOrientation_of_nonempty` | Nullity $d - p + 1$ and solution count $2^{d - (p - 1)}$ |
| §3.2 Lemma 4 (`pfaff.tex:508-527`) | `sum_matchingSign_eq_det`, `sum_matchingSign_ne_zero`, `nonempty_perfectMatching` | $\sum_{M} \Lambda(M) = \det(\partial_R) \ne 0$ |
| §3.2 Observation 1 (`pfaff.tex:534-540`) | `modifiedDigraph_outDegree_inl`, `modifiedDigraph_inDegree_inr`, `modifiedDigraph_inDegree_inl_of_internal`, `modifiedDigraph_inDegree_inl_of_external`, `modifiedDigraph_inDegree_le_one`, `obs_deg_a_counterexample_of_rowBasis`, `obs_deg_a_counterexample_k4` | Disproves literal `(a)` on external edges (`indeg = 0`); proves sharp bound `indeg <= 1` |
| §3.2 Lemma 5 (`pfaff.tex:541-567`) | `sum_cyclic_matchingSign_eq_zero` | Sign-reversing involution on cyclic matchings |
| §3.2 Corollary 2 (`pfaff.tex:569-575`) | `exists_acyclic_perfectMatching` | Existence of an acyclic perfect matching in $G(K')$ |
| §3.2 Theorem 2 (`pfaff.tex:578-585`) | `exists_pfaffianOrientation` | Inductive sink-peeling construction of a Pfaffian orientation |

## Concrete Witnesses

- **`K_4` tetrahedral sphere** (`SimpleGraph.completeGraphFin4SurfaceEmbedding`, genus `0`, 4 vertices): `k4_card_pfaffianOrientations` proves `2 ^ 3 = 8` Pfaffian orientations, and `obs_deg_a_counterexample_k4` constructs an explicit counterexample to literal Observation 1(a).
- **$3 \times 3$ punctured torus** (`torus3x3Embedding` on $C_3 \square C_3$, genus `1`, 9 vertices, 18 edges, 9 quadrilateral faces, Figure 3): `torus3x3_pfaffianMatrix_dims` proves the Pfaffian matrix has dimension `22 × 32` (`8` face equations + `14` internal-edge equations), and `torus3x3_card_pfaffianOrientations` proves `2 ^ 10 = 1024` Pfaffian orientations.
- **$K_{3,3}$ toroidal embedding** (`SimpleGraph.k33TorusEmbedding`, genus `1`, 6 vertices): `k33_card_pfaffianOrientations` proves `2 ^ 7 = 128` Pfaffian orientations.

## Build and Verification

All modules compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2605_23548'
```
