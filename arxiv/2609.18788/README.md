# Largest-Dihedral-Angle Bisection Algorithm Does Not Preserve Mesh Regularity for Tetrahedral Partitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergey Korotov and Jérôme Michaud, *Largest-dihedral-angle bisection algorithm does not preserve mesh regularity for tetrahedral partitions* (`arXiv:2609.18788v1`, September 16, 2026).

## Formalization Notes

**Paper**: Sergey Korotov and Jérôme Michaud, *Largest-dihedral-angle bisection algorithm does not preserve mesh regularity for tetrahedral partitions*, `arXiv:2609.18788v1` (September 16, 2026), https://arxiv.org/abs/2609.18788v1.

None.

## Source & Attribution

- **Title**: *Largest-dihedral-angle bisection algorithm does not preserve mesh regularity for tetrahedral partitions*
- **Authors / Creators**: Sergey Korotov and Jérôme Michaud
- **Source**: `arXiv:2609.18788v1` (September 16, 2026), https://arxiv.org/abs/2609.18788v1
- **Copyright**: Copyright © 2026 Sergey Korotov, Jérôme Michaud (retained under the source license)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as-is" without representations or warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2609_18788.lean` and `Papers/arxiv_2609_18788/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from the `arXiv:2609.18788v1` LaTeX preprint, translating the informal definitions, lemmas, theorems, and proofs into machine-checked Lean 4 code.
- **Non-Endorsement**: Nothing in this adaptation implies that the original authors endorse this formalization or any use made of their work.

## Mathematical Scope

Every definition, lemma, theorem, and corollary in `arXiv:2609.18788v1` is formalized unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional megatheorems and zero unproven conjecture hypotheses.

- **Geometric carriers**: Nondegenerate tetrahedra are modeled directly as three-dimensional affine simplices `Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3` in $\mathbb{R}^3$, using Euclidean diameter `Metric.diam s.closedSimplex` ($h_T$), simplex inradius `Affine.Simplex.inradius` ($r_T$), simplex volume `Affine.Simplex.volume`, unoriented Euclidean vertex angles `EuclideanGeometry.angle` ($\angle$), outward unit face normals `Affine.Simplex.outwardUnitNormal`, and internal facet/edge dihedral angles `Affine.Simplex.dihedralAngle` / `Papers.arxiv_2609_18788.edgeDihedralAngle`.
- **Conforming partitions & simplicial complexes**: Ciarlet face-to-face conformity (`Papers.arxiv_2609_18788.IsConformingTetraPartition`) requires exact union coverage, distinct closed simplices, and $T_1 \cap T_2 = \mathrm{conv}(V(T_1) \cap V(T_2))$ for all pairs in the partition, with pairwise disjoint open interiors (`IsConformingTetraPartition.disjoint_openSimplex`), a canonical bridge to `Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))` (`IsConformingTetraPartition.toSimplicialComplex`), and a concrete three-tetrahedron hanging-node non-conformity counterexample (`exists_hangingNode_not_isConformingTetraPartition`).

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2609.18788v1`) | Mathematical Content | Module & Main Lean Declarations (`Papers.arxiv_2609_18788`) |
|:--- |:--- |:--- |
| Section 1, Definition 1.1 & $\Gamma(T)$ | Largest-dihedral-angle bisection (LAB), internal dihedral angle-bisector plane & cut point, non-midpoint property, and maximum-angle functional $\Gamma(T)$ | `DihedralBisection.lean`, `InvariantFamily.lean`: `dihedralBisectorPlane`, `dihedralBisectorPoint`, `IsLargestDihedralEdge`, `IsUniqueLargestDihedralEdge`, `IsLABBisection`, `IsTieFreeLABBisection`, `maxAngle`, `InLABParamRange.dihedralBisectorPoint_ne_midpoint` |
| Section 1, Theorem 1.2 | Fixed-seed counterexample $T_0 = \mathrm{conv}\{O, P, A_0, B_0\}$ (Equation (1.1), volume $\sqrt{15}/1024$), nested tie-free LAB branch $T_n$, exponential face-angle decay and $h_{T_n}/r_{T_n}$ divergence (Equation (1.2)), $h_{T_n} \to 1$ and $\bigcap_{n \ge 0} T_n = [O, P]$ (Equation (1.3)), uniform bounds $\gamma \le \theta_e(T_n) \le G$ and $\Gamma(T_n) \le G < \pi$ (Equation (1.4)), and $(n + 1)$-element conforming $n$-cut LAB partitions | `MainCounterexample.lean`: `fixed_seed_lab_counterexample` |
| Section 2, Lemma 2.1 | Outward unit normals, exact dihedral cosines (Equation (2.5)), and strict uniqueness of $PA$ as the largest-dihedral edge across $T(a, b)$ | `InvariantFamily.lean`: `outwardUnitNormal_labModelTetrahedron_zero`..`_three`, `cos_edgeDihedralAngle_labModelTetrahedron_one_two`, `InLABParamRange.isUniqueLargestDihedralEdge` |
| Section 2, Lemma 2.2 | Spatial angle-bisector ratio $\lvert ZE \rvert / \lvert EW \rvert = \mathrm{dist}(Z, \mathrm{line}(XY)) / \mathrm{dist}(W, \mathrm{line}(XY))$ (Equation (2.6)) and exact return step (Equations (2.7)–(2.8)) | `DihedralBisection.lean`, `InvariantFamily.lean`: `dist_dihedralBisectorPoint_div_eq_infDist_div`, `dist_div_dist_eq_infDist_div_infDist_of_dihedralBisector`, `infDist_labOrigin_line_labApex_labVertexA`, `infDist_labVertexB_line_labApex_labVertexA`, `InLABParamRange.dihedralBisectorPoint_eq` |
| Section 2, Lemma 2.3 | Joint antitonicity of $F(t, b) = (t + Q(t, b))^{-1}$ (Equation (2.9)) and invariance of $0 < b \le 1/4$, $3/4 \le a/b \le 4/5$ (Equation (2.3)) under $(a, b) \mapsto (a b / (a + W), a)$ | `RecurrenceAlgebra.lean`: `InLABParamRange`, `labParamStep`, `labRatioMap_anti`, `inLABParamRange_labParamStep` |
| Section 3, Theorem 3.1 | Geometric degeneration rates (Equation (1.2)), diameter limit and segment intersection (Equation (1.3)), and uniform dihedral and face-angle bounds (Equation (1.4)) along $T_n$ | `InvariantFamily.lean`, `RecurrenceAlgebra.lean`: `angle_OPA_labBranchTetrahedron_le`, `diam_div_inradius_labBranchTetrahedron_ge`, `tendsto_diam_labBranchTetrahedron_one`, `iInter_labBranchTetrahedron_closedSimplex`, `edgeDihedralAngle_labBranchTetrahedron_bounds`, `maxAngle_labBranchTetrahedron_le`, `labBranchTetrahedron_geometric_conclusions` |
| Section 4, Theorem 4.1 | Conforming $(n + 1)$-element tetrahedral partition $\mathcal{T}_n = \{S_0, \dots, S_{n-1}, T_n\}$ of $T_0$ obtained by $n$ tie-free LAB cuts | `ConformingMesh.lean`, `MainCounterexample.lean`: `labConformingPartition`, `card_labConformingPartition`, `isTieFreeLABCutPartition_labConformingPartition`, `isConformingTetraPartition_labConformingPartition`, `labConformingSimplicialComplex`, `exists_conforming_labCutPartition` |
| Section 4, Corollary 4.2 | Level-wise minimum face angle decay to $0$ and non-decay of maximum element diameter across $\mathcal{D}_n(T_0)$, independently of tie-breaking outside the constructed branch | `ConformingMesh.lean`, `MainCounterexample.lean`: `IsCompleteLABLevel`, `tendsto_minFaceAngle_completeLABLevel`, `one_le_diam_le_maxDiam_completeLABLevel`, `complete_local_lab_tree_degeneration` |

## Module Layout

- `Papers/arxiv_2609_18788.lean`: Top-level umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2609_18788/RecurrenceAlgebra.lean`: Exact recurrence algebra, invariant parameter domain, sequence bounds, and cosine inequalities.
- `Papers/arxiv_2609_18788/DihedralBisection.lean`: Tetrahedral edge subdivision, dihedral/face angle extrema, internal dihedral bisectors, spatial angle-bisector ratio, and LAB relations.
- `Papers/arxiv_2609_18788/InvariantFamily.lean`: Spatial family $T(a, b)$, involutive base-ray swap isometry, outward normals and dihedral cosines, unique selected edge, embedded branch $T_n$, siblings $S_n$, and degeneration/angle bounds.
- `Papers/arxiv_2609_18788/ConformingMesh.lean`: Ciarlet conforming tetrahedral partitions, `Geometry.SimplicialComplex` realization, hanging-node counterexample, $n$-cut LAB partitions, complete local LAB descendant levels, and apex-coned boundary-bisection conformity.
- `Papers/arxiv_2609_18788/MainCounterexample.lean`: Concrete conforming adaptive partitions $\mathcal{T}_n$, complete local tree degeneration, and the main fixed-seed counterexample theorem.
- `## Formalization Notes`: Formalization notes log (`None.`).
