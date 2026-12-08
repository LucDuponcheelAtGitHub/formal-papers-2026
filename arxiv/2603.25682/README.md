# Formalization of *On the Formalization of Network Topology Matrices in HOL* (`arXiv:2603.25682v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement discrepancies encountered in the compiled LaTeX source
(`NTM.tex`, `arXiv:2603.25682v1`) when translating the informal
equations and prose into Lean 4. All discrepancies below are localized to informal display equations
or surrounding prose; the paper's corresponding Isabelle/HOL lemma formulations in `NTM.tex` are
valid, and both concrete counterexamples and amended theorems are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

Standing non-vacuity for `WdgSys ℕ` is witnessed by `Papers.arxiv_2603_25682.wdgSys_nonempty_witness`
(and `Papers.arxiv_2603_25682.twoNodeOneEdgeSys` / `threeNodeOneEdgeSys`).

---

### 1. Diagonal Summation Bound in Equation `(\ref{placeholder})` (`NTM.tex:542`)

- **Source location**: `NTM.tex:542`, Definition `\label{DEF:LAPMAT}` (Equation `\label{placeholder}`).
- **Compiled claim**:
  $$\ell_{ij} = \sum_{h=1,\, h \neq i}^{n} a_{ih} \quad \text{if } i = j,$$
  where $m$ is the number of nodes and $n$ is the number of edges (`NTM.tex:526`).
- **Note**: The upper limit of the diagonal sum is written as the edge count $n$ rather than
  the node count $m$. Whenever $n < m$ and node $i$ has an outgoing edge to a node of index
  $h \ge n$, the $n$-bounded sum omits $a_{ih} > 0$ and differs from the $(i, i)$ entry of
  $\mathcal{L} = \mathcal{D}_{out} - \mathcal{A}$.
- **Counterexample (`Papers.arxiv_2603_25682.erratum_laplacian_diag_edgeCount_ne`)**: On
  `threeNodeOneEdgeSys` ($m = 3$ nodes `[0, 1, 2]`, $n = 1$ edge `(0, 2)` of weight `1`),
  `G.lapMat 0 0 = 1`, whereas the `n`-bounded sum $\sum_{h < n,\, h \neq 0} a_{0, h}$ is `0`.
- **Formalization**: Summing over the node range $h < m$ ($h \neq i$), matching the paper's Isabelle
  lemma `laplacian_index` (`NTM.tex:572`), yields the exact identity formalized in
  `Papers.arxiv_2603_25682.WdgSys.laplacian_index`.

---

### 2. Transpose-Multiplication Claim in Equation `(\ref{helper1})` (`NTM.tex:612`)

- **Source location**: `NTM.tex:612` (Equation `\label{helper1}` in Section `\label{sec5lap}`).
- **Compiled claim**: $\mathbb{J}_m^T \mathcal{L} = \mathcal{L}^T \mathbb{J}_m$ for the Laplacian
  $\mathcal{L}$ of a weighted directed graph `wdg_sys` and all-ones matrix $\mathbb{J}_m$.
- **Note**: Because $\mathbb{J}_m^T = \mathbb{J}_m$, entry $(i, j)$ of
  $\mathbb{J}_m^T \mathcal{L}$ is the $j$-th column sum of $\mathcal{L}$, whereas entry $(i, j)$ of
  $\mathcal{L}^T \mathbb{J}_m$ is the $i$-th column sum of $\mathcal{L}$. Equality holds only when
  all column sums of $\mathcal{L}$ are equal (which, since the sum of all entries of $\mathcal{L}$
  is zero, forces every column sum to vanish, i.e., weight-balance).
- **Counterexample (`Papers.arxiv_2603_25682.erratum_allOnes_transpose_mul_lap_ne`)**: On
  `twoNodeOneEdgeSys` ($m = 2$ nodes `[0, 1]`, $n = 1$ edge `(0, 1)` of weight `1`), entry $(0, 1)$
  of $(\mathbb{J}_2)^T \mathcal{L}$ is `-1`, whereas entry $(0, 1)$ of $\mathcal{L}^T \mathbb{J}_2$
  is `1`.
- **Formalization**: The zero-equivalence $(\mathbb{J}_z)^T A = \mathbf{0}_z \iff A^T \mathbb{J}_z =
  \mathbf{0}_z$ stated in Table `\label{tablemmacol}` (`mult_transp_ones_sq_mat`, `NTM.tex:632–634`)
  holds unconditionally and is formalized as `Papers.arxiv_2603_25682.mult_transp_ones_sq_mat`.

---

### 3. Missing Right Factor $\mathbb{J}_m$ in Equation `(\ref{helper3})` (`NTM.tex:615`)

- **Source location**: `NTM.tex:615` (Equation `\label{helper3}` in Section `\label{sec5lap}`).
- **Compiled claim**: $\mathcal{L}^T \mathbb{J}_m = \mathcal{D}_{out} - \mathcal{D}_{in}$.
- **Note**: Every entry $(i, j)$ of $\mathcal{L}^T \mathbb{J}_m$ equals
  $(\mathcal{D}_{out})_{ii} - (\mathcal{D}_{in})_{ii}$ regardless of $j$, so the matrix is constant
  along each row, whereas $\mathcal{D}_{out} - \mathcal{D}_{in}$ is diagonal and equals `0`
  whenever $i \neq j$. Thus Equation `(\ref{helper3})` fails off the diagonal whenever the graph is
  not weight-balanced ($\mathcal{D}_{out} \neq \mathcal{D}_{in}$).
- **Counterexample (`Papers.arxiv_2603_25682.erratum_lap_transpose_mul_allOnes_ne`)**: On
  `twoNodeOneEdgeSys`, $(\mathcal{L}^T \mathbb{J}_2)_{0, 1} = 1 \neq 0 =
  (\mathcal{D}_{out} - \mathcal{D}_{in})_{0, 1}$.
- **Formalization**: The sharp matrix identity $\mathcal{L}^T \mathbb{J}_m = (\mathcal{D}_{out} -
  \mathcal{D}_{in}) \mathbb{J}_m$ is proved in
  `Papers.arxiv_2603_25682.WdgSys.lap_transpose_mul_allOnes_eq`, matching the entrywise Isabelle
  formulation `mult_lap_transp_ones_eq_diff_deg` in Table `\label{tablemmacol}` (`NTM.tex:640–645`,
  formalized as `Papers.arxiv_2603_25682.WdgSys.mult_lap_transp_ones_eq_diff_deg`).

---

### 4. Sign Characterization of $\mathcal{L}[\beta, \beta]$ vs. $\mathcal{L}[\beta, \beta]^{-1}$ (`NTM.tex:897`)

- **Source location**: `NTM.tex:897` (prose immediately following Definition `\label{DEF:KR}` in
  Section 7.1).
- **Compiled claim**: "In addition, $\mathcal{L}[\beta, \beta]$ is an invertible and non-negative
  submatrix of $\mathcal{L}$, which is obtained by the rows and columns indexed using $\beta$."
- **Note**: As an interior principal submatrix of a Laplacian matrix $\mathcal{L}$, the block
  $D = \mathcal{L}[\beta, \beta]$ is an invertible Z-matrix with nonnegative row sums: its
  diagonal entries are nonnegative, while its off-diagonal entries $-a_{ij}$ ($i \neq j \in \beta$)
  are nonpositive (and strictly negative whenever an interior edge exists). Rather than $D$ itself,
  it is the inverse matrix $D^{-1} = \mathcal{L}[\beta, \beta]^{-1}$ (`D'` in `Lred_is_Laplacian`,
  `NTM.tex:929`) that is entrywise nonnegative.
- **Counterexample (`Papers.arxiv_2603_25682.exists_partitionedWdgSys_interior_neg_inv_nonneg` /
  `fourNodeKronSys_witness`)**: On the concrete 4-node `PartitionedWdgSys ℕ` (`n1 = [0, 1]`,
  `n2 = [2, 3]`, unit edges `(2, 3)`, `(2, 0)`, `(3, 1)`), the eliminated block
  $D = \begin{bmatrix} 2 & -1 \\ 0 & 1 \end{bmatrix}$ is invertible (`IsUnit D`) and has negative
  off-diagonal entry `D 0 1 = -1 < 0`, while its inverse
  $D^{-1} = \begin{bmatrix} 1/2 & 1/2 \\ 0 & 1 \end{bmatrix}$ is entrywise nonnegative and
  `fourNodeKronSys.kronRed` satisfies `IsLaplacian`.
- **Formalization**: Entrywise nonnegativity of $D^{-1}$ is proved unconditionally for every invertible real
  Z-matrix with nonnegative row sums (`Papers.arxiv_2603_25682.inv_nonneg_of_isZMatrix_rowSum_nonneg`),
  discharging the `0 ≤ D' i j` assumption of `Lred_is_Laplacian` automatically in
  `Papers.arxiv_2603_25682.PartitionedWdgSys.D'_nonneg_of_krLapPred`,
  `PartitionedWdgSys.Lred_is_Laplacian_of_krLapPred`, and
  `PartitionedWdgSys.Lred_is_Laplacian_of_isUnit`.

## Source & Attribution

- **Title**: *On the Formalization of Network Topology Matrices in HOL*
- **Author(s)**: Kubra Aksoy, Adnan Rashid, Osman Hasan, Sofiene Tahar
- **Copyright**: Copyright © 2026 Kubra Aksoy, Adnan Rashid, Osman Hasan, Sofiene Tahar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.25682 (`arXiv:2603.25682v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, matrix
constructions, structural theorems, algebraic factorizations, Kron reduction closure theorem,
resistive circuit power-dissipation theorem, and benchmark network witnesses in
`NTM.tex` (`arXiv:2603.25682v1`).

All declarations live inside `namespace Papers.arxiv_2603_25682` and compile with zero `sorry`s
under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`), with no custom
axioms. Three localized informal display-equation discrepancies and one prose characterization in
`NTM.tex` (`NTM.tex:542`, `NTM.tex:612`, `NTM.tex:615`, `NTM.tex:897`) are documented with
concrete counterexamples and adjusted formulations matching the paper's valid Isabelle/HOL lemmas in
`## Formalization Notes`.

## Canonical Shared Carriers Reused

- `Digraph`, `Digraph.IsLoopless`, `Digraph.IsSymmetric`, `Digraph.adjMatrix`
  (`PaperLib.Combinatorics.Digraph.Basic`, `PaperLib.Combinatorics.Digraph.ExpanderMixing`)
- `Matrix.IsNonnegWeightMatrix`, `Matrix.outWeight`, `Matrix.inWeight`, `Matrix.IsWeightBalanced`,
  `Matrix.outLaplacian`, `Matrix.isSymm_outLaplacian_iff`, `Matrix.outLaplacian_mulVec_const`,
  `Matrix.outLaplacian_mulVec_apply`, `Matrix.vecMul_outLaplacian_apply`,
  `Matrix.isWeightBalanced_iff_vecMul_one_outLaplacian`,
  `Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet`
  (`PaperLib.Combinatorics.Digraph.WeightedLaplacian`)
- `Matrix.IsZMatrix`, `Matrix.det_eq_principalMinor_mul_principalMinor_compl_of_block_zero`
  (`PaperLib.LinearAlgebra.Matrix.MMatrix`)
- `ElectricalNetwork.ResistorNetwork`, `ResistorNetwork.laplacianMatrix`,
  `ResistorNetwork.netCurrent`, `ResistorNetwork.dirichletEnergy`, `ResistorNetwork.ohmCurrent`,
  `ResistorNetwork.flowEnergy`, `ResistorNetwork.posSemidef_laplacianMatrix`
  (`PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance`)
- `Matrix.diagonal`, `Matrix.diag`, `Matrix.IsDiag`, `Matrix.IsSymm`, `Matrix.fromBlocks`,
  `Matrix.inv`, `Matrix.isUnit_iff_isUnit_det`, `Matrix.mul_nonsing_inv`, `Matrix.nonsing_inv_mul`
  (`Mathlib`)

## Module Map

| Module | Paper Scope (`NTM.tex`) | Key Formalized Declarations |
|:--- |:--- |:--- |
| [NetworkSystems.lean](Papers/arxiv_2603_25682/NetworkSystems.lean) | Preliminaries & §4 (`NTM.tex:195–320`, Fig. `fig:rellocal`) | `diagMatrix`, `allOnes`, twelve-level hierarchy (`NetwSys` through `SymBinaryWdgSys`), `NetwSys.toDigraph`, `NetwSys.toFinDigraph` |
| [TopologyMatrices.lean](Papers/arxiv_2603_25682/TopologyMatrices.lean) | §5 (`NTM.tex:332–700`, Table `tablemmacol`) | `adjacencyMat`, `weiOutdegree`, `weiIndegree`, `weiOutdeg`, `weiIndeg`, `weightBalanced`, `outDegreeMat`, `inDegreeMat`, `laplacianMat`, `IsLaplacian`, `WdgSys.L_mat`, `WdgSys.lapMat_eq_outLaplacian`, `WdgSys.laplacian_index`, `WdgSys.zero_row_sums`, `WdgSys.zero_col_sums`, `SymWdgSys.laplacian_mat_sym`, `WdgSys.L_laplacian`, and formalization notes disproofs `erratum_laplacian_diag_edgeCount_ne`, `erratum_allOnes_transpose_mul_lap_ne`, `erratum_lap_transpose_mul_allOnes_ne` |
| [IncidenceRelations.lean](Papers/arxiv_2603_25682/IncidenceRelations.lean) | §6 (`NTM.tex:722–844`, Fig. `fig:relmatrices`) | `outIncMat`, `inIncMat`, `incMat`, `SimpleNetwSys.incidence_in_out_inc`, `weightMat`, `WeightMatProp`, `SimpleWdgSys.rel_D_out_I_out`, `SimpleWdgSys.rel_D_in_I_in`, `SimpleWdgSys.rel_adj_Iout_Iin`, `SimpleWdgSys.rel_lap_inc`, and `SimpleBinaryWdgSys` unit-weight specializations |
| [KronReduction.lean](Papers/arxiv_2603_25682/KronReduction.lean) | §7.1 (`NTM.tex:850–934`) | `splitBlock₁₁`–`₂₂`, `fourBlockMat`, `kronRed`, `PartitionedWdgSys.kronRed`, `KrLapPred`, `PartitionedWdgSys.kr_lap_pred_exp`, `PartitionedWdgSys.Lred_is_Laplacian`, unconditional inverse nonnegativity `inv_nonneg_of_isZMatrix_rowSum_nonneg`, `PartitionedWdgSys.Lred_is_Laplacian_of_isUnit`, and `fourNodeKronSys_witness` / `exists_partitionedWdgSys_interior_neg_inv_nonneg` |
| [ResistiveCircuits.lean](Papers/arxiv_2603_25682/ResistiveCircuits.lean) | §7.2 (`NTM.tex:935–1043`, Fig. `fig:rescirc`) | `WdgSys.curFlowBtwNodes`, `WdgSys.kclCinj`, `WdgSys.useful_eq1`, `WdgSys.lap_c_inj`, `WdgSys.powerDissipated`, `SymWdgSys.useful_eq2`, `SymWdgSys.total_pow_dissp`, `SymWdgSys.toResistorNetwork`, `SymWdgSys.lapMat_posSemidef`, and `symWdgSys_witness` |
| [Witnesses.lean](Papers/arxiv_2603_25682/Witnesses.lean) | §4–§5 Benchmarks (`NTM.tex:345–468`, Figs. `Fig:weidgad`, `Fig: degrees`) | `ieee5BusSys`, `ieee5BusBinarySys`, entrywise IEEE 5-bus matrix checks (`ieee5BusSys_adjMat_entries`, `ieee5BusSys_dOut_entries`, `ieee5BusSys_dIn_entries`, `ieee5BusSys_lapMat_entries`), `ieee5BusSys_properties`, `weightedBalancedCycleSys`, `symBinaryTriangleSys`, and joint non-vacuity `networkHierarchy_joint_witnesses` |

Root entry module: [Papers/arxiv_2603_25682.lean](Papers/arxiv_2603_25682/).

## Related formalizations

- **Original Lean/Rocq/Coq formalization (Kubra Aksoy, Adnan Rashid, Osman Hasan et al.)** — Original Lean/Rocq/Coq formalization described in arXiv:2603.25682; this Lean 4 package is an independent AI-generated formalization from the paper.
