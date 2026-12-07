# Non-Binary Quasi-Cyclic LDPC Codes with Entanglement Assistance (`arXiv:2608.16761v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Non-Binary Quasi-Cyclic LDPC Codes with Entanglement Assistance*
(`arXiv:2608.16761v1`) by Pavan Kumar and Shayan Srinivasa Garani, verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview

The paper constructs array-based non-binary classical quasi-cyclic low-density parity-check
(QC-LDPC) codes over a finite field $\mathbb{F}_q$ by tiling $r \times r$ circulant-shift diagonal
matrices $D^{(s)}$ of odd prime order $r$ (with $\mathrm{char}(\mathbb{F}_q) \nmid r$), proves
that their Tanner graphs have girth strictly greater than $4$, determines the exact rank of any
block-row submatrix of their parity-check arrays, and derives two families of non-binary
entanglement-assisted quasi-cyclic quantum LDPC (EA-QC-QLDPC) codes:

1. **Two-code single-ebit family (Theorem 3)**: Constructed from a pair of
   block-disjoint submatrices $H_1, H_2$ of $\mathbf{A}_M \in \mathcal{C}_A$ with $\ell_1 \ge 1$
   and $\ell_2 \ge 1$ distinct block-rows, requiring only a single pre-shared entangled pair
   ($c = \mathrm{rank}_{\mathbb{F}_q}(H_1 H_2^T) = 1$) with parameters
   $[[r^2, r^2 - 2r - (r - 1)(\ell_1 + \ell_2 - 2) + 1; 1]]_q$ and unassisted overall Tanner graph
   girth $> 4$.
2. **Single-code family (Theorem 4)**: Constructed from a single submatrix $H$
   of $\mathbf{A}_M \in \mathcal{C}_A$ with $\ell$ distinct block-rows ($1 \le \ell$ and
   $2\ell < r$), with $\mathrm{rank}_{\mathbb{F}_q}(H H^T) = r + (\ell - 1)(r - 1)$, parameters
   $[[r^2, (r - 1)(r - \ell + 1); r + (\ell - 1)(r - 1)]]_q$, and Tanner graph girth $> 4$.

## Module Map & Paper Correspondence

All declarations live in `namespace Papers.arxiv_2608_16761` across three modules
(`Papers/arxiv_2608_16761/Defs.lean`, `Papers/arxiv_2608_16761/RankAnalysis.lean`, and
`Papers/arxiv_2608_16761/EntanglementAssisted.lean`):

| Paper Item (`main.tex`) | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Circulant-shift diagonal matrices $D^{(i)}$ & Eq. (1) (lines 110–115) | `Papers/arxiv_2608_16761/Defs.lean` | `circShiftDiag`, `circShiftDiag_zero`, `sum_inv_smul_row_circShiftDiag`, `sum_inv_smul_row_circShiftDiag_sub_eq_zero` |
| Matrix composition $\circ$ and inversion $(\cdot)^\Gamma$, Eq. (2) (lines 116–123) | `Papers/arxiv_2608_16761/Defs.lean` | `circShiftOp`, `circShiftGamma`, `circShiftOp_circShiftDiag`, `circShiftGamma_circShiftDiag`, `circShiftOp_circShiftGamma_circShiftDiag` |
| Parity-check matrix $H$, model matrix $M$, & closed paths (Eqs. (3)–(4), lines 124–155) | `Papers/arxiv_2608_16761/Defs.lean` | `qcParityCheckMatrix`, `qcLDPCCode`, `IsClosedBlockPath`, `blockCycleProd`, `IsClosedNonBacktrackingTannerWalk` |
| **Theorem 1** (Eq. (5), lines 157–165; see `## Formalization Notes`) | `Papers/arxiv_2608_16761/Defs.lean` | `theorem_2k_cycle`, `blockCycleProd_eq_circShiftDiag_zero_iff`, `IsClosedNonBacktrackingTannerWalk.exists_tannerGraph_walk`, `theorem_2k_cycle_of_isCycle`, `theorem_6_cycle_iff`, `theorem_2k_cycle_simple_counterexample_k4` |
| **Corollary 1** (lines 233–238) | `Papers/arxiv_2608_16761/Defs.lean` | `corollary_4_cycle_free`, `corollary_4_cycle_free_ordered`, `four_lt_egirth_tannerGraph_of_no_fourCycle`, `four_lt_girth_tannerGraph_of_no_fourCycle` |
| Classes $C_M$ (Eq. (6)), $\mathbf{A}_M$ (Eq. (7)), $\mathcal{C}_A$ (Eq. (8)), $\mathbf{H}$, & girth $> 4$ (lines 241–322) | `Papers/arxiv_2608_16761/RankAnalysis.lean` | `IsModelMatrixCM`, `classCM`, `blockMatrixAM`, `classCA`, `canonicalModelMatrixH`, `canonicalBlockMatrixH`, `blockRowSubmatrix`, `no_fourCycle_blockRowSubmatrix`, `four_lt_egirth_blockRowSubmatrix`, `four_lt_girth_blockRowSubmatrix`, `isAcyclic_blockRowSubmatrix_of_subsingleton`, `egirth_blockRowSubmatrix_eq_top_of_subsingleton`, `girth_blockRowSubmatrix_eq_zero_of_subsingleton` |
| **Lemma 1** (lines 323–349) & **Remark 1** (lines 350–352) | `Papers/arxiv_2608_16761/RankAnalysis.lean` | `lemma1_dotProduct_row_canonicalBlockMatrixH`, `remark1_dotProduct_row_blockMatrixAM` |
| **Theorem 2** (lines 353–433) & **Corollary 2** (lines 443–450) | `Papers/arxiv_2608_16761/RankAnalysis.lean` | `theorem1_rank_submatrix_canonicalBlockMatrixH`, `corollary1_rank_submatrix_blockMatrixAM`, `rank_blockMatrixAM`, `finrank_checkedBy_blockRowSubmatrix` |
| **Remark 2** (lines 451–468) | `Papers/arxiv_2608_16761/RankAnalysis.lean` | `remark2Matrix`, `remark2Matrix_det_ne_zero`, `remark2Matrix_rank_eq_nine` |
| Two-code & single-code CSS EAQECC parameter formulas (Galindo et al. 2019, Theorem 4, lines 470–491) | `Papers/arxiv_2608_16761/EntanglementAssisted.lean` | `twoCodeCSSEAQECC`, `stabilizerEbits`, `stabilizerLogicalDim`, `stabilizerEbits_cssEAQECC`, `stabilizerLogicalDim_cssEAQECC`, `stabilizerEbits_twoCodeCSSEAQECC_checkedBy`, `stabilizerLogicalDim_twoCodeCSSEAQECC_checkedBy`, `eaqeccEbits_cssEAQECC_checkedBy`, `eaqeccLogicalDim_cssEAQECC_checkedBy` |
| **Theorem 3** (Eq. (13), lines 483–503) | `Papers/arxiv_2608_16761/EntanglementAssisted.lean` | `thetaMatrix`, `mul_transpose_disjoint_blockRowSubmatrix`, `rank_mul_transpose_disjoint_blockRowSubmatrix`, `fromRowsBlockRowSubmatrixTannerIso`, `theorem3_eaqecc_from_pair` |
| **Example 1** ($r = 7, [[49, 12; 1]]_8$, lines 504–507) | `Papers/arxiv_2608_16761/EntanglementAssisted.lean` | `example1_eaqecc_r7` |
| **Lemma 2** (lines 509–568; see `## Formalization Notes`) | `Papers/arxiv_2608_16761/EntanglementAssisted.lean` | `matrixL`, `lemma2_rank_matrixL`, `rank_matrixL_of_char_dvd`, `lemma2_rank_matrixL_char_dvd_counterexample`, `lemma2_rank_matrixL_zero_eq_zero` |
| **Theorem 4** (Eqs. (14)–(15), lines 569–629; see `## Formalization Notes`) | `Papers/arxiv_2608_16761/EntanglementAssisted.lean` | `diagDrMatrix`, `mul_transpose_self_blockRowSubmatrix`, `rowReducedHHT_apply`, `generatedBy_inf_checkedBy_blockRowSubmatrix_eq_bot`, `rank_mul_transpose_self_blockRowSubmatrix`, `theorem4_eaqecc_from_single_code`, `theorem4_ell_one_tannerGraph_acyclic`, `nonvacuity_theorem3_and_theorem4_r5` |

## Formalization Notes

1. **Theorem 1 (`main.tex:157-162`, `arXiv:2608.16761v1`) — Simple $2k$-cycles vs. closed non-backtracking alternating walks for $k \ge 4$**:
   - **Note**: Theorem 1 states that there exists a $2k$-cycle in the Tanner graph of $H$ (Equation (3)) if and only if there exists a closed block path $(i_0, j_0), (i_0, j_1); \ldots; (i_{k-1}, j_{k-1}), (i_{k-1}, j_0)$ (requiring only consecutive block indices to differ: $i_\ell \ne i_{\ell+1}$ and $j_\ell \ne j_{\ell+1}$ cyclically, `main.tex:150`) satisfying Equation (5). Under the literal graph-theoretic reading of "$2k$-cycle" as a *simple* cycle (`Walk.IsCycle` of length $2k$), the backward implication is false for $k \ge 4$ under all standing hypotheses of Section II ($n \ge 3$, $1 \le m < t$, $a_u \in \mathbb{F}_q \setminus \{0\}$), because a closed block path of length $2k \ge 8$ may revisit vertices (for example, traversing a $4$-cycle twice).
   - **Formal counterexample & literal simple-cycle results**:
     - `Papers.arxiv_2608_16761.theorem_2k_cycle_of_isCycle` proves the *forward* direction for literal simple cycles (`Walk.IsCycle` of length $2k$) for every $k \ge 1$.
     - `Papers.arxiv_2608_16761.theorem_6_cycle_iff` proves the literal simple-cycle biconditional for $k = 3$ (length $6$), complementing the $k = 2$ (length $4$) simple-cycle equivalence in Corollary 1 (`corollary_4_cycle_free`).
     - `Papers.arxiv_2608_16761.theorem_2k_cycle_simple_counterexample_k4` (`Papers/arxiv_2608_16761/Defs.lean`) refutes the literal simple-cycle backward implication starting at $k = 4$: for $n = 3$, $m = 1 < t = 2$, $M = 0 \in \mathbb{Z}_3^{2 \times 3}$, and $a_u = 1$ over any field $F$, there is a length-$8$ closed block path satisfying Equation (5), yet every connected component of `(qcParityCheckMatrix a M).tannerGraph` has $5$ vertices ($K_{2,3}$), so no simple $8$-cycle exists.
   - **Formalization**: `Papers.arxiv_2608_16761.theorem_2k_cycle` proves the exact equivalence for *closed non-backtracking alternating walks* of length $2k$ (`Papers.arxiv_2608_16761.IsClosedNonBacktrackingTannerWalk`, each realizing a genuine closed non-backtracking walk of length $2k$ in `(qcParityCheckMatrix a M).tannerGraph` via `IsClosedNonBacktrackingTannerWalk.exists_tannerGraph_walk`), matching Fossorier (2004, Theorem 2.1). All downstream girth-$>4$ and coding-theoretic results (Theorems 2–4, Corollaries 1–2, Lemmas 1–2, Example 1) use $4$-cycle freeness and hold literally without modification.

2. **Lemma 2 (`main.tex:509-568`, `arXiv:2608.16761v1`) — Standing hypotheses $a_i \ne 0$ and $\mathrm{char}(\mathbb{F}_q) \nmid r$**:
   - **Note**: Locally at `main.tex:517`, Lemma 2 writes $a_i \in \mathbb{F}_q$ (dropping $\setminus \{0\}$ from the global definition of $D^{(0)}$ at `main.tex:110` and Remark 1(1) at `main.tex:632`), and in the closing sentence of the proof (`main.tex:567`), asserts that $\mathrm{gfrank}_q(L) = r - 1$ holds *"Whether the characteristic $p$ of field $\mathbb{F}_q$ divides the circulant size $r$ or not"*. Both standing assumptions are required: if $a = 0$ then $L = 0$ has rank $0 \ne r - 1$, and if $p \mid r$ (so $r = 0$ in $\mathbb{F}_q$), the intermediate row-scaling step $R_i \leftarrow r^{-1} R_i$ (`main.tex:531`) is undefined and $(r - 1) a_j = -a_j$ in $\mathbb{F}_q$, making every row of $L$ equal to $(-a_0, \ldots, -a_{r-1})$ so $\mathrm{rank}_{\mathbb{F}_q}(L) = 1 \ne r - 1$ for any odd prime $r \ge 3$ (assuming $a_j \ne 0$).
   - **Formal counterexamples**: `Papers.arxiv_2608_16761.lemma2_rank_matrixL_zero_eq_zero` proves `(matrixL (0 : ZMod r → F)).rank = 0` (`≠ r - 1` for `2 ≤ r`), and `Papers.arxiv_2608_16761.lemma2_rank_matrixL_char_dvd_counterexample` proves that for every odd prime $r \ge 3$, every field $F$ with $(r : F) = 0$, and every $a : \mathbb{Z}_r \to F \setminus \{0\}$, `(matrixL a).rank = 1` and `(matrixL a).rank ≠ r - 1`.
   - **Formalization**: Under the standing assumptions $p \nmid r$ (`main.tex:241`) and $a_i \in \mathbb{F}_q \setminus \{0\}$ (`main.tex:110`), Lemma 2 (`Papers.arxiv_2608_16761.lemma2_rank_matrixL`) and Theorem 4 (`Papers.arxiv_2608_16761.theorem4_eaqecc_from_single_code`) hold as stated.

3. **Theorem 4 (`main.tex:569-571`, `arXiv:2608.16761v1`) — Acyclic Tanner graph at $\ell = 1$ (`egirth = ⊤` vs. `SimpleGraph.girth = 0`)**:
   - **Note**: Theorem 4 assumes $1 \le \ell$ (with $2\ell < r$) and asserts that the Tanner graph of $C = \ker(H)$ has girth $> 4$. When $\ell = 1$, $H$ is a single block-row of $r \times r$ circulant-shift diagonal matrices, so every column of $H$ has weight at most $1$ and `H.tannerGraph` is acyclic (`IsAcyclic`). Its extended girth is `H.tannerGraph.egirth = ⊤ > 4`, whereas Mathlib's `ℕ`-valued `SimpleGraph.girth` totalizes `⊤` to `0`.
   - **Formalization**: `Papers.arxiv_2608_16761.theorem4_eaqecc_from_single_code` states `4 < H.tannerGraph.egirth` unconditionally for all $\ell \ge 1$ (`four_lt_egirth_blockRowSubmatrix`) and `2 ≤ ℓ → 4 < H.tannerGraph.girth` (`four_lt_girth_blockRowSubmatrix`), while `Papers.arxiv_2608_16761.theorem4_ell_one_tannerGraph_acyclic` (`isAcyclic_blockRowSubmatrix_of_subsingleton`) explicitly establishes `H.tannerGraph.IsAcyclic`, `H.tannerGraph.egirth = ⊤`, and `H.tannerGraph.girth = 0` at $\ell = 1$.

## Source & Attribution

- **Title**: *Non-Binary Quasi-Cyclic LDPC Codes with Entanglement Assistance*
- **Author(s)**: Pavan Kumar, Shayan Srinivasa Garani
- **Copyright**: Copyright © 2026 Pavan Kumar, Shayan Srinivasa Garani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16761 (`arXiv:2608.16761v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
