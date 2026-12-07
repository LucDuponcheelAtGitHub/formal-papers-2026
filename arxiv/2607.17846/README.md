# Structural Properties of the Köthe Dual of the Matricial Bloch Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Liviu-Gabriel Marcoci's paper *"Structural Properties of the Köthe
Dual of the Matricial Bloch Space"* (`arXiv:2607.17846v1`, compiled source `main-v3__2_.tex`).

## Formalization Notes

**Source paper**: Liviu-Gabriel Marcoci, *Structural Properties of the Köthe Dual of the Matricial Bloch Space*, [`arXiv:2607.17846v1`](https://arxiv.org/abs/2607.17846) (compiled source `main-v3__2_.tex`).

None.

## Source & Attribution

- **Title**: *Structural Properties of the Köthe Dual of the Matricial Bloch Space*
- **Author(s)**: Liviu-Gabriel Marcoci
- **Copyright**: Copyright © 2026 Liviu-Gabriel Marcoci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.17846 (`arXiv:2607.17846v1`, compiled source `main-v3__2_.tex`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and remarks in Sections 1–5 of the
paper — together with the Banach space structure on $\mathcal{B}(D, \ell_2)$ (Section 2) and the
closed-graph finiteness of the Köthe-dual operator norm $\|A\|_K$ on $\mathcal{B}(D, \ell_2)^K$
(Section 6, Problem 6.3) — are formalized and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Section 6 poses three open mathematical questions
(an intrinsic characterization of $\mathcal{B}(D, \ell_2)^K$, explicit solid cores and Köthe duals
for related spaces, and Banach-space isomorphism / optimal constants; the closed-graph finiteness
statement inside Problem 6.3 is formalized here).

## Module Structure and Source Correspondence

* `Papers.arxiv_2607_17846.Preliminaries` (`Papers/arxiv_2607_17846/Preliminaries.lean`),
  re-exporting four Section 2 modules:
  * `Papers.arxiv_2607_17846.Preliminaries.Operators`: $\ell_2(\mathbb{N}^+)$, bounded operator
    representation, upper-triangular matrices (`UpperTriMatrix`), diagonals (`diagMat`, `diagEntry`),
    row/column sequences (`rowSeq`, `colSeq`), Schur product (`schurMul`), `MOne`, diagonal
    operator and trace-class norms (`diagOpENorm`, `diagTraceENorm`), and compactness criteria.
  * `Papers.arxiv_2607_17846.Preliminaries.MixedNorms`: dyadic blocks `dyadicBlock`, scalar
    mixed-norm spaces $\ell(2,1)$ and $\ell_0(2,1)$, matrix spaces $\mathcal{M}_{S_1}(2,1)$ (`MS1`),
    $\mathcal{M}_\infty(2,1)$ (`MInf`), $\mathcal{R}(2,1)$ (`R21`), $\mathcal{C}(2,1)$ (`C21`),
    Minkowski comparison (`ms1ENorm_le_r21ENorm`, `ms1ENorm_le_c21ENorm`), and Köthe duals
    (`kotheDual`).
  * `Papers.arxiv_2607_17846.Preliminaries.Bloch`: diagonal projections
    (`diagProjOp_opNorm_le`, Lemma 2.4), matricial Bloch space $\mathcal{B}(D, \ell_2)$
    (`MatricialBloch`), little Bloch space $\mathcal{B}_{0,c}(D, \ell_2)$ (`LittleMatricialBloch`),
    and uniform coefficient/dyadic estimates (`norm_diagEntry_le_exp_mul_blochNorm`,
    `sqrt_sum_dyadicBlock_rowSeq_le`, `sqrt_sum_dyadicBlock_colSeq_le`, Lemma 2.5).
  * `Papers.arxiv_2607_17846.Preliminaries.Toeplitz`: scalar $H^\infty(D)$ (`IsHInfty`,
    `hInftyENorm`, `hInftyNorm`) and Bloch space $\mathcal{B}$ (`IsScalarBloch`, `scalarBlochENorm`,
    `scalarBlochNorm`), upper-triangular Toeplitz matrices (`toeplitzOfFun`, `toeplitzMatrix`), and
    isometric embeddings (`toeplitzOfFun_representsOp_of_isHInfty`,
    `opENorm_toeplitzOfFun_eq_hInftyENorm`, `blochNorm_toeplitzOfFun_eq_scalarBlochNorm`, Lemma 2.6).
* `Papers.arxiv_2607_17846.Failure` (`Papers/arxiv_2607_17846/Failure.lean`, Section 3 & Theorem A):
  * `mInf_not_subset_kotheDual_matricialBloch`: Proposition 3.1 ($\mathcal{M}_\infty(2,1)
    \not\subset \mathcal{B}(D, \ell_2)^K$).
  * `dichotomy_part_i`, `dichotomy_part_ii`, `dichotomy_part_iii`, `placement_dichotomy`:
    Theorem 3.2 (explicit placement dichotomy for $A^{(1)}$ and $A^{(2)}$).
  * `no_diagonal_description`, `ms1_not_subset_kotheDual_matricialBloch`, `theorem_A`:
    Corollary 3.3 and Theorem A (impossibility of any permutation-invariant diagonal description of
    $\mathcal{B}(D, \ell_2)^K$).
  * `diagSchattenENorm_dichotomyA1`, `not_mSchatten_subset_kotheDual_matricialBloch`: Remark 3.4
    (failure across all Schatten norms $S_p$, $0 < p \le \infty$).
  * `littleBloch_dichotomy`, `ms1_not_subset_kotheDual_littleMatricialBloch`: Remark 3.5 (transfer
    of the placement dichotomy to $\mathcal{B}_{0,c}(D, \ell_2)$ via $\widetilde{A}$,
    $\widetilde{A}^{(2)}$, and $\widetilde{B}$).
* `Papers.arxiv_2607_17846.Sufficient` (`Papers/arxiv_2607_17846/Sufficient.lean`, Section 4):
  * `sufficient_kotheDual`, `mOneENorm_schurMul_le_r21ENorm_mul_blochENorm`,
    `mOneENorm_schurMul_le_c21ENorm_mul_blochENorm`: Theorem 4.1 (row/column sufficiency
    $\mathcal{R}(2,1) + \mathcal{C}(2,1) \subset \mathcal{B}(D, \ell_2)^K$ with bound $16$).
  * `mOne_le_r21_inf_c21`, `mOne_le_kotheDual_matricialBloch`: Corollary 4.2 ($\mathcal{M}_1
    \subset \mathcal{R}(2,1) \cap \mathcal{C}(2,1) \subset \mathcal{B}(D, \ell_2)^K$).
  * `incomparable_row_col`: Proposition 4.3 (incomparability of $\mathcal{R}(2,1)$ and
    $\mathcal{C}(2,1)$ and strictness inside $\mathcal{B}(D, \ell_2)^K$).
* `Papers.arxiv_2607_17846.Necessary.BlockMajorants` (`Papers/arxiv_2607_17846/Necessary/BlockMajorants.lean`):
  * `scalarBlochNorm_sum_block_poly_le`: Lemma 5.1 (Bloch norm bound $78 M$ for dyadic polynomial
    blocks).
  * `exists_analyticMajorant_dyadic`: Lemma 5.2 (band-limited analytic polynomial majorants via
    the de Leeuw–Kahane–Katznelson / Kislyakov majorant theorem).
* `Papers.arxiv_2607_17846.Necessary.BanachDual` (`Papers/arxiv_2607_17846/Necessary/BanachDual.lean`):
  * `MatricialBlochSpace`: complex Banach space structure (`NormedAddCommGroup`, `NormedSpace`,
    `CompleteSpace`) on $\mathcal{B}(D, \ell_2)$.
  * `kotheDualENorm`, `kotheDualNorm`, `kotheDualENorm_lt_top_of_mem_kotheDual`: Köthe-dual
    operator norm $\|A\|_K$ and closed-graph finiteness on $\mathcal{B}(D, \ell_2)^K$.
* `Papers.arxiv_2607_17846.Necessary` (`Papers/arxiv_2607_17846/Necessary.lean`, Section 5,
  Theorem B & Theorem C):
  * `IsToeplitz`, `sigmaENorm`, `sigmaNorm`, `toeplitz_test_iff_mem_ms1`, `theorem_C`:
    Theorem 5.3 and Theorem C (Toeplitz-test characterization of $\mathcal{M}_{S_1}(2,1)$ and
    two-sided equivalence $\sigma(A) \le 16 \|A\|_{\mathcal{M}_{S_1}(2,1)}$,
    $\|A\|_{\mathcal{M}_{S_1}(2,1)} \le 1170000\,\sigma(A)$).
  * `kotheDual_matricialBloch_lt_ms1`: Theorem 5.4 ($\mathcal{B}(D, \ell_2)^K \subsetneq
    \mathcal{M}_{S_1}(2,1)$).
  * `sandwich_cor`, `theorem_B`: Corollary 5.5 and Theorem B (two-sided quantitative sandwich
    $\mathcal{R}(2,1) + \mathcal{C}(2,1) \subset \mathcal{B}(D, \ell_2)^K \subsetneq
    \mathcal{M}_{S_1}(2,1)$).
  * `eq_zero_of_isToeplitz_of_mem_kotheDual`, `toeplitz_vs_full_kotheDual`: Remarks 5.6 and 5.7.
* `Papers.arxiv_2607_17846.Umbrella` (`Papers/arxiv_2607_17846/Umbrella.lean`): paper root umbrella
  re-exporting all project modules and exposing `main_theorems_A_B_C`.
