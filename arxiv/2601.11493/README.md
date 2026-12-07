# Efficient Error Estimators for Generalized Nyström (`arXiv:2601.11493v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Efficient error estimators for Generalized Nyström* by Lorenzo Lazzarino, Katherine J. Pearce, and Nathaniel Pritchard ([`arXiv:2601.11493v1`](https://arxiv.org/abs/2601.11493)), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

All items below refer to the compiled LaTeX source (`main_r.tex`) of Lorenzo Lazzarino, Katherine J. Pearce, and Nathaniel Pritchard, *Efficient error estimators for Generalized Nyström* (`arXiv:2601.11493v1`), and are verified in Lean 4 under standard Lean axioms.

### 1. Symmetric Nyström Leave-One-Out Replicate Update (Section 2.5, Eq. (2.5))

- **Source statement**: In Section 2.5 (Eq. (2.5)), the leave-one-column-out symmetric Nyström replicate is written as
  $$\widetilde{A}_{-j} = A - \frac{t_j t_j^*}{[H^{-1}]_{j,j}}, \qquad j = 1, \dots, s,$$
  where $H = \Omega^* A \Omega$ and $t_j$ is the $j$-th column of $T = A \Omega H^{-1}$.
- **Note**: The right-hand side subtracts the rank-one downdate from the full matrix $A$ rather than from the rank-$s$ symmetric Nyström approximation $\widetilde{A} = (A\Omega) H^{-1} (A\Omega)^*$. In general, $\widetilde{A}_{-j}$ has rank at most $s - 1$, whereas $A - \frac{t_j t_j^*}{[H^{-1}]_{j,j}}$ differs from $\widetilde{A}_{-j}$ by $A - \widetilde{A}$. Note that $(A - \widetilde{A}_{-j})\omega_j = \frac{t_j}{[H^{-1}]_{j,j}}$ still holds because $(A - \widetilde{A})\omega_j = 0$.
- **Lean counterexample**: `Papers.arxiv_2601_11493.exists_nystrom_raw_replicate_ne` in [`Preliminaries.lean`](Papers/arxiv_2601_11493/Preliminaries.lean) takes the positive-definite matrix $A = \mathrm{diag}(1, 2) \in \mathbb{R}^{2 \times 2}$ (`A.PosDef`) and full-column-rank sketch $\Omega = \begin{bmatrix} 1 \\ 0 \end{bmatrix} \in \mathbb{R}^{2 \times 1}$ (so $H = \Omega^T A \Omega = I_1$ is invertible), giving $\widetilde{A}_{-0} = 0$ whereas $A - \frac{t_0 t_0^T}{[H^{-1}]_{0,0}} = \mathrm{diag}(0, 2) \neq 0$.
- **Formalization**: Replacing $A$ by $\widetilde{A} = \mathrm{nystromSketch}\,A\,\Omega$ gives the exact identity
  $$\widetilde{A}_{-j} = \widetilde{A} - \frac{t_j t_j^*}{[H^{-1}]_{j,j}},$$
  formalized as `Papers.arxiv_2601_11493.nystromLeaveCol_eq_sub_rankOne` in [`Preliminaries.lean`](Papers/arxiv_2601_11493/Preliminaries.lean).

### 2. Missing Outer Square Root in Naive Symmetric Nyström LOO (Section 2.5, Eq. (2.4))

- **Source statement**: In Section 2.5 (Eq. (2.4)), the naive symmetric Nyström leave-one-out estimator is written without an outer square root on the sum:
  $$\textup{LOO} := \frac{1}{\sqrt{s}} \sum_{j=1}^s \left\| \left(A - \widetilde{A}_{-j}\right)\omega_j \right\|_2^2,$$
  and equated in Eq. (2.6) to the Frobenius-norm expression
  $$\textup{LOO}_{\textup{rep}} := \frac{1}{\sqrt{s}} \left\| R H^{-1} \textup{diag}\left\{ \frac{1}{[H^{-1}]_{j,j}} : j = 1, \dots, s \right\} \right\|_F.$$
- **Note**: Because the Frobenius norm in Eq. (2.6) includes a square root over the sum of squared column norms while Eq. (2.4) omits the square root on $\sum_{j=1}^s \|(A - \widetilde{A}_{-j})\omega_j\|_2^2$, the two formulas differ whenever $\sum_{j=1}^s \|(A - \widetilde{A}_{-j})\omega_j\|_2^2 \notin \{0, 1\}$ (consistent also with Eq. (3.1), Eq. (3.2), and Eq. (3.14), all of which carry $(\cdots)^{1/2}$).
- **Lean counterexample**: `Papers.arxiv_2601_11493.exists_nystrom_unrooted_naiveLOO_ne` in [`Preliminaries.lean`](Papers/arxiv_2601_11493/Preliminaries.lean) takes $A = [2] \in \mathbb{R}^{1 \times 1}$ (`A.PosDef`) and $\Omega = I_1$ (with QR factors $Q = I_1, R = 2 I_1$), where the unrooted expression evaluates to $4$ whereas $\textup{LOO}_{\textup{rep}}$ evaluates to $2$.
- **Formalization**: Defining `nystromNaiveLOO` with the outer square root,
  $$\textup{LOO} := \frac{1}{\sqrt{s}} \left( \sum_{j=1}^s \left\| \left(A - \widetilde{A}_{-j}\right)\omega_j \right\|_2^2 \right)^{1/2},$$
  restores exact equality with `nystromReplicateLOO` (`Papers.arxiv_2601_11493.nystromNaiveLOO_eq_replicateLOO` in [`Preliminaries.lean`](Papers/arxiv_2601_11493/Preliminaries.lean)).

### 3. Invertibility of $(s-1) \times (s-1)$ Submatrices in Fast LPO and LTO (Section 3.1, Eqs. (3.3), (3.5), (3.6), (3.13))

- **Source statement**: Throughout Section 3.1 (paragraphs *Leave-Pair-out (LPO) replicate formula* and *Leave-Twins-out (LTO) replicate formula*), under the standing assumption that the square core matrix $H = \Phi^* A \Omega \in \mathbb{F}^{s \times s}$ has full rank (is invertible), the paper applies Banachiewicz block inversion (Eq. (3.5)) to $H_{-s,-s}$ and rank-one downdate (Eq. (3.6), analogously $H_{-\ell,-j}$) to equate the naive LPO and LTO estimators (Eqs. (3.1) and (3.2)) with the fast reciprocal formulas (Eqs. (3.3) and (3.13)):
  $$\textup{LPO}_{\textup{fast}} = \frac{1}{s} \left( \sum_{j,\ell=1}^s \left| \frac{1}{[H^{-1}]_{j,\ell}} \right|^2 \right)^{1/2}, \qquad \textup{LTO}_{\textup{fast}} = \frac{1}{\sqrt{s}} \left( \sum_{j=1}^s \left| \frac{1}{[H^{-1}]_{j,j}} \right|^2 \right)^{1/2}.$$
- **Note**: Invertibility of $H$ alone does not guarantee that every $(s - 1) \times (s - 1)$ submatrix $H_{-\ell,-j}$ is invertible—equivalently (as proved in `isUnit_dropRowCol_iff_inv_apply_ne_zero`), that every entry $[H^{-1}]_{j,\ell}$ of $H^{-1}$ is nonzero. When some $[H^{-1}]_{j,\ell} = 0$, the corresponding submatrix $H_{-\ell,-j}$ is singular, so the rank-one inverse downdate fails and the reciprocal $[H^{-1}]_{j,\ell}^{-1}$ is undefined.
- **Lean counterexamples**:
  1. `Papers.arxiv_2601_11493.exists_invertible_naiveLTO_ne_fastLTO_and_naiveLPO_ne_fastLPO` in [`LeavePairAndTwinsOut.lean`](Papers/arxiv_2601_11493/LeavePairAndTwinsOut.lean) takes the symmetric invertible matrix $A = \begin{bmatrix} 1 & 1 \\ 1 & 0 \end{bmatrix} \in \mathbb{R}^{2 \times 2}$ and $\Omega = \Phi = I_2$. All of $A, \Omega, \Phi$, and $H = A$ are invertible, yet $H^{-1} = \begin{bmatrix} 0 & 1 \\ 1 & -1 \end{bmatrix}$ satisfies $[H^{-1}]_{0,0} = 0$. The naive LTO and LPO estimators equal $1$, whereas the fast formulas evaluate (under $0^{-1} = 0$) to $\sqrt{1/2} \neq 1$ and $\frac{\sqrt{3}}{2} \neq 1$, respectively.
  2. `Papers.arxiv_2601_11493.exists_invertible_diag_nonzero_naiveLPO_ne_fastLPO` in [`LeavePairAndTwinsOut.lean`](Papers/arxiv_2601_11493/LeavePairAndTwinsOut.lean) takes $A = \Phi = I_2$ and $\Omega = \begin{bmatrix} 1 & 0 \\ 5 & 1 \end{bmatrix} \in \mathbb{R}^{2 \times 2}$. Here $H = \Omega$ is invertible and every diagonal entry $[H^{-1}]_{j,j} = 1$ is nonzero (so $\textup{LTO}_{\textup{naive}} = \textup{LTO}_{\textup{fast}}$ holds), yet $[H^{-1}]_{0,1} = 0$, causing $\textup{LPO}_{\textup{naive}} = \frac{13}{5} \neq \frac{1}{2}\sqrt{\frac{51}{25}} = \textup{LPO}_{\textup{fast}}$.
- **Formalization**: Assuming `IsUnit H` together with `∀ j ℓ, (H⁻¹) j ℓ ≠ 0` (equivalently, every $(s - 1) \times (s - 1)$ submatrix `dropRowCol H ℓ j` has bijective `mulVec` action) yields `naiveLPO A Ω Φ = fastLPO H = fastLPOFrob H` (`naiveLPO_eq_fastLPO`, `naiveLPO_eq_fastLPO_of_isUnit_dropRowCol`); assuming `IsUnit H` together with `∀ j, (H⁻¹) j j ≠ 0` (equivalently, `∀ j, IsUnit (dropRowCol H j j)`) yields `naiveLTO A Ω Φ = fastLTO H = fastLTOFrob H` (`naiveLTO_eq_fastLTO`, `naiveLTO_eq_fastLTO_of_isUnit_dropRowCol`). Note also that in Section 4 (Chan matrix experiment), coordinate sketches $\Omega = \Phi = I_n$ ($n \ge 2$) satisfy `[H⁻¹] j j = 1 ≠ 0` for all $j$ while `[H⁻¹] 1 0 = 0` (`chanMatrix_identity_sketch_inv_lower_zero` in [`LeaveRightOutAndExperiments.lean`](Papers/arxiv_2601_11493/LeaveRightOutAndExperiments.lean)), explaining why LTO is applicable on coordinate sketches of upper-triangular matrices while LPO requires sketches for which $H^{-1}$ has no zero entries.

## Source & Attribution

- **Title**: *Efficient error estimators for Generalized Nyström*
- **Author(s)**: Lorenzo Lazzarino, Katherine J. Pearce, Nathaniel Pritchard
- **Copyright**: Copyright © 2026 Lorenzo Lazzarino, Katherine J. Pearce, Nathaniel Pritchard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.11493 (`arXiv:2601.11493v1`, submitted 2026-01-16; arXiv `math.NA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all matrix constructions, algebraic downdate identities, oblique projection properties, estimator equivalences, and discrete experiment operator models in `arXiv:2601.11493v1` over `ℝ` and `ℂ` (`[RCLike 𝕜]`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

- **Preliminaries & Epperly–Tropp Symmetric Nyström LOO (Sections 2.1–2.5)**:
  - Submatrix deletions (`dropCol`, `dropRow`, `dropRowCol`), orthogonal-complement coordinate masks (`colMask`), entrywise Schur complements (`entrySchurComplement`), thin rectangular QR factorizations (`exists_qr_decomposition`), square unitary SVDs (`exists_square_svd`), and rectangular ordered thin real SVDs (`exists_rectangular_svd`).
  - Symmetric Nyström sketch approximation (`nystromSketch`), block Schur-complement residual identity (`sub_nystromSketch_fromBlocks`), positive definiteness and diagonal inverse positivity under positive-definite matrices (`pos_re_diag_inv_of_posDef`), rank-one replicate downdate (`nystromLeaveCol_eq_sub_rankOne`), column-residual evaluation (`sub_nystromLeaveCol_mulVec`), and the QR-based equivalence `nystromNaiveLOO_eq_replicateLOO` (Section 2.5, Eqs. (2.4)–(2.6)).
  - Constructive disproofs of two typographical discrepancies in Section 2.5 (Eqs. (2.4) and (2.5): `exists_nystrom_raw_replicate_ne` and `exists_nystrom_unrooted_naiveLOO_ne`).
- **Leave-Pair-Out (LPO) and Leave-Twins-Out (LTO) Estimators (Section 3.1, Eqs. (3.1)–(3.13))**:
  - Leave-pair-out approximation `genNystromLeavePair`, naive estimators `naiveLPO` and `naiveLTO`, fast reciprocal formulas `fastLPO` and `fastLTO`, Frobenius-norm matrix forms `fastLPOFrob` and `fastLTOFrob`, and exact norm identities `fastLPO_eq_fastLPOFrob` and `fastLTO_eq_fastLTOFrob`.
  - $2 \times 2$ Banachiewicz block inversion (`banachiewicz_inv_fromBlocks`), arbitrary-index $(\ell, j)$ rank-one inverse downdate (`inv_sub_rankOne_eq_dropRowCol_inv`), submatrix invertibility equivalence `isUnit_dropRowCol_iff_inv_apply_ne_zero` (`(H⁻¹) j ℓ ≠ 0`), diagonal and last-index specializations (`inv_sub_rankOne_diag`, `inv_sub_rankOne_last`), replicate downdate `genNystromLeavePair_eq_sub_rankOne`, oblique projection identities (`obliqueProj_mul_self`, `obliqueProj_mul_right_sketch_of_mulVec_injective`, `sub_obliqueProj_mulVec_sketch_col`), and exact equivalences `naiveLPO_eq_fastLPO`, `naiveLPO_eq_fastLPOFrob`, `naiveLTO_eq_fastLTO`, and `naiveLTO_eq_fastLTOFrob`.
  - Constructive counterexamples showing that invertibility of `H = Φᴴ * A * Ω` alone does not prevent zero entries in `H⁻¹` (singular `(s - 1) × (s - 1)` submatrices), refuting `naiveLTO = fastLTO` and `naiveLPO = fastLPO` without nonvanishing inverse entries (`exists_invertible_naiveLTO_ne_fastLTO_and_naiveLPO_ne_fastLPO` and `exists_invertible_diag_nonzero_naiveLPO_ne_fastLPO`).
- **Leave-Right-Out (LRO) Estimator & Discrepant Regime (Section 3.2, Eqs. (3.14)–(3.22))**:
  - Reuses `Matrix.genNystromApprox`, `Matrix.genNystromLeaveCol`, `Matrix.naiveLRO`, `Matrix.fastLRO`, `Matrix.pos_re_diag_inv_gram_of_mulVec_injective`, and `Matrix.naiveLRO_eq_fastLRO` from `PaperLib.NumericalAnalysis.LinearAlgebra.GeneralizedNystrom`.
  - Formalizes the Frobenius-norm fast LRO formula `fastLROFrob` (`fastLRO_eq_fastLROFrob`, `naiveLRO_eq_fastLROFrob`), the row-dimension inequality `le_card_rows_of_mulVec_injective` (`s ≤ r`), rank-one Gram inverse and Moore–Penrose pseudoinverse downdates (`gram_inv_sub_rankOne_eq_dropCol_gram_inv`, `pinv_sub_rankOne_eq_dropCol_pinv`), the rank-one replicate downdate `genNystromLeaveCol_eq_sub_rankOne`, and the single-column residual norm identity `norm_sq_sub_genNystromLeaveCol_mulVec`.
- **Numerical Experiment Operator Models & Witnesses (Section 4, Eqs. (4.1)–(4.2))**:
  - Exponentially decaying singular-value matrices (`expDecaySingularValue`, `expDecayMatrix`), exact singular-value identification (`singularValues_expDecayMatrix`), and squared Frobenius norm (`frobenius_norm_sq_expDecayMatrix`).
  - Upper-unitriangular Chan matrices (`chanMatrix`), upper triangularity, unit determinant (`det_chanMatrix`), explicit closed-form inverse (`inv_chanMatrix`), squared Frobenius norm (`frobenius_norm_sq_chanMatrix`), and coordinate-sketch zero off-diagonal inverse entry (`chanMatrix_identity_sketch_inv_lower_zero`).
  - Centered finite-difference 1D and 2D Dirichlet advection-diffusion discretizations (`advectionDiffusion1D`, `advectionDiffusion2D`), adjoint transpose identities (`transpose_advectionDiffusion1D`, `transpose_advectionDiffusion2D`), non-symmetry (`not_isSymm_advectionDiffusion2D`), strict quadratic-form coercivity and unconditional invertibility (`dotProduct_advectionDiffusion2D_mulVec_pos`, `isUnit_advectionDiffusion2D`, including the $18 \times 18$ grid $324 \times 324$ operator `advectionDiffusion2D_grid18_nonSymm_isUnit`), positive definiteness of the pure-diffusion part (`posDef_symmPart_advectionDiffusion2D`), and joint non-vacuity witnesses for LPO, LTO, and LRO across all three matrix families.

See `## Formalization Notes` for statement discrepancies identified and constructively disproved during formalization.

## Module Organization

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root umbrella | [`Papers.arxiv_2601_11493`](Papers/arxiv_2601_11493/) | Publicly exports all paper submodules |
| Section 2 | [`Preliminaries`](Papers/arxiv_2601_11493/Preliminaries.lean) | `dropCol`, `dropRow`, `dropRowCol`, `colMask`, `entrySchurComplement`, `exists_qr_decomposition`, `exists_square_svd`, `exists_rectangular_svd`, `nystromSketch`, `nystromLeaveCol`, `sub_nystromSketch_fromBlocks`, `pos_re_diag_inv_of_posDef`, `nystromLeaveCol_eq_sub_rankOne`, `sub_nystromLeaveCol_mulVec`, `nystromNaiveLOO`, `nystromReplicateLOO`, `nystromNaiveLOO_eq_replicateLOO`, `exists_nystrom_raw_replicate_ne`, `exists_nystrom_unrooted_naiveLOO_ne` |
| Section 3.1 | [`LeavePairAndTwinsOut`](Papers/arxiv_2601_11493/LeavePairAndTwinsOut.lean) | `genNystromLeavePair`, `naiveLPO`, `naiveLTO`, `fastLPO`, `fastLPOFrob`, `fastLTO`, `fastLTOFrob`, `banachiewicz_inv_fromBlocks`, `inv_sub_rankOne_eq_dropRowCol_inv`, `isUnit_dropRowCol_iff_inv_apply_ne_zero`, `genNystromLeavePair_eq_sub_rankOne`, `obliqueProj`, `naiveLPO_eq_fastLPO`, `naiveLPO_eq_fastLPOFrob`, `naiveLTO_eq_fastLTO`, `naiveLTO_eq_fastLTOFrob`, `exists_invertible_naiveLTO_ne_fastLTO_and_naiveLPO_ne_fastLPO`, `exists_invertible_diag_nonzero_naiveLPO_ne_fastLPO` |
| Sections 3.2 & 4 | [`LeaveRightOutAndExperiments`](Papers/arxiv_2601_11493/LeaveRightOutAndExperiments.lean) | `fastLROFrob`, `fastLRO_eq_fastLROFrob`, `naiveLRO_eq_fastLROFrob`, `gram_inv_sub_rankOne_eq_dropCol_gram_inv`, `pinv_sub_rankOne_eq_dropCol_pinv`, `genNystromLeaveCol_eq_sub_rankOne`, `norm_sq_sub_genNystromLeaveCol_mulVec`, `expDecayMatrix`, `singularValues_expDecayMatrix`, `chanMatrix`, `inv_chanMatrix`, `frobenius_norm_sq_chanMatrix`, `advectionDiffusion1D`, `advectionDiffusion2D`, `transpose_advectionDiffusion2D`, `isUnit_advectionDiffusion2D` |
| Section 4 (joint) | [`JointWitnesses`](Papers/arxiv_2601_11493/JointWitnesses.lean) | `exists_joint_lpo_lto_lro_expDecay_fin_two`, `exists_joint_lpo_lto_lro_chanMatrix_fin_three`, `exists_joint_lpo_lto_lro_advectionDiffusion2D_fin_two`, `advectionDiffusion2D_grid18_nonSymm_isUnit` |
