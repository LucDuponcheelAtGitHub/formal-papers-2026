# Online TT-ALS for Streaming Tensor Decomposition with Incremental Orthogonalization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, incremental orthogonalization algorithm, monotonicity and temporal smoothness guarantees, and computational complexity bounds from Hiroki Takeda, Yuto Miyatake, and Daisuke Furihata, *"Online TT-ALS for Streaming Tensor Decomposition with Incremental Orthogonalization"* (`arXiv:2606.31061v1`).

## Formalization Notes

### 1. Single-Slice Right-Orthogonality Boundary Condition ($r_{n-1} = 1$)

- **Source location**: `main.tex`, Section 3.3 (*Orthogonality Constraints*, lines 403–407) and Section 3.4 (*Algorithm Description*, Algorithm 1 line 12, line 468) in `arXiv:2606.31061v1`.
- **Statement in source**: Section 3.3 states that imposing left-orthogonality on $\{\mathcal{G}_i[t]\}_{i=1}^{k-1}$ and right-orthogonality on $\{\mathcal{G}_i[t-1]\}_{i=k+1}^{n-1}$ together with normalizing $\bm{g}_n[t-1]$ implies both
  $$\mathbf{A}_k[t]^\top \mathbf{A}_k[t] = \mathbf{I}_{r_{k-1}} \quad \text{and} \quad \mathbf{B}_k[t-1]\mathbf{B}_k[t-1]^\top = \mathbf{I}_{r_k}$$
  for every $k \in \{1, \dots, n-1\}$. In the single-slice streaming update ($I_n[t-1] = 1$, where $\bm{g}_n[t-1] \in \mathbb{R}^{r_{n-1}}$ is a unit vector), Algorithm 1 line 12 sets $\mathbf{B}_{n-1}[t-1] \leftarrow \bm{g}_n[t-1] \in \mathbb{R}^{r_{n-1} \times 1}$.
- **Note**: Because $\mathbf{B}_{n-1}[t-1] = \bm{g}_n[t-1] \in \mathbb{R}^{r_{n-1} \times 1}$ has only one column, the product $\mathbf{B}_{n-1}[t-1]\mathbf{B}_{n-1}[t-1]^\top = \bm{g}_n[t-1]\bm{g}_n[t-1]^\top \in \mathbb{R}^{r_{n-1} \times r_{n-1}}$ has rank at most $1$. Consequently, $\mathbf{B}_k[t-1]\mathbf{B}_k[t-1]^\top = \mathbf{I}_{r_k}$ holds for all $k \in \{1, \dots, n-1\}$ if and only if $r_{n-1} = 1$ (which matches the standard Tensor Train boundary condition $r_n = 1$ when viewing $\bm{g}_n[t-1] \in \mathbb{R}^{r_{n-1} \times 1 \times 1}$ as the $n$-th core of a single-slice TT decomposition). For $r_{n-1} \ge 2$, $\bm{g}_n[t-1]\bm{g}_n[t-1]^\top \ne \mathbf{I}_{r_{n-1}}$ for every unit vector $\bm{g}_n[t-1]$.
- **Note on Proposition 4.1**: Proposition 4.1 (lines 576–604) explicitly assumes $\mathbf{A}_k[t]^\top \mathbf{A}_k[t] = \mathbf{I}_{r_{k-1}}$ and $\mathbf{B}_k[t-1]\mathbf{B}_k[t-1]^\top = \mathbf{I}_{r_k}$ as hypotheses, and therefore holds unconditionally for all ranks (`Papers.arxiv_2606_31061.localCoreObj_opt_le`).
- **Downstream inheritance in Algorithm 1**: The end-to-end single-step monotonicity theorem `Papers.arxiv_2606_31061.frobeniusNorm_sub_onlineTTALSStep_le_of_last_one` and the end-to-end temporal smoothness theorem `Papers.arxiv_2606_31061.onlineTTALSStep_temporal_smoothness_bound` (in [`AlgorithmAndSmoothness.lean`](Papers/arxiv_2606_31061/AlgorithmAndSmoothness.lean)) inherit this $r_{n-1} = 1$ boundary condition.
- **Formalization artifacts** (in [`OrthogonalityAndLocalSolve.lean`](Papers/arxiv_2606_31061/OrthogonalityAndLocalSolve.lean)):
  - **Counterexample (`r_{n-1} = 2`)**: `Papers.arxiv_2606_31061.not_isOrthonormalCols_transpose_suffixUnfoldMatWithLast_fin_two` proves that for $d = 2$ ($n = 3$ total modes), spatial dimensions $I = (1, 1)$, and TT-ranks $r = (2, 2, 2)$, no unit vector $g \in \mathbb{R}^2$ satisfies $\mathbf{B}_1^\top \in \mathrm{IsOrthonormalCols}$ (i.e., $\mathbf{B}_1 \mathbf{B}_1^\top = \mathbf{I}_2$).
  - **Adjusted formulation (`r_{n-1} = 1`)**: `Papers.arxiv_2606_31061.isOrthonormalCols_transpose_suffixUnfoldMatWithLast_of_last_one` proves $\mathbf{B}_k[t-1]\mathbf{B}_k[t-1]^\top = \mathbf{I}_{r_k}$ for all spatial modes $k$ whenever $r_{n-1} = 1$, $\|\bm{g}_n[t-1]\|_2^2 = 1$, and cores $k+1, \dots, n-1$ are right-orthogonal.

### 2. Column-Orthonormality Dimension in Thin QR (Section 3.4.2)

- **Source location**: `main.tex`, Section 3.4.2 (*Core Update and Left-Orthogonalization*, line 526) in `arXiv:2606.31061v1`.
- **Note**: The source text states that $\mathbf{Q} \in \mathbb{R}^{(r_0 I_1) \times r_1}$ satisfies $\mathbf{Q}^\top \mathbf{Q} = \mathbf{I}_{r_0 I_1}$; its column-orthonormality identity is $\mathbf{Q}^\top \mathbf{Q} = \mathbf{I}_{r_1}$, as formalized by `IsLeftOrthCore` and `thinQR`.

### 3. Explicit Tensor Order Factor $n$ in Complexity Bounds (Section 4.2)

- **Source location**: `main.tex`, Section 4.2 (*Computational Analysis*, lines 649 and 660) in `arXiv:2606.31061v1`.
- **Note**: The source text states the total core-update complexity as $\mathcal{O}(I^{n-1} r + I^{n-2} r^2)$ and the total per-step complexity as $\mathcal{O}(I^{n-1} r + I^{n-2} r^2 + n I r^3)$, treating tensor order $n$ as fixed in the leading spatial term while retaining $n$ explicitly in $n I r^3$. The formalization retains the explicit factor $n$ on $I^{n-1} r$ (giving $\mathcal{O}(n I^{n-1} r + I^{n-2} r^2 + n I r^3)$) in `coreUpdateCost_le`, `onlineTTALSStepCost_le`, and `onlineTTALSStepCost_le_dominant` in [`Complexity.lean`](Papers/arxiv_2606_31061/Complexity.lean).

## Source & Attribution

- **Title**: *Online TT-ALS for Streaming Tensor Decomposition with Incremental Orthogonalization*
- **Author(s)**: Hiroki Takeda, Yuto Miyatake, Daisuke Furihata
- **Copyright**: Copyright © 2026 Hiroki Takeda, Yuto Miyatake, Daisuke Furihata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31061 (`arXiv:2606.31061v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all definitions, algebraic identities, algorithm transitions, propositions, and complexity bounds in Sections 2–4 (Preliminaries through Computational Analysis) of `arXiv:2606.31061v1`, built directly on `TensorTrain.TTDecomposition` and `Matrix.exists_thin_qr_factorization`. Section 5 (Experiments) reports empirical video/synthetic benchmark tables and plots and contains no formal theorem statements.
- **Boundary condition note**: See `## Formalization Notes` for a minor rank-boundary note regarding single-slice right-orthogonality of $\mathbf{B}_{n-1}[t-1] = \bm{g}_n[t-1]$ ($r_{n-1} = 1$ vs. $r_{n-1} \ge 2$).

## Module Map

All declarations live in `namespace Papers.arxiv_2606_31061`:

1. [`Preliminaries.lean`](Papers/arxiv_2606_31061/Preliminaries.lean) (Section 2 & Section 3.1):
   - Mode permutation `(3,2,1)` (`swapFirstThird3`), column-major matricization/folding (`matLeft3`, `foldLeft3`, `matRight3`, `foldRight3`), mode contractions (`contractLastFirst`, `leftContractCore`, `coreContractRight`), and last-mode slice concatenation (`concatLastMode`, `spatialWithLast`).
   - Slice-wise decomposition of the full streaming Frobenius objective (`isGlobalMin_streamingTT_iff_sum_slices`, connecting the full-tensor objective (Eq. 1) and the slice-wise objective (Eq. 2)).
   - Left- and right-orthogonality predicates (`IsLeftOrthCore`, `IsRightOrthCore`), thin QR and LQ factorizations (`thinQR`, `thinLQ`), and concrete `2 × 2` Givens witnesses (`givensCoreWitness`).
2. [`OrthogonalityAndLocalSolve.lean`](Papers/arxiv_2606_31061/OrthogonalityAndLocalSolve.lean) (Section 3.2, Section 3.3, Section 3.4.2 & Proposition 4.1):
   - Prefix and suffix interface unfoldings $\mathbf{A}_k[t]$ (`prefixUnfoldMat`) and $\mathbf{B}_k[t-1]$ (`suffixUnfoldMatWithLast`).
   - Inductive left-orthogonality propagation (`isOrthonormalCols_prefixUnfoldMat`), inductive right-orthogonality propagation under $r_{n-1} = 1$ (`isOrthonormalCols_transpose_suffixUnfoldMatWithLast_of_last_one`), and a rank-`2` counterexample for single-slice $\mathbf{B}_{n-1}[t-1]$ (`not_isOrthonormalCols_transpose_suffixUnfoldMatWithLast_fin_two`).
   - Exact local subproblem equivalence (`frobeniusNorm_sq_sub_spatialWithLast_eq_core3Norm_sq`), stationary normal equations (`localCoreGrad_eq_sub_of_orth`, `localCoreOptUpdate_normal_eq`), final weight vector optimality (`lastWeightOptUpdate`, `sum_sq_sub_mulVec_eq_opt_add_sq`), and **Proposition 4.1** (`localCoreObj_opt_le` and `frobeniusNorm_sub_spatialWithLast_opt_le`).
3. [`AlgorithmAndSmoothness.lean`](Papers/arxiv_2606_31061/AlgorithmAndSmoothness.lean) (Section 3.4 & Proposition 4.2):
   - Phase 1 backward thin-LQ sweep (`normalizeLastStep`, `rightSweepAux`, `rightOrthogonalizeStep`) with exact reconstruction invariance (`rightOrthogonalizeStep_reconstruct`) and right-orthogonality guarantee (`rightOrthogonalizeStep_isRightOrth`).
   - Phases 2–3 forward core update with thin-QR left-orthogonalization and $\mathbf{R}$-propagation (`forwardSingleCoreStep`, `forwardSweepAux`, `onlineTTALSStep`, `onlineTTALSRun`) with step-wise monotonicity (`frobeniusNorm_sub_forwardSingleCoreStep_le`, `frobeniusNorm_sub_onlineTTALSStep_le_of_last_one`).
   - **Proposition 4.2** (Temporal Smoothness Bound: `temporal_smoothness_bound`, `onlineTTALSStep_temporal_smoothness_bound`) and a joint non-vacuity witness on `2 × 2` slices with TT-ranks `(1, 2, 1)` (`witness_onlineTTALSStep_smoothness`).
4. [`Complexity.lean`](Papers/arxiv_2606_31061/Complexity.lean) (Section 4.2):
   - Exact arithmetic operation counts for right-orthogonalization (`rightOrthoCost_le`), left/right interface contractions (`contractionCost_le`), core updates (`coreUpdateCost_le`), and left-orthogonalization (`leftOrthoCost_le`).
   - Total per-step cost bound $\mathcal{O}(I^{n-1} r + I^{n-2} r^2 + n I r^3)$ (`onlineTTALSStepCost_le`), dominant-regime bound $\mathcal{O}(I^{n-1} r)$ for $I \ge r \ge n$ (`onlineTTALSStepCost_le_dominant`), asymptotic improvement over TT-FOA's $\mathcal{O}(I^{n-1} r^2)$ (`onlineTTALSStepCost_lt_ttfoa`), and concrete instantiations at $n = 5, I = 30$.
