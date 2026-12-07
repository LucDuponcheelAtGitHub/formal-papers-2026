# Efficient Tensor Bases for Pairwise Comparisons (`arXiv:2608.25923v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Efficient tensor bases for pairwise comparisons*
- **Author(s)**: Konrad Kułakowski, Ryszard Smarzewski
- **Copyright**: Copyright © 2026 Konrad Kułakowski, Ryszard Smarzewski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.25923 (`arXiv:2608.25923v1`); arXiv cs.CE (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Mathematical Scope

This directory contains a complete formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of `arXiv:2608.25923v1` by Konrad Kułakowski and Ryszard
Smarzewski. Every definition, problem, lemma, proposition, theorem, corollary, remark, and concrete
example across Sections 1–9 of the paper is proved under standard Lean axioms inside
`namespace Papers.arxiv_2608_25923`, with no external axiom extensions or unformalized sections.

1. **Tensor Algebra of Consistent Matrices (`TensorAlgebra.lean`, Section 3 & Section 5 subspaces)**:
   Formalizes the outer tensor product $x \otimes y = x y^T$ (`Matrix.vecMulVec`), tensor sum
   $x \oplus y$, tensor quotient $x \oslash x = [x_i / x_j]$ (`Matrix.ratioMatrix`), tensor
   difference $y \ominus y = [y_i - y_j]$, Hadamard product (`Matrix.hadamard`) and quotient, the
   multiplicative group $\mathcal{M}_n$ of positive reciprocal pairwise comparison (PC) matrices
   (`IsPCMatrix`, backed by `Matrix.IsPositiveReciprocal`), its consistent subgroup $\mathcal{C}_n$
   (`IsConsistentMatrix`, backed by `Matrix.IsMultiplicativelyConsistent`), the additive group
   $\mathcal{S}_n$ of skew-symmetric matrices (`IsSkewSymmMatrix`, backed by `skewAdjoint`), its
   additively consistent subspace $\mathcal{A}_n$ (`IsAddConsistentMatrix`), equivalence of
   ordered-triple ($1 \le i < k < j \le n$) and full transitivity, priority vector uniqueness up to
   multiplicative and additive constants, submodules `skewSymmSubmodule`
   ($\dim_{\mathbb{R}} \mathcal{S}_n = \frac{1}{2} n(n - 1)$) and `addConsistentSubmodule`, and
   the entrywise logarithmic/exponential group isomorphisms between $(\mathcal{M}_n, \cdot)$ and
   $(\mathcal{S}_n, +)$ and between $(\mathcal{C}_n, \cdot)$ and $(\mathcal{A}_n, +)$.
2. **Consistent Approximation and Weighted Frobenius Projections (`ConsistentApprox.lean`, Sections 4–5 & 7)**:
   Proves that $\mathcal{C}_n$ is closed in $\mathbb{R}^{n \times n}$ and that a best consistent
   approximation $\hat{x} \oslash \hat{x} \in \mathcal{C}_n$ exists for every $M \in \mathcal{M}_n$
   in any positive-definite matrix norm (Theorem 4.1),
   proves the Collatz–Wielandt variational characterization $\lambda_{\max}(A) = \min_{x > 0}
   r_A(x)$ and uniqueness of the Perron root (Remark 2), proves additive consistent approximation
   existence in any norm and uniqueness under strict convexity (Problem 4.2),
   formalizes the weighted Frobenius inner product $\langle X, Y \rangle_{F(\varrho)}$ and
   two-sided diagonal scaling $S_{\mathrm{scale}} \cdot M = D M D$ bridged to
   `Matrix.frobeniusNormedAddCommGroup`, proves that the weighted row-mean operator
   $\mathcal{P}_{\mathcal{A}}$ is the unique orthogonal projection of $\mathcal{S}_n$ onto
   $\mathcal{A}_n$ (Lemma 5.1), proves that the generalized geometric-mean
   priority vector uniquely solves the logarithmic least-squares approximation problem for
   $M \in \mathcal{M}_n$ (Theorem 4.2), and formalizes the
   multiplicative PC projection $\mathcal{P}_{\mathcal{C}} M = \exp(\mathcal{P}_{\mathcal{A}}(\ln M))$
   (Definition 1 and Lemma 7.1).
3. **Minimal-Support and Orthogonal Tensor Bases of $\mathcal{A}_n$ (`TensorBasis.lean`, `OrthogonalBasis.lean`, Sections 1–2 & 5–7)**:
   Constructs the minimal-support tensor basis $A_k = e_k \otimes e - e \otimes e_k = e_k \ominus e_k$
   ($k = 1, \dots, n - 1$) of $\mathcal{A}_n$, proves the row-mean basis expansion
   $A = \sum_{k=1}^{n-1} (y_k - y_n) A_k$, linear independence, and
   $\dim_{\mathbb{R}} \mathcal{A}_n = n - 1$ (Theorem 5.2), compares $|\mathrm{supp}(A_k)| = 2n - 2$
   (Remark 3) with $|\mathrm{supp}(\hat{A}_k)| = 2k(n - k)$ for the
   Koczkodaj–Orłowski basis $\hat{A}_k$ (Section 2), computes the Gram inner products of $\{A_k\}$
   (Lemma 6.1), proves that the explicit tensor vectors
   $x^k_1 = \dots = x^k_{k-1} = \frac{1}{n - k + 1}$, $x^k_k = 1$,
   $x^k_{k+1} = \dots = x^k_n = 0$ produce the Gram–Schmidt orthogonal basis
   $B_k = x^k \ominus x^k$ of $\mathcal{A}_n$ solving Problem 1.1 (Lemma 6.2 and Theorem 6.3),
   derives the closed-form orthogonal projection expansion of $\mathcal{P}_{\mathcal{A}} S$
   (Corollary 6.4), verifies Examples 1–3 ($n = 3, 4$), and
   proves the inner-power orthogonal windowing decomposition
   $\mathcal{P}_{\mathcal{C}} M = \prod_{k=1}^{n-1} [M, B_k]^{\frac{n - k + 1}{2n(n - k)} B_k}$
   (Theorem 7.2).
4. **Saaty and SVD Windowing of PC Matrices (`SaatyWindowing.lean`, `SvdWindowing.lean`, Sections 8–9)**:
   Formalizes Saaty's Perron-eigenvector projection $\mathcal{R}_{\mathcal{C}} M = x^+ \oslash x^+$
   (Remark 4, Definition 2), its collapse on
   positive row-stochastic matrices backed by Mathlib's `Matrix.rowStochastic` (Example 4), its
   Hadamard quotient factorization $\mathcal{R}_{\mathcal{C}} M = (\lambda_{\max}^{-1} M) / P$ by
   a positive row-stochastic matrix $P$ (Proposition 8.1), the collapse of
   $\mathcal{P}_{\mathcal{C}}$ on multiplicatively stochastic matrices (Example 5), the
   Perron-weighted PC projection (Remark 5), the SVD projection
   $\mathcal{T}_{\mathcal{C}} M = u_1 \oslash u_1$ (Definition 3),
   coincidence $\mathcal{T}_{\mathcal{C}} M = \mathcal{R}_{\mathcal{C}} M$ on normal positive
   matrices via Mathlib's `IsStarNormal` (Example 6), doubly stochastic
   collapse via Mathlib's `doublyStochastic` and transpose non-collapse (Example 7),
   the rank-one Frobenius Eckart–Young–Mirsky approximation theorem for
   arbitrary matrices (`svdRankOneApprox`) and for $\mathcal{T}_{\mathcal{G}} M = \sigma_1 u_1
   \otimes v_1$ over $\mathcal{G}_n$ (Theorem 9.1), characteristic polynomial identity and
   coincidence $\mathcal{T}_{\mathcal{C}}(a \otimes b) = \mathcal{R}_{\mathcal{C}}(a \otimes b) =
   a \oslash a$ on $\mathcal{G}_n$ (Lemma 9.3), and the composite
   projection factorizations $\mathcal{T}_{\mathcal{C}} M =
   \mathcal{P}_{\mathcal{C}}(\mathcal{T}_{\mathcal{G}} M) =
   \mathcal{R}_{\mathcal{C}}(\mathcal{T}_{\mathcal{G}} M) = u_1 \oslash u_1$ (Theorem 9.2
   and Theorem 9.4).

---

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (Introduction, Problem 1.1) | `Papers/arxiv_2608_25923/OrthogonalBasis.lean` | `span_orthBasisMatrix_prefix_eq`, `linearIndependent_orthBasisMatrix`, `span_orthBasisMatrix_eq_addConsistentSubmodule`, `orthAddConsistentBasis`, `problem_1_1_solution` |
| Section 2 (Main results, Koczkodaj–Orłowski basis) | `Papers/arxiv_2608_25923/TensorBasis.lean` | `koczkodajBasisMatrix`, `isAddConsistentMatrix_koczkodajBasisMatrix`, `card_matrixSupport_koczkodajBasisMatrix`, `basisMatrix_eq_koczkodajBasisMatrix_sub`, `koczkodajAddConsistentBasis` |
| Section 3 (Tensor notation of consistent matrices) | `Papers/arxiv_2608_25923/TensorAlgebra.lean` | `onesVec`, `tensorProd`, `tensorSum`, `tensorQuot`, `tensorDiff`, `hadamardMul`, `hadamardDiv`, `tensorProd_mulVec`, `tensorSum_mulVec`, `IsPCMatrix`, `IsConsistentMatrix`, `isConsistentMatrix_iff_ordered_triples`, `isConsistentMatrix_iff_exists_tensorQuot`, `IsSkewSymmMatrix`, `IsAddConsistentMatrix`, `isAddConsistentMatrix_iff_ordered_triples`, `isAddConsistentMatrix_iff_exists_tensorDiff`, `skewSymmSubmodule`, `addConsistentSubmodule`, `finrank_skewSymmSubmodule`, `matrixLog`, `matrixExp` |
| Section 4 (Consistent approximation of PC matrices, Theorem 4.1, Remark 2, Problem 4.2, Theorem 4.2) | `Papers/arxiv_2608_25923/ConsistentApprox.lean` | `distToConsistent`, `isClosed_setOf_isConsistentMatrix`, `exists_best_consistent_approx_of_seminorm`, `exists_best_consistent_approx_of_normedSpace`, `exists_best_consistent_approx`, `collatzWielandtRatio`, `collatzWielandtRatio_eq_sInf`, `tensorQuot_eq_perronVec_of_collatzWielandtRatio_eq`, `distToAddConsistent`, `exists_best_addConsistent_approx_of_seminorm`, `unique_best_addConsistent_approx_of_strictConvex`, `weightedFrobInner`, `weightedFrobNorm`, `frobNorm_eq_frobenius_norm`, `scalingMatrix`, `scalingDiag`, `hadamardMul_scalingMatrix_eq_mul_diagonal`, `logPriorityVec`, `tensorQuot_logPriorityVec_unique_minimizer` |
| Section 5 (Characterization of additive consistency, Lemma 5.1, Theorem 5.2, Remark 3, Examples 1–2) | `Papers/arxiv_2608_25923/ConsistentApprox.lean`, `Papers/arxiv_2608_25923/TensorBasis.lean`, `Papers/arxiv_2608_25923/OrthogonalBasis.lean` | `weightedRowMean`, `addConsistentProj`, `addConsistentProj_unique_minimizer`, `skewSymm_orthogonal_decomp`, `stdBasisVec`, `rowConstMatrix`, `colConstMatrix`, `basisMatrix`, `tensorDiffLin`, `tensorDiff_eq_sum_basisMatrix`, `addConsistent_eq_sum_weightedRowMean_basisMatrix`, `addConsistentBasis`, `finrank_addConsistentSubmodule`, `matrixSupport`, `card_matrixSupport_basisMatrix`, `example_5_1_orthBasisMatrix_zero`, `example_5_1_b1_coeff`, `example_5_1_b2_coeff`, `example_5_1_proj_eq` |
| Section 6 (Orthogonal basis of $\mathcal{A}_n$, Lemma 6.1, Lemma 6.2, Theorem 6.3, Corollary 6.4, Example 3) | `Papers/arxiv_2608_25923/OrthogonalBasis.lean` | `frobInner_basisMatrix_self`, `frobInner_basisMatrix_of_ne`, `frobInner_basisMatrix`, `gramSchmidtBasisMatrix`, `orthBasisVec`, `orthBasisMatrix`, `orthBasisMatrix_eq_add_sum_basisMatrix`, `frobInner_basisMatrix_orthBasisMatrix_of_lt`, `frobInner_orthBasisMatrix_of_ne`, `frobInner_orthBasisMatrix_self`, `orthBasisMatrix_eq_add_sum_orthBasisMatrix`, `orthBasisMatrix_eq_gramSchmidt`, `gramSchmidtBasisMatrix_eq_orthBasisMatrix`, `unweightedAddConsistentProj_eq_sum_orthBasisMatrix`, `unweightedAddConsistentProj_eq_explicit_sum_orthBasisMatrix`, `example_6_1_b1_coeff`, `example_6_1_b2_coeff`, `example_6_1_b3_coeff`, `example_6_1_proj_eq` |
| Section 7 (Orthogonal windowing of PC matrices, Definition 1, Lemma 7.1, Theorem 7.2) | `Papers/arxiv_2608_25923/ConsistentApprox.lean`, `Papers/arxiv_2608_25923/OrthogonalBasis.lean` | `pcProj`, `unweightedPcProj`, `isConsistentMatrix_pcProj`, `pcProj_eq_matrixExp_addConsistentProj_matrixLog`, `innerPower`, `log_innerPower_eq_frobInner`, `matrixRpow`, `hadamardProd`, `unweightedPcProj_eq_hadamardProd_innerPower` |
| Section 8 (Saaty windowing of PC matrices, Remark 4, Definition 2, Example 4, Proposition 8.1, Example 5, Remark 5) | `Papers/arxiv_2608_25923/SaatyWindowing.lean` | `IsPerronPair`, `isPerronPair_perronRoot_perronVec`, `eq_perronRoot_and_exists_pos_smul_of_isPerronPair`, `not_nonneg_and_not_nonpos_of_eigenpair_lt_perronRoot`, `saatyProj`, `isConsistentMatrix_saatyProj`, `IsRowStochasticPos`, `saatyProj_eq_ones_of_isRowStochasticPos`, `exists_isRowStochasticPos_saatyProj_eq`, `IsMultStochasticPos`, `unweightedPcProj_eq_ones_of_isMultStochasticPos`, `pcProj_eq_ones_of_weightedRowMean_matrixLog_eq_zero`, `saatyWeightedPcProj` |
| Section 9 (SVD windowing of PC matrices, Definition 3, Example 6, Example 7, Theorem 9.1, Theorem 9.2, Lemma 9.3, Theorem 9.4) | `Papers/arxiv_2608_25923/SvdWindowing.lean` | `topSingularValue`, `topLeftSingularVec`, `topRightSingularVec`, `singularValues_one_lt_topSingularValue`, `svdProj`, `svdProj_eq_saatyProj_of_isStarNormal`, `IsDoublyStochasticPos`, `saatyProj_and_svdProj_eq_ones_of_isDoublyStochasticPos`, `saatyProj_and_svdProj_transpose_ne_ones_of_not_isDoublyStochasticPos`, `IsPosTensorMatrix`, `svdRankOneApprox`, `eckart_young_frobNorm_isLeast`, `tensorProj`, `frobNormSq_sub_tensorProj_eq_sum_singularValues_sq`, `frobNorm_sub_tensorProj_eq_sInf_posTensor`, `svdProj_eq_pcProj_tensorProj`, `charpoly_tensorProd`, `det_tensorProd_sub_smul_one`, `svdProj_tensorProd_eq_saatyProj_tensorProd`, `svdProj_eq_saatyProj_tensorProj` |

See [Formalization Notes](#formalization-notes) for formalization notes and statement discrepancies documented during verification.

## Formalization Notes

This document records statement and display discrepancies encountered while formalizing
Konrad Kułakowski and Ryszard Smarzewski, *"Efficient tensor bases for pairwise comparisons"*,
`arXiv:2608.25923v1` (`smarzewski_tensor_art_v1.1_arxiv.tex`),
together with their Lean counterexamples and repaired statements inside
`namespace Papers.arxiv_2608_25923`.

---

### 1. Theorem 4.2 — Reciprocity Hypothesis for Logarithmic Least-Squares Priority Vectors

- **Source location**: Section 4, Theorem 4.2 (lines 776–788) and Equation (12).
- **Discrepancy**: Theorem 4.2 states that for a positive matrix $M = [m_{ij}] \in \mathbb{R}^{n \times n}$,
  the solution $C = w \oslash w \in \mathcal{C}_n$ minimizing the weighted Frobenius distance
  $\|\ln M - \ln C\|_{F(\varrho)}$ is given by the generalized geometric-mean priority vector
  $w_i = \left(\prod_{k=1}^n m_{ik}^{\varrho_k}\right)^{1/|\varrho|}$. In the discussion preceding
  the theorem (lines 748–752), the authors invoke the fact that $S = \ln M$ lies in the space
  $\mathcal{S}_n$ of skew-symmetric matrices, which holds when $M \in \mathcal{M}_n$ is a positive
  reciprocal (PC) matrix. For a general positive matrix $M > 0$ that is not reciprocal, $\ln M$ is
  not skew-symmetric, and its orthogonal projection onto $\mathcal{A}_n \subset \mathcal{S}_n$ uses
  the skew-symmetric part $\frac{1}{2}(\ln M - (\ln M)^T)$ rather than the raw row means of
  $\ln M$.
- **Lean counterexample & repaired theorem**:
  - Counterexample (`Papers.arxiv_2608_25923.errata_thm_3_2_non_reciprocal_counterexample` in
    `Papers/arxiv_2608_25923/ConsistentApprox.lean`): exhibits a strictly positive $3 \times 3$
    matrix $M > 0$ with unit diagonal ($m_{ii} = 1$) and uniform weights $\varrho = (1, 1, 1)$ for
    which $C' = e \oslash e \in \mathcal{C}_3$ achieves strictly smaller logarithmic Frobenius
    distance to $M$ than $w \oslash w$.
  - Repaired statement (`Papers.arxiv_2608_25923.tensorQuot_logPriorityVec_unique_minimizer` in
    `Papers/arxiv_2608_25923/ConsistentApprox.lean`): proves that for every positive reciprocal
    matrix $M \in \mathcal{M}_n$ (`IsPCMatrix M`) and positive weight vector $\varrho > 0$,
    $C = w \oslash w$ with $w_i = \left(\prod_{k=1}^n m_{ik}^{\varrho_k}\right)^{1/|\varrho|}$ is
    the unique consistent matrix minimizing $\|\ln M - \ln C'\|_{F(\varrho)}$ over
    $C' \in \mathcal{C}_n$.

---

### 2. Lemma 5.1 — Fixing the Last Coordinate $y_n$ of the Additive Priority Vector

- **Source location**: Section 5, Lemma 5.1 (lines 831–845) and Equations (15)–(16).
- **Discrepancy**: Lemma 5.1 states that $\mathcal{P}_{\mathcal{A}} S = [y_i - y_j]$ is determined
  by an additive priority vector $y = (y_1, \dots, y_n)^T$ where $y_n$ is an arbitrary real number
  and $y_i = \frac{1}{|\varrho|} \sum_{j=1}^n \varrho_j s_{ij}$ for $i = 1, \dots, n - 1$
  (Equation (15)). Because Equation (15) does not include an additive offset relative to $y_n$,
  the differences $y_i - y_n$ ($1 \le i \le n - 1$) match $(\mathcal{P}_{\mathcal{A}} S)_{in}$ only
  when $y_n$ is set equal to the $n$-th weighted row mean
  $y_n = \frac{1}{|\varrho|} \sum_{j=1}^n \varrho_j s_{nj}$, as the authors specify immediately
  after the lemma in Equation (16) (lines 849–857).
- **Lean counterexample & repaired theorem**:
  - Counterexample (`Papers.arxiv_2608_25923.errata_lem_4_1_arbitrary_yn_counterexample` in
    `Papers/arxiv_2608_25923/ConsistentApprox.lean`): exhibits an explicit skew-symmetric matrix
    $S \in \mathcal{S}_3$ and uniform weights $\varrho = (1, 1, 1)$ where fixing $y_1, y_2$ by
    Equation (15) and choosing $y_3 = 0 \ne \frac{1}{|\varrho|} \sum_{j=1}^3 \varrho_j s_{3j}$ yields
    $y \ominus y \ne \mathcal{P}_{\mathcal{A}} S$ with strictly suboptimal Frobenius error.
  - Repaired statement (`Papers.arxiv_2608_25923.addConsistentProj_unique_minimizer` in
    `Papers/arxiv_2608_25923/ConsistentApprox.lean`): defines $y_i = \frac{1}{|\varrho|} \sum_{j=1}^n
    \varrho_j s_{ij}$ for all $i = 1, \dots, n$ as in Equations (15)–(16) and proves that
    $\mathcal{P}_{\mathcal{A}} S = y \ominus y$ is the unique minimizer in $\mathcal{A}_n$.

---

### 3. Lemma 6.1 — Transposed Cases and Omitted Minus Sign in $\langle A_k, A_j \rangle$

- **Source location**: Section 6, Lemma 6.1 (lines 1119–1127).
- **Discrepancy**: In Lemma 6.1, the displayed piecewise formula for the Frobenius inner products of
  the basis matrices $A_k = e_k \ominus e_k$ is printed with the $k = j$ and $k \ne j$ branches
  swapped and the minus sign on the off-diagonal value omitted:
  $$\langle A_k, A_j \rangle = \begin{cases} 2 & \text{if } k = j, \\ 2(n-1) & \text{if } k \ne j. \end{cases}$$
  As used immediately by the authors in the proof of Lemma 6.2 (lines 1151,
  1159, and 1170), each $A_k$ has $2(n-1)$ nonzero entries equal to $\pm 1$, giving
  $\langle A_k, A_k \rangle = 2(n-1)$, while for $k \ne j$ the supports of $A_k$ and $A_j$ overlap
  at $(k, j)$ and $(j, k)$ with opposite signs, giving $\langle A_k, A_j \rangle = -2$.
- **Lean counterexample & repaired theorem**:
  - Counterexample (`Papers.arxiv_2608_25923.errata_lem_5_1_counterexample` in
    `Papers/arxiv_2608_25923/OrthogonalBasis.lean`): verifies on $n = 3$ ($n > 2$) that
    $\langle A_1, A_1 \rangle = 4 \ne 2$ and $\langle A_1, A_2 \rangle = -2 \ne 2(3 - 1)$.
  - Repaired statements (`Papers.arxiv_2608_25923.frobInner_basisMatrix_self`,
    `Papers.arxiv_2608_25923.frobInner_basisMatrix_of_ne`, and
    `Papers.arxiv_2608_25923.frobInner_basisMatrix` in
    `Papers/arxiv_2608_25923/OrthogonalBasis.lean`): prove
    $\langle A_k, A_j \rangle = 2(n - 1)$ for $k = j$ and $-2$ for $k \ne j$.

---

### 4. Example 3 — Orthogonal Projection Coefficients for $n = 4$

- **Source location**: Section 6, Example 3 (lines 1257–1337).
- **Discrepancy**: In the $n = 4$ orthogonal expansion of $\mathcal{P}_{\mathcal{A}} S$ for
  $S \in \mathcal{S}_4$:
  1. Line 1331 prints $\frac{\langle S, B_2 \rangle}{\langle B_2, B_2 \rangle} =
     \frac{-2 s_{12} + s_{13} + s_{14} + 3 s_{23} + 3 s_{24}}{4}$, using denominator $4$ rather than
     the true denominator $8$ coming from $\langle B_2, B_2 \rangle = 16/3$ and
     $\langle S, B_2 \rangle = \frac{2}{3}(-2 s_{12} + s_{13} + s_{14} + 3 s_{23} + 3 s_{24})$.
  2. Line 1335 prints $\frac{\langle S, B_3 \rangle}{\langle B_3, B_3 \rangle} =
     \frac{-s_{12} + s_{13} - s_{23} + 3 s_{24}}{2}$ instead of
     $\frac{-s_{13} + s_{14} - s_{23} + s_{24} + 2 s_{34}}{4}$ (from $\langle B_3, B_3 \rangle = 4$
     and $\langle S, B_3 \rangle = -s_{13} + s_{14} - s_{23} + s_{24} + 2 s_{34}$).
- **Lean counterexamples & repaired theorems**:
  - Counterexamples (`Papers.arxiv_2608_25923.errata_ex_6_1_b2_coeff_counterexample` and
    `Papers.arxiv_2608_25923.errata_ex_6_1_b3_coeff_counterexample` in
    `Papers/arxiv_2608_25923/OrthogonalBasis.lean`): evaluate the $B_2$ formula on $S = B_2 \in
    \mathcal{S}_4$ (where $\frac{\langle B_2, B_2 \rangle}{\langle B_2, B_2 \rangle} = 1$ while
    the printed expression gives $2 \ne 1$) and the $B_3$ formula on $S = B_3 \in \mathcal{S}_4$
    (where $\frac{\langle B_3, B_3 \rangle}{\langle B_3, B_3 \rangle} = 1$ while the printed
    expression gives $\frac{3}{4} \ne 1$).
  - Repaired statements (`Papers.arxiv_2608_25923.example_6_1_b2_coeff`,
    `Papers.arxiv_2608_25923.example_6_1_b3_coeff`, and
    `Papers.arxiv_2608_25923.example_6_1_proj_eq` in
    `Papers/arxiv_2608_25923/OrthogonalBasis.lean`): prove the exact symbolic formulas for all
    $S \in \mathcal{S}_4$.

---

### 5. Example 5 — Omitted Logarithm in the Weighted Multiplicative Stochasticity Condition

- **Source location**: Section 8, Example 5 (lines 1561–1584).
- **Discrepancy**: For a positive matrix $Q = [q_{ij}] > 0$, line 1575 states that in the weighted
  case $\mathcal{P}_{\mathcal{C}} Q = e \oslash e$ holds whenever
  $\frac{1}{|\varrho|} \sum_{j=1}^n \varrho_j q_{ij} = 0$ ($i = 1, \dots, n$), omitting $\ln$
  before $q_{ij}$. Because $q_{ij} > 0$ and $\varrho_j > 0$, the weighted arithmetic mean
  $\frac{1}{|\varrho|} \sum_{j=1}^n \varrho_j q_{ij}$ is strictly positive for every $n \ge 1$.
- **Lean verification & repaired theorem**:
  - Positivity lemma (`Papers.arxiv_2608_25923.weightedRowMean_pos_of_isPosMatrix` in
    `Papers/arxiv_2608_25923/SaatyWindowing.lean`): proves $0 < \frac{1}{|\varrho|} \sum_{j=1}^n
    \varrho_j q_{ij}$ for all $n \ge 1$, $\varrho > 0$, and $Q > 0$.
  - Repaired statement (`Papers.arxiv_2608_25923.pcProj_eq_ones_of_weightedRowMean_matrixLog_eq_zero`
    in `Papers/arxiv_2608_25923/SaatyWindowing.lean`): proves $\mathcal{P}_{\mathcal{C}} Q = e
    \oslash e$ under the intended logarithmic condition
    $\frac{1}{|\varrho|} \sum_{j=1}^n \varrho_j \ln q_{ij} = 0$ ($i = 1, \dots, n$).

---

### 6. Example 7 — Coincidence Condition and Row-Stochastic SVD Projection

- **Source location**: Section 9, Example 7 (lines 1665–1684).
- **Discrepancy**:
  1. The first conclusion (lines 1673–1680) claims that for a positive matrix $M > 0$, the Saaty and
     SVD projections coincide for $M$ and $M^T$ if and only if
     $\mathcal{R}_{\mathcal{C}} M = \mathcal{R}_{\mathcal{C}}(M^T) = \mathcal{T}_{\mathcal{C}} M =
     \mathcal{T}_{\mathcal{C}}(M^T) = \alpha e \oslash e$ for some $\alpha > 0$. While every
     doubly stochastic positive matrix satisfies this identity, the converse fails: any non-constant
     symmetric positive matrix $M = M^T > 0$ (such as
     $M = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$) is normal, so all four projections
     $\mathcal{R}_{\mathcal{C}} M, \mathcal{R}_{\mathcal{C}}(M^T), \mathcal{T}_{\mathcal{C}} M,
     \mathcal{T}_{\mathcal{C}}(M^T)$ coincide without equaling $\alpha e \oslash e$ for any
     $\alpha > 0$.
  2. The final sentence (lines 1680–1683) states that if a positive matrix $P$ is row-stochastic
     ($P e = e$) but not doubly stochastic ($P^T e \ne e$), then
     $\mathcal{R}_{\mathcal{C}} P = \mathcal{T}_{\mathcal{C}} P = e \oslash e$, while
     $\mathcal{R}_{\mathcal{C}}(P^T) \ne \alpha e \oslash e$ and
     $\mathcal{T}_{\mathcal{C}}(P^T) \ne \alpha e \oslash e$. While $\mathcal{R}_{\mathcal{C}} P =
     e \oslash e$, $\mathcal{R}_{\mathcal{C}}(P^T) \ne \alpha e \oslash e$, and
     $\mathcal{T}_{\mathcal{C}}(P^T) \ne \alpha e \oslash e$ hold for every such $P$,
     $\mathcal{T}_{\mathcal{C}} P = u_1 \oslash u_1$ is governed by the principal eigenvector
     $u_1$ of $P P^T$, and $(P P^T) e = P(P^T e)$ is in general not a scalar multiple of $e$.
- **Lean counterexamples & repaired theorems**:
  - Counterexamples (`Papers.arxiv_2608_25923.errata_ex_8_3_iff_counterexample` and
    `Papers.arxiv_2608_25923.errata_ex_8_3_svdProj_stochastic_ne_ones` in
    `Papers/arxiv_2608_25923/SvdWindowing.lean`): verify both discrepancies explicitly on
    $M = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ and
    $P = \begin{pmatrix} 1/2 & 1/2 \\ 1/4 & 3/4 \end{pmatrix}$.
  - Repaired statements (`Papers.arxiv_2608_25923.saatyProj_and_svdProj_eq_ones_of_isDoublyStochasticPos`,
    `Papers.arxiv_2608_25923.saatyProj_and_svdProj_eq_smul_ones_of_isDoublyStochasticPos`, and
    `Papers.arxiv_2608_25923.saatyProj_and_svdProj_transpose_ne_ones_of_not_isDoublyStochasticPos`
    in `Papers/arxiv_2608_25923/SvdWindowing.lean`): prove coincidence on $\alpha e \oslash e$ for
    doubly stochastic positive matrices and prove $\mathcal{R}_{\mathcal{C}} P = e \oslash e$,
    $\mathcal{R}_{\mathcal{C}}(P^T) \ne (\alpha e) \oslash (\alpha e)$, and
    $\mathcal{T}_{\mathcal{C}}(P^T) \ne (\alpha e) \oslash (\alpha e)$ whenever $P$ is positive
    row-stochastic and not doubly stochastic.

---

### 7. Theorem 9.1 — Squared Frobenius Norm in the Eckart–Young–Mirsky Rank-One Error Identity

- **Source location**: Section 9, Theorem 9.1 (lines 1715–1720).
- **Discrepancy**: Having defined the Frobenius norm in Section 4 (line 715) with the square root
  $\|X\|_F = \left(\sum_{i,j=1}^n x_{ij}^2\right)^{1/2}$, Theorem 9.1 prints the rank-one
  approximation residual as $\|M - \mathcal{T}_{\mathcal{G}} M\|_F = \sum_{k=2}^n \sigma_k^2$,
  omitting the exponent $2$ on the norm (or the square root on the right-hand side).
- **Lean counterexample & repaired theorems**:
  - Counterexample (`Papers.arxiv_2608_25923.errata_thm_8_1_unsquared_frobNorm_counterexample` in
    `Papers/arxiv_2608_25923/SvdWindowing.lean`): verifies on the circulant PC matrix
    $M = \begin{pmatrix} 1 & 2 & 1/2 \\ 1/2 & 1 & 2 \\ 2 & 1/2 & 1 \end{pmatrix} \in \mathcal{M}_3$
    that $\|M - \mathcal{T}_{\mathcal{G}} M\|_F^2 = \sigma_2^2 + \sigma_3^2 = 7/2$ whereas
    $\|M - \mathcal{T}_{\mathcal{G}} M\|_F = \sqrt{7/2} \ne 7/2$.
  - Repaired statements (`Papers.arxiv_2608_25923.frobNormSq_sub_svdRankOneApprox_eq_sum_singVal_sq`,
    `Papers.arxiv_2608_25923.eckart_young_frobNormSq_isLeast`,
    `Papers.arxiv_2608_25923.eckart_young_frobNorm_isLeast`,
    `Papers.arxiv_2608_25923.frobNormSq_sub_tensorProj_eq_sum_singularValues_sq`,
    `Papers.arxiv_2608_25923.frobNorm_sub_tensorProj_eq_sqrt_sum_singularValues_sq`, and
    `Papers.arxiv_2608_25923.frobNorm_sub_tensorProj_eq_sInf_posTensor` in
    `Papers/arxiv_2608_25923/SvdWindowing.lean`): prove
    $\|M - \mathcal{T}_{\mathcal{G}} M\|_F^2 = \sum_{k=2}^n \sigma_k^2$ and
    $\|M - \mathcal{T}_{\mathcal{G}} M\|_F = \sqrt{\sum_{k=2}^n \sigma_k^2}$ alongside rank-one
    optimality and infimum attainment over $\mathcal{G}_n$.
