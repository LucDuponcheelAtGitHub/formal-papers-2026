# Data Informativity for Feedback Rectification of Switched Linear Systems (`arXiv:2607.19578v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled mathematical definition, lemma, proposition, theorem,
algorithm guarantee, and nonlinear-program bound in Philipp Schmitz, Hannes Gernandt, Maria C.
Honecker, and Karl Worthmann, *Data informativity for feedback rectification of switched linear
systems* (`arXiv:2607.19578v2`, updated 2026-11-11). All proofs compile under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

## Formalization Notes

This note records three minor technical discrepancies encountered while formalizing Philipp Schmitz,
Hannes Gernandt, Maria C. Honecker, and Karl Worthmann, *Data informativity for feedback
rectification of switched linear systems* (`arXiv:2607.19578v2`,
`arxiv_feedback_rectification.tex`). (In revision `v2`, the authors resolved the v1 off-by-one
sample-length issue around Willems' fundamental lemma and added existential/conjugacy
quantification in `thm:informativity_rectification`, `cor:fixed_poles_informativity`, and
`cor:full_rank_rectification`.) Each remaining item below is repairable, accompanied by a public
counterexample proved under standard Lean axioms, and followed by sharp amended formulations from
which all downstream results in the paper are proved in full.

---

### 1. Fixed-Vector Necessity in Theorem `thm:moore`

- **Source location**: Theorem `thm:moore`, `arxiv_feedback_rectification.tex:233–248`.
- **Note**: For a fixed list of nonzero vectors $v_1, \dots, v_n \in \mathbb{C}^n$, the
  existence of real feedback $F \in \mathbb{R}^{m \times n}$ satisfying $(A + BF) v_i = \lambda_i v_i$
  for all $i$ does not imply condition (i) (linear independence of $\{v_1, \dots, v_n\}$, since a
  repeated eigenvector satisfies the eigenvalue equations) or condition (ii) (existence of an
  involution $\pi$ with $v_{\pi(i)} = \overline{v_i}$, since scaling a real eigenvector by
  $\mathrm{i}$ preserves linear independence and the eigenvalue equation while breaking
  conjugacy).
- **Counterexamples (proved under standard Lean axioms)**:
  - `Papers.arxiv_2607_19578.counterexample_moore_fixed_v_necessity_linearIndependent`
    (`MooreRectification.lean`): $n = 2$, $m = 1$, $A = 0$, $B = 0$, $\lambda_1 = \lambda_2 = 0$,
    $v_1 = v_2 = (1, 0)^\top$, $F = 0$.
  - `Papers.arxiv_2607_19578.counterexample_moore_fixed_v_necessity_involution`
    (`MooreRectification.lean`): $n = 1$, $m = 1$, $A = 0$, $B = 0$, $\lambda_1 = 0$,
    $v_1 = (\mathrm{i})$, $F = 0$ (linearly independent, yet no involution satisfies
    $v_{\pi(1)} = \overline{v_1}$).
- **Formalization**: `thm:moore` holds in three complementary sharp forms:
  1. Fixed-$v$ sufficiency `(i) ∧ (ii) ∧ (iii) → ∃ F, ...` (`moore_sufficient`).
  2. Fixed-$v$ equivalence under `(i)` and `(ii)` (`moore_iff_of_linearIndependent_selfConjugate`),
     together with unconditional necessity of `(iii)` (`moore_necessary_mem_range`).
  3. Existential eigenbasis equivalence: existence of real feedback $F$ and a linearly independent
     eigenbasis $v_1, \dots, v_n$ for $\lambda$ is equivalent to existence of vectors
     $v_1, \dots, v_n$ and an involution $\pi$ satisfying `(i) ∧ (ii) ∧ (iii)`
     (`moore_exists_eigenbasis_iff`).

---

### 2. Conjugate Pairing of Witnesses in Explicit Feedback Formulas (9), (21), and (23)

- **Source locations**:
  - Equation `eq:F_explicit_with_inverse` (9), `arxiv_feedback_rectification.tex:263–269`, and Remark
    `rem:real_feedback`, `arxiv_feedback_rectification.tex:270–303`.
  - Corollary `cor:fixed_poles_informativity` Equations `eq:F_data` (21) and `eq:column_lifts` (23),
    `arxiv_feedback_rectification.tex:485–490,560–570`.
- **Note**: While `thm:informativity_rectification` (`475–490`) in `v2` explicitly requires
  conjugation-compatible matrices $G_q$, when $B$ (respectively $B_q$) lacks full column rank,
  choosing arbitrary kernel witnesses $w_i$ with $N(\lambda_i) w_i = v_i$ in
  `eq:F_explicit_with_inverse` (respectively column lifts $g_{q,i}$ with $X_q g_{q,i} = v_i$ and
  $(X_q^+ - \lambda_{q,i} X_q) g_{q,i} = 0$ in `eq:column_lifts`) without pairing them under
  complex conjugation can produce a non-real matrix $F$ (respectively $U_q G_q V^{-1}$), because
  complex components in $\ker B$ (respectively $\ker B_q$) are unconstrained. (In Remark
  `rem:real_feedback`, the derivation silently assumes $\hat{w}_{\pi(i)} = \overline{\hat{w}_i}$
  where $\hat{w}_i = M(\lambda_i) w_i$.)
- **Counterexamples (proved under standard Lean axioms)**:
  - `Papers.arxiv_2607_19578.counterexample_moore_explicit_formula_nonreal`
    (`MooreRectification.lean`): $n = 1$, $m = 2$, $A = [0]$, $B = [1, 0]$, $\lambda_1 = 0$,
    $v_1 = [1]$, $N(0) = [1, 0]$, $M(0) = \begin{bmatrix} 0 & 0 \\ 0 & 1 \end{bmatrix}$,
    $w_1 = (1, \mathrm{i})^\top$ yields $F = -(0, \mathrm{i})^\top \notin \mathbb{R}^{2 \times 1}$.
  - `Papers.arxiv_2607_19578.counterexample_fixed_poles_explicit_formula_nonreal` and
    `Papers.arxiv_2607_19578.counterexample_moore_dd_explicit_formula_nonreal`
    (`DataRectification.lean`): $n = 1$, $m = 2$, $T = 3$, $A = [0]$, $B = [1, 0]$,
    $X = [1, 0, 0]$, $U = \begin{bmatrix} 0 & 0 & 1 \\ 0 & 1 & 0 \end{bmatrix}$,
    $X_+ = [0, 0, 1]$, $\lambda_1 = 0$, $v_1 = [1]$, $g_{1,1} = (1, \mathrm{i}, 0)^\top$ satisfies
    `eq:column_lifts`, yet $U G V^{-1} = (0, \mathrm{i})^\top \notin \mathbb{R}^{2 \times 1}$.
- **Formalization**: Require conjugate-paired witnesses $M(\lambda_{\pi(i)}) w_{\pi(i)} =
  \overline{M(\lambda_i) w_i}$ (respectively $U_q g_{q,\pi(i)} = \overline{U_q g_{q,i}}$, or
  conjugation-compatible $G_q$). Existence of such witnesses whenever conditions hold is proved in
  `exists_conjugate_kernelParam_witness`, `exists_conjugate_data_witness`, and
  `exists_conjugate_dataEigenspace_witness`; automatic conjugacy when $B$ is injective is proved in
  `kernelParam_witness_conjugate_of_injective` and `data_input_conjugate_of_injective`; and
  real-valued feedback guarantees are proved in `moore_explicit_feedback`,
  `moore_dd_explicit_feedback`, `informativity_explicit_feedback`, and
  `fixed_poles_informativity_explicit_feedback`.

---

### 3. Positive State Dimension $0 < n$ in Corollary `cor:full_rank_rectification` Part (a)

- **Source location**: Corollary `cor:full_rank_rectification` Part (a),
  `arxiv_feedback_rectification.tex:599–614` (`eq:rankq`, `eq:identified_model`).
- **Note**: While full row rank $\operatorname{rank} [X_q^\top\; U_q^\top]^\top = n + m$
  unconditionally implies that any nonempty consistency set $\Sigma_q(\mathcal{D}_q)$ is a
  singleton (`existsUnique_consistentSet_of_fullRowRankData`, valid for all $n \ge 0$), the converse
  direction—that uniqueness of $(A_q, B_q) \in \Sigma_q(\mathcal{D}_q)$ implies full row rank
  $n + m$—implicitly relies on a nontrivial state dimension $n > 0$. When $n = 0$ and $m \ge 1$,
  the matrix space $\mathbb{R}^{0 \times 0} \times \mathbb{R}^{0 \times m}$ has only the empty
  matrix pair $(0, 0)$, so $\Sigma_q(\mathcal{D}_q) = \{(0, 0)\}$ is a singleton even when
  $U_q = 0$ and $\operatorname{rank} [X_q^\top\; U_q^\top]^\top = 0 < n + m$.
- **Counterexample (proved under standard Lean axioms)**:
  - `Papers.arxiv_2607_19578.counterexample_fullRank_iff_n_zero` (`DataRectification.lean`):
    $n = 0$, $m = 1$, $T = 1$, $X = 0$, $U = 0$, $X^+ = 0$ satisfies
    $\exists!\, p \in \Sigma(\mathcal{D})$ while $\operatorname{rank} [X^\top\; U^\top]^\top = 0 \ne 1 = n + m$.
- **Formalization**: The forward implication holds for every $n \in \mathbb{N}$
  (`existsUnique_consistentSet_of_fullRowRankData`), while the full equivalence assumes explicit
  $0 < n$ (`fullRowRankData_iff_existsUnique_consistentSet` in `DataRectification.lean` and
  `isFullRowRankData_iff_consistentSet_singleton` in `WillemsData.lean`).

## Source & Attribution

- **Title**: *Data informativity for feedback rectification of switched linear systems*
- **Author(s)**: Philipp Schmitz, Hannes Gernandt, Maria C. Honecker, Karl Worthmann
- **Copyright**: Copyright © 2026 Philipp Schmitz, Hannes Gernandt, Maria C. Honecker, Karl Worthmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19578 (`arXiv:2607.19578v2`, updated 2026-11-11); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Namespace**: Every paper declaration resides in `namespace Papers.arxiv_2607_19578` across the
  seven submodules under `Papers/arxiv_2607_19578/`. General Rado matroid/vector-space/matrix
  transversal infrastructure was upstreamed into `PaperLib.Combinatorics.Matroid.RadoTransversal`.
- **Canonical carriers**: Built directly on `Matrix`, `Matrix.PosDef`, `Matrix.IsUpperTriangular`,
  `Matrix.IsDiag`, `spectralRadius`, `Matrix.IsControllable`, `Dynamics.hankelMatrixNat`,
  `Dynamics.hankelWindowNat`, `Dynamics.IsPersistentlyExciting`,
  `Dynamics.willems_fundamental_lemma_rank`, `Matrix.IsMoorePenroseInverse`, `Matrix.pinv`,
  `LinearMap.singularValues`, `Matroid.vectorMatroid`, and
  `LinearIndependent.exists_transversal_iff_forall_finrank_span_ge`.
- **Formalization notes**: Three minor technical discrepancies in `arxiv_feedback_rectification.tex`
  (`thm:moore` fixed-vector necessity, conjugate pairing in `eq:F_explicit_with_inverse` and
  `eq:column_lifts` when $B$ lacks full column rank, and $0 < n$ in the converse of
  `cor:full_rank_rectification` Part (a)) are documented with public counterexamples and sharp
  amended formulations in [Formalization Notes](#formalization-notes); all downstream claims are
  proved in full.
- **Numerical examples (Section 4)**: Section 4 of `arxiv_feedback_rectification.tex` reports two
  rounded numerical illustrations (a 6-state 4-mode random switched system rounded to two decimal
  places with Figure `fig:rand` in `rectifiable.pdf`, and a 7-state 2-mode Aerosonde UAV model
  rounded to three decimal places with Figure `fig:aero` in `aeroprobe.pdf`). These rounded
  numerical simulations and trajectory plots contain no formal theorem statements; non-vacuity of
  the full data-driven Rado verification, nonlinear program, and CQLF pipeline is formally
  certified on exact non-degenerate multi-mode unstable switched systems in
  `Papers.arxiv_2607_19578.rado_verification_fin2_witness`,
  `Papers.arxiv_2607_19578.switched_data_rectification_witness`, and
  `Papers.arxiv_2607_19578.nlp_nontrivial_annihilator_witness`.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `PaperLib/Combinatorics/Matroid/RadoTransversal.lean` | Upstream prerequisite (§3.2) | `Matroid.exists_indep_transversal_iff`, `LinearIndependent.exists_transversal_iff_forall_finrank_span_ge`, `Matrix.exists_col_transversal_isUnit_iff_forall_rank_ge` |
| `Papers/arxiv_2607_19578/Defs.lean` | §§2.1–3.1 | `switchedTraj`, `switchedControlTraj`, `quadLyapFun`, `IsCQLF`, `IsAsymptoticallyStable`, `IsExponentiallyStable`, `vecCols`, `pencilMatrix`, `IsKernelParam`, `IsSelfConjugateInvolution`, `IsTupleConjugateInvolution`, `IsConjugationCompatible`, `IsFeedbackRectifiable`, `IsFeedbackRectifiableOver`, `dataU`, `dataX`, `dataXPlus`, `IsFullRowRankData`, `consistentSet`, `IsInformativeForRectification`, `dataEigenspaceMode`, `dataEigenspace`, `IsLeftAnnihilator`, `reducedDataPencil`, `reducedDataPencilReal` |
| `Papers/arxiv_2607_19578/Lyapunov.lean` | §2.1 (`prop:lyapunov`) | `exists_cqlf_of_simultaneous_upperTriangular`, `isExponentiallyStable_of_simultaneous_upperTriangular`, `isAsymptoticallyStable_of_simultaneous_upperTriangular`, `isCQLF_of_simultaneous_diagonal`, `IsCQLF.isExponentiallyStable`, `IsExponentiallyStable.isAsymptoticallyStable`, `map_ofReal_map_re_inv_conjTranspose_mul_inv_eq_of_col_involution` |
| `Papers/arxiv_2607_19578/MooreRectification.lean` | §2.2 (`thm:moore`, `rem:real_feedback`, `def:fbrect`, `prop:rect`) | `moore_explicit_feedback`, `moore_sufficient`, `moore_necessary_mem_range`, `moore_iff_of_linearIndependent_selfConjugate`, `moore_exists_eigenbasis_iff`, `real_feedback_block_factorization`, `isFeedbackRectifiable_of_common_kerParam`, `counterexample_moore_fixed_v_necessity_linearIndependent`, `counterexample_moore_fixed_v_necessity_involution`, `counterexample_moore_explicit_formula_nonreal` |
| `Papers/arxiv_2607_19578/WillemsData.lean` | §3.1 (`lem:data_consistency`, `cor:full_rank_rectification`, `lem:reduced_eigenspace`) | `sysId_from_fullRowRankData`, `data_consistency_tfae`, `consistentSet_parametrization`, `willems_fullRowRankData`, `mosaicHankel`, `IsCollectivelyPersistentlyExciting`, `willems_fragmented_fullRowRankData`, `data_kernel_eq`, `range_kernelParam_top_eq_data_image`, `exists_isLeftAnnihilator`, `mem_dataEigenspaceMode_iff_leftAnnihilator`, `dataEigenspace_eq_ker_reducedDataPencil` |
| `Papers/arxiv_2607_19578/DataRectification.lean` | §3.1 (`thm:informativity_rectification`, `cor:fixed_poles_informativity`, `cor:full_rank_rectification`, `lem:reduced_eigenspace`) | `informativity_explicit_feedback`, `informativity_rectification_iff`, `fixed_poles_informativity_iff`, `fixed_poles_informativity_explicit_feedback`, `informativity_feedback_and_schur_stability`, `rank_X_eq_of_isInformativeForRectification`, `informative_without_fullRowRankData_witness`, `existsUnique_consistentSet_of_fullRowRankData`, `fullRowRankData_iff_existsUnique_consistentSet`, `counterexample_fullRank_iff_n_zero`, `dataEigenspaceMode_eq_range_kernelParam`, `isInformativeForRectification_iff_isFeedbackRectifiable`, `isFeedbackRectifiable_iff_exists_common_kerParam`, `fixed_poles_informativity_iff_reducedDataPencil`, `counterexample_fixed_poles_explicit_formula_nonreal` |
| `Papers/arxiv_2607_19578/RadoVerification.lean` | §3.2 (`prop:rado_rectification`, `alg:1`, `rem:complex`, `rem:complexity_alg1`) | `blockSCols`, `transversalMatrix`, `exists_basisMatrix_ker_reducedDataPencilReal`, `rado_rectification_tfae`, `rado_rectification_iff_rank_test`, `rado_rectification_iff_transversal`, `rado_rectification_feedback_recovery`, `RadoVertex`, `InSearchTree`, `SearchTreeEdge`, `inSearchTree_truncate`, `exists_path_from_root_of_inSearchTree`, `inSearchTreeFullEquivIsUnit`, `searchTree_extension_count_bound`, `dfsRadoSearch`, `algorithm1_correctness`, `complexPairBlock`, `realBlock_eig_iff_complex_eig`, `realBlock_closedLoop_iff_complex_eig`, `rado_verification_fin2_witness` |
| `Papers/arxiv_2607_19578/NonlinearProgram.lean` | §3.3 (`eq:opt`, `eq:aug_lagr`, `alg:2`) & Non-Vacuity | `nlpObjective`, `realFrobeniusNormSq_eq_sum_singularValue_sq`, `nlpObjective_eq_half_sum_singularValue_sq_add_inv_sq`, `nlpObjective_ge_cond_bound`, `nlpConstraint₁`, `nlpConstraint₂`, `nlpConstraint`, `card_nlpConstraint_domain_of_isLeftAnnihilator`, `IsNLPFeasible`, `augLagrangian`, `augLagrangian_eq_objective_of_feasible`, `objective_le_augLagrangian_zero_mult`, `nlp_feasible_implies_informative`, `nlp_feasible_yields_stabilizing_cqlf`, `complexBlockDiskFeasible`, `exists_complexBlockDiskFeasible_iff_norm_le`, `reducedDataPencil_complex_pair_iff_realBlock`, `switched_data_rectification_witness`, `nlp_nontrivial_annihilator_witness` |

## Paper-to-Lean Result Correspondence

| Paper Result (`arxiv_feedback_rectification.tex`) | Lean Declaration(s) (`Papers.arxiv_2607_19578.*`) | Notes |
|:--- |:--- |:--- |
| Proposition `prop:lyapunov` (L207–213) | `exists_cqlf_of_simultaneous_upperTriangular`, `isExponentiallyStable_of_simultaneous_upperTriangular`, `isCQLF_of_simultaneous_diagonal` | Proves real positive-definite CQLF via $\operatorname{Re}(S^{-*}S^{-1})$, matching $\frac{1}{2} x^\top T^{-*} T^{-1} x$ on $\mathbb{R}^n$ in the diagonal case |
| Theorem `thm:moore` & Eqs. (8)–(9) (L233–269) | `moore_sufficient`, `moore_explicit_feedback`, `moore_iff_of_linearIndependent_selfConjugate`, `moore_exists_eigenbasis_iff` | Adjusted formulations + counterexamples documented in `## Formalization Notes` |
| Remark `rem:real_feedback` (L270–303) | `mul_vecCols_inv_im_eq_zero`, `realPart_mul_vecCols_inv_spec`, `real_feedback_block_factorization` | Both general permutation-matrix conjugacy and explicit real–imaginary block factorization |
| Definition `def:fbrect` (L328–338) | `IsFeedbackRectifiable` | Exact definition of feedback rectifiability with $\{\Lambda_q\}_{q=1}^Q$ |
| Proposition `prop:rect` (L351–370) | `isFeedbackRectifiable_of_common_kerParam` | Direct multi-mode sufficient condition from `moore_sufficient` |
| Lemma `lem:data_consistency` & Eq. (15) (L411–453) | `data_consistency_tfae`, `consistentSet_nonempty_iff_ker_le`, `consistentSet_nonempty_iff_mul_pinv_eq_zero`, `consistentSet_nonempty_iff_rank_fromRows_eq`, `consistentSet_parametrization` | 4-way consistency characterization and Moore–Penrose affine parametrization of $\Sigma_q(\mathcal{D}_q)$ |
| Definition `def:informative_rectification` (L455–468) | `IsInformativeForRectification` | Exact definition over $\Sigma_q(\mathcal{D}_q)$ |
| Theorem `thm:informativity_rectification`, Eqs. (20)–(21) (L470–538) | `informativity_rectification_iff`, `informativity_explicit_feedback`, `informativity_feedback_and_schur_stability` | Full equivalence with conjugation-compatible $V, G_q$ and explicit real feedback $F_q = U_q G_q V^{-1}$ |
| Corollary `cor:fixed_poles_informativity` & Eqs. (22)–(23) (L551–591) | `fixed_poles_informativity_iff`, `fixed_poles_informativity_explicit_feedback`, `exists_conjugate_dataEigenspace_witness`, `rank_X_eq_of_isInformativeForRectification` | Joint data eigenspace characterization, conjugate witness lift, necessary rank condition $\operatorname{rank} X_q = n$, and nonreal counterexample documented in `## Formalization Notes` |
| Willems' fundamental lemma prose citation (L597–598) | `willems_fullRowRankData`, `willems_fragmented_fullRowRankData` | Exact rank-$n+m$ data informativity for length-$T_q$ single and fragmented input windows |
| Corollary `cor:full_rank_rectification`, Eqs. (24)–(27) (L599–694) | `existsUnique_consistentSet_of_fullRowRankData`, `fullRowRankData_iff_existsUnique_consistentSet`, `sysId_from_fullRowRankData`, `dataEigenspaceMode_eq_range_kernelParam`, `isInformativeForRectification_iff_isFeedbackRectifiable`, `isFeedbackRectifiable_iff_exists_common_kerParam` | Singleton $\Sigma_q$ equivalence (for $n > 0$, plus `n = 0` counterexample in `## Formalization Notes`), $[A_q\; B_q] = X_q^+[X_q; U_q]^\dagger$, $\mathcal{E}_q^{\mathcal{D}}(\lambda) = \operatorname{im} N_q(\lambda)$, and model-based recovery |
| Left annihilator & Lemma `lem:reduced_eigenspace`, Eqs. (28)–(29) (L697–738) | `exists_isLeftAnnihilator`, `isLeftAnnihilator_rank_eq`, `mem_dataEigenspaceMode_iff_leftAnnihilator`, `dataEigenspace_eq_ker_reducedDataPencil`, `fixed_poles_informativity_iff_reducedDataPencil` | Existence/rank $2n - \operatorname{rank}[X_q; X_q^+]$ and length-independent pencil $\mathcal{E}^{\mathcal{D}}(\boldsymbol{\lambda}) = \ker \Phi(\boldsymbol{\lambda})$ |
| Proposition `prop:rado_rectification`, Eqs. (30)–(33) (L746–816) | `rado_rectification_tfae`, `rado_rectification_iff_rank_test`, `rado_rectification_iff_transversal`, `rado_rectification_feedback_recovery` | Rado rank test equivalence via `PaperLib.Combinatorics.Matroid.RadoTransversal`, real feasibility of $[X_q; X_q^+]G_q = [V; V\Lambda_q]$, $F_q = U_q G_q V^{-1}$, and CQLF stability |
| Search tree $\mathcal{G}=(\mathcal{V},\mathcal{E})$, `alg:1`, `rem:complex`, `rem:complexity_alg1` (L817–894) | `inSearchTree_truncate`, `exists_path_from_root_of_inSearchTree`, `inSearchTreeFullEquivIsUnit`, `searchTree_extension_count_bound`, `dfsRadoSearch`, `algorithm1_correctness`, `realBlock_eig_iff_complex_eig`, `realBlock_closedLoop_iff_complex_eig` | Prefix closure, root reachability, bijection with nonsingular $V$, complexity bound, DFS soundness/completeness, real $2\times 2$ block representation for conjugate pairs |
| NLP `eq:opt` (34a)–(34d), `eq:aug_lagr` (35), `alg:2`, complex-conjugate NLP remark (L906–1014) | `nlpObjective`, `nlpObjective_eq_half_sum_singularValue_sq_add_inv_sq`, `nlpObjective_ge_cond_bound`, `nlpConstraint`, `card_nlpConstraint_domain_of_isLeftAnnihilator`, `IsNLPFeasible`, `augLagrangian`, `augLagrangian_eq_objective_of_feasible`, `nlp_feasible_implies_informative`, `nlp_feasible_yields_stabilizing_cqlf`, `exists_complexBlockDiskFeasible_iff_norm_le`, `reducedDataPencil_complex_pair_iff_realBlock` | Singular-value conditioning lower bound $\ge 2\sigma_1\sigma_n^{-1}$, constraint dimension $\eta$, augmented Lagrangian, `alg:2` CQLF/stability synthesis, disk slack remark, and non-vacuity witnesses |
