# Efficient Hermitian and Skew-Hermitian Splitting Methods for Linear Systems in Micromagnetic Simulations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yingxi Miao and Changjian Xie, *Efficient Hermitian and skew-Hermitian
splitting methods for linear systems in micromagnetic simulations* (`arXiv:2608.24576v1`), proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

Every compiled mathematical definition, construction, equivalence, remark, theorem, and corollary
in `BDF3_Scheme_DE_no_tilde_algebra.tex` (Sections 2.1–2.3,
Remark 2.1, Section 3.1 including Theorem 3.1, Corollary 3.2, and IHSS eqs. (3.8)–(3.9), and the
analytic formulations and properties referenced in Sections 4–5) is formalized in
`namespace Papers.arxiv_2608_24576`. Empirical plots, CPU timing figures, and numerical
experiment tables in Section 4 (Figures 1–10 and Tables 1–6) and prose summaries are experimental
or descriptive rather than mathematical theorem statements; all underlying theoretical claims
(spectral-radius bounds, tolerance schedules, eigenvalue dominance near $11/6$, row sparsity, and
block-operator structures) are formalized. Five source discrepancies identified in the compiled
TeX are documented under [`## Formalization Notes`](#formalization-notes) with compiling
counterexamples and sharp repairs under standard Lean axioms.

## Module Map

- [`Papers/arxiv_2608_24576.lean`](Papers/arxiv_2608_24576/): Top-level export module
  `Papers.arxiv_2608_24576`.
- [`Defs.lean`](Papers/arxiv_2608_24576/Defs.lean): Continuous Landau–Lifshitz–Gilbert (LLG) equation using Mathlib's canonical
  `InnerProductSpace.laplacian` (`Δ`), homogeneous Neumann boundary condition, Gibbs free energy, stray field, pointwise norm conservation along trajectories, and unit-sphere PDE
  formulation equivalence (`llg_formulation_equivalence`,
  `llg_formulation_equivalence_of_contDiff`, `llg_formulation_equivalence_on_domain`,
  `llg_c1_large_eq_eq_model`).
- [`ContinuousModel.lean`](Papers/arxiv_2608_24576/ContinuousModel.lean): Global trajectory unit-norm conservation
  (`norm_eq_of_forall_hasDerivAt_llgDoubleCross`), smooth 1D and 3D bounded-domain non-vacuity
  witnesses (`llg_formulation_equivalence_nonvacuous`, `llg_domain_nonvacuous`,
  `llg_domain_3D_nonvacuous`), and bridges from fourth-order finite-difference operators to `Δ`
  and cell-centered Neumann ghost extrapolation.
- [`FiniteDifference.lean`](Papers/arxiv_2608_24576/FiniteDifference.lean): Fourth-order finite-difference stencils with $O(h^4)$ Taylor consistency, third-order Neumann
  ghost extrapolation (`neumannGhostExtend`, `neumannGhostExtend_even_sub_isBigO`,
  `neumannGhostExtend_right_even_sub_isBigO`), and symmetric negative-semidefinite 1D/3D
  fourth-order Neumann discrete Laplacian matrices.
- [`HermitianSkewSplitting.lean`](Papers/arxiv_2608_24576/HermitianSkewSplitting.lean): Hermitian/skew-Hermitian
  decomposition via canonical `Matrix.hermitianPart`, `skewAdjointPart`, `Matrix.IsSkewHermitian`,
  `Matrix.symmetricPart`, and `Matrix.IsStrictlyAccretive`
  (`isStrictlyAccretive_iff_posDef_hermitianPart`, `isStrictlyAccretive_map_ofReal_iff`), purely
  imaginary spectrum of skew-Hermitian matrices, Theorem 3.1 (`\label{thm:HSS-convergence}` via
  `hss_convergence`, sharpness `spectralRadius_hssIterMatrix_eq_of_isHermitian`, and
  `hss_nonHermitian_witness`), and Corollary 3.2 (`\label{cor:HSS-opt-beta}` via
  `hss_optimal_beta`, `IsOptimalSpectralRadiusParam`, and
  `isOptimalSpectralRadiusParam_hssOptBeta_of_isHermitian`).
- [`InexactHSS.lean`](Papers/arxiv_2608_24576/InexactHSS.lean): Spectral and condition-number bridges
  (`isStrictlyAccretive_iff_forall_eigenvalues_hermitianPart_pos`, `l2CondNumber_hermitianPart_eq`),
  inexact HSS (IHSS) tolerance schedules (`ihssTolEps`, `ihssTolEta` from `\label{sec:ihss}`),
  step characterization via `Matrix.linearResidual` (`IsIHSSStep`, `isIHSSStep_iff_linearResidual`),
  exact zero-tolerance reduction (`isIHSSStep_zero_iff`), one-step error identity
  (`ihss_error_identity`), Bai–Golub–Ng normwise contraction and convergence
  (`ihss_one_step_norm_le`, `exists_tol_ihss_contraction_and_tendsto`), and an explicit
  non-Hermitian IHSS witness (`ihss_nonHermitian_witness`).
- [`Schemes.lean`](Papers/arxiv_2608_24576/Schemes.lean): BDF3 time-difference stencil (`LinearMultistep.bdf3`),
  third-order one-sided extrapolation with $O(k^3)$ Taylor consistency (`extrapolate3_sub_isBigO`),
  pointwise unit-sphere projection, block cross-product operators via `TauCeti.crossProductMatrix`,
  Scheme A (`\label{scheme-third-order}`, `schemeAMat`, `schemeAMat_block_apply`,
  `schemeA_step_iff_mulVec_eq`, repaired RHS bridge `schemeARHS_repaired_eq_bdf3_llgExpanded`),
  Scheme B (`\label{proposed}`, `schemeBMat`, `schemeBMat_block_apply`,
  `schemeB_step_iff_mulVec_eq`), and Remark 2.1 (`extrapolate3_unit_not_unit_example`,
  `remark_damping_inner_laplacian_ne_neg_gradSq`, `remark_schemeA_ne_schemeB`,
  `remark_schemeA_rhs_ne_schemeB_rhs`).
- [`SchemeConvergence.lean`](Papers/arxiv_2608_24576/SchemeConvergence.lean): Unconditional HSS convergence on spatially
  constant fields (`hss_convergence_schemeA_const`, `hss_convergence_schemeB_const`,
  `hss_convergence_schemes_neumann1D_3D`), sharp small-step strict accretivity and HSS convergence
  for general spatially varying fields (`isStrictlyAccretive_schemeAMat_of_step_bound`,
  `isStrictlyAccretive_schemeBMat_of_step_bound`, `exists_small_step_hss_convergence_schemes`),
  minimum-eigenvalue bounds near $11/6$ (`minEigenvalue_hermitianPart_schemeAMat_ge`,
  `minEigenvalue_hermitianPart_schemeBMat_ge`), 1D row sparsity
  (`fourthOrderNeumannLaplacian1D_row_support_card_le`, `schemeA_neumann1D_row_support_card_le`,
  `schemeB_neumann1D_row_support_card_le`), intended-domain non-Hermitian strictly accretive joint
  witness (`micromagnetic_schemes_joint_witness`), and compiling counterexamples and repairs for the
  notes below.

## Formalization Notes

The following discrepancies were identified in the compiled LaTeX source
`BDF3_Scheme_DE_no_tilde_algebra.tex` (`arXiv:2608.24576v1`).
Items 1–4 are accompanied by compiling counterexamples and sharp repairs proved under standard
Lean axioms in [`SchemeConvergence.lean`](Papers/arxiv_2608_24576/SchemeConvergence.lean) (and [`Schemes.lean`](Papers/arxiv_2608_24576/Schemes.lean));
Item 5 records minor typographical omissions in display equations.

1. **Scheme A splitting symmetry and positive definiteness for spatially varying $\hat{\mathbf{m}}$**
   (`BDF3_Scheme_DE_no_tilde_algebra.tex:371-385`, `1782-1797`, `arXiv:2608.24576v1`):
   Section 2.2 writes $A = H_1 + S_1$ (printed as $A = H_1 + S_2$ on line 371) and Section 4.2.1
   asserts that $H = \frac{1}{2}(A + A^*) = H_1$ and $S = \frac{1}{2}(A - A^*) = S_1$ with $S_1$
   skew-symmetric. Because $\hat{\mathbf{m}}$ multiplies $\Delta_h$ on the left by a spatially
   varying diagonal block while $\Delta_h$ is non-diagonal, the product $\hat{\mathbf{m}} \times
   \Delta_h$ does not commute with $\Delta_h$, so $S_1^\top \neq -S_1$,
   $\frac{1}{2}(A + A^*) \neq H_1$, and $A$ need not be real-positive definite for large $k$.
   - *Counterexample*: `Papers.arxiv_2608_24576.exists_schemeA_printedS_not_skewSymm_and_not_isStrictlyAccretive`
     (on the 2-node 1D fourth-order Neumann grid with spatially varying unit-sphere $\hat{\mathbf{m}}$
     and $k = 10$, $\alpha = 1/2$, $\varepsilon = 1$).
   - *Repairs*:
     - For spatially constant $\hat{\mathbf{m}}$, $H_1 = \frac{1}{2}(A + A^*)$ and
       $S_1 = \frac{1}{2}(A - A^*)$ hold exactly and $A$ is unconditionally real-positive definite
       (`Papers.arxiv_2608_24576.isStrictlyAccretive_schemeAMat_const`,
       `Papers.arxiv_2608_24576.hss_convergence_schemeA_const`).
     - For arbitrary spatially varying $\hat{\mathbf{m}}$, real-positive definiteness and HSS
       convergence hold under the sharp small-step row-sum condition
       (`Papers.arxiv_2608_24576.isStrictlyAccretive_schemeAMat_of_step_bound`,
       `Papers.arxiv_2608_24576.exists_small_step_hss_convergence_schemes`).

2. **Scheme B `(2, 3)` block entry typo and splitting symmetry/positive definiteness**
   (`BDF3_Scheme_DE_no_tilde_algebra.tex:442`, `455`, `464-481`, `arXiv:2608.24576v1`):
   - In the explicit $3 \times 3$ block expansion of $\hat{\mathbf{m}} \times (\hat{\mathbf{m}}
     \times \Delta_h \tilde{\mathbf{m}})$, $B$, and $H_2$, the $(2, 3)$ block entry is printed as
     $\hat{u}\hat{v}\Delta_h$ (lines 442, 455, 468), whereas the exact square of the cross-product
     matrix has $(2, 3)$ entry $\hat{v}\hat{w}\Delta_h$ (matching the $(3, 2)$ entry).
     - *Counterexample*: `Papers.arxiv_2608_24576.exists_schemeB_printed_entry23_ne_actual`.
     - *Repair*: `Papers.arxiv_2608_24576.crossProductMatrix_sq_eq`,
       `Papers.arxiv_2608_24576.schemeBPrintedH_block_apply`, and
       `Papers.arxiv_2608_24576.schemeBMat_block_apply`.
   - Even with the corrected $(2, 3)$ entry $\hat{v}\hat{w}\Delta_h$, Section 2.3 writes
     $B = H_2 + S_2$ and asserts that the first part (misprinted as $H_1$ on line 464) is symmetric
     and $S_2$ is skew-symmetric. For spatially varying $\hat{\mathbf{m}}$, neither $H_2$ is
     symmetric nor $S_2$ is skew-symmetric, and $B$ need not be real-positive definite for large $k$.
     - *Counterexample*: `Papers.arxiv_2608_24576.exists_schemeB_printedH_not_symm_and_not_isStrictlyAccretive`.
     - *Repairs*: `Papers.arxiv_2608_24576.isStrictlyAccretive_schemeBMat_const`,
       `Papers.arxiv_2608_24576.hss_convergence_schemeB_const`,
       `Papers.arxiv_2608_24576.isStrictlyAccretive_schemeBMat_of_step_bound`, and
       `Papers.arxiv_2608_24576.exists_small_step_hss_convergence_schemes`.

3. **Sign of $\hat{\mathbf{m}} \cdot \hat{\mathbf{f}}$ in Scheme A**
   (`BDF3_Scheme_DE_no_tilde_algebra.tex:343`, `357` vs. `242`, `arXiv:2608.24576v1`):
   Equation `\label{eq-model}` (line 242) has the expanded damping coefficient
   $\alpha(\varepsilon |\nabla \mathbf{m}|^2 - \mathbf{m} \cdot \mathbf{f})\mathbf{m}$, whereas
   Scheme A (`\label{scheme-third-order}`, line 343, and its rearranged linear system, line 357)
   prints $+\hat{\mathbf{m}}_h^{n+3} \cdot \hat{\mathbf{f}}_h^{n+3}$ in place of
   $-\hat{\mathbf{m}}_h^{n+3} \cdot \hat{\mathbf{f}}_h^{n+3}$ (and line 357 also omits the factor
   $k$ on $\alpha \hat{\mathbf{f}}_h^{n+3}$).
   - *Counterexample*: `Papers.arxiv_2608_24576.exists_schemeA_f_sign_discrepancy` shows that
     replacing $-\langle \mathbf{m}, \mathbf{f} \rangle$ with $+\langle \mathbf{m}, \mathbf{f} \rangle$
     breaks equivalence with `\label{eq-5}` on the unit sphere.
   - *Repairs and faithful RHS*: `Papers.arxiv_2608_24576.schemeARHS` and
     `Papers.arxiv_2608_24576.schemeA_step_iff_mulVec_eq` formalize the exact linear system
     obtained by multiplying `\label{scheme-third-order}` by $k$ (including $k\alpha\hat{\mathbf{f}}$),
     `Papers.arxiv_2608_24576.schemeARHSRepaired` and
     `Papers.arxiv_2608_24576.schemeARHS_repaired_eq_bdf3_llgExpanded` formalize the sign-corrected
     BDF3 discretization matching `\label{eq-model}`, and `Papers.arxiv_2608_24576.llg_formulation_equivalence`
     formalizes the exact sign in `\label{eq-model}`.

4. **Spectral real-part implication in Section 3.1**
   (`BDF3_Scheme_DE_no_tilde_algebra.tex:1124-1125`, `arXiv:2608.24576v1`):
   Section 3.1 states: "We have known the real parts of complex eigenvalues for $B$ are positive.
   Thus, the eigenvalues of Hermitian $H$ are positive which means the matrix $B$ is positive
   definite." Having all complex eigenvalues of $B$ in the open right half-plane does not imply that
   $H = \frac{1}{2}(B + B^*)$ is positive definite (the reverse implication holds).
   - *Counterexample*: `Papers.arxiv_2608_24576.exists_spectrum_re_pos_not_isStrictlyAccretive`
     (with non-Hermitian $B = \bigl(\begin{smallmatrix} 1 & 3 \\ 0 & 1 \end{smallmatrix}\bigr)$,
     whose unique eigenvalue is $1$, yet $\operatorname{Re}(x^* B x) = -1 < 0$ for
     $x = (1, -1)^\top$).
   - *Repair*: `Papers.arxiv_2608_24576.re_pos_of_mem_spectrum_of_isStrictlyAccretive` proves the
     valid converse direction (`B.IsStrictlyAccretive` implies `0 < μ.re` for every
     `μ ∈ spectrum ℂ B`), and `Papers.arxiv_2608_24576.isStrictlyAccretive_iff_forall_eigenvalues_hermitianPart_pos`
     formalizes the equivalence between positive eigenvalues of $H$ and strict accretivity of $B$.

5. **Minor typographical omissions in display equations**
   (`BDF3_Scheme_DE_no_tilde_algebra.tex:267`, `357`, `490-491`, `arXiv:2608.24576v1`):
   Line 267 writes $f_{i-1,j,k,k}$ for $f_{i-1,j,k}$; line 357 omits the time-step factor $k$ on
   $\alpha \hat{\mathbf{f}}_h^{n+3}$ when multiplying `\label{scheme-third-order}` by $k$; line 490
   writes $\hat{\mathbf{m}}^{m+3}\cdot\Delta \tilde{\mathbf{m}}_h^{n+3} \neq |\nabla \hat{\mathbf{m}}^{n+3}|$
   in place of $\hat{\mathbf{m}}^{n+3}\cdot\Delta_h\tilde{\mathbf{m}}_h^{n+3} \neq -|\tilde{\nabla}_{h,(4)} \hat{\mathbf{m}}^{n+3}|^2$;
   and Remark 2.1 (line 491) omits $k$ (and $\varepsilon$ in the Scheme B damping term) and writes
   $+\alpha\varepsilon\Delta_h$ instead of $-k\alpha\varepsilon\Delta_h$ for Scheme A. The
   formalization uses the exact algebraic expressions derived from `\label{FD-4th-2}`, and `\label{proposed}`.

## Source & Attribution

- **Title**: *Efficient Hermitian and skew-Hermitian splitting methods for linear systems in micromagnetic simulations*
- **Author(s)**: Yingxi Miao, Changjian Xie
- **Copyright**: Copyright © 2026 Yingxi Miao, Changjian Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24576 (`arXiv:2608.24576v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
