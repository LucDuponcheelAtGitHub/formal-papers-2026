# A Variant of the Block Preconditioner for Indefinite Complex Symmetric Linear Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2608.29985v1`, with all declarations isolated in
`namespace Papers.arxiv_2608_29985` and exported through `Papers/arxiv_2608_29985.lean`.

## Source & Attribution

- **Title**: *A variant of the block preconditioner for indefinite complex symmetric linear systems*
- **Author(s)**: Mehdi Makhdomi, Davod Khojasteh Salkuyeh
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.29985 (`arXiv:2608.29985v1`); arXiv math.NA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, analytical remarks, parameter-selection formulas, and
two-dimensional finite-difference PDE operator constructions from Sections 1–5 of
`VBP.tex` (`arXiv:2608.29985v1`) are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems and no unproved
conjecture or preprint hypotheses are assumed.

Empirical MATLAB (R2020a) floating-point FGMRES/inexact-CG CPU runtime and iteration-count tables
(Tables 1–8) and plotted figures (`Fig1.eps`–`Fig4.eps`, which are not bundled in the arXiv TeX
submission) in Section 5 report numerical experiments rather than mathematical theorems; the
underlying PDE operator families (Examples 1 and 2), their 2D Discrete Sine Transform Type I
(DST-I) diagonalizations, eigenvalue intervals, sharp indefiniteness criteria, and quasi-optimal
parameter formulas are formalized in `HelmholtzOperators.lean`, `StructuralOperators.lean`, and
`QuasiOptimal.lean`. Four statement and display discrepancies in `arXiv:2608.29985v1` are
documented with `Fin 2` counterexamples and sharp repairs in `README.md#formalization-notes`.

## Mathematical Overview & Module Map

| Module | Contents (`VBP.tex`) |
| :--- | :--- |
| `Papers/arxiv_2608_29985/Defs.lean` | Section 1: symmetric indefinite real matrices (`IsSymmIndefinite` and spectral characterization via extremal eigenvalues), complex symmetric matrix `cslComplexMatrix W T = W + i T`, real `2 × 2` block reformulation `cslBlockMatrix W T = [[T, -W], [W, T]]` (Equations (1)–(2)), Schur-complement nonsingularity, and the HSS, BS, VHSS, and MBP comparison block preconditioners (Equations (3)–(6)). |
| `Papers/arxiv_2608_29985/VBPSplitting.lean` | Sections 2–3: proposed VBP preconditioner `vbpPrecond` (Equation (7)), triangular product factorization and nonsingularity, VBP matrix splitting (Equations (8)–(9)), stationary iteration (`vbpIterMatrix`, `vbpStep`, Equations (10)–(11)), Algorithm 1 two-step SPD inner solver (`vbpSolveStep1`, `vbpSolveStep2`, `vbpSolve`), and right-preconditioned upper block-triangular form `[[vbpTheta1, vbpTheta2], [0, I]]` (Equation (26)). |
| `Papers/arxiv_2608_29985/QuadraticBounds.lean` | Sections 2–3: complex Euclidean norm identities, extremal eigenvalues of `T⁻¹`, and unit-vector Rayleigh and singular-value bounds for `c = x^* T x` and `b = x^* W T⁻¹ W x` (Equations (14) and (24)). |
| `Papers/arxiv_2608_29985/Convergence.lean` | Section 2: complex eigenpair Schur reduction (Equations (15)–(17)), Rayleigh-quotient eigenvalue formula (Equations (18)–(19)), Theorem 1 global convergence and sharp spectral-radius/iteration equivalences (`vbpIterMatrix_spectralRadius_lt_one_and_tendsto`, `tendsto_vbpStep_complex_iterate`, `vbpIterMatrix_spectralRadius_lt_one_iff`, `vbpStep_forall_tendsto_iff`), Remark 1 realness and eigenvalue/singular-value convergence criteria (`vbpSingularBeta`), and `γ`-invariance of the characteristic polynomial, spectrum, and spectral radius. |
| `Papers/arxiv_2608_29985/Spectrum.lean` | Section 3: Rayleigh enclosure of `vbpTheta1` in `[vbpSpecLower, vbpSpecUpper]` (Equations (22) and (25)), characteristic polynomial factorization, algebraic multiplicity `≥ n` of `1` and repaired spectral enclosure `{1} ∪ [vbpSpecLower, vbpSpecUpper]` for Theorems 2–3 (`vbp_precond_eig_one_and_spectrum`, `vbp_theorem2_unrepaired_counterexample_fin_two`), Theorem 5 minimal-polynomial degree bound `≤ n + 1` (`minpoly_natDegree_vbpPrecond_inv_mul_le`), and Remark 2 exact-arithmetic GMRES termination in at most `n + 1` steps (`vbp_gmres_terminates_in_card_add_one` via `Matrix.gmresIterate`). |
| `Papers/arxiv_2608_29985/Eigenvectors.lean` | Section 3: Theorem 4 coupling operator `vbpEigMatrixK`, spectral nonsingularity criterion `IsUnit (α • 1 - γ • W ^ 2) ↔ ∀ μ ∈ spectrum ℝ W, α / γ ≠ μ ^ 2`, Case I (`ζ = 1`) and Case II (`ζ ≠ 1`) eigenvector characterizations (`eigenspace_one_iff`, `eigenspace_ne_one_iff`), linear independence of `n + r` eigenvectors (`linearIndependent_vbpCase1Eigvec_sumElim_vbpCase2Eigvec`), and existence of a maximal Case II family of rank `r = (W * T⁻¹ * W - α • 1).rank` (`exists_max_case2_eigenvectors`). |
| `Papers/arxiv_2608_29985/HelmholtzOperators.lean` | Section 5, Example 1 (Equation (56)): 2D five-point negative Dirichlet Laplacian `dirichletLaplacian2D` on `Fin m × Fin m`, orthonormal 2D DST-I matrix `dstTwoMatrix`, mesh-scaled Helmholtz matrices `helmholtzTestW` and `helmholtzTestT`, exact extremal eigenvalues, spectral enclosures, and sharp indefiniteness frequency criterion (`isSymmIndefinite_helmholtzTestW_iff`). |
| `Papers/arxiv_2608_29985/StructuralOperators.lean` | Section 5, Example 2 (Equation (62)): structural dynamics frequency-response operators `structDynW`, `structDynT`, `structTestW`, and `structTestT`, 2D DST-I diagonalizations, spectral enclosures, sharp indefiniteness criterion (`isSymmIndefinite_structTestW_iff`), and closed-form `m = 2` (`Fin 2 × Fin 2`) spectral evaluations. |
| `Papers/arxiv_2608_29985/QuasiOptimal.lean` | Sections 4–5: Frobenius-norm objective `vbpFrobObj` (Equation (50)), six-term trace expansion (Equation (51)), completion of the square, first-order calculus stationarity, and strict global minimality of `vbpQuasiOptAlpha` (Equation (52)), comparison parameters (`vhssQuasiOptAlpha`, `bsQuasiOptAlpha`, `mbpQuasiOptAlpha`, `mbpSingularQuasiOptAlpha`), exact 2D DST-I Frobenius-norm formulas, and end-to-end joint verification on Example 1 (`helmholtzTest_two_six_joint_vbp_theory`) and Example 2 (`structTest_two_six_joint_vbp_theory`). |

## Formalization Notes

### Statement and Display Discrepancies (`arXiv:2608.29985v1`)

Formalization notes for Mehdi Makhdomi and Davod Khojasteh Salkuyeh, *A variant of the block
preconditioner for indefinite complex symmetric linear systems*, `arXiv:2608.29985v1`
(`VBP.tex`). All counterexamples and repaired statements reside in
`namespace Papers.arxiv_2608_29985` and are verified under standard Lean axioms.

### 1. Section 3, Theorem 2 (Equation (22), `VBP.tex` lines 401–456): Unit Eigenvalue Omitted from Spectral Interval

- **Source statement**: Under the assumptions of Theorem 1 (`W` symmetric indefinite, `T` symmetric
  positive definite, `α > 0`, `γ > 0`, and `(b - c) / 2 < α` for unit vectors `x ∈ ℂ^n`), Theorem 2
  states that the spectrum of the preconditioned matrix `\mathscr{P}_{\mathrm{VBP}}^{-1}\mathscr{A}`
  satisfies
  \[
    \sigma(\mathscr{P}_{\mathrm{VBP}}^{-1}\mathscr{A}) \subset
      \left[
        \frac{\lambda_{\min}(T) + \sigma_{\min}^2(W)/\lambda_{\max}(T)}{\alpha + \lambda_{\max}(T)},
        \,
        \frac{\lambda_{\max}(T) + \sigma_{\max}^2(W)/\lambda_{\min}(T)}{\alpha + \lambda_{\min}(T)}
      \right].
  \]
- **Discrepancy**: In the proof of Theorem 2 (`VBP.tex` lines 420–424), every eigenvalue
  `\zeta = 1 - \lambda` of `\mathscr{P}_{\mathrm{VBP}}^{-1}\mathscr{A}` is rewritten via Equation
  (19) (`\lambda = (\alpha - b)/(\alpha + c)`). However, in the proof of Theorem 1
  (`VBP.tex` line 349), Equation (19) is derived only for nonzero eigenvalues `\lambda \neq 0`
  of `\mathscr{L}_{\mathrm{VBP}}`. Because the second block row of `\mathscr{R}_{\mathrm{VBP}}`
  vanishes identically, `\lambda = 0` is always an eigenvalue of `\mathscr{L}_{\mathrm{VBP}}` of
  algebraic multiplicity at least `n`, so `\zeta = 1` is always an eigenvalue of
  `\mathscr{P}_{\mathrm{VBP}}^{-1}\mathscr{A}` of algebraic multiplicity at least `n`—as the authors
  subsequently state in Theorem 3 (`VBP.tex` lines 457–459). When `\alpha` is large enough that the
  upper endpoint `vbpSpecUpper` is strictly less than `1`, the eigenvalue `1` lies outside the
  interval in Equation (22).
- **Counterexample under all standing and local assumptions**: On `Fin 2` (`n = 2`), setting
  `W = diag(1, -1)` (symmetric indefinite), `T = I` (symmetric positive definite), `\alpha = 3 > 0`,
  and `\gamma = 1 > 0` gives `b = c = 1` on every unit vector (so `(b - c)/2 = 0 < 3 = \alpha`),
  `1 \in \sigma(\mathscr{P}_{\mathrm{VBP}}^{-1}\mathscr{A})`, and `[vbpSpecLower, vbpSpecUpper] =
  [1/2, 1/2]`, which does not contain `1`. Formalized in
  `vbp_theorem2_unrepaired_counterexample_fin_two` (`Papers/arxiv_2608_29985/Spectrum.lean`).
- **Sharp repair**: All eigenvalues of the `(1, 1)` block `\Theta_1` lie in
  `[vbpSpecLower, vbpSpecUpper]` (`vbpTheta1_spectrum_real_subset`,
  `vbpTheta1_spectrum_complex_mem_Icc`), while all eigenvalues of
  `\mathscr{P}_{\mathrm{VBP}}^{-1}\mathscr{A}` are real, strictly positive, and contained in
  `\{1\} \cup [vbpSpecLower, vbpSpecUpper]` (`vbp_precond_spectrum_real_subset`,
  `vbp_precond_spectrum_complex_subset`, `vbp_precond_eig_one_and_spectrum` in
  `Papers/arxiv_2608_29985/Spectrum.lean`).

### 2. Section 1, Equations (3) and (5) (`VBP.tex` lines 136–152 and 173–188): `(1, 1)` Block of Right Factor in HSS and VHSS Displays

- **Source displays**: Equations (3) and (5) write `\alpha I - W` in the `(1, 1)` block of the
  second matrix factor while equating the product to an expanded `2 \times 2` block matrix whose
  `(1, 1)` block is `\frac{1}{2}(\alpha I + T)`.
- **Discrepancy**: Multiplying out the displayed factors produces
  `\frac{1}{2\alpha}(\alpha I + T)(\alpha I - W)` in the `(1, 1)` block rather than
  `\frac{1}{2}(\alpha I + T)` whenever `W \neq 0` and `\alpha I + T` is nonsingular.
- **Counterexamples under all standing assumptions**: Formalized on `Fin 2` with
  `W = diag(1, -1)`, `T = I`, `\alpha = 3` in `hss_raw_factor_ne_hssPrecond_fin_two` and
  `vhss_raw_factor_ne_vhssPrecond_fin_two` (`Papers/arxiv_2608_29985/Defs.lean`).
- **Sharp repair**: Replacing `\alpha I - W` by `\alpha I` in the `(1, 1)` block of the right
  factor yields the exact expanded block preconditioners `hssPrecond` and `vhssPrecond`
  (`hssPrecond_eq_mul`, `vhssPrecond_eq_mul` in `Papers/arxiv_2608_29985/Defs.lean`).

### 3. Section 2, Equation (9) (`VBP.tex` lines 246–252): Subscript in Remainder Splitting Display

- **Source display**: Equation (9) writes
  `\mathscr{R}_{\text{VBP}} = \mathscr{P}_{\text{MBP}} - \mathscr{A} =
  [[\alpha I - \gamma W^2, W - \gamma W T], [0, 0]]` immediately after `\mathscr{A} =
  \mathscr{P}_{\text{VBP}} - \mathscr{R}_{\text{VBP}}` in Equation (8).
- **Discrepancy**: `\mathscr{P}_{\text{MBP}} - \mathscr{A}` has nonzero `(2, 2)` block
  `(\alpha - 1) T - \alpha^{-1} W^2` in general and does not equal `\mathscr{R}_{\text{VBP}}`; the
  intended minuend matching Equation (8) is `\mathscr{P}_{\text{VBP}}`.
- **Counterexample under all standing assumptions**: Formalized on `Fin 2` with `W = diag(1, -1)`,
  `T = I`, `\alpha = 3`, `\gamma = 1` in `mbpPrecond_sub_ne_vbpRemainder_fin_two`
  (`Papers/arxiv_2608_29985/VBPSplitting.lean`).
- **Sharp repair**: `vbpPrecond W T α γ - vbpRemainder W T α γ = cslBlockMatrix W T`
  (`vbpPrecond_sub_vbpRemainder`, `isMatrixSplitting_vbp` in
  `Papers/arxiv_2608_29985/VBPSplitting.lean`).

### 4. Section 3, Proof of Theorem 5, Equation (42) (`VBP.tex` lines 709–718): Left vs. Right Preconditioned Block-Triangular Form

- **Source display**: Recalling Equation (26), Equation (42) writes the left-preconditioned matrix
  `\mathscr{P}_{\mathrm{VBP}}^{-1}\mathscr{A}` as the upper block-triangular matrix
  `[[\Theta_1, \Theta_2], [0, I]]`.
- **Discrepancy**: As shown in Equation (26) (`VBP.tex` line 463), `[[\Theta_1, \Theta_2],
  [0, I]]` is the right-preconditioned matrix `\mathscr{A}\mathscr{P}_{\mathrm{VBP}}^{-1}`, whereas
  `\mathscr{P}_{\mathrm{VBP}}^{-1}\mathscr{A}` generally has a nonzero `(2, 1)` block.
- **Counterexample under all standing assumptions**: Formalized on `Fin 2` with `W = diag(1, -1)`,
  `T = I`, `\alpha = 3`, `\gamma = 1` in `vbp_left_precond_ne_upper_block_fin_two`
  (`Papers/arxiv_2608_29985/Spectrum.lean`).
- **Sharp repair**: Because `\mathscr{P}_{\mathrm{VBP}}^{-1}\mathscr{A} =
  \mathscr{P}_{\mathrm{VBP}}^{-1}(\mathscr{A}\mathscr{P}_{\mathrm{VBP}}^{-1})\mathscr{P}_{\mathrm{VBP}}`
  is similar to `[[\Theta_1, \Theta_2], [0, I]]`, the degree-`(n + 1)` polynomial
  `\Psi(\lambda) = \Phi_{\Theta_1}(\lambda)(\lambda - 1)` annihilates both matrices, preserving the
  statement of Theorem 5 (`cslBlockMatrix_mul_vbpPrecond_inv` in
  `Papers/arxiv_2608_29985/VBPSplitting.lean`; `aeval_charpoly_mul_sub_one_fromBlocks`,
  `aeval_vbpAnnihilatingPoly_eq_zero`, and `minpoly_natDegree_vbpPrecond_inv_mul_le` in
  `Papers/arxiv_2608_29985/Spectrum.lean`).
