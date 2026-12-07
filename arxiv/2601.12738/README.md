# Monotonicity of Pairs of Operators and Generalized Inertial Proximal Method (`arXiv:2601.12738v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Monotonicity of Pairs of Operators and Generalized Inertial
Proximal Method"* by Ba Khiet Le, Zakaria Mazgouri, and Michel Théra (`arXiv:2601.12738v1`,
`arXiv math.OC (2026)`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing **Ba Khiet Le, Zakaria
Mazgouri, and Michel Théra**, *"Monotonicity of Pairs of Operators and Generalized Inertial Proximal
Method"*, `arXiv:2601.12738v1` (`LMT_2026.tex`). Each item includes
the exact compiled source location in `arXiv:2601.12738v1`, a mathematical explanation, compiling
Lean 4 counterexamples under standard Lean axioms on canonical Hilbert-space carriers satisfying all
standing assumptions, and the corresponding amended theorem.

---

### 1. Step-Size Bound and Neighborhood Invariance in Quasi-Newton Convergence (Theorem 3.7)

- **Compiled source location (`arXiv:2601.12738v1`)**: Section 3.2, equations (5)–(6)
  (lines 736–752) and Theorem 3.7 (lines 754–802).
- **Statement in source**: Given $v(x) = f'(x^*) x$ with $f'(x^*)$ invertible, $\alpha$-strong
  monotonicity of $(f, v)$ on $B(x^*, \varepsilon)$, and
  $W := v^{-1}(B(v(x^*), \varepsilon_1)) \subset B(x^*, \varepsilon)$, equation (6) defines the
  quasi-Newton iteration
  $$x_{k+1} = x_k - h\,(f'(x^*))^{-1} f(x_k), \qquad x_0 \in W,\quad h > 0,$$
  and Theorem 3.7 asserts that if $f(x) = 0$ admits a solution $\tilde{x} \in W$, then $\tilde{x}$
  is the unique solution in $W$ and $(x_k)$ converges linearly to $\tilde{x}$.
- **Mathematical note**:
  Uniqueness of $\tilde{x}$ in $W$ holds unconditionally as stated. For the linear convergence
  conclusion, two conditions used inside the proof (lines 781–801) are omitted from the statement:
  1. **Upper bound on $h > 0$**: Equation (6) allows arbitrary $h > 0$, whereas line 782 of the
     proof specializes to $h = \alpha / L_f^2$ (where $L_f$ is a Lipschitz constant of $f$ on
     $B(x^*, \varepsilon)$; more generally $0 < h < 2 \alpha / L_f^2$). For $h \ge 2 \alpha /
     L_f^2$, even $f = \mathrm{id}$ on $\mathcal{H} = \mathbb{R}$ at $h = 2$ oscillates as
     $x_k = (-1)^k x_0$ inside $W$ without converging.
  2. **Centering of $W$ when $\tilde{x} \ne x^*$**: Line 801 deduces $x_{k+1} \in W$ from the
     contraction estimate $\|v(x_{k+1}) - v(\tilde{x})\| \le q \|v(x_k) - v(\tilde{x})\|$. Because
     $W = \{x : \|v(x) - v(x^*)\| < \varepsilon_1\}$ is centered at $v(x^*)$ rather than
     $v(\tilde{x})$, shrinking distance toward $v(\tilde{x})$ does not automatically preserve
     membership in $B(v(x^*), \varepsilon_1)$ when $\tilde{x} \ne x^*$, even at the proof's step
     size $h = \alpha / L_f^2$. In $\mathcal{H} = \mathbb{R}^2$, a globally $C^1$ map $f$ with
     $x^* = 0$, $f'(0) = I_2$, $\alpha = 1/2$, $L_f = 2$ on $B(0, \varepsilon)$, $\tilde{x} \in W$,
     and $x_0 \in W$ can step outside $B(0, \varepsilon)$ at $k = 1$ under $h = \alpha / L_f^2 =
     1/8$ and remain fixed at a point $x_1 \ne \tilde{x}$.
- **Compiling counterexamples (`Papers/arxiv_2601_12738/QuasiNewtonSharpness.lean`)**:
  - `Papers.arxiv_2601_12738.quasiNewton_oversize_step_counterexample`: exhibits
    $\mathcal{H} = \mathbb{R}$, $f = \mathrm{id}$, $x^* = \tilde{x} = 0$, $\varepsilon = 2$,
    $\alpha = 1$, $L_f = 1$, $\varepsilon_1 = 1$, $x_0 = 1/2 \in W$, and $h = 2 > 0$ for which
    $(x_k)$ remains in $W$ and does not converge to $0$.
  - `Papers.arxiv_2601_12738.quasiNewton_exit_neighborhood_counterexample`: exhibits a globally
    $C^1$ operator $f : \mathbb{R}^2 \to \mathbb{R}^2$ on `EuclideanSpace ℝ (Fin 2)` with
    $x^* = 0$, $f'(0) = \mathrm{id}$, $(f, v)$ $\frac{1}{2}$-strongly monotone and $2$-Lipschitz on
    $B(0, 0.5001)$, $\varepsilon_1 = 0.5$, $\tilde{x} = (0.499, 0) \in W$ with $f(\tilde{x}) = 0$,
    $x_0 = (0.499, 0.031) \in W$, and $h = \alpha / L_f^2 = 1/8$, such that $x_1 \notin W$ and
    $x_k = x_1 \ne \tilde{x}$ for all $k \ge 1$.
- **Unconditional uniqueness and sharp repaired convergence (`Papers/arxiv_2601_12738/LocalQuasiNewton.lean`)**:
  - `Papers.arxiv_2601_12738.quasiNewton_unique_zero_in_neighborhood`: proves unconditional
    uniqueness of $\tilde{x} \in W$.
  - `Papers.arxiv_2601_12738.quasiNewtonSeq_mem_and_linear_convergence`: proves $x_k \in W$ for
    all $k$ and $R$-linear convergence $x_k \to \tilde{x}$ whenever $f$ is $L_f$-Lipschitz on
    $B(x^*, \varepsilon)$ ($L_f > 0$), $h \in (0, 2 \alpha / L_f^2)$, and
    $\|v(x_0) - v(\tilde{x})\| + \|v(\tilde{x}) - v(x^*)\| < \varepsilon_1$.
  - `Papers.arxiv_2601_12738.quasiNewtonSeq_linear_convergence_of_inner_third`: specializes to
    $h = \alpha / L_f^2$ when $\tilde{x}, x_0 \in v^{-1}(B(v(x^*), \varepsilon_1 / 3))$.
  - `Papers.arxiv_2601_12738.exists_quasiNewton_linear_convergence_of_contDiffAt`: composes
    Theorem 3.6 and Theorem 3.7 directly under `ContDiffAt ℝ 1 f xStar` without any extra
    Lipschitz hypothesis.

---

### 2. Pair Monotonicity in the $3 \times 3$ Singular Matrix Example (Remark 3.2 & Example 5.1)

- **Compiled source location (`arXiv:2601.12738v1`)**: Section 3.1, Remark 3.2 (lines 559–565) and
  Section 5, Example 5.1 (lines 1488–1502 and 1531–1544).
- **Statement in source**: For
  $$A = \begin{bmatrix} 1 & 2 & 3 \\ 4 & 5 & 6 \\ 7 & 8 & 9 \end{bmatrix}, \qquad
    B_1 = v_2 = \begin{bmatrix} 1 & 0 & 0 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{bmatrix}, \qquad
    B_2 = v_1 = A + B_1 = \begin{bmatrix} 2 & 2 & 3 \\ 4 & 5 & 6 \\ 7 & 8 & 9 \end{bmatrix},$$
  and $F(x) = A x - b$ with $b = (14, 32, 50)^\top$, Remark 3.2 and Example 5.1 state that $B_2$ is
  invertible, $J_A^{v_2}$ is well-defined, and the pairs $(A, B_1)$, $(A, B_2)$, $(F, v_1)$, and
  $(F, v_2)$ are monotone on $\mathbb{R}^3$.
- **Mathematical note**:
  As stated in the paper, $A$ is singular and non-monotone, $x^* = (1, 2, 3)^\top$ solves
  $F(x^*) = 0$, $B_2 = v_1$ is invertible ($\det B_2 = -3$), and $\gamma A + B_1$ is invertible for
  every $\gamma \ne 0$ ($\det(\gamma A + B_1) = -3 \gamma^2$), so $J_A^{v_2}$ and $J_{\gamma F}^{v_2}$
  ($\gamma > 0$) are indeed single-valued and everywhere defined. However, $B_1^\top A =
  \begin{bmatrix} 1 & 2 & 3 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{bmatrix}$ has indefinite symmetric part:
  at $x = (100, -201, 100)^\top \in \mathbb{R}^3$, $A x = (-2, -5, -8)^\top$,
  $B_1 x = (100, 0, 0)^\top$, and $B_2 x = (98, -5, -8)^\top$, yielding
  $\langle A x, B_1 x \rangle = -200 < 0$ and $\langle A x, B_2 x \rangle = -107 < 0$, so neither
  $(A, B_1)$ nor $(A, B_2)$ (nor $(F, v_2)$, $(F, v_1)$) is globally monotone on $\mathbb{R}^3$.
- **Compiling counterexamples (`Papers/arxiv_2601_12738/GlobalMonotonicity.lean` & `AffineExample.lean`)**:
  - `Papers.arxiv_2601_12738.not_isMonotoneMatrix_transpose_remark32B1_mul`,
    `Papers.arxiv_2601_12738.not_isMonotonePair_remark32_B1`, and
    `Papers.arxiv_2601_12738.not_isMonotonePair_remark32_B2`.
  - `Papers.arxiv_2601_12738.not_isMonotonePair_example51_v1` and
    `Papers.arxiv_2601_12738.not_isMonotonePair_example51_v2` (while confirming invertibility and
    resolvent well-definedness in `Papers.arxiv_2601_12738.isUnit_remark32B2`,
    `Papers.arxiv_2601_12738.isWellDefinedWarpedResolvent_remark32A_v2`, and
    `Papers.arxiv_2601_12738.isWellDefinedWarpedResolvent_example51_v2`).
- **Amended rank-$1$ kernel construction (`GlobalMonotonicity.lean` & `AffineExample.lean`)**:
  Taking $u = (1, -2, 1)^\top \in \ker A \cap \ker A^\top$ and setting $A_1 := u u^\top$ gives
  $A_1^\top A = 0$ identically, so Theorem 3.1 applies directly:
  - Both $(A, A_1)$ and $(A, A + A_1)$ are globally monotone pairs on $\mathbb{R}^3$, with
    $\det(A + A_1) = -108$ and $\det(\gamma A + A_1) = -108 \gamma^2$
    (`Papers.arxiv_2601_12738.isMonotonePair_remark32_repairA1`,
    `Papers.arxiv_2601_12738.isMonotonePair_remark32_repairB2`,
    `Papers.arxiv_2601_12738.isUnit_remark32RepairB2`).
  - Both the invertible companion $v_1^{\mathrm{rep}} = A + A_1$ and the singular rank-$1$
    companion $v_2^{\mathrm{rep}} = A_1$ satisfy Assumption 1 and the convergence guarantees of
    Theorem 4.3 (`Papers.arxiv_2601_12738.example51_gippa_convergence_repairV1`,
    `Papers.arxiv_2601_12738.example51_gippa_singular_kernel_infDist_zero`).

## Source & Attribution

- **Title**: Monotonicity of Pairs of Operators and Generalized Inertial Proximal Method
- **Authors**: Ba Khiet Le, Zakaria Mazgouri, and Michel Théra
- **Copyright**: Copyright © 2026 Ba Khiet Le, Zakaria Mazgouri, and Michel Théra (retained under
  the source license)
- **Source**: <https://arxiv.org/abs/2601.12738>, formalized version `arXiv:2601.12738v1`
  (`arXiv math.OC (2026)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind as
  set forth in Section 5 of `CC BY 4.0` (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2601_12738/` (exported
  by `Papers/arxiv_2601_12738.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from the source preprint `arXiv:2601.12738v1`, translating its
  mathematical definitions, theorems, examples, and proofs into machine-checked Lean 4. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

Every compiled mathematical definition, remark, lemma, proposition, theorem, corollary, and
concrete example in Sections 1–5 of `arXiv:2601.12738v1` is formalized inside
`namespace Papers.arxiv_2601_12738` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s, zero custom axioms, and zero imported megatheorems:

- **Hilbert-space generality and continuous linear kernels**: Set-valued inclusions $0 \in F(x)$,
  monotone and $\alpha$-strongly monotone operator pairs, warped resolvents
  $J_F^v = (F + v)^{-1} \circ v$, $R$-continuity, Opial's weak convergence lemma, local strong
  monotonicity of $(f, f'(x^*))$, the fixed-derivative quasi-Newton method, and the Generalized
  Inertial Proximal Point Algorithm (`GIPPA`) are formalized on arbitrary real inner product and
  Hilbert spaces. Inertial `GIPPA` kernels in Section 4 are typed as continuous linear maps
  `v : H →L[ℝ] H` (the paper assumes bounded linear $v$ at lines 1199–1200, 1304, and 1373 so
  $v^{-1}$ is continuous under the Open Mapping Theorem when $v$ is bijective; Remark 4.4's
  non-inertial `GPPA` properties are proved for arbitrary nonlinear maps `v : H → H`).
- **Unconditional linear rate across the full inertial interval**: In Section 4 (Theorem 4.3(iv)),
  in addition to formalizing both the warped and primal explicit small-inertia contraction bounds,
  a two-step Lyapunov argument establishes $R$-linear convergence of both $(v(x_n))$ and (for
  bijective $v$) $(x_n)$ across the entire inertial parameter range $\bar{\alpha} \in [0, 1/3)$.
- **Statement discrepancies**: Two statement discrepancies in `arXiv:2601.12738v1` (step-size and
  centering conditions in Theorem 3.7, and pair monotonicity of the $3 \times 3$ matrix example in
  Remark 3.2 / Example 5.1) are documented in `## Formalization Notes` alongside compiling
  counterexamples and sharp amended theorems.

## Section-to-Module Mapping

| Paper section (`arXiv:2601.12738v1`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2601_12738.lean` | Public re-export of all nine paper modules |
| Section 2: Monotone Pairs & Warped Resolvents | `Papers/arxiv_2601_12738/WarpedResolvent.lean` | `fixedPointSet`, `IsMonotonePair`, `IsStronglyMonotonePair`, `IsStronglyMonotonePairOn` (Eq. (3), Rem. 2.1); `IsWellDefinedWarpedResolvent`, `setWarpedResolvent`, `warpedResolvent`, `IsMonotonePair.isDisjointlyInjective_opAdd_opSmul_of_norm_sub_le`, `IsMonotonePair.isWellDefinedWarpedResolvent_opSmul_of_continuous` (Def. 2.2, Rem. 2.3) |
| Section 2: Regularity, Recurrences & Opial Lemma | `Papers/arxiv_2601_12738/InertialRecurrence.lean` | `IsWeakSeqClusterPt`, `HasStronglyWeaklyClosedGraph`, `HasClosedGraphAt`, `IsRContinuousAt` (Def. 2.4); `norm_smul_add_one_sub_smul_sq` (Lem. 2.5); `exists_tendsto_of_le_mul_add_summable`, `summable_of_le_mul_add_summable_of_lt_one` (Lem. 2.6); `isBounded_and_summable_and_exists_tendsto_of_inertial_recurrence` (Lem. 2.7); `opial_weak_convergence` (Lem. 2.8) |
| Section 3.1: Global Monotonicity | `Papers/arxiv_2601_12738/GlobalMonotonicity.lean` | `isMonotonePair_add_of_isMonotoneMatrix_transpose_mul` and `isMonotonePair_add_of_inner_adjoint_nonneg` (Thm. 3.1); $3 \times 3$ matrix counterexamples and rank-$1$ kernel repair (Rem. 3.2); `exists_orthogonal_diagonal_of_isSymm_not_isUnit` and `isUnit_and_isMonotonePair_orthogonal_replaceZeroDiag` (Prop. 3.3); flexible/non-invertible diagonal companion `isMonotonePair_orthogonal_diagonal_of_mul_nonneg` and `not_isUnit_and_isMonotonePair_orthogonal_self_of_exists_zero` (Rem. 3.4); `isUnit_and_isMonotonePair_inv_transpose_replaceZeroDiag` (Thm. 3.5) |
| Section 3.2: Local Strong Monotonicity & Quasi-Newton | `Papers/arxiv_2601_12738/LocalQuasiNewton.lean` | `exists_isStronglyMonotonePairOn_and_lipschitzOnWith_ball_of_contDiffAt` and `exists_isStronglyMonotonePairOn_ball_of_contDiffAt` (Thm. 3.6); `quasiNewtonNeighborhood`, `quasiNewtonSeq` (Eq. (6)); `quasiNewton_unique_zero_in_neighborhood`, `quasiNewtonSeq_mem_and_linear_convergence`, `quasiNewtonSeq_linear_convergence_of_inner_third`, and `exists_quasiNewton_linear_convergence_of_contDiffAt` (Thm. 3.7) |
| Section 3.2: Quasi-Newton Sharpness Counterexamples | `Papers/arxiv_2601_12738/QuasiNewtonSharpness.lean` | `quasiNewton_oversize_step_counterexample` and `quasiNewton_exit_neighborhood_counterexample` (sharpness of step-size and centering hypotheses in Thm. 3.7) |
| Section 1 & Section 4: GIPPA & Energy Estimates | `Papers/arxiv_2601_12738/InertialProximal.lean` | `gippaSeq`, `gippaExtrap`, stopping criterion `gippaSeq_mem_zeroSet_of_eq_gippaExtrap`, classical `PPA` specialization; `IsMonotoneWarpedKernel` (Assumption 1), `IsStronglyMonotoneWarpedKernel` (Assumption 1'); `gippa_norm_sub_sq_step_le` (Lem. 4.1); `gippa_isBounded_and_summable_norm_sub_sq` (Cor. 4.2); nonlinear-kernel `GPPA` properties `gppa_nonlinear_tendsto_norm_sub_zero`, `gppa_nonlinear_weakSeqClusterPt_mem_zeroSet`, `gppa_nonlinear_tendsto_infDist_zeroSet_zero` (Rem. 4.4) |
| Section 4: Main GIPPA Convergence Analysis | `Papers/arxiv_2601_12738/InertialConvergence.lean` | `gippa_tendsto_norm_extrap_sub_zero`, `gippa_tendsto_residual_zero`, `gippa_weakSeqClusterPt_mem_zeroSet`, `gippa_tendsto_infDist_zeroSet_zero`, `gippa_weak_convergence`, `gippa_strong_convergence`, `gippa_linear_convergence_map`, `gippa_explicit_rate_map_of_small_alpha`, `gippa_explicit_rate_of_small_alpha`, `gippa_linear_convergence` (Thm. 4.3) |
| Section 5: Singular Affine Example | `Papers/arxiv_2601_12738/AffineExample.lean` | Example 5.1 singular affine inclusion, Hoffman $R$-continuity `isRContinuousAt_opInv_example51Op`, and repaired invertible and singular rank-$1$ kernel `GIPPA` convergence (`example51_gippa_convergence_repairV1`, `example51_gippa_singular_kernel_infDist_zero`) |
| Section 5: Nonlinear Trigonometric Example | `Papers/arxiv_2601_12738/TrigonometricExample.lean` | Example 5.2 nonlinear non-monotone trigonometric system, $\frac{1}{10}$-strong pair monotonicity `isStronglyMonotonePair_example52`, unique zero existence via Minty surjectivity, and global $R$-linear and explicit small-inertia convergence (`example52_gippa_linear_convergence`, `example52_gippa_explicit_small_alpha_rate`, `example52_gippa_explicit_primal_small_alpha_rate`) |
