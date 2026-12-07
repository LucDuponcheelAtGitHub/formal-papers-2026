# Formalization of *A High-Order Conformal FEM for Multidimensional Nonlinear Collisional Breakage Equations: Analysis and Computation* (`arXiv:2604.10613v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records statement discrepancies, false/underspecified numerical benchmark claims,
and typographical notes encountered while formalizing Arushi Arushi and Naresh Kumar, *"A High-Order
Conformal FEM for Multidimensional Nonlinear Collisional Breakage Equations: Analysis and
Computation"*, `arXiv:2604.10613v1` (`NCFE.tex`), under standard
Lean axioms. Every substantive discrepancy is accompanied by a machine-checked counterexample on
$\mathcal{D} = (0, 1)$ or $\mathbb{R}_+^1$ in
`Papers/arxiv_2604_10613/ErrataCounterexamples.lean` and
`Papers/arxiv_2604_10613/CaseAndBlowupErrata.lean`.

---

### 1. Off-Diagonal Basis Cross Terms in the Semidiscrete and Fully Discrete Matrix Forms

- **Source location**: `arXiv:2604.10613v1` (`NCFE.tex`), Section 3.1, Eq. (10) and
  matrix ODE system (lines 348–371), and Section 4, coordinate equations and residuals
  $\mathbf{F}(\boldsymbol{\alpha}^n)$, $\mathbf{G}(\boldsymbol{\alpha}^n)$ (lines 864–903).
- **Observation**: Substituting $u_h(\mathbf{x}, t) = \sum_{i=1}^M \alpha_i(t) \varphi_i(\mathbf{x})$
  into the quadratic forms $\mathcal{A}(u_h, u_h; \varphi_j)$ and $\mathcal{B}(u_h, u_h; \varphi_j)$
  yields the full double sums $\sum_{i=1}^M \sum_{k=1}^M \alpha_i \alpha_k
  \mathcal{A}(\varphi_i, \varphi_k; \varphi_j)$ and $\sum_{i=1}^M \sum_{k=1}^M \alpha_i \alpha_k
  \mathcal{B}(\varphi_i, \varphi_k; \varphi_j)$, whereas Eq. (10) and lines 359–369,
  865–903 retain only the diagonal Hadamard-square terms $\sum_{i=1}^M \alpha_i^2
  \mathcal{A}(\varphi_i, \varphi_i; \varphi_j)$ and $\sum_{i=1}^M \alpha_i^2
  \mathcal{B}(\varphi_i, \varphi_i; \varphi_j)$. Because distinct nodal Lagrange shape functions on
  a common mesh cell have overlapping support, the off-diagonal cross terms ($i \ne k$) do not
  vanish in general.
- **Formalization resolution**: `SemidiscreteStability.lean` defines both the full trilinear tensors
  `aggTensor`, `breakTensor`, and `semidiscreteQuadRHS`—proving exact equivalence between the
  variational Eq. (9) and the coordinate ODE
  $\mathbf{M} \boldsymbol{\alpha}'(t) = \mathrm{semidiscreteQuadRHS}(\boldsymbol{\alpha}(t))$
  (`semidiscrete_variational_iff_mulVec`, `semidiscrete_variational_iff_ode`)—and the diagonal
  matrices `aggDiagMatrix`, `breakDiagMatrix`, and `hadamardSq`. Likewise,
  `FullyDiscreteStability.lean` defines `bdf1CoordResidual`, `bdf2CoordResidual`, and
  `bdf2Jacobian` from the full bilinear coordinate expansion (`isBDF2Solution_iff_coordResiduals`).
- **Counterexample (`ErrataCounterexamples.lean`)**: On $\mathcal{D} = (0, 1)$ with the conforming
  $P_1$ Lagrange space $\mathrm{span}\{1 - x, x\}$ (`P1Submodule`, `P1Basis`), collision kernel
  $\Gamma \equiv 1$ (`ce1Gamma`), breakage kernel $\beta(x, y, z) = 6 \max(0, y_0 - x_0)$
  (`ce1Beta`), and coefficient vector $\boldsymbol{\alpha} = (1, 1)^\top$ ($u_h \equiv 1$),
  `ce1_aggForm_full_eq_half` and `ce1_aggDiagMatrix_sum_eq_quarter` establish
  $\mathcal{A}(u_h, u_h; \varphi_0) = 1/2$ versus $\sum_i \alpha_i^2 A_{i0} = 1/4$, and
  `ce1_semidiscreteQuadRHS_ne_hadamardSq` proves that the full variational right-hand side is not
  equal to $(\mathbf{B} - \mathbf{A})^\top \boldsymbol{\alpha}^{\odot 2}$.

---

### 2. Finite-Time Blow-Up Refuting Global `[0, T]` Semidiscrete Existence (Section 3.1)

- **Source location**: `arXiv:2604.10613v1` (`NCFE.tex`), Section 3.1, *"Existence and Uniqueness
  of the Semidiscrete Solution"* (lines 449–454).
- **Observation**: Lines 449–454 invoke the classical Cauchy–Lipschitz (Picard–Lindelöf) theorem
  to assert global existence of $\boldsymbol{\alpha}(t) \in C^1([0, T]; \mathbb{R}^M)$ on any
  interval $[0, T]$ for *arbitrary* initial conditions $\boldsymbol{\alpha}^0 \in \mathbb{R}^M$.
  Because the semidiscrete vector field $\mathbf{M}^{-1}\mathbf{F}(\boldsymbol{\alpha})$ is
  quadratic, Picard–Lindelöf only guarantees local existence on $[0, \delta]$ for some $\delta > 0$,
  and solutions with large or non-dissipative initial data can blow up in finite time.
- **Formalization resolution**: `SemidiscreteStability.lean` proves local Cauchy–Lipschitz
  existence (`exists_local_semidiscreteSolution`) on $[0, \delta]$, global uniqueness on $[0, T]$
  when two solutions exist (`semidiscreteSolution_unique`), and the finite-time a priori bound
  $\|u_h(t)\| \le \|u_h(0)\| / (1 - K t \|u_h(0)\|)$ up to $t < 1 / (K \|u_h(0)\|)$
  (`semidiscrete_stability_le`).
- **Counterexamples (`CaseAndBlowupErrata.lean`)**:
  - On `P1Submodule` ($\mathcal{D} = (0, 1)$, $\Gamma \equiv 1$, $\beta \equiv 0$, initial datum
    $u_0 \equiv -1$), `isSemidiscreteSolution_blowupNegUh` constructs the exact solution
    $u_h(t) = -(1 - t)^{-1} \mathbf{1}$ on $[0, T]$ for every $T < 1$, and
    `semidiscrete_global_existence_false` proves that no `IsSemidiscreteSolution` exists on
    $[0, 2]$.
  - On the conforming constant subspace `P0Submodule = span {1} ⊆ P1Submodule` with
    bounded nonnegative kernels $\Gamma \equiv 1$ (`ce1Gamma`) and $\beta(x, y, z) =
    12 \max(0, y_0 - x_0)$ (`ce3Beta`) and strictly positive initial datum $u_0 \equiv 1$,
    `isSemidiscreteSolution_blowupPosUh` constructs the nonnegative solution
    $u_h(t) = (1 - t)^{-1} \mathbf{1}$ on $[0, T]$ for every $T < 1$, and
    `semidiscrete_global_existence_nonneg_false` disproves global existence on $[0, 2]$.

---

### 3. Degree Condition in Hypervolume Conservation and Sign-Changing Basis Functions in Number Preservation

- **Source location**: `arXiv:2604.10613v1` (`NCFE.tex`), Section 3.2, *"Hypervolume
  Conservation"* (lines 522–572) and *"Number Preservation"* (lines 574–622).
- **Observation**:
  1. Line 526 tests Eq. (10) with $\phi_j(\mathbf{x}) = \prod_{i=1}^d x_i$ without noting
     that a total-degree-$r$ simplicial conforming space $V_h^r$ contains the coordinate monomial
     $\prod_{i=1}^d x_i$ only when $r \ge d$ (see `prodCoord_mem_lagrangeSubmodule` in
     `PaperLib/NumericalAnalysis/FiniteElement/LagrangeSpace/Simplicial.lean`). For example,
     $P_1$ simplicial elements in $d \ge 2$ do not contain $\prod_{i=1}^d x_i$.
  2. In *"Number Preservation"*, testing Eq. (9) with $\phi_h \equiv 1 \in V_h$ gives
     $$\frac{d}{dt} \int_{\mathcal{D}} u_h(\mathbf{x}, t)\, d\mathbf{x}
       = \int_{\mathcal{D}} \int_{\mathcal{D}} (\nu(\mathbf{y}, \mathbf{z}) - 1)
         \Gamma(\mathbf{y}, \mathbf{z}) u_h(\mathbf{y}, t) u_h(\mathbf{z}, t)\, d\mathbf{y}\,
         d\mathbf{z}.$$
     Lines 608–618 keep only the diagonal sum $\sum_i \alpha_i^2 \iint (\nu - 1)\Gamma
     \varphi_i(y)\varphi_i(z)$ and invoke $\varphi_i \ge 0$ (line 614) to conclude
     $\frac{d}{dt} \int_{\mathcal{D}} u_h\, d\mathbf{x} \ge 0$. High-order Lagrange nodal basis
     functions ($r \ge 2$) take negative values (`p2NodalPoly_zero_sign_change`:
     $\psi_0(3/4) = -1/8 < 0$), and even for $r = 1$ an arbitrary state $u_h \in V_h$ can change
     sign, for which $(\nu - 1)\Gamma$ need not be positive semidefinite on $L^2(\mathcal{D})$.
     (On lines 558 and 594, the intermediate displays $I_i^{\mathrm{loss}}$ and $J_i^{\mathrm{gain}}$
     also contain minor domain/index typos $\int_{\mathbf{x}}^{\mathbf{x}_{\max}}$ for
     $\int_{\mathcal{D}}$ and $\varphi_i(\mathbf{x})$ for $\varphi_i(\mathbf{z})$, which do not
     affect the Fubini cancellation for Eq. (9).)
- **Formalization resolution**: `SemidiscreteStability.lean` requires `truncHypervolL2 xMax hx ∈ V_h`
  for hypervolume conservation (`semidiscrete_hasDerivWithinAt_truncHypervolMoment_zero`,
  `semidiscrete_truncHypervolMoment_eq_init`), proves the exact zeroth-moment derivative identity
  for all $u_h \in V_h$ when $1 \in V_h$ (`semidiscrete_hasDerivWithinAt_truncNumberMoment`), and
  establishes nonnegativity and monotonicity under pointwise a.e. nonnegativity
  $0 \le_{\mathrm{a.e.}} u_h(t)$ (`semidiscrete_truncNumberMoment_rate_nonneg`,
  `semidiscrete_truncNumberMoment_monotoneOn`). Notice also that a globally bounded breakage kernel
  $\beta \le b_0$ on $\mathcal{D} = (0, x_{\max})$ satisfies $\int_0^y \beta(x, y, z)\, dx \le b_0
  \prod_i y_i \to 0$ as $y \to 0^+$, whereas physical kernels such as binary breakage
  $\beta(x, y, z) = 2^d / \prod_i y_i$ paired with $\Gamma(y, z) = \prod_i y_i \prod_i z_i$ have
  bounded combined product $\beta \Gamma$; the moment-law theorems use `IsBoundedCombinedKernel`
  (`isBoundedCombinedKernel_shatter_product`).
- **Counterexample (`ErrataCounterexamples.lean`)**: On $\mathcal{D} = (0, 1)$ with binary breakage
  $\beta(x, y, z) = 2 / y_0$ for $0 < x_0 \le y_0$ (`ce2Beta`, satisfying `HasNoOversizeFragments`,
  `HasFragmentMultiplicity` with $\nu \equiv 2$, and `ConservesFragmentHypervolume`), symmetric
  nonnegative collision kernel $\Gamma(y, z) = y_0 z_0 (y_0 - z_0)^2$ (`ce2Gamma`, satisfying
  `IsBoundedCollisionKernel xMax1 ce2Gamma 1` and `IsBoundedCombinedKernel xMax1 ce2Beta ce2Gamma
  2`), and $u_h(x) = 1 - 2 x_0 \in P_1$ (`ce2SignChangingUh_mem_P1Submodule`),
  `ce2_numberMoment_rate_eq` and `ce2_numberMoment_rate_neg` prove
  $\mathcal{B}(u_h, u_h; 1) - \mathcal{A}(u_h, u_h; 1) = -1/180 < 0$.

---

### 4. Integrand Squares and Uniform Amplitude Control in Semidiscrete Error Analysis

- **Source location**: `arXiv:2604.10613v1` (`NCFE.tex`), Section 3 (*"A Priori Error Estimate for
  the Semidiscrete Scheme"*), Theorem 3.3 (lines 638–643 and 798–805).
- **Observation**: Line 641 prints the time-integral term without squares as
  $(\int_0^t (\|u\|_{H^{r+1}} + \|u_t\|_{H^{r+1}})\, ds)^{1/2}$, whereas the proof's derivation and
  concluding display (lines 766–803) establish the dimensionally homogeneous squared integrand
  $(\int_0^t (\|u(s)\|_{H^{r+1}}^2 + \|u_t(s)\|_{H^{r+1}}^2)\, ds)^{1/2}$. In addition, as noted in
  the proof (lines 685 and 709), the local Lipschitz constants $C_{\mathcal{A}}, C_{\mathcal{B}}$
  depend on upper bounds for $\|u\|_{L^2(\mathcal{D})}$ and $\|u_h\|_{L^2(\mathcal{D})}$; an
  $h$-independent constant $C$ over $[0, T]$ holds either under an explicit uniform $L^2(\mathcal{D})$
  bound $\|u_h(\tau)\| \le R$ or unconditionally on the Lemma 3.1 stability horizon
  $K T \|u(0)\|_{L^2(\mathcal{D})} < 1$ (since $\|u_h(0)\| = \|\Pi_h u(0)\| \le \|u(0)\|$).
- **Formalization resolution**: `SemidiscreteError.lean` formalizes both `semidiscrete_error_le_of_bound`
  (for general $1 \le r$ and $0 \le s \le r$ given uniform $L^2(\mathcal{D})$ bounds) and the
  unconditional $h$-independent estimate `semidiscrete_error_le` under
  $K T \|u(0)\|_{L^2(\mathcal{D})} < 1$ with the squared integrand of lines 799–803, extending the
  degree range from $r > 1$ to all $r \ge 1$.

---

### 5. Amplitude Dependence and Typos in Fully Discrete BDF2 Stability (Lemma 4.1)

- **Source location**: `arXiv:2604.10613v1` (`NCFE.tex`), Section 4, Lemma 4.1 (lines 999–1159).
- **Observation**:
  1. Lemma 4.1 states the backward Euler step-1 bound $\|U_h^1\| \le (1 - K \Delta t)^{-1/2}
     \|U_h^0\|$ and the BDF2 triple-norm bound under the amplitude-independent condition $\Delta t <
     \frac{1}{4 K}$, where $K = C_0 b_0 |\mathcal{D}|^{3/2} + C_0 |\mathcal{D}|^{1/2}$. In the
     proof (lines 1097–1104 and 1125–1129), passing from the cubic bound $4 \Delta t C \|U_h^n\|^3$
     to a linear discrete Grönwall inequality in $|||U_h^n|||^2$ uses an upper bound $\|U_h^n\| \le R$,
     so the effective constant is $K R$ rather than $K$. Because the equation is scaling-nonlinear,
     $\Delta t < \frac{1}{4 K}$ alone does not control $\|U_h^1\| / \|U_h^0\|$ for arbitrarily large
     initial data.
  2. Even with $R = 1$, line 1004 prints $(1 - K \Delta t)^{-1/2}$ (missing the factor of $2$
     derived in proof line 1129, $(1 - 2 K \Delta t)^{-1/2}$), and line 1008 writes $N - 2$ in the
     exponential factor for $|||U_h^n|||^2$ whereas the step index is $n - 2$.
- **Formalization resolution**: `FullyDiscreteStability.lean` proves `bdf2_stability_step_one`
  (with the exact factor $(1 - 2 K R \tau)^{-1/2}$ under $\|U_h^1\| \le R$ and $2 K R \tau < 1$),
  `bdf2_stability_step_one_tripleNormSq`, `bdf2_stability_tripleNormSq_le` (with step index $n - 2$
  under $\|U_h^m\| \le R$ and $4 K R \tau < 1$), and `bdf2_stability_norm_le_uniform`, as well as the
  unconditional bootstrap theorem `existsUnique_bdf2Solution_in_ball_and_norm_le` establishing
  existence, uniqueness, and uniform $h$-independent stability in $\{w \in V_h \mid \|w\| \le R\}$
  when $4 K R \tau \le \frac{1}{2}$ and $\frac{5}{3} K_T \|\Pi_h u_{\mathrm{in}}\| \le \frac{2}{3} R$.
- **Counterexample (`ErrataCounterexamples.lean`)**: On $\mathcal{D} = (0, 1)$ with the conforming
  $P_2$ Lagrange space (`P2Submodule`), $\Gamma \equiv 1$ ($C_0 = 1$),
  $\beta(x, y, z) = 12 \max(0, y_0 - x_0)$ ($b_0 = 12$, $K = 13$), and $\tau = 1/1000 <
  \frac{1}{4 K} = \frac{1}{52}$, `isBDF2Solution_ce3Uh` constructs an exact step-1 solution in
  $P_2$ with $\|U_h^1\|^2 = \frac{21}{16} \|U_h^0\|^2$ and $\|U_h^0\| \ne 0$ (`ce3_norm_sq_rel`),
  violating $(1 - K \tau)^{-1/2} \|U_h^0\| \ge \|U_h^1\|$ (`ce3_unguarded_step_one_bound_false`).

---

### 6. Bounded-Ball Branch Selection and Index Mismatch in Theorem 4.2 Convergence

- **Source location**: `arXiv:2604.10613v1` (`NCFE.tex`), Section 4, *"Existence and Uniqueness"*
  (lines 904–920), and Section 4.1, Theorem 4.2 (lines 1171–1328).
- **Observation**:
  1. At each implicit time step, Eq. (11) is a quadratic algebraic system on $V_h$. Its
     Jacobian $\mathbf{J}(\boldsymbol{\alpha})$ is affine in $\boldsymbol{\alpha}$, so for small
     $\tau$ it is coercive on any bounded ball $\{w \in V_h \mid \|w\|_{L^2(\mathcal{D})} \le R\}$
     rather than globally on all of $V_h$, and the unguarded quadratic equation admits parasitic
     $O(1 / \Delta t)$ roots far from the origin. Without restricting $U_h^n$ to a bounded ball
     $\|U_h^n\|_{L^2(\mathcal{D})} \le R$, a solution of Eq. (11) can jump to a parasitic
     root and fail to converge as $\Delta t \to 0$.
  2. Line 1174 assumes regularity $u \in H^1(0, T; H^{s+1}(\mathcal{D})) \cap H^3(0, T;
     L^2(\mathcal{D}))$ with $s \in \{1, 2, \dots, r\}$, whereas lines 1181–1327 write $h^{2(r+1)}$
     and $\|u\|_{H^{r+1}}$ in both the theorem statement and the proof; the optimal spatial order
     matching $H^{s+1}(\mathcal{D})$ regularity is $h^{2(s+1)}$ (reducing to $h^{2(r+1)}$ when
     $s = r$).
- **Formalization resolution**: `FullyDiscreteStability.lean` proves local Jacobian coercivity and
  invertibility (`dotProduct_bdf2Jacobian_mulVec_pos`, `isUnit_bdf2Jacobian`) and unique single-step
  solvability in $\{w \in V_h \mid \|w\| \le R\}$ (`existsUnique_bdf1_step_in_ball`,
  `existsUnique_bdf2_step_in_ball`). `FullyDiscreteConvergence.lean` proves Theorem 4.2 with optimal
  spatial rate $h^{2(s+1)}$ for all $0 \le s \le r$ (and $s = r$ specializations) both for any
  bounded-amplitude BDF2 solution (`bdf2_convergence_sq_le`, `bdf2_convergence_top_degree_sq_le`)
  and unconditionally via the bounded-ball bootstrap (`bdf2_convergence_bootstrap_sq_le`).
- **Counterexample (`ErrataCounterexamples.lean`)**: On $\mathcal{D} = (0, 1)$ with `P1Submodule`,
  $\Gamma \equiv 1$, $\beta \equiv 0$, and exact solution $u \equiv 0$, both $U \equiv 0$
  (`isBDF2Solution_zero_ce4`) and the parasitic sequence $U_{\mathrm{par}}^n = 0$ ($n < N$),
  $U_{\mathrm{par}}^N = -\frac{3}{2 \Delta t}$ (`isBDF2Solution_ce4ParasiticSol`) satisfy
  `IsBDF2Solution` for all $N \ge 2$; at $U_{\mathrm{par}}^N$ the Jacobian quadratic form is
  $-\frac{3}{2 \Delta t} < 0$ (`ce4_bdf2Jacobian_neg_on_ones`), and
  $\|U_{\mathrm{par}}^N - u(t_N)\|^2 = \frac{9}{4 \Delta t^2}$ refutes any $O(\Delta t^4)$ error
  bound without bounded-ball selection (`ce4ParasiticSol_norm_sq`, `ce4_not_order_timeStep_sq`).

---

### 7. False and Underspecified Analytical Moment Claims in Section 5.1 Test Cases 3 and 4

- **Source location**: `arXiv:2604.10613v1` (`NCFE.tex`), Section 5.1, Test Case 3 (lines
  1679–1787) and Test Case 4 (lines 1791–1918).
- **Observation**:
  1. **Test Case 3 (lines 1679–1682)**: Claims that the breakage kernel $\beta(x, y; z) =
     \frac{3}{2} x^{1/2} y^{1/2}$ (`ceCase3Beta`), collision kernel $\Gamma(x, y) = x y$, and
     initial condition $u_0(x) = e^{-x}$ yield $\mathcal{M}_0(t) = 1 + t$ and $\mathcal{M}_1(t) = 1$.
     In fact, $\int_0^y \beta(x, y; z)\, dx = y^2$ (strictly less than $2$ for $y \in (0, \sqrt{2})$),
     $\int_0^y x \beta(x, y; z)\, dx = \frac{3}{5} y^3 \ne y$, and at $t = 0$ the continuous NCBE
     operator produces $\mathcal{M}_0'(0) = 5 \ne 1$ and $\mathcal{M}_1'(0) = \frac{62}{5} \ne 0$.
  2. **Test Case 4 (lines 1791–1793)**: Specifies $\Gamma(x, y) = x^{1/3} y^{1/3}$ (`ceCase4Gamma`),
     $u_0(x) = e^{-x}$, and an unspecified *"random binary fragmentation rate"*, claiming
     $\mathcal{M}_0(t) = 1 + \frac{49}{50} t$ and $\mathcal{M}_1(t) = 1$. For *every* binary
     breakage kernel ($\nu \equiv 2$), the exact initial total-number rate is independent of the
     fragment distribution and equals $\mathcal{M}_0'(0) = \bigl(\int_0^\infty r^{1/3} e^{-r}\,
     dr\bigr)^2 = \Gamma_{\mathrm{Euler}}(4/3)^2 \approx 0.7974 \ne \frac{49}{50} = 0.98$.
- **Counterexamples (`CaseAndBlowupErrata.lean`)**:
  - `ceCase3Beta_integral_lowerBox` and `ceCase3Beta_not_hasFragmentMultiplicity` prove
    $\int_0^y \beta = y^2$ and refute `HasFragmentMultiplicity`;
    `ceCase3Beta_hypervol_integral_lowerBox` and `ceCase3Beta_not_conservesFragmentHypervolume`
    prove $\int_0^y x \beta = \frac{3}{5} y^3$ and refute `ConservesFragmentHypervolume`;
    `ceCase3_rate_totalNumber_eq` and `ceCase3_rate_totalHypervol_eq` prove $\mathcal{M}_0'(0) = 5$
    and $\mathcal{M}_1'(0) = \frac{62}{5}$.
  - `ceCase4_rate_totalNumber_lt` proves $0 \le \mathcal{M}_0'(0) \le (377/384)^2 < 49/50$ for
    every binary breakage kernel (`HasFragmentMultiplicity (posOrthant 1) β (fun _ _ ↦ 2)`), and
    `ceCase4_uniform_binary_rate_lt` specializes this unconditionally to `binaryBreakage1D`.

---

### 8. Minor Typographical Notes

- **Continuous test space (`NCFE.tex`, Section 2.1, Eq. (6), line 233)**: Line 233
  writes $V := H^1_0(\mathcal{D})$ for the continuous weak formulation while Section 2.2 (lines 262,
  310) defines the conforming Lagrange space $V_h \subset C^0(\overline{\mathcal{D}})$ without
  boundary conditions (so $1, \prod_i x_i \in V_h$ in Section 3.2). Because Eq. (6)
  contains no spatial derivatives, $L^2(\mathcal{D})$ continuity of $\mathcal{A}$ and $\mathcal{B}$
  and density of $H^1_0(\mathcal{D})$ in $L^2(\mathcal{D})$ imply that Eq. (6) on
  $H^1_0(\mathcal{D})$ is equivalent to testing against all of $L^2(\mathcal{D})$
  (`isWeakSolutionOn_truncH10Submodule_iff_top`), including $V_h$.
- **Section 5 prose and benchmark display typos (`NCFE.tex`, lines 1566, 2048, 2257, 2325, 2384)**:
  - Line 1566 prints $\mathcal{M}_0(t) = \frac{1}{1 - x}$ in prose where Table 3 (line 1570) gives
    $\mathcal{M}_0(t) = \frac{1}{1 - t}$ (`riccati_moment_eq_inv_one_sub`).
  - Line 2048 (Test Case 6) prints the initial distribution as $u(\mathbf{x}, 0) =
    \delta(x_1, 0)\delta(x_2, 0)\delta(x_3, 0)$ where $\mathcal{M}_{111}(0) = 1$ requires
    $\delta(x_1 - 1)\delta(x_2 - 1)\delta(x_3 - 1)$ (compare line 1923 in 2D).
  - Line 2257 (Section 5.2.1, Test Case 2) writes $u(x, y, t) = e^{-tx}[2t + t^2(1 - x)] +
    \delta(x - 1) e^{-t}$, omitting the spatial indicator $\mathbf{1}_{(0, 1)}(x)$ (fragments of
    monodisperse size-$1$ particles cannot exceed size $1$, and without
    $\mathbf{1}_{(0, 1)}$ the smooth term turns negative for $x > 1 + 2/t$ and shifts both
    moments by $+e^{-t}$); `ExactBenchmarks.lean` defines
    `diracCase2Density` with $\mathbf{1}_{(0, 1)}(x)$ and proves both moments $\mathcal{M}_0 =
    1 + t$, $\mathcal{M}_1 = 1$ and the measure-valued PDE identity.
  - Lines 2325 and 2384 (Sections 5.2.2–5.2.3, Test Cases 3 and 4) write $u(\mathbf{x}, 0)$ for
    the time-dependent exact profiles $u(\mathbf{x}, t) = (1 + t)^{2d} e^{-(1+t)\sum_i x_i}$,
    which satisfy the NCBE with the nonzero manufactured source term `manufacturedProductSource` as
    noted in Section 6 (line 2473) and proved in `ExactBenchmarks.lean`
    (`hasDerivAt_manufacturedProductProfile_pde`).

## Source & Attribution

- **Title**: *A High-Order Conformal FEM for Multidimensional Nonlinear Collisional Breakage Equations: Analysis and Computation*
- **Author(s)**: Arushi Arushi, Naresh Kumar
- **Copyright**: Copyright © 2026 Arushi Arushi, Naresh Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.10613 (`arXiv:2604.10613v1`, submitted 2026-04-12); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Verification Scope

This directory contains a Lean 4 formalization of the mathematical definitions, variational formulations, stability bounds, moment conservation laws, convergence theorems, analytical benchmark solutions, and moment laws from `NCFE.tex` (`arXiv:2604.10613v1`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiom declarations.

- **Covered mathematical scope**: All compiled definitions, continuous and truncated NCBE integral models, kernel invariants, continuous moment dynamics, weak formulations, conforming Lagrange discretizations (1D and multidimensional simplicial spaces with optimal $O(h^{s+1})$ $L^2$-projection error estimates), semidiscrete ODE well-posedness and stability (Lemma 3.1), discrete hypervolume conservation and particle-number growth, semidiscrete convergence (Theorem 3.3), fully discrete $\mathrm{BDF}2$ solvability (Eq. (11)), Jacobian coercivity, stability (Lemma 4.1), and squared-$L^2$ $O(h^{2(s+1)} + \tau^4)$ convergence (Theorem 4.2), together with Section 5 spatial error metrics (`lpError`, `l1Error`, `l2Error`, `h1Error`, `nodalSupError`, `relEssSupError`, `expOrderOfConv`, `relMomentError`), the 1D Kostoglou–Karabelas exact solution, the Section 5.2.1 Case 2 measure-valued Dirac exact solution, the 2D/3D manufactured profiles with exact source terms, $d$-dimensional product-shatter moment ODE laws, and the constant-kernel Riccati moment law.
- **Empirical / numerical simulation & Dirac initial-data boundary**: The raw numerical solver runs, CPU timings, solution plots, and numerical simulation tables in Section 5 (`Tables 1–10` and `Figures 2–8` of `NCFE.tex`) are empirical computational experiments rather than mathematical theorems; their underlying analytical norms, convergence orders, exact profiles, and moment laws are proved in `Benchmarks.lean` and `ExactBenchmarks.lean`. In Section 5.1 Cases 2, 5, and 6 (`riccati_moment_*`, `shatter_product_moments_*`), the moment laws are proved as moment-ODE implications and for smooth densities (while the measure-valued Dirac PDE and moments of Section 5.2.1 Case 2 are formalized directly in `ExactBenchmarks.lean`).
- **Statement clarifications & counterexamples**: All substantive statement discrepancies and false/underspecified claims identified during formalization—diagonal vs. full off-diagonal cross terms in Section 3.1 Eq. (10), finite-time blow-up refuting global $[0, T]$ existence in Section 3.1, the $r \ge d$ degree requirement and sign-changing basis functions in Section 3.2, squared integrands and uniform amplitude bounds in Theorem 3.3, amplitude dependence ($K R \tau$) and statement typos in Lemma 4.1, bounded-ball branch selection in Eq. (11) and the $H^{s+1}/H^{r+1}$ mismatch in Theorem 4.2, and the false/underspecified moment claims in Section 5.1 Test Cases 3 and 4—are documented in `## Formalization Notes` and backed by machine-checked counterexamples in `Papers/arxiv_2604_10613/ErrataCounterexamples.lean` and `Papers/arxiv_2604_10613/CaseAndBlowupErrata.lean`.

---

## Module Map

### Paper Modules (`Papers/arxiv_2604_10613/`)
- [`Defs.lean`](Papers/arxiv_2604_10613/Defs.lean) — Spatial domains (`posOrthant`, `truncDomain`), continuous NCBE operators (`contGain`, `contLoss`, `IsContNCBESolution`), domain-scoped kernel invariants (`IsSymmetricCollisionKernel S`, `HasNoOversizeFragments`, `HasFragmentMultiplicity`, `ConservesFragmentHypervolume`), continuous moment dynamics, truncated trilinear operators (`aggForm`, `breakForm`), operator bounds (`abs_aggForm_le`, `abs_breakForm_le`, `stabilityConst`), weak/semidiscrete predicates (`IsWeakSolutionOn`, `IsSemidiscreteSolution`), $\mathrm{BDF}2$ grid/difference operators (`timeStep`, `timeNode`, `backwardEulerDiff`, `bdf2Diff`, `bdf2TripleNormSq`), and `IsBDF2Solution`.
- [`SemidiscreteStability.lean`](Papers/arxiv_2604_10613/SemidiscreteStability.lean) — Mass matrix SPD invertibility (`posDef_semidiscreteMassMatrix`), exact variational-to-ODE equivalence (`semidiscrete_variational_iff_ode`), Picard–Lindelöf local existence (`exists_local_semidiscreteSolution`) and Grönwall uniqueness (`semidiscreteSolution_unique`), finite-time $L^2(\mathcal{D})$ stability (`semidiscrete_stability_le`), hypervolume conservation (`semidiscrete_truncHypervolMoment_eq_init`), and zeroth-moment growth (`semidiscrete_hasDerivWithinAt_truncNumberMoment`, `semidiscrete_truncNumberMoment_monotoneOn`).
- [`SemidiscreteError.lean`](Papers/arxiv_2604_10613/SemidiscreteError.lean) — Isometric $L^2(\mathcal{D})$ transport (`truncL2Equiv`), conforming Lagrange space (`truncLagrangeL2Submodule`), density of $H^1_0(\mathcal{D})$ (`truncH10Submodule`, `dense_truncH10Submodule`), continuous weak-form test-space equivalence (`isWeakSolutionOn_truncH10Submodule_iff_top`), and optimal $O(h^{s+1})$ semidiscrete convergence (`semidiscrete_error_le_of_bound`, `semidiscrete_error_top_degree_le_of_bound`, `semidiscrete_error_le`, `semidiscrete_error_top_degree_le`).
- [`FullyDiscreteStability.lean`](Papers/arxiv_2604_10613/FullyDiscreteStability.lean) — Discrete Riesz nonlinear operator (`discreteNonlinearOp`), $\mathrm{BDF}1$/$\mathrm{BDF}2$ coordinate residuals (`bdf1CoordResidual`, `bdf2CoordResidual`, `isBDF2Solution_iff_coordResiduals`), Fréchet derivative and local Jacobian coercivity (`hasFDerivAt_bdf2CoordResidual`, `dotProduct_bdf2Jacobian_mulVec_pos`, `isUnit_bdf2Jacobian`), single-step Banach contraction solvability (`existsUnique_bdf1_step_in_ball`, `existsUnique_bdf2_step_in_ball`), discrete stability (`bdf2_stability_step_one`, `bdf2_stability_tripleNormSq_le`, `bdf2_stability_norm_le_uniform`), and unconditional bootstrap solvability (`existsUnique_bdf2Solution_in_ball_and_norm_le`).
- [`FullyDiscreteConvergence.lean`](Papers/arxiv_2604_10613/FullyDiscreteConvergence.lean) — Vector-valued Bochner integration by parts (`integral_deriv_smul_eq_sub`), step-1 backward Euler and $\mathrm{BDF}2$ temporal truncation errors (`backwardEulerDiff_truncation_error_weighted_sq_le`, `bdf2Diff_truncation_error_eq`, `sum_bdf2Diff_truncation_error_sq_le`), spatial projection time-difference bounds (`lagrangeL2Proj_error_sq_le`, `sum_bdf2Diff_lagrangeL2Proj_error_sq_le`), discrete Grönwall lemma (`discrete_gronwall_le_of_step_le`), and Theorem 4.2 $O(h^{2(s+1)} + \tau^4)$ convergence (`bdf2_convergence_sq_le`, `bdf2_convergence_top_degree_sq_le`, `bdf2_convergence_bootstrap_sq_le`).
- [`Benchmarks.lean`](Papers/arxiv_2604_10613/Benchmarks.lean) — Spatial $L^p$, $L^1$, $L^2$, $H^1$, nodal $L^\infty$, relative $L^\infty$, EOC, and moment error metrics (`lpError`, `l1Error`, `l2Error`, `h1Error`, `h1Error_eq_sobolevNorm`, `nodalSupError`, `relEssSupError`, `expOrderOfConv`, `relMomentError`), exact 1D Kostoglou–Karabelas solution (`isContNCBESolution_kostoglouExact1D`), $d$-dimensional product-shatter moments (`shatter_product_moments_eq`, `shatter_product_moments_1D`, `shatter_product_moments_2D`, `shatter_product_moments_3D`), and constant-kernel Riccati moment blow-up (`riccati_moment_eq_inv_one_sub`, `riccati_moment_horizon_lt_one`).
- [`ExactBenchmarks.lean`](Papers/arxiv_2604_10613/ExactBenchmarks.lean) — Section 5.2.1 Case 2 measure-valued Dirac exact solution (`diracCase2Measure`, `totalNumber_diracCase2_add_atom`, `totalHypervol_diracCase2_add_atom`, `hasDerivAt_diracCase2Density`, `hasDerivAt_diracCase2AtomMass`) and Sections 5.2.2–5.2.3 2D/3D manufactured exponential profiles (`manufacturedProductProfile`, `manufacturedProductSource`, `totalNumber_manufacturedProductProfile`, `totalHypervol_manufacturedProductProfile`, `hasDerivAt_manufacturedProductProfile_pde`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2604_10613/ErrataCounterexamples.lean) — Conforming 1D $P_1$/$P_2$ Lagrange bridge to `FiniteElement.intervalLagrangeSubmodule` (`map_intervalLagrangeSubmodule_one`, `map_intervalLagrangeSubmodule_two`, `finrank_P1Submodule`, `finrank_P2Submodule`) and machine-checked counterexamples for Sections 3.1, 3.2, 4, and 4.1 (`ce1_semidiscreteQuadRHS_ne_hadamardSq`, `p2NodalPoly_zero_sign_change`, `ce2_numberMoment_rate_neg`, `ce3_unguarded_step_one_bound_false`, `ce4_bdf2Jacobian_neg_on_ones`, `ce4_not_order_timeStep_sq`).
- [`CaseAndBlowupErrata.lean`](Papers/arxiv_2604_10613/CaseAndBlowupErrata.lean) — Machine-checked finite-time blow-up refutations of global `[0, T]` semidiscrete existence (`isSemidiscreteSolution_blowupNegUh`, `semidiscrete_global_existence_false`, `isSemidiscreteSolution_blowupPosUh`, `semidiscrete_global_existence_nonneg_false`) and Section 5.1 Test Case 3–4 disproofs (`ceCase3Beta_not_hasFragmentMultiplicity`, `ceCase3Beta_not_conservesFragmentHypervolume`, `ceCase3_rate_totalNumber_eq`, `ceCase3_rate_totalHypervol_eq`, `ceCase4_rate_totalNumber_lt`, `ceCase4_uniform_binary_rate_lt`).
- [Formalization Notes](#formalization-notes) — Detailed analysis of statement discrepancies, false/underspecified benchmark claims, and typographical notes.

### Supporting Reusable Modules (`PaperLib/NumericalAnalysis/FiniteElement/`)
- `LagrangeSpace/Interval.lean`: univariate $P_r$ conforming Lagrange FEM space on $[a, b]$ and exact dimension formula $\dim V_h^r = r N + 1$ (bridged to 1D $P_1$/$P_2$ finite element spaces in `ErrataCounterexamples.lean`).
- `LagrangeSpace/Simplicial.lean`: multidimensional conforming simplicial triangulations (`SimplicialTriangulation`), quasi-uniform shape regularity (`IsQuasiUniformShapeRegular`), nodal interpolant/basis, constants/monomials in $V_h$, and $L^2(\Omega)$-orthogonal projection (`lagrangeL2Submodule`, `lagrangeL2Proj`).
- `LagrangeSpace/Triangulations.lean`: concrete quasi-uniform shape-regular triangulations in 1D (`uniformIntervalTriangulation`) and 2D (`uniformRectangleTriangulation`), used as the spatial discretization carrier for `SemidiscreteError.lean` and `FullyDiscreteConvergence.lean`.
- `LagrangeProjection.lean`: Bramble–Hilbert polynomial approximation on bounded convex open domains (`exists_convex_poly_approx_smooth`) and optimal $O(h^{s+1})$ $L^2$-projection error bounds (`exists_lagrangeL2Proj_error_le`, `exists_lagrangeL2Proj_norm_error_le`).

---

## Paper-to-Formalization Correspondence

| Source Section (`NCFE.tex`) | Mathematical Topic | Primary Lean Declarations |
|:--- |:--- |:--- |
| §1.2 Eqs. (1)–(4) | Continuous NCBE, kernel invariants, $\mathcal{M}_0, \mathcal{M}_1$ dynamics | `IsContNCBESolution`, `HasFragmentMultiplicity`, `ConservesFragmentHypervolume`, `IsContNCBESolution.hasDerivAt_totalNumber`, `IsContNCBESolution.hasDerivAt_totalHypervol` |
| §2.1 Eqs. (5)–(6) | Truncated domain, operator bounds, $H^1_0(\mathcal{D}) \leftrightarrow L^2(\mathcal{D})$ test equivalence | `truncDomain`, `abs_aggForm_le`, `abs_breakForm_le`, `stabilityConst`, `IsWeakSolutionOn`, `isWeakSolutionOn_truncH10Submodule_iff_top` |
| §2.2 | 1D & multidimensional $P_r$ conforming Lagrange spaces | `FiniteElement.intervalLagrangeSubmodule`, `map_intervalLagrangeSubmodule_one`, `FiniteElement.SimplicialTriangulation`, `truncLagrangeL2Submodule` |
| §3.1 Eqs. (9)–(10) | Mass matrix SPD, tensor ODE equivalence, local $C^1$ existence, uniqueness & blow-up | `posDef_semidiscreteMassMatrix`, `semidiscrete_variational_iff_ode`, `exists_local_semidiscreteSolution`, `semidiscreteSolution_unique`, `semidiscrete_global_existence_false` |
| §3.2 Lemma 3.1 & moment laws | Semidiscrete $L^2$ stability, hypervolume conservation, number monotonicity | `semidiscrete_stability_le`, `semidiscrete_truncHypervolMoment_eq_init`, `semidiscrete_hasDerivWithinAt_truncNumberMoment`, `semidiscrete_truncNumberMoment_monotoneOn` |
| §3 Lemma 3.2 & Theorem 3.3 | Optimal $O(h^{s+1})$ $L^2$-projection & semidiscrete $L^2$ error bounds | `FiniteElement.SimplicialTriangulation.exists_lagrangeL2Proj_norm_error_le`, `semidiscrete_error_le_of_bound`, `semidiscrete_error_le`, `semidiscrete_error_top_degree_le` |
| §4 Eq. (11) & Lemma 4.1 | Coordinate residuals, Jacobian coercivity, contraction solvability, stability & bootstrap | `isBDF2Solution_iff_coordResiduals`, `hasFDerivAt_bdf2CoordResidual`, `dotProduct_bdf2Jacobian_mulVec_pos`, `existsUnique_bdf1_step_in_ball`, `existsUnique_bdf2_step_in_ball`, `bdf2_stability_step_one`, `bdf2_stability_tripleNormSq_le`, `bdf2_stability_norm_le_uniform`, `existsUnique_bdf2Solution_in_ball_and_norm_le` |
| §4.1 Theorem 4.2 | Optimal $O(h^{2(s+1)} + \tau^4)$ fully discrete $\mathrm{BDF}2$ convergence | `backwardEulerDiff_truncation_error_weighted_sq_le`, `sum_bdf2Diff_truncation_error_sq_le`, `sum_bdf2Diff_lagrangeL2Proj_error_sq_le`, `discrete_gronwall_le_of_step_le`, `bdf2_convergence_sq_le`, `bdf2_convergence_top_degree_sq_le`, `bdf2_convergence_bootstrap_sq_le` |
| §5 | Spatial error norms, EOC, Kostoglou–Karabelas, Dirac Case 2, 2D/3D manufactured profiles, 1D/2D/3D moments, Riccati blow-up & Cases 3–4 disproofs | `l1Error`, `l2Error`, `h1Error`, `nodalSupError`, `relEssSupError`, `expOrderOfConv`, `relMomentError`, `isContNCBESolution_kostoglouExact1D`, `diracCase2Measure`, `hasDerivAt_manufacturedProductProfile_pde`, `shatter_product_moments_eq`, `riccati_moment_eq_inv_one_sub`, `ceCase3_rate_totalNumber_eq`, `ceCase4_uniform_binary_rate_lt` |

---

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2604_10613.Defs --module Papers.arxiv_2604_10613.SemidiscreteStability --module Papers.arxiv_2604_10613.SemidiscreteError --module Papers.arxiv_2604_10613.FullyDiscreteStability --module Papers.arxiv_2604_10613.FullyDiscreteConvergence --module Papers.arxiv_2604_10613.Benchmarks --module Papers.arxiv_2604_10613.ExactBenchmarks --module Papers.arxiv_2604_10613.ErrataCounterexamples --module Papers.arxiv_2604_10613.CaseAndBlowupErrata
```
