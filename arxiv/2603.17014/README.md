# A Space-Time Dual-Pairing Summation-by-Parts Framework for Forward and Adjoint Wave Equations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kenny Wiratama, Kenneth Duru, and Yunho Kim,
*A space-time dual-pairing summation-by-parts framework for forward and adjoint wave equations*
(`arXiv:2603.17014v2`, compiled from `template.tex`).

## Formalization Notes

This file records discrepancies and formal domain clarifications identified while formalizing
Kenny Wiratama, Kenneth Duru, and Yunho Kim,
*A space-time dual-pairing summation-by-parts framework for forward and adjoint wave equations*
(`arXiv:2603.17014v2`, `template.tex`).
Every mathematical discrepancy below (Items 1–5) is a minor, repairable algebraic or notational
omission; each is paired with a machine-checked counterexample under standard Lean axioms and a
sharp amended theorem. Item 6 documents standing domain and regularity hypotheses left implicit in
the preprint prose.

---

### 1. Missing wave-speed factor `c` in continuous adjoint energy estimates (Section 2.2, Theorems 3–4, `template.tex:393-408`)

- **Source statement**: In the time-reversed continuous adjoint IBVP (`template.tex:359`), the
  forcing term on the right-hand side is $-c^2 \mathcal{J}'(\bar{u})$, so in the notation of the
  forward equation (`template.tex:268`) one has $S = -c^2 \mathcal{J}'(\bar{u})$ and hence
  $\frac{1}{c} S = -c \mathcal{J}'(\bar{u})$. However, the two continuous adjoint energy bounds
  (`template.tex:396` and `template.tex:404`) write $\|\mathcal{J}'(\bar{u}(\cdot, s))\|_{L^2(\Omega)}$
  without the factor $c$.
- **Counterexamples**: On $[0, 1] \times [0, 1]$ with constant $c = 10$, $\sigma = 1$, homogeneous
  Neumann boundary conditions ($\alpha_L = \alpha_R = 1, \beta_L = \beta_R = 0$), and
  $\bar{\lambda}(x, \tau) = \tau^2$ (giving $\mathcal{J}'(\bar{u})(x, \tau) = -(2 + 2\tau)/100$),
  both unscaled inequalities fail:
  - `Papers.arxiv_2603_17014.cont_adjoint_damped_bound_erratum_counterexample` (`ContinuousAdjoint.lean`)
  - `Papers.arxiv_2603_17014.cont_adjoint_sqrt_energy_bound_erratum_counterexample` (`ContinuousAdjoint.lean`)
- **Formalization**: Restoring the factor $c$ inside the forcing norm
  $\|c\,\mathcal{J}'(\bar{u}(\cdot, s))\|_{L^2(\Omega)}$ yields the sharp bounds proved in
  `cont_adjoint_damped_bound`, `cont_adjoint_damped_bound_sharp`, `cont_adjoint_sqrt_energy_bound`,
  and `cont_adjoint_sqrt_energy_bound_of_rate` (`ContinuousAdjoint.lean`).

---

### 2. Boundary-data sign in the compact semi-discrete forcing term (Section 3.1.1, Eq. (31), `template.tex:548`)

- **Source statement**: Substituting the stable penalty parameters $\tau_L = 1$ and $\tau_R = -1$
  into the semi-discrete scheme (`template.tex:471-474`) yields the boundary-data forcing
  $$-\frac{1}{\alpha_L} \mathbf{c}^2 H_x^{-1} e_1 e_1^\top \mathbf{b}_L(t)
    + \frac{1}{\alpha_R} \mathbf{c}^2 H_x^{-1} e_N e_N^\top \mathbf{b}_R(t)
    = H_x^{-1}\mathbf{c}^2\left(-\frac{1}{\alpha_L}\mathbf{b}_L(t) + \frac{1}{\alpha_R}\mathbf{b}_R(t)\right).$$
  The compact-form expression in `template.tex:548` flips both signs to
  $\widetilde{\mathbf{S}}(t) = \mathbf{S}(t) + H_x^{-1}\mathbf{c}^2(\frac{1}{\alpha_L}\mathbf{b}_L(t) - \frac{1}{\alpha_R}\mathbf{b}_R(t))$.
- **Counterexample**: On the 2-node trapezoidal `IsDPSBPOperator (polySubspace 1)` grid
  ($w = [1/2, 1/2]$) with $c = \mathbf{1}$, $\sigma = \mathbf{0}$, $\alpha_L = \alpha_R = 1$,
  $\beta_L = \beta_R = 0$, $\tau_L = 1$, $\tau_R = -1$, $\mathbf{S} = 0$, $b_L(t) = 1$, and
  $b_R(t) = -1$, the function $\mathbf{u}(t) = -t^2 \mathbf{1}$ is an exact solution of
  `IsSemiDiscreteForwardSol` on $[0, 1]$ with $\mathbf{u}''(t) = -2\mathbf{1}$, yet fails
  `IsSemiDiscreteCompactSol` with the literal forcing
  $\mathbf{S}(t) + H_x^{-1}\mathbf{c}^2(\alpha_L^{-1}b_L(t)e_1 - \alpha_R^{-1}b_R(t)e_2) = +2\mathbf{1}$:
  - `Papers.arxiv_2603_17014.semiDiscrete_eq28_sign_erratum_counterexample` (`FullyDiscreteAdjoint.lean`)
- **Formalization**: Defining `semiDiscreteTildeS` with the corrected signs
  $H_x^{-1}\mathbf{c}^2(\frac{1}{\alpha_R}\mathbf{b}_R(t) - \frac{1}{\alpha_L}\mathbf{b}_L(t))$
  restores exact equivalence with the penalized semi-discrete system in
  `semiDiscreteForward_iff_compact` (`SemiDiscrete.lean`). (All stability theorems take homogeneous
  boundary data $b_L = b_R = 0$, so they are unaffected.)

---

### 3. Missing wave-speed factor `c` in semi-discrete adjoint energy estimates (Section 3.1.2, Theorems 7–8, `template.tex:595-609`)

- **Source statement**: In the semi-discrete adjoint ODE (`template.tex:578`), the forcing term is
  $-\mathbf{c}^2 \nabla \mathbf{J}(\bar{\mathbf{u}})$, so
  $\mathbf{c}^{-1} \mathbf{S} = -\mathbf{c} \nabla \mathbf{J}(\bar{\mathbf{u}})$. Both
  semi-discrete adjoint bounds (`template.tex:598` and `template.tex:606`) omit the factor
  $\mathbf{c}$ inside $\|\nabla \mathbf{J}(\bar{\mathbf{u}}(s))\|_{H_x}$.
- **Counterexamples**: On the 2-node trapezoidal `IsDPSBPOperator (polySubspace 1)` grid with
  $c = 10\,\mathbf{1}$, $\sigma = \mathbf{1}$, homogeneous Neumann boundary conditions, and
  $\bar{\boldsymbol{\lambda}}(\tau) = \tau^2 \mathbf{1}$ on $[0, 1]$, both unscaled bounds fail
  (Theorem 8 for every $\gamma_h \ge 0$):
  - `Papers.arxiv_2603_17014.semiDiscrete_adjoint_damped_bound_erratum_counterexample` (`FullyDiscreteAdjoint.lean`)
  - `Papers.arxiv_2603_17014.semiDiscrete_adjoint_sqrt_energy_bound_erratum_counterexample` (`FullyDiscreteAdjoint.lean`)
- **Formalization**: Restoring the factor $\mathbf{c}$ inside $\|\mathbf{c}\,\nabla \mathbf{J}(\bar{\mathbf{u}}(s))\|_{H_x}$
  yields the sharp estimates proved in `semiDiscrete_adjoint_energy_damped_bound` and
  `semiDiscrete_adjoint_sqrt_energy_bound` (`SemiDiscrete.lean`).

---

### 4. Dual-operator index and weight symmetry in discrete time reversal (Section 3.2.2, Lemma 4, `template.tex:812-818`)

- **Source statement**: Lemma 3 (`template.tex:804-807`, `arXiv:2603.17014v2`) defines the
  adjoint operator $\widehat{D}_t^{(k)} = D_t^+ - H_t^{-1} e_M e_M^\top$ when $D_t^{(k)} = D_t^-$
  (and $D_t - H_t^{-1} e_M e_M^\top$ when $D_t^{(k)} = D_t$). Lemma 4 (`template.tex:813-816`)
  writes $D_\tau^{(k)} = -R D_t^{(k)} R$ and asserts that
  $\widetilde{D}_\tau^{(k)} = D_\tau^{(k)} + H_t^{-1} e_1 e_1^\top = -R \widehat{D}_t^{(k)} R$.
  When $D_t^{(k)} = D_t^-$ is non-centered ($D_t^- \neq D_t^+$), the identity
  $-R \widehat{D}_t^{(k)} R = (-R D_t^+ R) + H_t^{-1} e_1 e_1^\top$ (for symmetric weights
  $R H_t R = H_t$) requires the dual operator $D_t^+$ rather than $D_t^-$ inside $D_\tau^{(k)}$.
- **Counterexample**: On the 3-node uniform grid $t = [0, 1/2, 1]^\top$ with symmetric composite
  trapezoidal weights $h_t = [1/4, 1/2, 1/4]^\top$ and the $\mathcal{P}_1$-exact non-centered
  DP-SBP pair (`isDPSBPOperator_upwind3`)
  $$D_t^- = \begin{pmatrix}-1 & 0 & 1\\ -2 & 2 & 0\\ 1 & -4 & 3\end{pmatrix}, \qquad
    D_t^+ = \begin{pmatrix}-3 & 4 & -1\\ 0 & -2 & 2\\ -1 & 0 & 1\end{pmatrix},$$
  the $(1, 1)$ entry of $-R \widehat{D}_t^{(-)} R = (-R D_t^+ R) + H_t^{-1} e_1 e_1^\top$ is
  $3$, whereas the $(1, 1)$ entry of $(-R D_t^- R) + H_t^{-1} e_1 e_1^\top$ is $1$:
  - `Papers.arxiv_2603_17014.lemma4_time_reversal_direction_erratum_counterexample` (`FullyDiscreteAdjoint.lean`)
- **Formalization**: Defining $D_\tau^{(k)} = -R D_{t,\mathrm{dual}}^{(k)} R$ (with $D_{t,\mathrm{dual}}^{(k)} = D_t^+$
  for $D_t^-$ and $D_t$ for the centered average) under symmetric temporal weights $R H_t R = H_t$
  preserves polynomial consistency (`timeRevOp_poly_exact`), exact conjugation
  $\widetilde{D}_\tau^{(k)} = -R \widehat{D}_t^{(k)} R$ (`penalizedTauOp_eq_neg_rev_adjoint_rev`),
  and the temporal upwind property `(B.1)` (`penalizedTauOp_isTimeUpwindOperator_left`,
  `penalizedTauOp_isTimeUpwindOperator_avg` in `FullyDiscreteAdjoint.lean`).

---

### 5. Missing inverse wave-speed factor `c⁻¹` in the fully discrete adjoint energy estimate (Section 3.2.2, Theorem 11, Eq. (57), `template.tex:854-860`)

- **Source statement**: In the fully discrete adjoint system (`template.tex:834`), the right-hand
  side forcing is $\bar{\mathbf{S}} = -(R \otimes \mathbf{c}^2)\nabla\widetilde{\mathbf{J}}(\mathbf{U})$.
  Applying Theorem 10 (`template.tex:768`), whose source term is
  $\|\mathbf{c}^{-1} \bar{\mathbf{S}}_k\|_{H_x}^2$, produces
  $\|\mathbf{c}^{-1}((R \otimes \mathbf{c}^2)\nabla\widetilde{\mathbf{J}}(\mathbf{U}))_k\|_{H_x}^2
  = \|((R \otimes \mathbf{c})\nabla\widetilde{\mathbf{J}}(\mathbf{U}))_k\|_{H_x}^2$.
  However, Eq. (57) (`template.tex:857`) omits the $\mathbf{c}^{-1}$ factor and writes
  $\|((R \otimes \mathbf{c}^2)\nabla\widetilde{\mathbf{J}}(\mathbf{U}))_k\|_{H_x}^2$.
- **Counterexample**: On the 2-node trapezoidal space-time grid ($M = N = 2$, $w = h = [1/2, 1/2]$,
  $\Delta t = 1$) with $c = 1/10$, $\sigma = 1$, homogeneous Neumann boundary conditions, and
  $\bar{\boldsymbol{\Lambda}}_{k,i} = [0, 1]_k$, we obtain $\widetilde{\mathcal{E}}_2 = 50$ whereas
  the unscaled right-hand side is $5/4$:
  - `Papers.arxiv_2603_17014.fullyDiscrete_adjoint_damped_bound_erratum_counterexample` (`FullyDiscreteAdjoint.lean`)
- **Formalization**: Restoring $\mathbf{c}^{-1}$ inside the source norm gives the sharp bound
  proved in `fullyDiscrete_adjoint_energy_damped_bound` (`FullyDiscreteAdjoint.lean`).

---

### 6. Explicit domain, quadrature, and regularity hypotheses (`arXiv:2603.17014v2`)

- **Targeted source version**: This formalization targets `arXiv:2603.17014v2` (`template.tex`), in
  which Lemma 3 (`Eq. (52)`, `template.tex:803-808`) considers the two temporal difference choices
  $D_t^{(k)} \in \{D_t^-, D_t\}$.
- **Continuous regularity**: Solutions in `Continuous.lean` and `ContinuousAdjoint.lean` take
  explicit $C^2$ regularity hypotheses (`ContDiff ℝ 2` / `ContinuousOn` second derivatives) needed
  to apply integration by parts and the fundamental theorem of calculus rigorously.
- **Diagonal quadrature norms & weight symmetry**: The discrete inner products and stability
  proofs (`SemiDiscrete.lean`, `FullyDiscreteForward.lean`, `FullyDiscreteAdjoint.lean`) formalize
  diagonal positive quadrature matrices $H_x = \mathrm{diag}(w)$ and $H_t = \mathrm{diag}(h_k \Delta t)$
  with $h_k \Delta t \neq 0$ and $c_i \neq 0$, matching the componentwise commutations ($H_x$ with
  $\mathbf{c}^{-2}$, $H_x^{1/2}$, and $\sum h_k \Delta t$) used in `template.tex:495,701,1498`.
  Lemma 4 assumes symmetric temporal weights ($R H_t R = H_t$), which holds for symmetric SBP
  quadratures such as composite trapezoidal rules.
- **Non-degenerate grids & boundary denominators**: Discrete grid theorems assume $2 \le N$ and
  $2 \le M$ (so left/right and initial/final nodes $x_1, x_N$ and $t_1, t_M$ are distinct) and
  standing non-zero denominator guards $\alpha_L \neq 0$, $\alpha_R \neq 0$ (`template.tex:465`)
  wherever $\beta_L / \alpha_L$, $\beta_R / \alpha_R$, $\alpha_L^{-1}$, or $\alpha_R^{-1}$ appear.

## Source & Attribution

- **Title**: *A space-time dual-pairing summation-by-parts framework for forward and adjoint wave equations*
- **Author(s)**: Kenny Wiratama, Kenneth Duru, Yunho Kim
- **Copyright**: Copyright © 2026 Kenny Wiratama, Kenneth Duru, Yunho Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17014 (`arXiv:2603.17014v2`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) sections are an AI-generated mathematical formalization adapted from `arXiv:2603.17014v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, remarks, exact convergence-test solutions, time-multiblock coupling, and adjoint-state gradient formulas from Sections 2, 3, and Appendices A–C of `template.tex` (`arXiv:2603.17014v2`) are formalized. Five minor repairable algebraic/notation discrepancies in the source preprint (missing wave-speed factors in adjoint source norms, a boundary-data sign in Eq. (31), and the dual-operator index in Lemma 4) are documented in [Formalization Notes](#formalization-notes) with machine-checked counterexamples and adjusted formulations.
- **Numerical experiments**: Section 4 and Appendix D report empirical MATLAB/`fminunc` convergence plots, tables, and 1D/2D Gaussian inverse reconstructions rather than mathematical theorems; the analytical exact solutions from Appendix B and the discrete misfit, adjoint gradient, and Euclidean reparameterization from Appendix C / Algorithm 1 are formalized, while empirical plots and numerical simulation tables are outside formal proof scope.

## Canonical Shared Carriers Reused

- `Mathlib`: `MeasureTheory.Lp`, `intervalIntegral`, `ContDiffAt`, `HasDerivAt`, `HasFDerivAt`, `Matrix`, `Matrix.kroneckerMap` (`⊗ₖ`), `Submodule`
- `PaperLib.Analysis.ODE.SquareRootGronwall`: `TauCeti.brezis_gronwall_le`
- `PaperLib.LinearAlgebra.Matrix.Kronecker`: `Matrix.transpose_kronecker`
- `PaperLib.NumericalAnalysis.SummationByParts.Operator`: `IsFSBPOperator`, `sbpBoundaryOp`, `stiffnessMatrix`, `nodalEval`, `nodalDeriv`, `weightedInner`, `weightedNormSq`, `weightedNorm`, `trapezoidalGrid`, `trapezoidalWeights`, `trapezoidalDiff`, `isFSBPOperator_trapezoidal`
- `PaperLib.NumericalAnalysis.SummationByParts.DualPairing`: `IsDPSBPOperator`, `dpAverage`, `shiftedStiffness`, `genWeightedInner`, `genWeightedNormSq`, `IsFSBPOperator.isDPSBPOperator`, `IsDPSBPOperator.isFSBPOperator_dpAverage`, `isDPSBPOperator_trapezoidal`, `upwind3Grid`, `upwind3Weights`, `upwind3Dplus`, `upwind3Dminus`, `isDPSBPOperator_upwind3`

## Module Map

| Module | Sections | Summary |
|---|---|---|
| `Papers/arxiv_2603_17014/Continuous.lean` | Sec. 2.1 | Continuous damped wave IBVP, Theorem 1, Corollary 1, Theorem 2 |
| `Papers/arxiv_2603_17014/ContinuousAdjoint.lean` | Sec. 2.2, App. B | Continuous Lagrangian & Lagrange identity, amended Theorems 3–4 + counterexamples, exact 1D/2D solutions & positive-energy witness |
| `Papers/arxiv_2603_17014/SemiDiscrete.lean` | Sec. 3, 3.1 | DP-SBP `(A.1)`–`(A.4)` & Remark 1, Theorems 5–6, Corollary 2, compact form equivalence, Lemma 1, semi-discrete Lagrangian & amended Theorems 7–8 |
| `Papers/arxiv_2603_17014/FullyDiscreteForward.lean` | Sec. 3.2.1 | Upwind `(B.1)`, space-time Kronecker formulation, auxiliary velocity equivalence, Lemma 2, Theorems 9–10, penalized time operators & witness |
| `Papers/arxiv_2603_17014/FullyDiscreteAdjoint.lean` | Sec. 3.2.2, App. A & C | Lemmas 3–4 (repaired), fully discrete Lagrangian & adjoint consistency, amended Theorem 11, two-block time multiblock, discrete gradient & Algorithm 1 reparameterization, discrete discrepancy counterexamples |

## Coverage Map

| Source Item (`template.tex`) | Lean Declaration (`Papers.arxiv_2603_17014.*`) | Notes |
|---|---|---|
| Sec. 2.1, Theorem 1 (L310) | `cont_energy_conservation` | Energy identity (Eq. (8)) |
| Sec. 2.1, Corollary 1 (L331) | `cont_energy_damped_bound`, `cont_energy_damped_bound_sharp` | Damped energy bound (Eq. (11)) |
| Sec. 2.1, Theorem 2 (L341) | `cont_sqrt_energy_bound`, `cont_sqrt_energy_bound_of_rate` | Square-root energy Grönwall bound (Eq. (12)) |
| Sec. 2.2, Continuous Lagrangian & Adjoint IBVP (L353–364) | `cont_lagrange_identity`, `cont_lagrange_identity_homogeneous`, `cont_lagrangian_first_variation` | First variation & time-reversed adjoint IBVP (Eqs. (13)–(14)) |
| Sec. 2.2, Theorem 3 (L393) | `cont_adjoint_damped_bound`, `cont_adjoint_damped_bound_sharp` | Repaired with `c` factor (Eq. (17)); see `## Formalization Notes` #1 |
| Sec. 2.2, Theorem 4 (L401) | `cont_adjoint_sqrt_energy_bound`, `cont_adjoint_sqrt_energy_bound_of_rate` | Repaired with `c` factor (Eq. (18)); see `## Formalization Notes` #1 |
| Sec. 3, `(A.1)`–`(A.4)` & Remark 1 (L420–451) | `remark1_traditional_sbp_isDPSBP`, `remark1_dpAverage_isFSBP` (on canonical `DualPairing.IsDPSBPOperator`) | Traditional SBP embedding & centered average (Eqs. (19)–(21)) |
| Sec. 3.1.1, Theorem 5 (L487) | `semiDiscrete_energy_conservation` | Semi-discrete energy conservation (Eq. (26)) |
| Sec. 3.1.1, Corollary 2 (L515) | `semiDiscrete_energy_damped_bound` | Semi-discrete damped energy bound (Eq. (28)) |
| Sec. 3.1.1, Theorem 6 (L523) | `semiDiscrete_sqrt_energy_bound`, `semiDiscrete_sqrt_energy_bound_of_rate` | Semi-discrete square-root energy bound (Eq. (29)) |
| Sec. 3.1.1, Compact form Eq. (31) (L532–550) | `semiDiscreteForward_iff_compact` | Repaired boundary-data sign; see `## Formalization Notes` #2 |
| Sec. 3.1.2, Lemma 1 (L558) | `semiDiscreteDxx_selfAdjoint` | Self-adjointness of $\widetilde{D}_{xx}$ |
| Sec. 3.1.2, Semi-discrete Lagrangian (L568–581) | `semiDiscrete_lagrangian_first_variation` | Adjoint consistency of semi-discrete system (Eqs. (32)–(33)) |
| Sec. 3.1.2, Theorem 7 (L595) | `semiDiscrete_adjoint_energy_damped_bound` | Repaired with `c` factor (Eq. (36)); see `## Formalization Notes` #3 |
| Sec. 3.1.2, Theorem 8 (L603) | `semiDiscrete_adjoint_sqrt_energy_bound` | Repaired with `c` factor (Eq. (37)); see `## Formalization Notes` #3 |
| Sec. 3.2.1, `(B.1)` & Eqs. (38)–(43) (L627–667) | `IsTimeUpwindOperator`, `isTimeUpwindOperator_left_of_isDPSBP`, `isTimeUpwindOperator_avg_of_isDPSBP`, `fullyDiscreteForward_iff_aux` | Upwind property & auxiliary-velocity equivalence |
| Sec. 3.2.1, Lemma 2 (L678) | `fullyDiscrete_energy_identity`, `fullyDiscrete_energy_lemma` | Completing-the-squares identity & energy lemma (Eq. (45)) |
| Sec. 3.2.1, Theorem 9 (L744) | `fullyDiscrete_energy_conservation_bound` | Source-free fully discrete stability (Eq. (47)) |
| Sec. 3.2.1, Theorem 10 (L762) | `fullyDiscrete_energy_damped_bound` | Damped fully discrete stability (Eq. (48)) |
| Sec. 3.2.1, Penalized form Eqs. (49)–(50) (L777–785) | `fullyDiscreteForward_iff_penalized` | Equivalence at $\mu_1 = \mu_3 = -1$ |
| Sec. 3.2.2, Lemma 3 (L797) | `penalizedTimeOp_adjoint_left`, `penalizedTimeOp_adjoint_avg`, `penalizedTimeOp_comp_adjoint` | Adjoints of $\widetilde{D}_t^{(j)}$ and $\widetilde{D}_t^{(i)}\widetilde{D}_t^{(j)}$ (Eqs. (51)–(52)) |
| Sec. 3.2.2, Lemma 4 (L812) | `timeRevOp_poly_exact`, `penalizedTauOp_eq_neg_rev_adjoint_rev`, `penalizedTauOp_isTimeUpwindOperator_left`, `penalizedTauOp_isTimeUpwindOperator_avg` | Consistency, repaired dual-operator reversal & upwind property (Eq. (53)); see `## Formalization Notes` #4 |
| Sec. 3.2.2, Fully discrete Lagrangian (L819–836) | `fullyDiscrete_lagrangian_first_variation` | First variation & fully discrete adjoint consistency (Eqs. (54)–(55)) |
| Sec. 3.2.2, Theorem 11 (L854) | `fullyDiscrete_adjoint_energy_damped_bound` | Repaired with $\mathbf{c}^{-1}$ factor (Eq. (57)); see `## Formalization Notes` #5 |
| Appendix A, Time multiblock Eqs. (59)–(60) (L1437–1460) | `IsFullyDiscreteTwoBlockSol`, `twoBlock_second_block_iff_penalized` | Two-block SAT coupling reduction |
| Appendix B, Exact 1D/2D solutions (L1462–1483) | `exactSolPhi_spec`, `exactSol1D_isContWaveEq`, `exactSol1D_hasContBCs`, `exactSol1D_hasContICs`, `exactSol2D_wave2D`, `exactSol2D_neumann_bcs`, `exactSol2D_ics` | Verified in all 3 sign regimes of $\omega$ |
| Appendix C, Eqs. (61)–(62) & Algorithm 1 (L1487–1514) | `fullyDiscreteBoundaryMisfit_first_variation`, `fullyDiscrete_grad_init_displacement_eq`, `fullyDiscrete_objective_grad_init_displacement_eq`, `fullyDiscrete_reparam_grad_eq` | Boundary misfit variation, adjoint initial-displacement gradient & $H_x^{1/2}$ reparameterization |
