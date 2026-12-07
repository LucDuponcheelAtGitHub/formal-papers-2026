# Backward Problem for a Degenerate Viscous Hamilton–Jacobi Equation (`arXiv:2603.09509`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the paper *Backward problem for a degenerate viscous Hamilton-Jacobi equation: stability and numerical identification* by S. E. Chorfi, A. Habbal, M. Jahid, L. Maniar, and A. Ratnani (`arXiv:2603.09509`), based on `Identication_HJ.tex`.

## Source & Attribution

- **Title**: *Backward problem for a degenerate viscous Hamilton-Jacobi equation: stability and numerical identification*
- **Author(s)**: S. E. Chorfi, A. Habbal, M. Jahid, L. Maniar, A. Ratnani
- **Copyright**: Copyright © 2026 S. E. Chorfi, A. Habbal, M. Jahid, L. Maniar, A. Ratnani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.09509v1 (`arXiv:2603.09509v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, theorems, sharp repairs, and counterexamples are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and no external literature axioms or conjecture axioms.
- Every mathematical definition, lemma, theorem, algorithm, and example-model admissibility claim in `Identication_HJ.tex` is formalized in `namespace Papers.arxiv_2603_09509`.
- Six minor statement discrepancies in the source preprint (interval typo in Theorem 2.3, omitted homogeneity `G = 0` in Theorems 2.5 and 2.6, omitted `0 < D < 1` in Theorem 2.6, parameter-dependence and constant quantification in Theorem 3.2, step-size/ball-projection/difference conditions in Lemmas 4.7 and 4.11, and the Newton update sign in Algorithm 2) are documented in [Formalization Notes](#formalization-notes), accompanied by formal counterexamples to the literal unguarded formulations (`LinearErrataCounterexamples.lean`, `InverseErrataCounterexamples.lean`, `Discretization.lean`) and sharp proofs of the intended results.
- Figures 1–8 (`figures/*.pdf`) and Tables 1–2 (`Identication_HJ.tex:951-1188`) report strictly empirical MATLAB/Python simulation trajectories and error counts; no mathematical definitions or theorem statements depend on them. The algebraic finite-difference schemes, Conjugate Gradient and Van Cittert solvers, and Assumption I / data-admissibility proofs for Wright–Fisher weights and Examples 1–3 are formalized in `Discretization.lean`, `IterativeSolvers.lean`, and `ExampleModels.lean`.

## Module Map

Root aggregator: [Papers/arxiv-2603.09509.lean](Papers/arxiv_2603_09509/)

1. **[WeightedSpaces.lean](Papers/arxiv_2603_09509/WeightedSpaces.lean)** — Assumption I (`IsDegenerateWeight`), inverse-weighted measure `invWeightMeasure`, Hilbert spaces `L2InvWeight` ($L^2_{1/a}(0,1)$) and `H1InvWeight` ($H^1_{1/a}(0,1)$), continuous embeddings into $L^2(0,1)$, boundary traces, Hardy/Poincaré inequality (`H1InvWeight.norm_toL2_le_norm_deriv`), completeness, and test-function density (`H1InvWeight.denseRange_toL2Inv`).
2. **[WeightedH2AndGreen.lean](Papers/arxiv_2603_09509/WeightedH2AndGreen.lean)** — Second-order weighted Sobolev space `H2InvWeight` ($H^2_{1/a}(0,1)$), completeness, density in $L^2_{1/a}(0,1)$, Green's formula (`H2InvWeight.integral_secondDeriv_mul_eq_neg_integral_deriv`, Lemma 2.1), and polynomial non-vacuity witnesses (`H2InvWeight.nonvacuity_weight_poly`, `H2InvWeight.exists_nonzero_h2InvWeight_poly`).
3. **[BochnerEvolution.lean](Papers/arxiv_2603_09509/BochnerEvolution.lean)** — Separability of `L2InvWeight` and `H1InvWeight`, continuous time-trace representatives (`bochnerRep`), fundamental theorem of calculus, smooth time multipliers (`bochnerW1pMulSmooth`), time-reversal (`bochnerW1pTimeRev`), and Hilbert integration by parts on `TauCeti.PDE.BochnerW1p`.
4. **[SolutionSpaces.lean](Papers/arxiv_2603_09509/SolutionSpaces.lean)** — Space-time carriers `SpaceTimeH2H1`, `TestSpaceH1`, and `WeakSpaceTimeH1`, together with strong, weak, homogeneous, adjoint, and viscous Hamilton–Jacobi solution predicates (`IsLinearBackwardSol`, `IsWeakLinearForcingSol`, `IsWeakLinearSol`, `IsWeakAdjointSol`, `IsVHJSol`).
5. **[DegenerateSemigroup.lean](Papers/arxiv_2603_09509/DegenerateSemigroup.lean)** — Unbounded operator `degenerateOp` ($Au = a u_{xx}$ on $H^2_{1/a}(0,1)$), self-adjointness and m-dissipativity (`degenerateOp_isSelfAdjoint`, `degenerateOp_isMDissipative`), analytic $C_0$-semigroup generation (`degenerateSemigroup`, `degenerateSemigroup_isAnalytic`; Theorem 2.2), positive-time smoothing into `H2InvWeight`, and semigroup self-adjointness.
6. **[LinearWellPosedness.lean](Papers/arxiv_2603_09509/LinearWellPosedness.lean)** — Separability and dense embedding of `H2InvWeight` into `H1InvWeight`, plus existence, uniqueness, and repaired energy estimates on $(0,T)$ for inhomogeneous linear weak solutions (`existsUnique_weakLinearForcingSol`, `weakLinearForcingSol_pointwise_energy_le`, `weakLinearForcingSol_energy_le`; first part of Theorem 2.3).
7. **[SemigroupWellPosedness.lean](Papers/arxiv_2603_09509/SemigroupWellPosedness.lean)** — $H^1$-regularity and strong energy estimate for $u_0 \in H^1_{1/a}(0,1)$ (`weakLinearForcingSol_h1_regularity`; second part of Theorem 2.3), homogeneous weak well-posedness and semigroup representation (`existsUnique_weakLinearSol`, `weakLinearSol_eq_semigroup`), and backward adjoint well-posedness (`existsUnique_weakAdjointSol`, `weakAdjointSol_eq_semigroup`).
8. **[CarlemanStability.lean](Papers/arxiv_2603_09509/CarlemanStability.lean)** — Exponential Carleman weight `carlemanWeight` ($\varphi(t) = e^{\lambda t}$) and the global Carleman estimate (`carlemanEstimate_sharp`, `carlemanEstimate_global`; Lemma 2.4, equation (2.3)).
9. **[LinearBackwardStability.lean](Papers/arxiv_2603_09509/LinearBackwardStability.lean)** — Carleman-to-Hölder balancing (`holder_of_carlemanBulkLHS`), repaired linear interior Hölder stability (`linear_interior_holder_stability`; Theorem 2.5), backward uniqueness (`linear_backward_uniqueness`), time-derivative inheritance, and repaired initial logarithmic stability (`linear_initial_log_stability`; Theorem 2.6).
10. **[VHJBackwardStability.lean](Papers/arxiv_2603_09509/VHJBackwardStability.lean)** — Power-difference inequality `abs_rpow_sub_rpow_le` (equation (3.3)) and nonlinear degenerate viscous Hamilton–Jacobi conditional Hölder stability in both regularity regimes (`vhj_holder_stability_case1`, `vhj_holder_stability_case2`; Theorem 3.2).
11. **[InverseIdentification.lean](Papers/arxiv_2603_09509/InverseIdentification.lean)** — Input-output operator `inputOutputOp` ($\Psi = S(T)$), self-adjointness, contraction, injectivity, non-surjectivity (`inputOutputOp_not_surjective`; Lemma 4.1), logarithmic convexity (`semigroup_log_convexity`, `semigroup_log_convexity_admissible`; Lemma 4.2, equation (4.2)), Fréchet derivatives (`misfitFunctional_hasFDerivAt`, `tikhonovFunctional_hasFDerivAt`; Lemma 4.4, equation (4.3)), 1-Lipschitz gradient (`misfitGrad_lipschitz`, `adjointGrad_lipschitz`; Lemma 4.5), monotonicity (`misfitGrad_monotone_eq`; Lemma 4.8), and minimizer existence and uniqueness (`misfit_minimizer_exists`, `misfit_minimizer_unique_on_subset`, `existsUnique_misfit_minimizer`; Lemmas 4.10 and 4.11).
12. **[LandweberConvergence.lean](Papers/arxiv_2603_09509/LandweberConvergence.lean)** — Generic and projected Landweber iterations (`landweberIter`, `projLandweberIter` via `TauCeti.projClosedBall`), step-size descent bounds (`landweber_step_descent`, `landweber_const_monotone_and_step_sq_le`, `landweber_variable_step_grad_tendsto_zero`), Fejér monotonicity, $O(1/n)$ objective convergence rate (`projLandweber_rate_le`, `projLandweber_rate_alpha_one`), weak convergence to a constrained minimizer (`projLandweber_tendsto_weak`), and specialization to `inputOutputOp` (`degProjLandweber_convergence`).
13. **[Discretization.lean](Papers/arxiv_2603_09509/Discretization.lean)** — Linear Crank–Nicolson discretization (`cnMatrixA`, `cnMatrixB`, strict row diagonal dominance `cnMatrixA_isStrictlyRowDiagDominant`, invertibility, $\ell_\infty$ inverse bound, SPD symmetrization `cnSymMatrixA_posDef`, stencil equivalence `cnStencil_eq_mulVec`) and nonlinear Crank–Nicolson residual `nlcnResidual`, exact Fréchet Jacobian `nlcnJacobian` (`nlcnResidual_hasFDerivAt`), invertibility, Newton solver (`nlcnNewtonStep`, `nlcnNewtonRun`), and Algorithm 2 literal-sign divergence counterexample (`nlcnNewton_literal_sign_diverges`).
14. **[IterativeSolvers.lean](Papers/arxiv_2603_09509/IterativeSolvers.lean)** — Conjugate Gradient Algorithm 1 (`cgIter`, `cgRun`), Krylov invariance, residual orthogonality, conjugacy, equivalence to `Matrix.cgIterate`, energy-norm and Tikhonov optimality, finite-step termination, and Van Cittert iteration (`vanCittertIter`, `vanCittert_tendsto_fixedPoint`, `exists_vanCittertStop`).
15. **[ExampleModels.lean](Papers/arxiv_2603_09509/ExampleModels.lean)** — Assumption I verification for Wright–Fisher diffusion weights $x^\mu(1-x)^\nu$ (`wrightFisher_isDegenerateWeight`) and weighted/bounded data admissibility for Examples 1, 2, and 3 (`example1_*`, `example2_*`, `example3_*`).
16. **[LinearErrataCounterexamples.lean](Papers/arxiv_2603_09509/LinearErrataCounterexamples.lean)** — Standard-Lean-axiom counterexamples for Section 2 discrepancies (`thmgenni_wrong_interval_counterexample`, `thm15_nonzero_forcing_counterexample`, `thmstab_nonzero_forcing_counterexample`).
17. **[InverseErrataCounterexamples.lean](Papers/arxiv_2603_09509/InverseErrataCounterexamples.lean)** — Standard-Lean-axiom counterexamples for Section 4 discrepancies (`landweber_alpha_gt_two_diverges`, `landweber_stepsize_gt_one_step_bound_counterexample`, `landweber_unprojected_exits_W_counterexample`).

## Formalization Notes

This document records minor statement discrepancies between the literal LaTeX formulations in `Identication_HJ.tex` (`arXiv:2603.09509`) and the sharp mathematical theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2603_09509`. For Items 1, 2, 3, 5.1, 5.2, and 6 below, a formal counterexample theorem refutes the literal unguarded formulation alongside a sharp repaired theorem proving the full intended conclusion; Items 4 and 5.3–5.4 record minor quantification, shorthand, or display typos alongside exact verified theorems.

---

### 1. Theorem 2.3 (`Identication_HJ.tex:183-188`)

- **Source discrepancy**:
  1. Line 184 states *"Moreover, if $f \in H^1_{\frac{1}{a}}(0,1)$"*, whereas the initial datum in line 184 is denoted $u_0$ (the notation $f$ appears earlier in equation (2.1) at line 159).
  2. Line 187 writes the space-time energy bound with $\int_0^1 \|u(t)\|^2_{H^1_{\frac{1}{a}}(0,1)}\,dt$ instead of $\int_0^T \|u(t)\|^2_{H^1_{\frac{1}{a}}(0,1)}\,dt$.
- **Counterexamples**:
  - `Papers.arxiv_2603_09509.thmgenni_wrong_interval_counterexample` (`LinearErrataCounterexamples.lean`):
    - For $T_1 = 1/2 < 1$, $(0,1) \not\subseteq (0, T_1)$, and extending a zero weak solution $u_1$ outside $(0, T_1)$ yields a positive integral on $(0,1)$ not controlled by $\|u_0\|^2 + \|G\|^2 = 0$.
    - For $T_2 = 2 > 1$, taking a smooth cutoff supported on $(1, 2)$ multiplied by the eigenfunction $x(1-x)$ of $a(x) = x(1-x)$ gives a solution $u_2$ with $u_2(0) = 0$, $\int_0^1 \|u_2(t)\|^2_{H^1_{1/a}}\,dt = 0$, and $\int_0^{T_2} \|u_2(t)\|^2_{H^1_{1/a}}\,dt > 0$, so $\int_0^1$ does not control the $(0,T)$ energy norm.
- **Repaired formalization**:
  - `Papers.arxiv_2603_09509.weakLinearForcingSol_energy_le` and `weakLinearForcingSol_pointwise_energy_le` (`LinearWellPosedness.lean`) establish the estimate over $(0,T)$, and `weakLinearForcingSol_h1_regularity` (`SemigroupWellPosedness.lean`) establishes the $H^1$-regularity and strong energy bound for $u_0 \in H^1_{1/a}(0,1)$.

---

### 2. Theorem 2.5 (`Identication_HJ.tex:375-383`)

- **Source discrepancy**:
  - Line 376 assumes $u$ satisfies equation (2.1) ($u_t - a u_{xx} = G$) without specifying $G = 0$, although the proof at line 387 drops the forcing term from equation (2.3).
  - Line 378 states that $C$ and $\theta$ depend on $t_0$ and $M_1$, whereas they also depend on $T$ (already noted in the proof at line 393).
- **Counterexample**:
  - `Papers.arxiv_2603_09509.thm15_nonzero_forcing_counterexample` (`LinearErrataCounterexamples.lean`): on $a(x) = x(1-x)$, $T = 1$, and $t_0 = 1/2$, taking $u(x,t) = t^2(1-t)^2 x(1-x)$ with forcing $G = u_t - a u_{xx} \neq 0$ gives $\|u(\cdot, 0)\|_{1,1/a} = 0 \le 1$ and $u(\cdot, T) = 0$ in $H^1_{1/a}(0,1)$ while $\|u(\cdot, t_0)\|_{1/a} > 0$, contradicting the stability inequality for every $C > 0$ and $\theta \in (0,1)$.
- **Repaired formalization**:
  - `Papers.arxiv_2603_09509.linear_interior_holder_stability` (`LinearBackwardStability.lean`) assumes `IsLinearBackwardSol T u 0` ($G = 0$) and obtains $C, \theta$ from $(a, T, t_0, M_1)$.

---

### 3. Theorem 2.6 (`Identication_HJ.tex:433-441`)

- **Source discrepancy**:
  1. Line 434 assumes equation (2.1) without setting $G = 0$, whereas the proof at line 451 treats $z = u_{tt}$ as solving an equation with forcing $G_{tt}$ while line 461 drops it.
  2. Line 440 states only that $D := \sum_{k=0}^2 \|\partial_t^k u(\cdot,T)\|_{1,1/a}$ is *"sufficiently small"*, which the proof at line 504 fixes as $D < 1$ (and non-degeneracy of $(\log(1/D))^{-\alpha}$ requires $0 < D < 1$).
- **Counterexample**:
  - `Papers.arxiv_2603_09509.thmstab_nonzero_forcing_counterexample` (`LinearErrataCounterexamples.lean`): for every $M_1 > 0$, $\alpha \in (0,1)$, $C > 0$, and smallness threshold $\delta > 0$, a cubic-in-time nonzero-forcing solution on $a(x) = x(1-x)$ and $T = 1$ satisfies $\|u_{tt}(\cdot, 0)\|_{1,1/a} \le M_1$ and $0 < D < \min(1, \delta)$, yet violates $\|u(\cdot, 0)\|_{1/a}^2 \le C (\log(1/D))^{-\alpha}$.
- **Repaired formalization**:
  - `Papers.arxiv_2603_09509.linear_initial_log_stability` (`LinearBackwardStability.lean`) assumes `IsLinearBackwardSol T u 0` ($G = 0$), `0 < D`, and `D < 1`.

---

### 4. Theorem 3.2 (`Identication_HJ.tex:538-551, 558, 572, 595`)

- **Source discrepancy**:
  - In **Case 2** (`Identication_HJ.tex:545-546`), the condition $|d(x,t)| \le C \sqrt{a(x)}$ uses a constant $C > 0$ that is not explicitly quantified in Case 2 (unlike $C$ in Case 1 at line 542).
  - Line 547 states that the output constants $C > 0$ and $\theta \in (0,1)$ depend only on $t_0$ and $M_1$, whereas they also depend on $T$, $q$, $K$, the coefficient bound $C_{\mathrm{bd}}$, and $b, c, d$.
  - Minor proof-display typos appear in equation (3.2) at line 558 (`+ a(x) y_{xx}` instead of `- a(x) y_{xx}`), at line 572 (missing left absolute-value bar around `u_x` inside `|u_x| - |v_x|`), and at line 595 (duplicating $\frac{|u_x|^{q-1}}{\sqrt{a(x)}}$ in place of $\frac{|u_x|^{q-1}}{\sqrt{a(x)}} + \frac{|v_x|^{q-1}}{\sqrt{a(x)}}$).
- **Repaired formalization**:
  - `Papers.arxiv_2603_09509.vhj_holder_stability_case1` and `vhj_holder_stability_case2` (`VHJBackwardStability.lean`) quantify the coefficient bound `C_bd` explicitly and state the full parameter dependencies cleanly.

---

### 5. Lemmas 4.4, 4.7, 4.8, and 4.11: Landweber Convergence, Fréchet Remainder, and Uniqueness (`Identication_HJ.tex:722, 739, 746, 820-834, 857-861`)

- **Source discrepancies**:
  1. **Landweber step-size upper bound (Lemma 4.7, `Identication_HJ.tex:821, 828`)**: Lemma 4.7 at line 821 assumes only $\alpha_n = \alpha_* > 0$ without an upper bound ($\alpha_* < 2$ is required for descent/gradient convergence, and $\alpha_* \le 1$ is required for the factor-$2$ inequality $\|f_{n+1} - f_n\|_{1/a}^2 \le 2(J(f_n) - J(f_{n+1}))$ at line 828; Remark 4.6(ii) at line 814 gives $0 < \lambda_0 \le \alpha_n \le 2/(1 + 2\lambda_1) < 2$).
  2. **Admissible set projection and $O(1/n)$ index (Lemma 4.7, `Identication_HJ.tex:806, 830-832`)**: The unprojected iteration (4.8) starting at $f_0 \in W$ need not remain in $W = \overline{B}(0, M)$, and the rate $J(f_n) - J(f_*) \le 2\lambda^2/n$ at line 831 is quantified over $\forall n \in \mathbb{N}$ rather than $n \ge 1$.
  3. **Uniqueness condition shorthand (Lemma 4.11, `Identication_HJ.tex:857-861`)**: Line 859 writes $\|\delta u(\cdot, T, f)\|_{1/a}^2 > 0$ for $f \in W_0$ (a shorthand from Lemma 4.8 for increments $\delta u(\cdot, T) = \Psi(f_1 - f_2)$ with distinct $f_1 \neq f_2 \in W_0$ as required by Zeidler Corollary 25.15; for the PDE operator $\Psi = \text{inputOutputOp}$ with $T > 0$, global injectivity (`inputOutputOp_injective`) already holds on $L^2_{1/a}(0,1)$ and guarantees uniqueness on every convex $W_0 \subseteq W$).
  4. **Fréchet derivative display typos (Lemma 4.4, `Identication_HJ.tex:722, 739, 746`)**: Line 722 omits the squares on $\|u(\cdot,T;f+\delta f)-u_T^\delta\|_{1/a}^2$ and $\|u(\cdot,T;f)-u_T^\delta\|_{1/a}^2$; line 739 omits the weight $\frac{1}{a(x)}$ inside $\int_0^1 [\delta u(x,T;f)]^2\,dx$ (present in line 740); and line 746 omits the $1/a$ subscript on $(J'(f), \delta f)_{1/a}$ and writes $o(\|\delta f\|_{1/a}^2)$ for a quadratic remainder $\frac{1}{2}\|\Psi(\delta f)\|_{1/a}^2$ that is $O(\|\delta f\|_{1/a}^2) = o(\|\delta f\|_{1/a})$ (and not $o(\|\delta f\|_{1/a}^2)$ on nonzero eigenmodes).
- **Counterexamples (`InverseErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2603_09509.landweber_alpha_gt_two_diverges`: for $a(x) = x(1-x)$ and $\alpha > 2$, both $J(f_n)$ and $\|J'(f_n)\|_{1/a}$ diverge exponentially along (4.8).
  - `Papers.arxiv_2603_09509.landweber_stepsize_gt_one_step_bound_counterexample`: even for $\alpha_* = 3/2 \in (1, 2)$ satisfying Remark 4.6(ii) with $\lambda_0 = 1, \lambda_1 = 1/6$, the inequality $\|f_1 - f_0\|_{1/a}^2 \le 2(J(f_0) - J(f_1))$ fails.
  - `Papers.arxiv_2603_09509.landweber_unprojected_exits_W_counterexample`: even with $\alpha = 1$ and $f_0 \in W$, the unprojected sequence exits $W$ at step $n = 1$ and does not converge weakly to any point of $W$.
- **Repaired formalization**:
  - Unprojected descent, gradient convergence, and step bounds under $\alpha < 2$ and $\alpha \le 1$ are proved in `landweber_step_descent`, `landweber_const_monotone_and_step_sq_le`, and `landweber_variable_step_grad_tendsto_zero` (`LandweberConvergence.lean`).
  - Projected Landweber convergence onto $W$ via `TauCeti.projClosedBall` (monotonicity, $O(1/n)$ rate for $n \ge 1$, and weak convergence to a minimizer in $W$) is proved in `projLandweber_part_one`, `projLandweber_rate_le`, `projLandweber_rate_alpha_one`, `projLandweber_tendsto_weak`, and `degProjLandweber_convergence` (`LandweberConvergence.lean`).
  - Exact Fréchet differentiability (`misfitFunctional_hasFDerivAt`) and minimizer uniqueness (`misfit_minimizer_unique_on_subset`, `misfit_minimizer_unique`, `existsUnique_misfit_minimizer`) are proved in `InverseIdentification.lean`.

---

### 6. Algorithm 2 Nonlinear Crank–Nicolson Newton Update Sign (`Identication_HJ.tex:1130-1131`)

- **Source discrepancy**:
  - In Algorithm 2 lines 7–8 (`Identication_HJ.tex:1130-1131`), line 1130 solves $\mathcal{J}\delta w_k = -F(w_k, u^n)$ and line 1131 updates $w_{k+1} \leftarrow w_k - \delta w_k$, which yields $w_{k+1} = w_k + \mathcal{J}(w_k)^{-1} F(w_k, u^n)$ (the opposite sign from Newton descent; the `%`-commented earlier draft at `Identication_HJ.tex:1110-1120` wrote $w = w^- + \delta w$).
- **Counterexample**:
  - `Papers.arxiv_2603_09509.nlcnNewton_literal_sign_diverges` (`Discretization.lean`): on the paper's uniform Crank–Nicolson grid with $N_x = 1$, $N_t = 1$, $T = 1$, $a(x) = x(1-x)$, Example 3 Hamiltonian $b(x) = (x(1-x))^2$, previous state $u^n = 0$, and initial guess $w_0 = 1$, the zero vector $0$ is the unique root of $F(\cdot, 0) = 0$ and $\mathcal{J}$ is strictly row diagonally dominant and invertible at every iterate, yet the literal compiled Algorithm 2 update produces $w_k = 2^k$ with $\|F(w_k, 0)\| = 3 \cdot 2^k \to \infty$ (never meeting the stopping test $|F(w_k, 0)| < \varepsilon_1$ for any $\varepsilon_1 \le 3$), whereas `nlcnNewtonStep` reaches the exact root $0$ in one step.
- **Repaired formalization**:
  - `Papers.arxiv_2603_09509.nlcnNewtonStep` and `nlcnNewtonRun` (`Discretization.lean`) implement the exact Newton descent update $w - \mathcal{J}(w)^{-1} F(w, u^n)$ satisfying $\mathcal{J}(w)(w - w_{\mathrm{next}}) = F(w, u^n)$ (`nlcnJacobian_mulVec_sub_nlcnNewtonStep`).
