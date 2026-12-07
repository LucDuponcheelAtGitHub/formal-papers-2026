# Spectral Conjugate Gradient Projection Methods for Large-Scale Monotone Equations Without Lipschitz Continuity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kabenge Hamiss, Mohammed Alshahrani, and Mujahid N. Syed,
*Spectral conjugate gradient projection methods for large-scale monotone equations without
Lipschitz continuity* (`arXiv:2605.15570v1`).

## Formalization Notes

All items below refer to the compiled source `main.tex` of
Kabenge Hamiss, Mohammed Alshahrani, and Mujahid N. Syed, *Spectral conjugate gradient projection
methods for large-scale monotone equations without Lipschitz continuity* (`arXiv:2605.15570v1`).

### 1. Subspace Quadratic Form of the Modified Perry Matrix (`main.tex`, Section 3, lines 166–169)

- **Source statement**: For any vector $a \in \operatorname{span}\{s_{k-1}, y_{k-1}\}$, the display
  on lines 167–169 states
  $$a^T \tilde{Q}_k a = t_k \frac{(a^T s_{k-1})^2}{y_{k-1}^T s_{k-1}} > 0.$$
- **Note**: Expanding $w^T \tilde{Q}_k w$ for general $w \in \mathbb{R}^n$ gives
  $$w^T \tilde{Q}_k w = \lambda \|w\|^2 - \frac{\lambda}{y^T s} (w^T s)(w^T y) + \frac{t_k}{y^T s} (w^T s)^2$$
  (`dotProduct_perryMatrix_mulVec` in `Preliminaries.lean`). The $\lambda$-terms cancel when $w$ is
  a scalar multiple of $s$ (`dotProduct_self_perryMatrix_mulVec_self`), but need not cancel on all
  of $\operatorname{span}\{s, y\}$. Because `GMOPCGM` replaces the raw matrix-vector product with
  the self-correcting diagonal multiplier $M_k$, this display does not affect Algorithm 1 or its
  convergence theorems.
- **Lean witness & repair**: `exists_span_quadForm_perryMatrix_counterexample` in
  `Papers/arxiv_2605_15570/Preliminaries.lean` exhibits a monotone $3$-Lipschitz linear operator on
  `EuclideanSpace ℝ (Fin 2)` with increments $s = (1, 0)$ and $y = (1, 2)$ ($\langle y, s \rangle = 1 > 0$)
  where $w_1 = y - s \in \operatorname{span}\{s, y\}$ gives $w_1^T \tilde{Q}_k w_1 = 4 \neq 0$ at
  $\lambda = 1, t_k = 1$, and $w_2 = y + s \in \operatorname{span}\{s, y\}$ gives
  $w_2^T \tilde{Q}_k w_2 = -3 < 0$ at $\lambda = 1, t_k = 1/4$. The exact secant-direction
  positivity is proved in `dotProduct_self_perryMatrix_mulVec_self_pos`.

### 2. Spectral Condition Number vs. Eigenvalue Spread in Lemma 4 (`main.tex`, lines 227–239)

- **Source statement**: Lemma 4 states that $t_k^* = \lambda / a$ minimizes the condition number of
  $\tilde{Q}_k$, while its proof on lines 234–238 minimizes the squared eigenvalue spread
  $(\eta_k^+ - \eta_k^-)^2 = (a t_k - \lambda)^2 + \lambda^2(b^2 - 1)$.
- **Note**: Whenever $b > 1$ and $\tilde{Q}_k$ is symmetric positive definite, the literal
  spectral condition ratio $\eta_k^+ / \eta_k^-$ attains its minimum at a value strictly larger than
  $\lambda / a$, whereas $t_k^* = \lambda / a$ uniquely minimizes $(\eta_k^+ - \eta_k^-)^2$ and
  $|\eta_k^+ - \eta_k^-|$.
- **Lean witness & repair**: `exists_conditionRatio_lt_at_optimalPerryParam` in
  `Papers/arxiv_2605_15570/Preliminaries.lean` constructs a monotone $2$-Lipschitz operator on
  `EuclideanSpace ℝ (Fin 2)` with $\lambda = 1, a = 1, b = 2$ where $\tilde{Q}_k$ is positive
  definite at both $t = 1$ and $t = 2$, yet $\eta_k^+ / \eta_k^- = 5 < 7 + 4\sqrt{3}$ at $t = 2$.
  Unique minimization of $(\eta_k^+ - \eta_k^-)^2$ and $|\eta_k^+ - \eta_k^-|$ at
  `optimalPerryParam` is proved in `perryEig_sub_sq_optimalPerryParam_le`,
  `perryEig_sub_sq_eq_optimalPerryParam_iff`, and `abs_perryEig_sub_optimalPerryParam_le`.

### 3. Initial Step $k = 0$ in Lemmas 5 and 6 (`main.tex`, lines 268–284, 338–345)

- **Source statement**: Lemma 5 states $G_k^T p_k \leq -\alpha_{\min} \|G_k\|^2$ for all iterates
  of Algorithm 1 (which permits any $0 < \alpha_{\min} \leq \alpha_{\max}$), and Lemma 6 states
  $G_k^T p_k \leq -\alpha_{\min}(1 - \frac{(1+\tau)^2}{4\alpha_{\min}^2}) \|G_k\|^2$ for all
  iterates of Algorithm 2 under $0 \leq \tau \leq 1$ and $\alpha_{\min} > (1+\tau)/2$.
- **Note**: At $k = 0$, both algorithms define $p_0 = -G_0$, so
  $G_0^T p_0 = -\|G_0\|^2$. When $G_0 \neq 0$, the stated bounds fail at $k = 0$ whenever
  $\alpha_{\min} > 1$ (for `GMOPCGM`) or $\alpha_{\min}(1 - \frac{(1+\tau)^2}{4\alpha_{\min}^2}) > 1$
  (for `GCGPM`, e.g. $\tau = 0, \alpha_{\min} = 2$).
- **Lean witness & repair**: `not_descent_gmopDir_zero_counterexample` and
  `not_descent_gcgpmDir_zero_counterexample` in `Papers/arxiv_2605_15570/Methods.lean` exhibit
  the $k = 0$ failures on `EuclideanSpace ℝ (Fin 1)` with $G = \mathrm{id}$. We prove the exact
  bounds unconditionally for all $k \geq 1$ (`descent_gmopDir_succ`, `descent_gcgpmDir_succ`),
  for all $k \geq 0$ under $\alpha_{\min} \leq 1$ or `gcgpmDescentConst τ αMin ≤ 1`
  (`descent_gmopDir`, `descent_gcgpmDir`, satisfied by the benchmark parameters in Table 1 as
  verified in `gcgpmDescentConst_table1_bounds`), and unconditionally for all $k \geq 0$ with
  constants $\min(1, \alpha_{\min})$ and $\min(1, \text{gcgpmDescentConst}\,\tau\,\alpha_{\min})$
  (`descent_gmopDir_min`, `descent_gcgpmDir_min`).

### 4. Clamping Factor in Line-Search Rearrangement (`main.tex`, Section 4, line 434)

- **Source statement**: Line 434 writes $G(z_k)^T p_k \leq -\zeta \alpha_k \|p_k\|^2 \|G(z_k)\|$,
  omitting the interval clamping factor $\Pi_{[\zeta_1, \zeta_2]}(\|G(z_k)\|)$ present in the
  line-search condition `\label{eq:linesearch1}` (line 298).
- **Note**: Because $\Pi_{[\zeta_1, \zeta_2]}(\|G(z_k)\|) = \max\{\zeta_1, \min\{\|G(z_k)\|, \zeta_2\}\}$
  is bounded below by $\zeta_1 > 0$ rather than proportional to $\|G(z_k)\|$ for large residuals,
  the exact lower bound from `\label{eq:linesearch1}` is
  $G(z_k)^T (x_k - z_k) \geq \zeta \zeta_1 \|x_k - z_k\|^2$.
- **Formalization**: `mul_spectralClamp_le_inner_sub_of_satisfiesLineSearch` and
  `mul_zeta_one_le_inner_sub_of_satisfiesLineSearch` in `Papers/arxiv_2605_15570/Methods.lean`
  prove the exact clamped and $\zeta_1$-floored separation bounds, which suffice for the Fejér
  dissipation and global convergence proofs in `Papers/arxiv_2605_15570/Convergence.lean`.

### 5. Feasibility and Secant Nonnegativity in Lemma 8 (`main.tex`, lines 413–428)

- **Source statement**: Lemma 8 states $\alpha_{\min} \|G_k\| \leq \|p_k\| \leq \kappa \|G_k\|$
  with $\kappa = \alpha_{\max} + 2(1 + \alpha_{\max})\frac{L\gamma + \tau}{\tau}$ under
  Assumptions A1–A3 alone.
- **Note**: In the proof of the upper bound (lines 423–427), the bound
  $\|v_{k-1}\| \leq (L\gamma + \tau)\|s_{k-1}\|$ uses non-expansiveness of $\Pi_\Gamma$ at
  $x_{k-1}$, which requires $x_{k-1} \in \Gamma$ (automatic for $k \geq 2$, and at $k = 1$ when
  $x_0 \in \Gamma$), while bounding $|\theta_k^G|$ requires
  $p_{k-1}^T v_{k-1} \geq \tau \alpha_{k-1} \|p_{k-1}\|^2 > 0$, which holds when
  $\langle s_{k-1}, y_{k-1} \rangle \geq 0$. Because $s_{k-1} = z_{k-1} - x_{k-1}$ and
  $y_{k-1} = G(x_k) - G(x_{k-1})$ evaluate $G$ at the projected iterate $x_k$ rather than
  $z_{k-1}$, monotonicity of $G$ does not guarantee $\langle s_{k-1}, y_{k-1} \rangle \geq 0$.
- **Lean witness & repair**: `exists_trustRegion_gmopDir_counterexample` in
  `Papers/arxiv_2605_15570/Convergence.lean` constructs a monotone $10$-Lipschitz affine map on
  `EuclideanSpace ℝ (Fin 2)` over a proper closed convex half-space containing $0$ and $x_0$
  where $\langle s_0, y_0 \rangle < 0$ and $\|p_1\| > \kappa \|G(x_1)\|$. The repaired trust-region
  theorem `trustRegion_gmopDir` proves the exact bound with constant `gmopTrustKappa` under
  `x k ∈ Γ` and `0 ≤ ⟪s_k, y_k⟫_ℝ`.

### 6. Global Monotonicity on $\mathbb{R}^{2n}$ of the Compressed Sensing Complementarity Map (`main.tex`, Section 6, line 674)

- **Source statement**: Line 674 states that the componentwise minimum mapping
  $G(z) = \min\{z, Qz + c\}$ in `\label{eq:complementarity}` is monotone and continuous on
  $\mathbb{R}^{2n}$.
- **Note**: While $Q = \bigl(\begin{smallmatrix} A^T A & -A^T A \\ -A^T A & A^T A \end{smallmatrix}\bigr)$
  is symmetric positive semidefinite and $G$ is globally Lipschitz continuous with nonempty
  solution set on $\mathbb{R}^{2n}_+$, the piecewise linear map $z \mapsto \min\{z, Qz + c\}$ need
  not satisfy $\langle G(z_1) - G(z_2), z_1 - z_2 \rangle \geq 0$ for all $z_1, z_2 \in \mathbb{R}^{2n}$
  when $A \neq 0$.
- **Lean witness & repair**: `inner_csMapping_counterexample` and
  `not_isMonotoneOperator_csMapping_counterexample` in
  `Papers/arxiv_2605_15570/CompressedSensing.lean` verify that for $m = n = 1$, $A = (10)$,
  $b = (21)$, $\tau = 1$, $z_1 = (1, 0)$, and $z_2 = (11/10, 3/20)$,
  $\langle G(z_1) - G(z_2), z_1 - z_2 \rangle = -191/400 < 0$. Global monotonicity for $A = 0$
  (`isMonotoneOperator_csMapping_zero`), global Lipschitz continuity
  (`isLipschitzMapping_csMapping`), full KKT optimality equivalence with `\label{eq:l1}`
  (`isMinOn_csObj_iff_mem_solutionSet_csMapping`), and nonemptiness of the solution set
  (`hasNonemptySolutionSet_csMapping`) are proved unconditionally.

### 7. Uniform Boundedness of Search Directions in Lemmas 9 and 11 and Theorems 1–3 (`main.tex`, Section 4, lines 430–434, 458–472, 476–478, 499–511)

- **Source statement**: Lemmas 9 and 11 and
  Theorems 1, 2, and 3 omit any uniform upper bound on $\{\|p_k\|\}$; in particular,
  line 471 asserts *"Since $\{x_k\}$ and $\{p_k\}$ are bounded (by Lemma~\ref{lem:limGMOP} and the
  descent inequality)"*.
- **Note**: The sufficient descent inequality $G_k^T p_k \leq -c_{\mathrm{desc}} \|G_k\|^2$
  implies only a *lower* bound $\|p_k\| \geq c_{\mathrm{desc}} \|G_k\|$, not an upper bound. Even
  under Assumptions A1–A3 and uniform bounds on $\{\|G(x_k)\|\}$, the search directions $\{p_k\}$
  need not be uniformly bounded without additional conditions such as Lipschitz continuity together
  with secant nonnegativity $\langle s_{k-1}, y_{k-1} \rangle \geq 0$ (Note 5). Moreover,
  restoring the interval clamping factor $\Pi_{[\zeta_1, \zeta_2]}(\|G(z_k)\|)$ in line 434
  (Note 4) leaves $\|G(z_k)\|^2$ in the denominator of the Fejér dissipation estimate, which
  similarly requires $\{\|z_k\|\}$ (and hence $\{\|p_k\|\}$) to be bounded above.
- **Lean witness & repair**: `exists_unbounded_gmopDir_of_bounded_grad` in
  `Papers/arxiv_2605_15570/Convergence.lean` proves that for every target bound $B > 0$, there
  exists an admissible Algorithm 1 step on the monotone $10$-Lipschitz affine operator
  $G(u, v) = (u - 1, 10v - 1)$ over the proper closed convex half-space
  $\Gamma = \{w \in \mathbb{R}^2 : 0 \leq w_0\}$ with $0 \in \Gamma$, $x_0 = 0 \in \Gamma$,
  $G(1, 1/10) = 0$, sufficient descent at $k = 0, 1$, and $\|G(x_0)\| \leq 2, \|G(x_1)\| \leq 2$,
  yet $\|p_1\| > B$. In `Convergence.lean`, `tendsto_step_mul_norm_gmop`,
  `tendsto_step_mul_norm_gcgpm`, `liminf_norm_gmop_eq_zero`,
  `liminf_norm_gmop_eq_zero_of_lipschitz`, and `liminf_norm_gcgpm_eq_zero` therefore include
  `(hp_bdd : ∃ C_p, ∀ k, ‖p k‖ ≤ C_p)`, while `liminf_norm_gmop_eq_zero_of_secant_nonneg` and
  `liminf_norm_gmop_eq_zero_of_lipschitz_of_secant_nonneg` discharge `hp_bdd` automatically under
  $x_0 \in \Gamma$ and $\langle s_k, y_k \rangle \geq 0$.

## Source & Attribution

- **Title**: *Spectral conjugate gradient projection methods for large-scale monotone equations without Lipschitz continuity*
- **Author(s)**: Kabenge Hamiss, Mohammed Alshahrani, Mujahid N. Syed
- **Copyright**: Copyright © 2026 Kabenge Hamiss, Mohammed Alshahrani, Mujahid N. Syed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15570 (`arXiv:2605.15570v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external axiomatic pillars and no unproven conjecture assumptions:

- **Preliminaries and Modified Optimal Perry Scaling Matrix**: real interval clamping
  `intervalProj`, Euclidean metric projection `projSet` onto nonempty closed convex subsets of
  `EuclideanSpace ℝ (Fin n)` with variational characterization, non-expansiveness, and Fejér
  contraction, monotonicity bridges `IsMonotoneOperator`, constrained solution sets `solutionSet`,
  standing assumptions `HasNonemptySolutionSet` (A1) and `IsLipschitzMapping` (A3), and the
  symmetric rank-two modified Perry scaling matrix `perryMatrix` with trace, squared Frobenius
  trace, multiplicity-$(n - 2)$ orthogonal eigenspace, nontrivial eigenvalues `perryEigPlus` and
  `perryEigMinus`, eigenvector existence, and unique eigenvalue-spread minimization by
  `optimalPerryParam`.
- **Proposed Methods (`GMOPCGM` and `GCGPM`)**: Barzilai–Borwein-type clamped spectral scaling
  `gmopLambda`, `GMOPCGM` search direction `gmopDir` with exact inner-product cancellation and
  sufficient descent, generalized Dai–Liao / Hager–Zhang-type `GCGPM` search direction `gcgpmDir`
  with AM–GM sufficient descent, derivative-free backtracking line search `SatisfiesLineSearch`
  and `armijoStep` with termination and maximality, Solodov–Svaiter hyperplane separation
  `solodovPoint`, trajectory predicates `IsAlgProjSequence`, `IsGMOPCGMRun`, and `IsGCGPMRun`,
  and non-degenerate two-dimensional constrained trajectory witnesses.
- **Global Convergence Analysis**: Fejér contraction, summability of dissipation, and asymptotic
  vanishing $\alpha_k \|p_k\| \to 0$ along `IsAlgProjSequence` (including the adaptive relaxation
  sequences $\gamma_k \in (0, 2)$ in Section 5), Armijo step-size lower bounds for Lipschitz
  operators, GMOPCGM trust-region bounds under feasibility and secant nonnegativity, and global
  $\liminf_{k \to \infty} \|G(x_k)\| = 0$ convergence for `GMOPCGM` both without Lipschitz
  continuity (`liminf_norm_gmop_eq_zero`) and with Lipschitz continuity
  (`liminf_norm_gmop_eq_zero_of_lipschitz`), as well as for `GCGPM` (`liminf_norm_gcgpm_eq_zero`).
  Global convergence theorems take uniform direction boundedness `∃ C_p, ∀ k, ‖p k‖ ≤ C_p`
  (discharged automatically in `liminf_norm_gmop_eq_zero_of_secant_nonneg` under `x 0 ∈ Γ` and
  `0 ≤ ⟪s_k, y_k⟫_ℝ`).
- **Applications to Compressed Sensing and Regularized Logistic Regression**: $\ell_1$-regularized
  least-squares objective `csObj`, positive/negative variable splitting and complementarity
  mapping `csMapping`, positive semidefiniteness of `csMatrixQ`, global Lipschitz continuity, full
  optimality equivalence with `solutionSet`, and solution existence; box-constrained regularized
  logistic regression objective `logregObj` and gradient `logregGrad`, componentwise box clamping
  projection `projSet_boxSet_eq_boxClamp`, $\mu$-strong monotonicity, global Lipschitz continuity,
  interior solution existence for $2 \log 2 / \mu < C^2$, and direct instantiation of both global
  convergence theorems (`logreg_gmop_convergence` and `logreg_gcgpm_convergence`).

Empirical Julia benchmark runs on 18 test problems, compressed sensing sweeps, and LIBSVM datasets
in Sections 5–7 lie outside formal theorem scope. Seven minor statement discrepancies in the source
preprint are documented with Lean counterexamples and amended theorems in
`## Formalization Notes`.

## Module Structure

| Source section | Lean module | Main contents |
|:--- |:--- |:--- |
| Root export | [`Papers/arxiv_2605_15570.lean`](Papers/arxiv_2605_15570/) | Public re-export of all formalized modules |
| Sections 2 & 3 (Perry matrix) | [`Preliminaries.lean`](Papers/arxiv_2605_15570/Preliminaries.lean) | `intervalProj`, `projSet`, `solutionSet`, `HasNonemptySolutionSet`, `IsLipschitzMapping`, `perryMatrix`, `trace_perryMatrix`, `trace_transpose_mul_perryMatrix`, `perryEigPlus`, `perryEigMinus`, `optimalPerryParam` |
| Sections 3 & 5 (Algorithms) | [`Methods.lean`](Papers/arxiv_2605_15570/Methods.lean) | `gmopLambda`, `gmopDir`, `descent_gmopDir_succ`, `gcgpmLambda`, `gcgpmDir`, `descent_gcgpmDir_succ`, `SatisfiesLineSearch`, `armijoStep`, `solodovPoint`, `IsAlgProjSequence`, `IsGMOPCGMRun`, `IsGCGPMRun` |
| Sections 4 & 5 (Convergence) | [`Convergence.lean`](Papers/arxiv_2605_15570/Convergence.lean) | `fejer_contraction_of_isAlgProjSequence`, `tendsto_step_mul_norm_gmop`, `tendsto_step_mul_norm_gcgpm`, `stepSize_lower_bound_gmop`, `stepSize_lower_bound_gcgpm`, `trustRegion_gmopDir`, `liminf_norm_gmop_eq_zero`, `liminf_norm_gmop_eq_zero_of_lipschitz`, `liminf_norm_gcgpm_eq_zero` |
| Section 6 (Compressed sensing) | [`CompressedSensing.lean`](Papers/arxiv_2605_15570/CompressedSensing.lean) | `csObj`, `nonnegOrthant`, `csMatrixQ`, `csMapping`, `isLipschitzMapping_csMapping`, `isMinOn_csObj_iff_mem_solutionSet_csMapping`, `hasNonemptySolutionSet_csMapping` |
| Section 7 (Logistic regression) | [`LogisticRegression.lean`](Papers/arxiv_2605_15570/LogisticRegression.lean) | `boxSet`, `boxClamp`, `projSet_boxSet_eq_boxClamp`, `logregObj`, `logregGrad`, `hasGradientAt_logregObj`, `stronglyMonotone_logregGrad`, `isLipschitzMapping_logregGrad`, `hasNonemptySolutionSet_boxSet_logregGrad`, `logreg_gmop_convergence`, `logreg_gcgpm_convergence` |
