# Operator Learning for Families of Finite-State Mean-Field Games (`arXiv:2602.13169v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, assumptions, regularity and well-posedness
theorems, discrete Picard solver, ReLU operator-approximation and generalization guarantees, Master
Equation PDE and uniqueness theory, and benchmark models from *Operator Learning for Families of
Finite-State Mean-Field Games* (`arXiv:2602.13169v1`).

## Formalization Notes

This document records mathematical statement discrepancies identified between the compiled LaTeX
source `main.tex` (`arXiv:2602.13169v1`) and the formalized Lean 4
theorems under standard Lean axioms, together with compiling counterexamples constructed on the
paper's canonical models and the amended hypotheses under which each statement holds.

---

### 1. Bounded Lipschitz Ball Hypothesis in Proposition 4.2 (`prop:jiao-approx-bound`)

- **Source location**: Section 4, Proposition 4.2 (`\label{prop:jiao-approx-bound}`, `main.tex`,
  lines 467–474).
- **Source statement**: Claims that for every $K \ge 1$, $W \ge c K^{(2d+1)/(2d+2)}$, and
  $L \ge 2 \lceil \log d \rceil + 2$,
  $$\sup_{\Phi \in \mathcal{C}^{0,1}([0,1]^d)} \inf_{\Psi \in \mathcal{NN}(W, L, K)} \|\Phi - \Psi\|_{\mathcal{C}([0,1]^d)} \le C K^{-1/(d+1)},$$
  taking the supremum over all Lipschitz continuous functions $\Phi$ on $[0, 1]^d$.
- **Note**: Every network $\Psi \in \mathcal{NN}(W, L, K)$ satisfies $|\Psi(x)| \le K$ on
  $[0, 1]^d$, whereas $\mathcal{C}^{0,1}([0, 1]^d)$ is unbounded (for example, $1$-Lipschitz
  constant functions $\Phi(x) = |K| + |M_{\mathrm{err}}| + 1$). Consequently, the unrestricted
  worst-case approximation error over $\mathcal{C}^{0,1}([0, 1]^d)$ is unbounded.
- **Counterexample**: [`unbounded_lipschitz_approx_unbounded`](Papers/arxiv_2602_13169/ReLUApprox.lean) proves that for any
  $(d, W, L, K, M_{\mathrm{err}})$, there exists a $1$-Lipschitz function $\Phi$ on $[0, 1]^d$
  such that every $\Psi \in \mathcal{NN}(W, L, K)$ incurs uniform error strictly greater than
  $M_{\mathrm{err}}$.
- **Formalized statement**: Restricting $\Phi$ to the unit Lipschitz ball `InUnitLipschitzBall d Φ`
  (as in Theorem 3.2 of Jiao, Wang, and Yang, 2023) yields [`jiao_approx_bound`](Papers/arxiv_2602_13169/ReLUApprox.lean)
  and its coordinate-stacked vector extension [`jiao_approx_bound_vector`](Papers/arxiv_2602_13169/ReLUApprox.lean).

---

### 2. Weight Scaling, Output Clamping, and Depth Dependence in Proposition 4.4 and Corollary 4.5

- **Source location**: Section 4, Proposition 4.4 (`\label{prop:jiao-generalization-unregularized}`,
  `main.tex`, lines 508–514) and Corollary 4.5 (`\label{cor:sample-complexity}`, `main.tex`,
  lines 516–523).
- **Source statement**: States the $O(n^{-1/(d+3)} \log n)$ (respectively
  $O(n^{-1/(d+k+4)} \log n)$) excess squared-$L^2(\rho)$ risk bound under one-sided weight scaling
  $K = \mathcal{O}(n^{(d+1)/(2d+6)})$, any depth $L \ge 2 \lceil \log d \rceil + 3$, and directly
  for an unclipped approximate empirical risk minimizer $\widehat{\Psi}_n \in \mathcal{NN}(W, L, K)$
  satisfying Eq. (4.3) (`eqn:trained-erm`) with unconstrained optimization tolerance
  $\varepsilon_{\mathrm{opt}} > 0$.
- **Discrepancies**:
  1. *Lower weight-budget scaling*: Interpreting $K = \mathcal{O}(\dots)$ as an upper bound allows
     $K = 1$, for which $\mathcal{NN}(W, L, 1)$ cannot approximate functions with oscillation or
     slope larger than $1$.
  2. *Output clamping $\pi_B$ for unconstrained $\varepsilon_{\mathrm{opt}} > 0$*: Without
     post-training coordinatewise clamping $\pi_B$ onto $[-B, B]$ (as applied in Theorem 4.1 of
     Jiao, Wang, and Yang, 2023), a network in $\mathcal{NN}(W, L, K)$ with balanced scaling
     $K = \Theta(n^{(d+1)/(2d+6)})$ and amplitude $O(K)$ can attain empirical risk at most
     $\varepsilon_{\mathrm{opt}} = K^2 / 16$ when the sample distribution fluctuates away from
     exact balance, causing the excess risk $-\varepsilon_{\mathrm{opt}}$ to remain bounded away
     from zero for all $n \ge 2$.
  3. *Depth quantifier*: In layer-by-layer Rademacher peeling (Lemma 4.3 of Jiao, Wang, and Yang,
     2023), the empirical Rademacher complexity grows by $2^L$, so a single depth-independent
     constant $\widetilde{C}$ cannot hold over unbounded $L \ge 2 \lceil \log d \rceil + 3$ unless
     $L$ is fixed (e.g., $L = 2\lceil \log d \rceil + 3 = O(\log d)$ as in Jiao–Wang–Yang Theorem
     4.1) or bounded above by $c_L (2\lceil \log d \rceil + 3)$.
- **Counterexamples**:
  - [`underscaled_K_excess_risk_lower_bound`](Papers/arxiv_2602_13169/ReLUGeneralizationCounterexamples.lean) and
    [`underscaled_K_generalization_counterexample`](Papers/arxiv_2602_13169/ReLUGeneralizationCounterexamples.lean): under
    uniform measure on $[0, 1]^d$ and $\Phi(x) = 2 x_0$, every $\Psi \in \mathcal{NN}(W, L, 1)$
    has population squared-$L^2$ error at least $1 / 32$, falsifying any $O(n^{-1/(d+3)} \log n)$
    bound at $K = 1$.
  - [`unclamped_erm_excess_risk_counterexample`](Papers/arxiv_2602_13169/ReLUGeneralizationCounterexamples.lean): under a
    symmetric two-point Bernoulli measure on $[0, 1]^d$ with $\Phi \equiv 0$, balanced scaling
    $K = c_1 n^{(d+1)/(2d+6)}$, and diverging optimization tolerance
    $\varepsilon_{\mathrm{opt}} = K^2 / 16$, an explicitly measurable unclipped
    $\varepsilon_{\mathrm{opt}}$-approximate ERM incurs expected excess risk minus
    $\varepsilon_{\mathrm{opt}}$ at least $c_1^2 / 80$ for all sufficiently large $n \ge 2$,
    violating any $\widetilde{C} n^{-1/(d+3)} \log n$ decay.
- **Amended formulations**: Using two-sided scaling $c_1 n^{\alpha} \le K \le c_2 n^{\alpha}$ and
  post-training clamping `clampScalar B` / `clampEuclidean B` yields
  [`jiao_generalization_unregularized`](Papers/arxiv_2602_13169/ReLUGeneralization.lean),
  [`jiao_generalization_vector`](Papers/arxiv_2602_13169/ReLUGeneralization.lean), and
  [`ParametricMFGFamily.sample_complexity`](Papers/arxiv_2602_13169/FlowMapGuarantees.lean) (fixed $L$, with constants
  depending on $L$), together with the depth-uniform bounded-depth variants
  [`jiao_generalization_unregularized_boundedDepth`](Papers/arxiv_2602_13169/ReLUGeneralization.lean),
  [`jiao_generalization_vector_boundedDepth`](Papers/arxiv_2602_13169/ReLUGeneralization.lean), and
  [`ParametricMFGFamily.sample_complexity_boundedDepth`](Papers/arxiv_2602_13169/FlowMapGuarantees.lean), and the canonical
  logarithmic-depth theorems
  [`jiao_generalization_unregularized_canonicalDepth`](Papers/arxiv_2602_13169/ReLUGeneralization.lean) and
  [`ParametricMFGFamily.sample_complexity_canonicalDepth`](Papers/arxiv_2602_13169/FlowMapGuarantees.lean). Moreover,
  [`jiao_generalization_unregularized_of_bdd`](Papers/arxiv_2602_13169/ReLUGeneralization.lean) and
  [`ParametricMFGFamily.sample_complexity_of_bdd`](Papers/arxiv_2602_13169/FlowMapGuarantees.lean) recover the unclipped
  conclusion whenever $|\widehat{\Psi}_n(x)| \le B$ on the domain, and all bounds hold starting
  from $L \ge 2 \lceil \log d \rceil + 2$.

---

### 3. Parameter-Amplitude Dependence of Constants in Corollaries 4.3 and 4.5

- **Source location**: Section 4, Corollary 4.3 (`\label{cor:appx-flow-map}`, `main.tex`, lines
  476–483), Corollary 4.5 (`\label{cor:sample-complexity}`, `main.tex`, lines 516–523), and
  Appendix E.2 (`main.tex`, lines 1083–1097).
- **Source statement**: Writes the approximation and generalization constants as
  $c(\mathrm{diam}(\mathcal{K}), T)$, $C(\mathrm{diam}(\mathcal{K}), T)$, and
  $\widetilde{C}(\mathrm{diam}(\mathcal{K}), T)$, depending solely on $\mathrm{diam}(\mathcal{K})$
  and the time horizon $T$.
- **Note**: Translating a fixed-diameter parameter set $\mathcal{K}$ away from the origin
  scales both the input-normalization affine offset and the output range of $\Phi(t, \eta, \kappa)$.
  For the regular family `shiftedConstantFamily R` on $d = 2$ states with $T = 1$,
  $\mathcal{K} = [R, R + 1]$ ($\mathrm{diam}(\mathcal{K}) = 1$), and $g_\kappa(x, \eta) = 2 \kappa_0$,
  we have $\Phi(0, \eta, R + 1) = (2(R + 1), 2(R + 1))$, while any raw-input network
  $\Psi \in \mathcal{NN}(W, L, 1)$ satisfies $|\Psi(0, \eta, R + 1)| \le R + 1$, forcing uniform
  error at least $R + 1$. Thus the constants must depend on the parameter amplitude / enclosure
  radius around the origin (and the underlying family regularity bounds), not only on
  $(\mathrm{diam}(\mathcal{K}), T)$.
- **Counterexample**: [`shiftedConstantFamily`](Papers/arxiv_2602_13169/FlowMapCounterexamples.lean) and
  [`cor_appx_flow_map_constants_depend_on_paramSet_sup`](Papers/arxiv_2602_13169/FlowMapCounterexamples.lean).
- **Formalized statement**: [`ParametricMFGFamily.appx_flow_map`](Papers/arxiv_2602_13169/FlowMapApprox.lean),
  [`ParametricMFGFamily.appx_flow_map_exact`](Papers/arxiv_2602_13169/FlowMapApprox.lean), and
  [`ParametricMFGFamily.sample_complexity`](Papers/arxiv_2602_13169/FlowMapGuarantees.lean) allow the constants to depend on
  the full `ParametricMFGFamily` specification (including parameter enclosure radius and output
  bounds) via the explicit affine cube transport `(decMat, decShiftVec)`.

---

### 4. Simplex Directional Derivative Orientation in the Master Equation (Appendix C)

- **Source location**: Appendix C, Equation (C.1) (`\label{master_equation:finite_horizon}`,
  `main.tex`, lines 770–775), Equation (C.2) (`\label{eqn:dir-derivative}`, `main.tex`, lines
  776–781), and Appendix E (`main.tex`, line 854).
- **Source statement**: Defines $e_{yz} := e_y - e_z$ and
  $$D^\eta_{yz} \phi(\eta) := \lim_{h \to 0^+} \frac{\phi(\eta + e_{yz} h) - \phi(\eta)}{h},$$
  asserting that $\eta + e_{yz} h \in \mathcal{P}([d])$ for small $h > 0$, and writes the Master
  Equation as
  $$\partial_t U(t, x, \eta) + \sum_{y, z \in [d]} \eta_y D^\eta_{yz} U(t, x, \eta) \gamma^*_z(y, \Delta_y U(t, \cdot, \eta)) + \overline{H}(x, \eta, \Delta_x U(t, \cdot, \eta)) = 0.$$
- **Discrepancies**:
  1. *Simplex boundary exit*: Because $e_y - e_z$ adds mass to coordinate $y$ and removes mass from
     coordinate $z$, $\eta + h(e_y - e_z)$ exits the simplex whenever $\eta_z = 0$ and $h > 0$
     (whereas the forward mass-transfer direction $e_z - e_y$ remains inside $\mathcal{P}([d])$
     for all $0 \le h \le \eta_y$).
  2. *PDE sign*: Since the KFP velocity satisfies $\dot{\mu}_t = \sum_{y, z} \mu_t(y)
     \gamma^*_z(y, \Delta_y u_t)(e_z - e_y)$, differentiating $u_t(x) = U(t, x, \mu_t)$ along
     solutions gives the `+` Master Equation using derivatives along $e_z - e_y$ (`simplexDirDeriv`).
     Substituting $e_y - e_z$ (`paperDirDeriv`) negates the nonlocal coupling sum, leaving a
     strictly nonzero PDE residual on regular MFGs.
- **Counterexamples**:
  - [`paperDirDeriv_boundary_exits_probSimplexSet`](Papers/arxiv_2602_13169/MasterEquation.lean) proves
    `basisSimplex 0 + h • (basisSimplex 0 - basisSimplex 1) ∉ probSimplexSet 2` for every `h > 0`.
  - [`masterEquation_paper_sign_counterexample`](Papers/arxiv_2602_13169/MasterEquation.lean) constructs the regular
    2-state quadratic MFG `quadSignMFG` (`quadSignMFG_isRegular`) and exhibits $\eta_0 = (3/4, 1/4)$
    and $t \in (0, 1)$ at which the Master Equation residual evaluated with `paperDirDeriv` is
    strictly positive while the true `simplexDirDeriv` PDE vanishes.
- **Formalized statement**: [`add_smul_basisSimplex_sub_mem_probSimplexSet`](Papers/arxiv_2602_13169/MasterEquation.lean),
  [`FiniteStateMFG.simplexDirDeriv_masterField`](Papers/arxiv_2602_13169/MasterEquation.lean),
  [`FiniteStateMFG.masterField_satisfies_masterEquation`](Papers/arxiv_2602_13169/MasterEquation.lean), and
  [`FiniteStateMFG.eq_masterField_of_isMasterEquationSolution`](Papers/arxiv_2602_13169/MasterEquation.lean) establish
  simplex invariance, PDE satisfaction, and uniqueness using `simplexDirDeriv` along `e_z - e_y`.

---

### 5. Regularity Assumptions vs. Section 5, Example 1 (Cybersecurity Model)

- **Source location**: Section 2.2 (`main.tex`, line 392) and Section 5, Example 1
  (`\label{sec:num-exps}`, `main.tex`, lines 529–538).
- **Source statement**: Section 2.2 states that Assumption 2.2 (`\label{asmp:param-terminal-cost}`,
  which requires Assumption 2.1 / `\label{asmp:mfg-uniqueness}` for all $\kappa \in \mathcal{K}$)
  holds in the test cases considered in Section 5. Section 5 Example 1 specifies the 4-state
  cybersecurity model with action-independent running cost
  $f(x, a) = k_D \mathbf{1}_{\{DS, DI\}}(x) + k_I \mathbf{1}_{\{DI, UI\}}(x)$, binary action
  $a \in \{0, 1\}$, and $F \equiv 0$.
- **Note**: Whenever the running cost $f(x, a)$ is independent of the control $a$ (or the
  action set is binary switching linearly between two transition rate rows $q_0 \neq q_1$), the
  minimizer of $a \mapsto f(x, a) + \langle a, p \rangle$ is non-unique at $p = 0$, the resulting
  Hamiltonian $H(x, p)$ fails to be differentiable at $p = 0$, and $D^2_{pp} H(x, p) = 0$
  identically wherever $H(x, \cdot)$ is $C^2$. Hence the stated cybersecurity example does not
  satisfy `IsRegularMFG` or `IsParametricRegular` (strict concavity $D^2_{pp} H \le -C_{2,H} < 0$).
- **Counterexamples**: [`csMFG_not_isRegularMFG`](Papers/arxiv_2602_13169/BenchmarkMFGs.lean),
  [`csFamily_not_isParametricRegular`](Papers/arxiv_2602_13169/BenchmarkMFGs.lean),
  [`csMFG_hamiltonian_not_differentiableAt_zero`](Papers/arxiv_2602_13169/BenchmarkMFGs.lean),
  [`csBinaryHamiltonian_nonregular`](Papers/arxiv_2602_13169/BenchmarkMFGs.lean), and
  [`csBinaryHamiltonian_second_fderiv_zero_off_hyperplane`](Papers/arxiv_2602_13169/BenchmarkMFGs.lean).
- **Contrast with Example 2**: By contrast, Section 5 Example 2 (the high-dimensional quadratic MFG
  family `quadraticFamily d` with $f(x, a) = 4 \sum_{y \neq x} (a_y - 2)^2$, $A = [1, 3]$,
  $F(x, \eta) = \eta_x$, $T = 1$, $g_\kappa(x, \eta) = \kappa_x + \eta_x$) satisfies all of
  Assumptions 2.1 and 2.2 in every dimension $d \ge 1$ (`quadraticFamily_isParametricRegular` and
  `quadraticFamily_joint_nonvacuity` in [`BenchmarkMFGs.lean`](Papers/arxiv_2602_13169/BenchmarkMFGs.lean)).

---

### 6. Almost-Everywhere and Support-Measure Guards in Equilibrium Equivalence (Section 2.1)

- **Source location**: Introduction (`\label{fig:diagram}`, `main.tex`, line 283), Section 2.1
  (`\label{def:mfg-equilibrium}`, `main.tex`, lines 329–344), and Appendix B (`main.tex`, lines
  729–733).
- **Source statement**: States without null-set or positive-mass qualification that
  $(\overline{\alpha}, \overline{\mu})$ is an MFG equilibrium if and only if
  $\overline{\alpha}_y(t, x) = \gamma^*_x(y, \Delta_y u(t, \cdot))$ for $(t, x, y)$ on $[0, T] \times
  [d] \times [d]$.
- **Discrepancies**:
  1. *Lebesgue-null perturbations*: Because $J_\eta(\alpha, \mu)$ and the state-law ODE
     $\dot{\nu}_t = \nu_t \alpha_t$ depend on $\alpha$ only up to a Lebesgue-null set of times, an
     admissible control can differ from $\gamma^*(x, \Delta_x u(t, \cdot))$ at isolated times
     (e.g., $t = 1/2$) while remaining an exact `IsMFGEquilibrium` with $\mu_t(0) > 0$.
  2. *Zero-mass states*: Whenever $\mu_t(x) = 0$ on $[0, T]$, row $x$ of $\alpha(t)$ receives weight
     $0$ in both $J_\eta$ and the KFP equation, so an admissible equilibrium control need not equal
     the optimal rate selector $\gamma^*(x, \Delta_x u(t, \cdot))$ at zero-mass states $x$ even
     everywhere in $t \in [0, T]$.
- **Counterexample**: [`equilibrium_pointwise_necessity_counterexample`](Papers/arxiv_2602_13169/FlowMapCounterexamples.lean)
  establishes both failures: (a) on the regular MFG `(shiftedConstantFamily 0).toMFG 0`, perturbing
  the optimal feedback at $t = 1/2$ preserves `IsMFGEquilibrium` despite $(M.\mathrm{measureSol}\;
  \eta_0\;(1/2))_0 > 0$; and (b) on [`zeroRateOptimalMFG`](Papers/arxiv_2602_13169/FlowMapCounterexamples.lean)
  ($\mathcal{A} = [0, 1]$, strictly convex $f(x, a) = \sum_{y \neq x} a_y^2$, $F = g = 0$,
  $\eta_0 = e_0$), setting row $1$ to rate $1/2$ yields an equilibrium differing from the unique
  system feedback `0` at every $t \in [0, 1]$.
- **Formalized statement**: [`FiniteStateMFG.isMFGSystemSolution_of_isMFGEquilibrium`](Papers/arxiv_2602_13169/WellPosedness.lean)
  and [`FiniteStateMFG.isMFGEquilibrium_iff_eq_sol_of_isRegular`](Papers/arxiv_2602_13169/FlowMap.lean) formalize the
  exact characterization: $(\alpha, \mu)$ is an equilibrium iff $\alpha$ is admissible, $\mu =
  M.\mathrm{measureSol}\;\eta$ on $[0, T]$, and $\alpha(t, x, y) = M.\mathrm{equilibriumControl}\;
  (M.\mathrm{valueSol}\;\eta)\;t\;x\;y$ for Lebesgue-a.e. $t \in [0, T]$ whenever $\mu_t(x) > 0$.

---

### 7. Quantifier Order, Uniform Bounds, and Nonempty Parameter Support (Assumptions 2.2 & B.3)

- **Source location**: Section 2.2, Assumption 2.2 (`\label{asmp:param-terminal-cost}`, `main.tex`,
  lines 393–400), Appendix B, Assumption B.3 (`\label{asmp:hamiltonian-hess}`, `main.tex`, lines
  756–761), and Section 4, Corollary 4.5 (`main.tex`, lines 516–523).
- **Source statements**:
  - Assumption 2.2 requires that for all $\kappa \in \mathcal{K}$, $g_\kappa$ satisfies Assumption 2.1,
    and states "for any $\kappa, \kappa' \in \mathcal{K}$, there exists a constant $C > 0$ such that
    $|g_\kappa(x, \mu) - g_{\kappa'}(x, \mu)| \le C|\kappa - \kappa'|$".
  - Assumption B.3 assumes $D^2_{pp} H$ and $D_p H$ exist and are Lipschitz on $[-W, W]$ "for some
    $W > 0$".
- **Discrepancies & Counterexamples**:
  1. *Uniform $\eta$-derivative Lipschitz bound $L_g$ across $\kappa \in \mathcal{K}$*: Checking
     Assumption 2.1 pointwise per $\kappa$ permits $L_g(\kappa)$ to diverge as $\kappa \to 0$.
     On [`nonUniformTerminalLipFamily`](Papers/arxiv_2602_13169/FlowMapCounterexamples.lean) ($g_\kappa(x, \eta) =
     \kappa_0^3 (\eta_0 - 1/2) / (\kappa_0^4 + (\eta_0 - 1/2)^2)$ on $\mathcal{K} = [0, 1]$), every
     `toMFG κ` is `IsRegularMFG` and $g_\kappa$ is uniformly $(3/2)$-Lipschitz in $\kappa$, yet
     [`nonUniformTerminalLipFamily_counterexample`](Papers/arxiv_2602_13169/FlowMapCounterexamples.lean) refutes both
     `flowMap_jointly_lipschitz` and Lemma E.2 (`u_stability_term_condition`).
  2. *Quantifier order for $C_\kappa$ in Assumption 2.2*: Literally placing `∃ C > 0` inside
     `∀ κ, κ' ∈ K` allows $C$ to depend on $(\kappa, \kappa')$ and permits discontinuous jumps.
     On [`discontinuousParamFamily`](Papers/arxiv_2602_13169/FlowMapCounterexamples.lean) ($g_\kappa = \mathbf{1}_{\kappa_0 > 0}$
     on $\mathcal{K} = [-1, 1]$), all uniform `toMFG κ` regularity bounds and literal
     $\forall \kappa_1, \kappa_2, \exists C > 0$ hold, yet
     [`discontinuousParamFamily_counterexample`](Papers/arxiv_2602_13169/FlowMapCounterexamples.lean) refutes both
     `flowMap_jointly_lipschitz` and Lemma E.2 (`u_stability_term_condition`).
  3. *Oscillation-linked window $W$ in Assumption B.3*: If $W$ is not linked to the universal a
     priori value-oscillation bound `oscBoundAt r₀ ≤ W`, $H(x, \cdot)$ can be smooth and strictly
     concave on $[-W, W]$ while losing differentiability along the equilibrium gradient $\Delta_x u$.
     On [`localHessianMfg`](Papers/arxiv_2602_13169/FlowMapCounterexamples.lean) ($\mathcal{A} = [0, 2]$,
     $f(x, a) = \sum_{y \neq x} (a_y - 1)^2$, $g(0, \cdot) = 4, g(1, \cdot) = 0$),
     [`localHessianMfg_counterexample`](Papers/arxiv_2602_13169/FlowMapCounterexamples.lean) verifies local $C^2$ strict
     concavity on `openGradBox 2 (3/2) x` (`W = 1 < W' = 3/2`) alongside `4 ≤ oscBoundAt r₀`,
     failure of `ContDiffOn ℝ 2 (H 0)` on `openGradBox 2 W' 0` for all $W' > 2$, and
     `D^2 H(1, Δ_1 g) = 0`.
  4. *Empty parameter set measure boundary*: `IsParametricRegular` holds vacuously when
     $\mathcal{K} = \emptyset$ (`emptyParamFamily`), while [`emptyParamSet_no_probMeasure`](Papers/arxiv_2602_13169/FlowMapCounterexamples.lean)
     proves no probability measure $\rho$ can be supported on `flowMapDomainSet emptyParamFamily`,
     so the measure assumption of Corollary 4.5 forces $\mathcal{K} \neq \emptyset$.
- **Formalized statement**: `IsRegularMFG` and `IsParametricRegular` in
  [`RegularityAndDiscretization.lean`](Papers/arxiv_2602_13169/RegularityAndDiscretization.lean) enforce uniform
  $(L_g, W, W', C_{2,H}, L_{H,2}, C_\kappa)$ across $\kappa \in \mathcal{K}$ and require
  `∃ r₀ ∈ M.rateSet, M.oscBoundAt r₀ ≤ W` with $W < W'$.

---

### 8. Time-Step Length, Implicit Backward Step, and Picard Damping Index (Appendix D)

- **Source location**: Appendix D, `main.tex`, lines 809–817, 822–825, and
  Algorithm 2 (`\label{alg:picard}`, lines 835–842).
- **Source statements**:
  1. Line 809 defines $\Delta t := 1 / M$ to partition $[0, T]$ via $t_i = i \Delta t$ for
     $i = 0, \dots, M$.
  2. Eq. (D.1) (`\label{eqn:time-disc-mfg}`, line 812) writes the backward scheme
     $u(t_{i+1}, x) - u(t_i, x) = -\Delta t \, \overline{H}(x, \mu(t_{i+1}), \Delta_x u(t_i, \cdot))$.
  3. Algorithm 2 (`alg:picard`, line 838) sets
     $\tilde{\mu}^{(k+1)} \gets \delta^{(k)} \tilde{\mu}^{(k)} + (1 - \delta^{(k)}) \mu^{(k)}$
     before incrementing $k \gets k + 1$.
- **Discrepancies**:
  1. *Horizon scaling of $\Delta t$*: $\Delta t = 1 / M$ reaches $t_M = T$ only when $T = 1$; for
     general horizons $T > 0$, $\Delta t = T / M$ (`discreteStepSize M.horizon N`), consistent with
     Section 3 (`main.tex:410`) and Appendix G (`main.tex:1128`).
  2. *Implicit backward HJB solve*: In Eq. (D.1), $u_i$ appears inside $\Delta_x u_i$ on the
     right-hand side, making each backward step an implicit nonlinear system rather than an explicit
     update; well-definedness for arbitrary $\Delta t \ge 0$ requires solving a fixed-point problem.
  3. *Line-8 iterate index*: Using $\mu^{(k)}$ instead of the updated forward sweep $\mu^{(k+1)}$ in
     line 8 leaves $\tilde{\mu}^{(1)} = \mu^{(0)}$ whenever $\delta^{(0)} = 0$ (as used throughout
     Section 5 per `main.tex:826`). Consequently, step $k = 1$ repeats step $k = 0$ identically
     ($u^{(2)} = u^{(1)}$, $\mu^{(2)} = \mu^{(1)}$), triggering premature termination in the `while`
     criterion (`main.tex:835`) after a single pass even when the Eq. (D.1) residual is nonzero.
- **Counterexamples**: [`literal_alg_picard_stalls_at_zero_damping`](Papers/arxiv_2602_13169/DiscretePicard.lean) and
  [`literal_alg_picard_nonzero_residual_counterexample`](Papers/arxiv_2602_13169/DiscretePicard.lean) construct a regular
  2-state quadratic MFG at $N = 1$ and $\delta \equiv 0$ where `literalAlgPicardState` satisfies
  `(st 2).1 = (st 1).1` and `(st 2).2.1 = (st 1).2.1` while `(st 1)` fails `IsDiscreteMFGSolution`.
- **Formalized statement**: [`DiscretePicard.lean`](Papers/arxiv_2602_13169/DiscretePicard.lean) solves the implicit
  Eq. (D.1) step unconditionally for all $\Delta t \ge 0$ via a shifted Banach contraction
  (`existsUnique_implicitBackwardHJBStep`, `implicitBackwardHJBStep`), defines `dampedPicardIter`
  using $\tilde{\mu}^{(k+1)} = \delta^{(k)} \tilde{\mu}^{(k)} + (1 - \delta^{(k)}) \mu^{(k+1)}$,
  and proves contraction and damped convergence (`contractingWith_picardMuMap`,
  `contractingWith_picardUMap`, `tendsto_dampedPicardIter_of_contractingWith`,
  `tendsto_dampedPicardU_of_contractingWith`) to solutions of `IsDiscreteMFGSolution`.

## Source & Attribution

- **Title**: *Operator Learning for Families of Finite-State Mean-Field Games*
- **Author(s)**: William Hofgard, Asaf Cohen, Mathieu Laurière
- **Copyright**: Copyright © 2026 William Hofgard, Asaf Cohen, Mathieu Laurière (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.13169 (`arXiv:2602.13169v1`, 2026-02-13); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2602.13169v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every paper-level declaration lives inside `namespace Papers.arxiv_2602_13169`
  on canonical shared `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ODE.massSimplex`,
  `TauCeti.schauderFixedPoint_closedConvex_continuousOn`,
  `TauCeti.norm_le_gronwallBound_of_norm_deriv_le`, `NeuralNetwork.relu`, `NeuralNetwork.ANN`,
  `ProbabilityTheory.empiricalSupExcess`, etc.).
- **Source Discrepancies & Repairs**: All mathematical statement discrepancies identified in
  `arXiv:2602.13169v1`—bounded Lipschitz balls in Proposition 4.2, two-sided weight scaling,
  output clamping $\pi_B$, and depth quantifiers in Proposition 4.4 / Corollary 4.5,
  parameter-amplitude dependence in Corollaries 4.3 and 4.5, simplex directional derivative
  orientation in Appendix C, regularity failure of the 4-state cybersecurity example in Section 5,
  `∀ᵐ t` / `0 < μ_t(x)` equilibrium guards in Section 2.1, uniformity/quantifier/window/support
  hypotheses in Assumptions 2.2 & B.3, and $\Delta t = T/M$, implicit Eq. (D.1), and Algorithm 2
  line-8 damping index in Appendix D—are documented in [Formalization Notes](#formalization-notes) alongside compiling
  Lean counterexamples and sharp amended formulations.
- **Empirical / Experimental Boundary**: Numerical experiments (PyTorch training runs, Adam/AdamW
  schedules, GPU wall-clock measurements, Figures 1–13, and Tables 1–2 in Sections 3, 5, and
  Appendices A, G) are outside the scope of deductive formal proof. The underlying mathematical
  objects—time-discretized Picard iteration (`alg:picard`), both benchmark MFG models, parametric
  regularity for the arbitrary-dimension quadratic benchmark (`d = 3, 4, 5, 10, 20`), and sample
  complexity bounds with explicit optimization error $\varepsilon_{\mathrm{opt}}$ and Picard label
  discrepancy $\delta_{\mathrm{pic}}$—are formalized.

## Module Architecture

Root importer: [`Papers/arxiv_2602_13169.lean`](Papers/arxiv_2602_13169/) (`public import`s all 21 leaf modules).

### 1. Mean-Field Game Core, Discretization, Stability & Flow Map
- [`MarkovDynamics.lean`](Papers/arxiv_2602_13169/MarkovDynamics.lean): probability simplex `probSimplexSet` /
  `ProbSimplex d` (on `ODE.massSimplex`), discrete gradient `discreteGrad`, admissible rate vectors
  `AdmissibleRateVec`, transition-rate matrices `TransitionRateMatrix`, measurable Markovian controls
  `IsAdmissibleControl`, and Carathéodory Kolmogorov forward state-law existence and uniqueness
  (`stateLawFrom`, `existsUnique_stateLawFrom`, Eq. 2.1).
- [`Defs.lean`](Papers/arxiv_2602_13169/Defs.lean): pure data carrier `FiniteStateMFG`, expected cost functional
  `costFunctional` (Eq. 2.2), Nash equilibrium `IsMFGEquilibrium` (Definition 2.1), Hamiltonians
  `hamiltonian` / `extHamiltonian` (Eq. 2.4), optimal rate selector `IsOptimalRateSelector`
  (Assumption B.1), and forward–backward system predicates `IsMFGSystemSolutionOn` /
  `IsMFGSystemSolution` (Eq. 2.3).
- [`RegularityAndDiscretization.lean`](Papers/arxiv_2602_13169/RegularityAndDiscretization.lean): universal a priori
  value and gradient bounds (`aprioriBoundAt`, `oscBoundAt`), `IsLasryLionsMonotone` (Eq. 2.5),
  standing regularity `IsRegularMFG` (Assumptions 2.1, B.1–B.3), Gomes–Mohr–Souza envelope identity
  `fderiv_hamiltonian_apply_eq_inner` (Eq. B.4), `ParametricMFGFamily` & `IsParametricRegular`
  (Assumption 2.2), and uniform time discretization grid (`discreteTimeGrid`, `discreteStepSize`).
- [`DiscretePicard.lean`](Papers/arxiv_2602_13169/DiscretePicard.lean): unconditional solvability of the implicit
  Eq. (D.1) backward HJB step (`existsUnique_implicitBackwardHJBStep`, `implicitBackwardHJBStep`),
  backward/forward sweeps (`backwardHJBSweep`, `forwardKFPSweep`), `IsDiscreteMFGSolution`, CFL
  simplex preservation, Banach contraction and damped Picard convergence (`contractingWith_picardMuMap`,
  `contractingWith_picardUMap`, `tendsto_dampedPicardIter_of_contractingWith`, Algorithm 2), and
  literal `alg:picard` line-8 stall counterexamples (`literal_alg_picard_stalls_at_zero_damping`,
  `literal_alg_picard_nonzero_residual_counterexample`).
- [`WellPosedness.lean`](Papers/arxiv_2602_13169/WellPosedness.lean): backward HJB Grönwall stability, global classical
  solution existence (`FiniteStateMFG.exists_mfgSystemSolutionOn`) via Schauder's fixed-point
  theorem and Arzelà–Ascoli compactness, and equilibrium verification/necessity
  (`isMFGEquilibrium_of_solution`, `isMFGSystemSolution_of_isMFGEquilibrium`).
- [`ParametricStability.lean`](Papers/arxiv_2602_13169/ParametricStability.lean): uniform Lipschitz regularity of
  `rateSelector` and `paramTerminalCost`, backward HJB stability (Lemma E.2,
  `u_stability_term_condition`), and forward KFP estimate (Lemma E.3, `mu_intermediate_bound`).
- [`FlowMap.lean`](Papers/arxiv_2602_13169/FlowMap.lean): joint `(η, κ)` stability (Lemma E.4, `final_stability`),
  uniqueness (`existsUnique_mfgSystemSolutionOn`), canonical flows `(valueSolOn, measureSolOn)`,
  master field semigroup consistency (`masterField`, `masterField_consistency`), `a.e.` support
  equivalence (`isMFGEquilibrium_iff_eq_sol_of_isRegular`), flow map `ParametricMFGFamily.flowMap`
  (Definition 2.2), and joint Lipschitz continuity (Theorem 4.1, `flowMap_jointly_lipschitz`).

### 2. ReLU Approximation & Generalization Theory
- [`ReLUNetwork.lean`](Papers/arxiv_2602_13169/ReLUNetwork.lean): norm-constrained feedforward ReLU architecture
  `ReLUNetwork` (grounded in `NeuralNetwork.relu` with canonical `toANNChain` /
  `toANNChain_realize` bridge to `NeuralNetwork.ANN`), `weightNormProd`, `InNNClass`, affine
  precomposition, parallel network stacking, output clamping `clampEuclidean`, empirical/population
  squared risk, `IsApproxERM`, and excess-risk decomposition.
- [`ReLUApprox.lean`](Papers/arxiv_2602_13169/ReLUApprox.lean): Kuhn simplex triangulation and hat partition of unity on
  `[0, 1]^d`, scalar and vector-valued Jiao–Wang–Yang ReLU approximation bounds (`jiao_approx_bound`,
  `jiao_approx_bound_vector`, Proposition 4.2), and unbounded $\mathcal{C}^{0,1}$ counterexample
  (`unbounded_lipschitz_approx_unbounded`).
- [`ReLURademacher.lean`](Papers/arxiv_2602_13169/ReLURademacher.lean): layer-wise weight normalization, countable
  pointwise-dense approximation and measurable approximate-ERM selection, empirical Rademacher
  complexity bound (`absEmpiricalRademacherComplexity_nnEvalSet_le`), and clamped squared-loss
  symmetrization (`integral_empiricalSupExcess_neg_clampedSqLossSet_le`).
- [`ReLUGeneralization.lean`](Papers/arxiv_2602_13169/ReLUGeneralization.lean): scalar and vector-valued $O(n^{-1/(d+3)}
  \log n)$ generalization guarantees under balanced scaling `K = Θ(n^((d+1)/(2d+6)))` in fixed,
  bounded-depth, and canonical logarithmic-depth forms (`jiao_generalization_unregularized`,
  `jiao_generalization_vector`, `*_boundedDepth`, `jiao_generalization_unregularized_canonicalDepth`,
  Proposition 4.4) and bounded unclipped specialization (`jiao_generalization_unregularized_of_bdd`).
- [`ReLUGeneralizationCounterexamples.lean`](Papers/arxiv_2602_13169/ReLUGeneralizationCounterexamples.lean): compiling
  counterexamples showing necessity of lower weight scaling (`underscaled_K_excess_risk_lower_bound`,
  `underscaled_K_generalization_counterexample`) and output clamping
  (`unclamped_erm_excess_risk_counterexample`).

### 3. Linearized Theory, Flow-Map Guarantees & Master Equation
- [`RateCalculus.lean`](Papers/arxiv_2602_13169/RateCalculus.lean): $C^1$ time regularity of `(valueSolOn, measureSolOn)`,
  zero-sum tangent subspace `zeroSumSubspace`, smooth rate representation
  `FiniteStateMFG.rateApprox`, symmetry/negativity of `fderiv ℝ (M.rateApprox x)`, and linearized
  Lasry–Lions monotonicity.
- [`LinearizedFields.lean`](Papers/arxiv_2602_13169/LinearizedFields.lean): linearized HJB/KFP vector fields (`linHJBField`,
  `linKFPField`, `linTerminalVal`), `IsLinearizedMFGSolutionOn`, and uniform continuity and norm
  bounds.
- [`LinearizedMFG.lean`](Papers/arxiv_2602_13169/LinearizedMFG.lean): forced linearized stability
  (`forced_linearized_stability`), well-posedness (`existsUnique_linearizedMFGSolutionOn`) via
  finite-dimensional shooting, `(linValueSolOn, linMeasureSolOn)`, linearity, zero-sum conservation,
  and uniform bounds/time-Lipschitz regularity.
- [`LinearizedSensitivity.lean`](Papers/arxiv_2602_13169/LinearizedSensitivity.lean): uniform quadratic Fréchet remainder
  (`valueSolOn_measureSolOn_quadratic_remainder`), `η`-Lipschitz sensitivity (`linSolOn_lipschitz_eta`),
  semigroup property (`linSolOn_semigroup`), and initial-time sensitivity
  (`linSolOn_lipschitz_initTime`).
- [`FlowMapApprox.lean`](Papers/arxiv_2602_13169/FlowMapApprox.lean): raw input encoding `flowMapInput`, `flowMapRaw`,
  diagonal affine cube transport, ReLU approximation of the flow map (`appx_flow_map`,
  `appx_flow_map_exact`, Corollary 4.3), and fixed-grid augmented flow map (`augmentedFlowMap`,
  `augmentedFlowMap_jointly_lipschitz`, `appx_augmentedFlowMap`, Appendix G).
- [`FlowMapGuarantees.lean`](Papers/arxiv_2602_13169/FlowMapGuarantees.lean): sample complexity bounds for `flowMapRaw`
  (`sample_complexity`, `sample_complexity_boundedDepth`, `sample_complexity_canonicalDepth`,
  `sample_complexity_of_bdd`, Corollary 4.5) and noisy Picard-label extension
  (`sample_complexity_picard`, Algorithm 1 + Corollary 4.5).
- [`FlowMapCounterexamples.lean`](Papers/arxiv_2602_13169/FlowMapCounterexamples.lean): compiling counterexamples for
  parameter-amplitude constant dependence (`shiftedConstantFamily`,
  `cor_appx_flow_map_constants_depend_on_paramSet_sup`), `∀ᵐ t` and `0 < μ_t(x)` equilibrium
  necessity guards (`zeroRateOptimalMFG`, `equilibrium_pointwise_necessity_counterexample`),
  uniform `L_g` and `C_κ` quantifier order in Assumption 2.2 (`nonUniformTerminalLipFamily`,
  `nonUniformTerminalLipFamily_counterexample`, `discontinuousParamFamily`,
  `discontinuousParamFamily_counterexample`), oscillation-linked `W` in Assumption B.3
  (`localHessianMfg`, `localHessianMfg_counterexample`), and the `paramSet = ∅` measure boundary
  (`emptyParamFamily`, `emptyParamSet_no_probMeasure`).
- [`MasterEquation.lean`](Papers/arxiv_2602_13169/MasterEquation.lean): $C^{1,1}$ regularity of `M.valueSol` (Lemma E.1,
  `valueSol_c11_regularity`) and `M.masterField` (Proposition C.1, `masterField_c11_regularity`),
  Master Equation PDE satisfaction (`masterField_satisfies_masterEquation`), classical solution
  uniqueness via Schauder KFP fixed point (`eq_masterField_of_isMasterEquationSolution`), and
  boundary/sign counterexamples (`paperDirDeriv_boundary_exits_probSimplexSet`,
  `masterEquation_paper_sign_counterexample`).

### 4. Section 5 Benchmark Models
- [`BenchmarkMFGs.lean`](Papers/arxiv_2602_13169/BenchmarkMFGs.lean):
  - **Example 1 (Cybersecurity Model)**: `csMFG`, `csFamily`, `csBinaryHamiltonian`, and proofs
    that action-independent running cost and binary switching fail Assumption 2.1/2.2 and strict
    concavity (`csMFG_not_isRegularMFG`, `csFamily_not_isParametricRegular`,
    `csMFG_hamiltonian_not_differentiableAt_zero`, `csBinaryHamiltonian_nonregular`,
    `csBinaryHamiltonian_second_fderiv_zero_off_hyperplane`).
  - **Example 2 (High-Dimensional Quadratic Model)**: arbitrary-dimension `quadraticFamily d`,
    proof of dimension-free parametric regularity (`quadraticFamily_isParametricRegular`) for
    `d = 3, 4, 5, 10, 20`, and `quadraticFamily_joint_nonvacuity` witnessing simultaneous domain,
    measure, Lipschitz, ReLU approximation, and sample-complexity guarantees.

## Source-to-Lean Theorem Index

| Paper Item (`arXiv:2602.13169v1`) | Lean Declaration(s) | Module | Status |
|:--- |:--- |:--- |:--- |
| Eq. (2.1), Markov Dynamics | `stateLawFrom`, `existsUnique_stateLawFrom` | `MarkovDynamics.lean` | Formalized |
| Eq. (2.2), Def. 2.1, Cost & Equilibrium | `FiniteStateMFG.costFunctional`, `IsMFGEquilibrium` | `Defs.lean` | Formalized |
| Sec. 2.1, Equilibrium Equivalence | `isMFGEquilibrium_of_solution`, `isMFGSystemSolution_of_isMFGEquilibrium`, `isMFGEquilibrium_iff_eq_sol_of_isRegular` | `WellPosedness.lean`, `FlowMap.lean` | Repaired (`∀ᵐ t`, `0 < μ_t(x)`; see `## Formalization Notes`) |
| Eqs. (2.3)–(2.4), MFG System | `IsMFGSystemSolution`, `hamiltonian`, `extHamiltonian` | `Defs.lean` | Formalized |
| Eq. (2.5), Asmp. 2.1, B.1–B.3 | `IsLasryLionsMonotone`, `IsRegularMFG` | `RegularityAndDiscretization.lean` | Repaired (`oscBoundAt r₀ ≤ W`; see `## Formalization Notes`) |
| Eq. (B.4), Envelope Identity | `FiniteStateMFG.fderiv_hamiltonian_apply_eq_inner` | `RegularityAndDiscretization.lean` | Formalized |
| Def. 2.2, Flow Map | `ParametricMFGFamily.flowMap` | `FlowMap.lean` | Formalized |
| Asmp. 2.2, Parametric Regularity | `ParametricMFGFamily`, `IsParametricRegular` | `RegularityAndDiscretization.lean` | Repaired (uniform `L_g`, `∃ C_κ`; see `## Formalization Notes`) |
| Thm. 4.1, Flow Lipschitzness | `ParametricMFGFamily.flowMap_jointly_lipschitz` | `FlowMap.lean` | Formalized |
| Prop. 4.2, ReLU Approx. | `jiao_approx_bound`, `jiao_approx_bound_vector` | `ReLUApprox.lean` | Repaired (`InUnitLipschitzBall`; see `## Formalization Notes`) |
| Cor. 4.3, Flow Map Approx. | `ParametricMFGFamily.appx_flow_map`, `appx_flow_map_exact` | `FlowMapApprox.lean` | Repaired (amplitude constants; see `## Formalization Notes`) |
| Prop. 4.4, ReLU Generalization | `jiao_generalization_unregularized`, `*_boundedDepth`, `*_canonicalDepth`, `jiao_generalization_vector` | `ReLUGeneralization.lean` | Repaired (`K = Θ(...)`, `π_B`, depth; see `## Formalization Notes`) |
| Cor. 4.5, Alg. 1 Sample Complexity | `ParametricMFGFamily.sample_complexity`, `*_boundedDepth`, `*_canonicalDepth`, `sample_complexity_picard` | `FlowMapGuarantees.lean` | Repaired (`K = Θ(...)`, `π_B`, amplitude, depth; see `## Formalization Notes`) |
| Sec. 5, Ex. 1 Cybersecurity | `csMFG`, `csFamily`, `csBinaryHamiltonian` | `BenchmarkMFGs.lean` | Formalization note proved (`## Formalization Notes`) |
| Sec. 5, Ex. 2 Quadratic MFG | `quadraticFamily`, `quadraticFamily_isParametricRegular`, `quadraticFamily_joint_nonvacuity` | `BenchmarkMFGs.lean` | Formalized (`d ≥ 1`, incl. `3,4,5,10,20`) |
| Eqs. (C.1)–(C.4), Prop. C.1 | `masterField_c11_regularity`, `masterField_satisfies_masterEquation`, `eq_masterField_of_isMasterEquationSolution` | `FlowMap.lean`, `MasterEquation.lean` | Repaired (`e_z - e_y`; see `## Formalization Notes`) |
| Eq. (D.1), Alg. 2 Picard | `implicitBackwardHJBStep`, `IsDiscreteMFGSolution`, `contractingWith_picardMuMap`, `tendsto_dampedPicardIter_of_contractingWith` | `DiscretePicard.lean` | Repaired (`Δt = T/M`, `μ^{(k+1)}`, implicit `u_i`; see `## Formalization Notes`) |
| Lem. E.1, Value Flow $C^{1,1}$ | `FiniteStateMFG.valueSol_c11_regularity` | `MasterEquation.lean` | Formalized |
| Lem. E.2–E.4, Stability | `u_stability_term_condition`, `mu_intermediate_bound`, `final_stability` | `ParametricStability.lean`, `FlowMap.lean` | Formalized |
| App. G, Augmented Flow Map | `ParametricMFGFamily.augmentedFlowMap`, `appx_augmentedFlowMap` | `FlowMapApprox.lean` | Formalized |
