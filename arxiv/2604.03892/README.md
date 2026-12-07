# Lotka-Sharpe Neural Operators for Control of Population PDEs (`arXiv:2604.03892v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries,
and proofs of **Miroslav Krstic, Iasson Karafyllis, Luke Bhan, and Carina Veil**, *"Lotka-Sharpe
Neural Operators for Control of Population PDEs"* (`arXiv:2604.03892v1`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five localized mathematical discrepancies encountered while formalizing
Miroslav Krstic, Iasson Karafyllis, Luke Bhan, and Carina Veil, *"Lotka-Sharpe Neural Operators for
Control of Population PDEs"* (`arXiv:2604.03892v1`, `main.tex`) in
Lean 4 inside `namespace Papers.arxiv_2604_03892`. Each item below cites the exact compiled
location in `arXiv:2604.03892v1`, links to a compiling counterexample on the intended mathematical
carriers under all standing assumptions, and points to the amended statement proved in Lean.

---

### 1. Open-Loop Reduced `\eta`-ODE Parameters (Section 4.1, Eq. (19), `main.tex:603–609`)

- **Compiled statement**: Eq. (19) (`main.tex:603–609`) writes the reduced ODE on
  the invariant age-distribution manifold `\{\kappa_i x_i(a) = n_i(a)\langle \pi_{0,i}, x_i\rangle\}`
  as
  $$\dot\eta_1 = \zeta_2 - \frac{1}{x_1^*(0)\gamma_2} e^{\eta_2} - u, \qquad
    \dot\eta_2 = \zeta_1 - \frac{1}{x_1^*(0)\gamma_2} e^{-\eta_1} - u.$$
- **Note**: Substituting the equilibrium `\eta = 0` and nominal equilibrium control
  `u = u_{\mathrm{nom}}(0) = u^* = \zeta_2 - (x_1^*(0)\gamma_2)^{-1}` yields
  `(\dot\eta_1, \dot\eta_2) = (0, \zeta_1 - \zeta_2)`, which is nonzero whenever
  `\zeta_1 \ne \zeta_2`, and substituting `u_{\mathrm{nom}}(\eta)` does not reproduce the closed-loop
  drift displayed immediately afterward in `main.tex:614–618`. Differentiating
  `\eta_i = \ln(\langle \pi_{0,i}, x_i \rangle / (x_i^*(0)\kappa_i))` along the PDE
  (Eq. (3)) gives instead
  $$\dot\eta_1 = \zeta_1 - b e^{\eta_2} - u, \qquad
    \dot\eta_2 = \zeta_2 - a e^{-\eta_1} - u,$$
  with `a = (x_1^*(0)\gamma_2)^{-1}` and `b = \gamma_1 x_2^*(0) = \zeta_1 - \zeta_2 + a`, which
  vanishes at `\eta = 0, u = u^*`, agrees with `dotEtaNom` when `e_1 = e_2 = 0`, and matches
  `main.tex:614–618` and `644–647` identically.
- **Counterexample and formalization**:
  - Counterexample on `concretePredatorPreyController` (`\zeta_2 < \zeta_1`):
    `erratum_eq_eta_sys_equilibrium` (`ControlErrata.lean`).
  - Derivation from the PDE and repaired dynamics:
    `PredatorPreyController.pde_invariant_manifold_reduces_to_openLoopRHS`
    (`NeuralOperatorStabilization.lean`), `PredatorPreyController.openLoopRHS`, and
    `PredatorPreyController.closedLoopRHS` (`ControlPerturbation.lean`).

---

### 2. Off-Diagonal Sign in Lyapunov Derivative Matrix `Q` (Section 4.1, `main.tex:673–686`)

- **Compiled statement**: Lines `673–686` express the nominal Lyapunov derivative as
  `\dot V_1(\eta) = -[\phi_1\;\phi_2]\, Q\, [\phi_1\;\phi_2]^T` with off-diagonal entry
  `Q_{12} = Q_{21} = (\varepsilon - 2\beta(1+\varepsilon))/2`.
- **Note**: Expanding `\dot V_1^{\mathrm{nom}}(\eta) = \phi_1 \dot\eta_1^{\mathrm{nom}} +
  (1+\varepsilon)\phi_2 \dot\eta_2^{\mathrm{nom}}` yields
  `-\beta \phi_1^2 + (\varepsilon - 2\beta(1+\varepsilon))\phi_1 \phi_2 - \beta(1+\varepsilon)^2 \phi_2^2`.
  Because of the leading minus sign in `-\phi^T Q \phi`, the off-diagonal entry of `Q` must be
  `(2\beta(1+\varepsilon) - \varepsilon)/2 = -(\varepsilon - 2\beta(1+\varepsilon))/2`. Note that
  `\mathrm{tr}(Q)` and `\det(Q) = \varepsilon(4\beta(1+\varepsilon)-\varepsilon)/4` are invariant
  under negating the off-diagonal entries, preserving positive definiteness and `\lambda_{\min}(Q)`,
  so the stability condition `\beta > \varepsilon/(4(1+\varepsilon))` is unaffected while making the
  Lyapunov derivative identity hold identically.
- **Counterexample and formalization**:
  - Counterexample on `concretePredatorPreyController` inside `\Omega_{c_0^*/2} \subseteq \mathcal{D}_*`:
    `erratum_QMatrix_offDiag_sign` (`ControlErrata.lean`).
  - Repaired matrix and quadratic-form identity: `PredatorPreyController.QMatrix`,
    `PredatorPreyController.QMatrix_posDef`, `PredatorPreyController.phiVec_quadForm_eq`, and
    `PredatorPreyController.lyapunov_deriv_eq` (`ControlPerturbation.lean`).

---

### 3. Quantifier Order vs. Small-Sublevel Invariance in Theorem 2 and Corollary 2 (Section 6: Theorem 2, `main.tex:1915–1926`; Corollary 2, `main.tex:1952–1960`)

- **Compiled statement**: Theorem 2 states that for every `\delta > 0` and every
  `c \in (0, c_\delta^*)`, if `|e_1| + |e_2| \le \delta` and `\eta(0) \in \Omega_c`, then
  `\eta(t) \in \Omega_c` for all `t \ge 0`; Corollary 2 repeats this conclusion for
  every `c \in (0, c_\delta^*)` at fixed `\delta > 0`.
- **Note**: As reflected in the proof's own trapping condition (`main.tex:2338–2346`),
  positive invariance of `\Omega_c` requires the error-induced Lyapunov drift ball to lie strictly
  inside `\Omega_c` (for instance `(c_\varepsilon / \lambda_*) C_R \delta < \sqrt{c / M_c}`). When
  `\delta > 0` and a nonzero estimation error `(e_1, e_2)` are fixed first, taking `c \downarrow 0`
  sends `\sqrt{c / M_c} \to 0` while the linear error perturbation `\Delta_u(0, e_1, e_2)` remains
  bounded away from zero, causing trajectories starting in sufficiently small sublevels `\Omega_c`
  (`0 < c < c_\delta^*`) to exit `\Omega_c`.
- **Counterexample and formalization**:
  - Counterexample constructing a genuine `PredatorPreyController 2`, `\delta > 0` with
    `c_\delta^* > 0`, `c \in (0, c_\delta^*)`, and a single-hidden-layer
    `LotkaSharpeNeuralOperator 2 1` (`Real.sigmoid`) within `< \delta / 2` on both species whose
    closed-loop trajectory exits `\Omega_c`: `erratum_thm_spas_quantifier_order`
    (`ControlErrata.lean`).
  - Repaired semi-global statements (`\forall c \in (0, c_0^*), \exists \delta^* > 0, \forall \delta
    \in [0, \delta^*]`) and fixed-`\delta` threshold statements (`c \in (0, c_\delta^*)` with
    `(c_\varepsilon / \lambda_*) C_{R(c),\delta} \delta < \sqrt{c / M_c}` where
    `C_{R(c),\delta} = c.\mathrm{deltaUGain}\;\delta\;(c.\mathrm{rMax}\;c)`):
    `PredatorPreyController.spas_under_parameter_errors`,
    `PredatorPreyController.spas_under_fixed_delta_threshold`,
    `PredatorPreyController.spas_under_neural_operator`, and
    `PredatorPreyController.spas_under_neural_operator_fixed_delta` (`Stabilization.lean`), together
    with `PredatorPreyController.exists_lotkaSharpeNeuralOperator_spas` and
    `PredatorPreyController.spas_of_lotkaSharpeNeuralOperator_fixed_delta`
    (`NeuralOperatorStabilization.lean`).

---

### 4. Majorization of `M_c / m_c` (Section 7.2, `main.tex:2395–2411`)

- **Compiled statement**: At the end of the proof of Theorem 2 (`main.tex:2395–2411`), the ratio of
  the quadratic sandwich constants `M_c` and `m_c` is bounded by
  $$\frac{M_c}{m_c} \le e^{3(B_1(c)+B_2(c))}\left(q + \frac{1}{q}\right), \qquad
    q := (1+\varepsilon) q_0 e^{-3(B_1(c)-B_2(c))}, \quad q_0 := \frac{a}{b}.$$
- **Note**: Expanding `M_c / m_c` from lines `2386–2389` gives
  $$\frac{M_c}{m_c} = e^{3(B_1(c)+B_2(c))}
    \max\left\{e^{3(B_1(c)-B_2(c))},\; e^{-3(B_1(c)-B_2(c))},\;
      (1+\varepsilon)q_0,\; \frac{1}{(1+\varepsilon)q_0}\right\}.$$
  The sum `q + q^{-1}` bounds only the cross- combinations `(1+\varepsilon)q_0 e^{-3(B_1-B_2)}` and
  its reciprocal; when `\zeta_1 > \zeta_2` (so `a < b` and `B_1(c) > B_2(c)`) and `\varepsilon` is
  sufficiently large, `q + q^{-1} < (1+\varepsilon)q_0`, violating the displayed inequality on
  admissible sublevels `c \in (0, \min\{c_0^*, c_\delta^*\})`.
- **Counterexample and formalization**:
  - Counterexample on `concretePredatorPreyModel` (`\zeta_2 < \zeta_1`) with
    `c \in (0, \min\{c_0^*, c_\delta^*\})`: `erratum_MC_div_mC_majorization` (`ControlErrata.lean`).
  - Exact identity and valid four-term majorization: `PredatorPreyController.MC_div_mC_eq` and
    `PredatorPreyController.MC_div_mC_le` (`Stabilization.lean`).

---

### 5. Age-Horizon Powers in Lipschitz Constants for `\mathcal{G}_\gamma` and `\mathcal{G}_\kappa` (Appendix A.2, Lemma 1(i)–(ii), `main.tex:2642–2692`)

- **Compiled statement**: Lemma 1 (`main.tex:2642–2661`) states Lipschitz
  bounds on `[\zeta_{\min}, \zeta_{\max}]` with constants `L_\gamma = A \|g\|_\infty
  e^{\zeta_{\max} A}` and `L_\kappa = A^2 \|k\|_\infty e^{\zeta_{\max} A}`.
- **Note**: Using `|e^{-\zeta_1 a} - e^{-\zeta_2 a}| \le a e^{\max(-\zeta_{\min}, 0) A}
  |\zeta_1 - \zeta_2|` (`e^0 = 1` when `\zeta_{\min} \ge 0`), the integrands carry factors `a` (for
  `\mathcal{G}_\gamma`) and `a^2` (for `\mathcal{G}_\kappa`), whose integrals over `[0, A]` equal
  `\int_0^A a\,da = A^2 / 2` and `\int_0^A a^2\,da = A^3 / 3` rather than `A` and `A^2`
  (`main.tex:2674, 2691`), giving sharp constants `(A^2 / 2)\|g\|_\infty` and
  `(A^3 / 3)\|k\|_\infty` on `[0, \infty)`. When `A > 2` (for `\mathcal{G}_\gamma`) or `A > 3` (for
  `\mathcal{G}_\kappa`) and `\zeta_{\max} A` is small, `A^2 / 2 > A e^{\zeta_{\max} A}` and
  `A^3 / 3 > A^2 e^{\zeta_{\max} A}`, so the printed prefactors underbound the actual differences.
- **Counterexample and formalization**:
  - Counterexamples at `A = 4`: `erratum_gammaOp_lipschitzConst` and
    `erratum_kappaOp_lipschitzConst` (`OperatorLipschitz.lean`).
  - Sharp general bounds, nonnegative-interval bounds, and `A \le 2` / `A \le 3` specializations:
    `gammaOp_lipschitzOn`, `kappaOp_lipschitzOn`, `gammaOp_lipschitzOn_sharp`,
    `kappaOp_lipschitzOn_sharp`, `explicitOps_lipschitzOn`,
    `gammaOp_lipschitzOn_paper_of_age_le_two`, and `kappaOp_lipschitzOn_paper_of_age_le_three`
    (`OperatorLipschitz.lean`).

## Source & Attribution

- **Title**: *Lotka-Sharpe Neural Operators for Control of Population PDEs*
- **Author(s)**: Miroslav Krstic, Iasson Karafyllis, Luke Bhan, Carina Veil
- **Copyright**: Copyright © 2026 Miroslav Krstic, Iasson Karafyllis, Luke Bhan, Carina Veil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.03892 (`arXiv:2604.03892v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  - **Sections 2–3 (`LotkaSharpeOperator.lean`)**: Age-profile Banach space `C^0([0, A]; ℝ)`
    (`BoundedContinuousFunction (Set.Icc 0 A) ℝ`), survival probability `\Pi_\mu`, Laplace-transform
    equivalence with the Lotka-Sharpe characteristic integral, existence and uniqueness of the
    intrinsic growth rate `\zeta = \mathcal{G}_{\mathrm{LS}}(k, \mu) > 0`, explicit operators
    `\mathcal{G}_\kappa`, `\mathcal{G}_\gamma`, `\mathcal{G}_\pi`, adjoint normalization
    `\langle \pi_0, n \rangle = \kappa`, and Proposition 1 (`predatorPreyEquilibrium_characterization`)
    characterizing positive equilibria `(x_1^*, x_2^*, u^*)` of the age-structured predator-prey
    chemostat PDE.
  - **Section 5 & Appendix A.2 (`OperatorLipschitz.lean`, `NeuralApproximation.lean`)**: Sharp
    logarithmic bounds and monotonicity of `\mathcal{G}_{\mathrm{LS}}`, Lipschitz envelope sets
    `H_G` and `S`, Arzelà-Ascoli compactness of `H_G` and `S`, Theorem 1 (`lotkaSharpeOp_lipschitzOn`)
    proving supremum-norm Lipschitz continuity of `\mathcal{G}_{\mathrm{LS}}` with constants `L_1`
    and `L`, Lemma 1 (`explicitOps_lipschitzOn`) proving Lipschitz continuity of
    `(\mathcal{G}_\gamma, \mathcal{G}_\kappa, \mathcal{G}_\pi)`, and the Section 5 Corollary
    (`lotkaSharpeOp_neural_approx`, `lotkaSharpeOp_sigmoid_neural_approx`) constructing uniform
    single-hidden-layer `LotkaSharpeNeuralOperator` approximations over `S`.
  - **Sections 4, 6, 7.2 & Appendix A.1, A.3 (`ControlPerturbation.lean`, `Stabilization.lean`,
    `NeuralOperatorStabilization.lean`)**: Exact and neuro-approximated nonlinear feedback laws in
    PDE and reduced `\eta`-coordinates (`uApproxPDE_eq_uApprox`), invariant-manifold PDE-to-ODE
    reduction (`pde_invariant_manifold_reduces_to_openLoopRHS`), Lyapunov function `V_1`,
    positive-definite symmetric matrix `Q`, Lemma 2 (`deltaU_bound`), radial sublevel bounds
    `m_c r(\eta)^2 \le V_1(\eta) \le M_c r(\eta)^2`, positivity of `c_0^*` and `c_\delta^*`,
    Theorem 2 (`spas_under_parameter_errors`, `spas_under_fixed_delta_threshold`), Corollary 2
    (`spas_under_neural_operator`, `exists_lotkaSharpeNeuralOperator_spas`,
    `exists_sigmoid_lotkaSharpeNeuralOperator_spas`, `spas_of_lotkaSharpeNeuralOperator_fixed_delta`),
    Section 9.1 adaptive mortality filter regression and normalized gradient estimation-error
    monotonicity (`adaptive_mortality_filter_regression`, `adaptive_mortality_update_error_noninc`),
    and a concrete strictly age-varying predator-prey system (`concretePredatorPrey_endToEnd_spas`).
- **Statement repairs**: Five localized statement/formula discrepancies in `arXiv:2604.03892v1`
  are documented in `## Formalization Notes` alongside compiling counterexamples on genuine
  predator-prey carriers (`OperatorLipschitz.lean` and `ControlErrata.lean`).
- **Numerical simulation boundary**: Empirical Fourier Neural Operator training curves and finite-difference PDE simulation plots in Sections 8 and 9.2 are numerical illustrations outside the theorem scope; the underlying Section 8 age-varying profile approximability (`exists_ageVarying_sigmoid_neural_approx`) and Section 9.1 adaptive filter equations (`adaptive_mortality_filter_regression`, `adaptive_mortality_update_error_noninc`) are formalized.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2604_03892.lean` | Top-level umbrella re-exporting all seven modules |
| `Papers/arxiv_2604_03892/LotkaSharpeOperator.lean` | Lotka-Sharpe operator `\mathcal{G}_{\mathrm{LS}}`, explicit operators `\mathcal{G}_\kappa, \mathcal{G}_\gamma, \mathcal{G}_\pi`, and Proposition 1 (`predatorPreyEquilibrium_characterization`) |
| `Papers/arxiv_2604_03892/OperatorLipschitz.lean` | Envelope sets `H_G, S`, Theorem 1 (`lotkaSharpeOp_lipschitzOn`), Lemma 1 (`explicitOps_lipschitzOn`), and Lemma 1(i)–(ii) prefactor counterexamples |
| `Papers/arxiv_2604_03892/NeuralApproximation.lean` | Compactness of `H_G, S`, `LotkaSharpeNeuralOperator`, Section 5 Corollary (`lotkaSharpeOp_neural_approx`, `lotkaSharpeOp_sigmoid_neural_approx`), and age-varying profile witnesses |
| `Papers/arxiv_2604_03892/ControlPerturbation.lean` | Nominal/approximate PDE and ODE controllers, Lyapunov function `V_1`, matrix `Q`, directional derivative bounds, and Lemma 2 (`deltaU_bound`) |
| `Papers/arxiv_2604_03892/Stabilization.lean` | Sublevel quadratic bounds `m_c, M_c`, `c_0^*, c_\delta^*`, `\mathcal{KL}`/`\mathcal{K}` comparison functions, Theorem 2 (`spas_under_parameter_errors`, `spas_under_fixed_delta_threshold`), and Corollary 2 |
| `Papers/arxiv_2604_03892/NeuralOperatorStabilization.lean` | End-to-end `LotkaSharpeNeuralOperator` closed-loop SPAS, PDE-to-`\eta`-ODE reduction, Section 9.1 adaptive filter identities, and concrete predator-prey instantiation |
| `Papers/arxiv_2604_03892/ControlErrata.lean` | Compiling counterexamples for the four reduced-ODE, Lyapunov-matrix, quantifier-order, and `M_c / m_c` statement discrepancies |
