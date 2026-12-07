# Formalization of `arXiv:2604.00340v3` — *Extended State Observer for Localized Fault Awareness in RF Accelerating Structures*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record one sign-convention discrepancy encountered in the compiled LaTeX source of
Luke S. Baker, Sungil Kwon, Kwame Jyamfi, Quinten Cole, Isaac Roybal, AJ Garcia, Phil Torrez,
and Lawrence Castellano, *"Extended State Observer for Localized Fault Awareness in RF Accelerating
Structures"* (`arXiv:2604.00340v3`, `IEEE.tex`).

### 1. Sign Convention in the First-Order Gradient-Descent Detuning Update (Eq. (16))

- **Source location**: `IEEE.tex` (`arXiv:2604.00340v3`),
  Section III-C (*Detuning Observer*), lines 494–501, Eq. (16) (together
  with Eq. (4) on line 378, Eq. (15) on lines 487–493, and Tables I–II
  on lines 592–614).
- **Source statement**: With $J = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$, loaded
  half-bandwidth $\omega_{1/2} = \omega_0 / (2 Q_L) > 0$, port coupling $\kappa > 0$, steady-state
  reflected-wave estimate
  $$\hat u_k^{\mathrm{refl}}(\hat\Delta\omega) = u_{k-1}^{\mathrm{fwd}} - \kappa \left(I - \frac{\hat\Delta\omega}{\omega_{1/2}} J\right)^{-1} u_{k-1}^{\mathrm{fwd}},$$
  and reflected innovation $r_k^{\mathrm{refl}} = u_k^{\mathrm{refl}} - \hat u_k^{\mathrm{refl}}$,
  Section III-C states that first-order gradient descent on the squared Euclidean norm
  $\lVert r_k^{\mathrm{refl}} \rVert_2^2$ with step size $\alpha_\omega \ge 0$ yields the update
  $$\hat\Delta\omega_k = \hat\Delta\omega_{k-1} + \alpha_\omega (r_k^{\mathrm{refl}})' J u_{k-1}^{\mathrm{fwd}}.$$
- **Mathematical analysis**: Differentiating $(I - (\delta / \omega_{1/2}) J)^{-1} = (1 + (\delta / \omega_{1/2})^2)^{-1} (I + (\delta / \omega_{1/2}) J)$ at $\delta = 0$ gives
  $$\left.\frac{\partial \hat u^{\mathrm{refl}}}{\partial \delta}\right|_{\delta = 0} = -\frac{\kappa}{\omega_{1/2}} J u_{k-1}^{\mathrm{fwd}}, \qquad \left.\frac{\partial}{\partial \delta}\right|_{\delta = 0} \lVert u_k^{\mathrm{refl}} - \hat u^{\mathrm{refl}}(\delta) \rVert_2^2 = +\frac{2\kappa}{\omega_{1/2}} (r_k^{\mathrm{refl}})' J u_{k-1}^{\mathrm{fwd}},$$
  because the minus sign in $-\kappa$ and the minus sign in $r_k^{\mathrm{refl}} = u_k^{\mathrm{refl}} - \hat u_k^{\mathrm{refl}}$ cancel (`Papers.arxiv_2604_00340.hasDerivAt_reflectedObjSq_zero`, `Papers.arxiv_2604_00340.deriv_reflectedObjSq_zero`). Moreover, for noiseless steady-state reflections $u_k^{\mathrm{refl}} = \hat u^{\mathrm{refl}}(\Delta\omega)$, skew-orthogonality of $J$ yields the exact identity (`Papers.arxiv_2604_00340.dotProduct_reflectedInnovation_iqRotJ_mulVec`)
  $$(r_k^{\mathrm{refl}})' J u_{k-1}^{\mathrm{fwd}} = -\kappa \frac{(s - \hat s)(1 - s \hat s)}{(1 + s^2)(1 + \hat s^2)} \lVert u_{k-1}^{\mathrm{fwd}} \rVert_2^2, \qquad s = \frac{\Delta\omega}{\omega_{1/2}}, \; \hat s = \frac{\hat\Delta\omega_{k-1}}{\omega_{1/2}}.$$
  Consequently, for positive physical parameters $\omega_{1/2} > 0$, $\kappa > 0$, and $\alpha_\omega > 0$ (including the LANSCE 805 MHz values in Tables I–II: $\omega_0 = 2\pi \times 805 \times 10^6$, $Q_L = 1.61 \times 10^4$, $\kappa = 200$, $\alpha_\omega = 1.0$), adding $+\alpha_\omega (r_k^{\mathrm{refl}})' J u_{k-1}^{\mathrm{fwd}}$ steps in the positive gradient (ascent) direction and strictly increases $|\hat\Delta\omega_k - \Delta\omega|$ across the open half-bandwidth $|\Delta\omega|, |\hat\Delta\omega_{k-1}| < \omega_{1/2}$.
- **Lean counterexample & sharp amended theorems** (`Papers/arxiv_2604_00340/DetuningObserver.lean`):
  - Counterexamples to the `+` sign: `Papers.arxiv_2604_00340.detuningUpdatePrinted_lansce_counterexample`
    (verifying on the exact Table I–II LANSCE parameters with $u^{\mathrm{fwd}} = [1, 0]^\top$,
    $\Delta\omega = 1000$, and $\hat\Delta\omega_0 = 0$ that one step of
    `Papers.arxiv_2604_00340.detuningUpdatePrinted` moves to $\hat\Delta\omega_1 < 0$, strictly increases
    $|\hat\Delta\omega - \Delta\omega|$, moves in the strict positive-derivative direction, and
    strictly increases $\lVert r^{\mathrm{refl}} \rVert_2^2$) and
    `Papers.arxiv_2604_00340.detuningUpdatePrinted_strict_error_expansion`.
  - Repaired gradient-descent update: replacing $+\alpha_\omega$ by $-\alpha_\omega$ (equivalently
    replacing $J$ by $J^\top = -J$),
    $$\hat\Delta\omega_k = \hat\Delta\omega_{k-1} - \alpha_\omega (r_k^{\mathrm{refl}})' J u_{k-1}^{\mathrm{fwd}}$$
    (`Papers.arxiv_2604_00340.detuningUpdate`), steps in the strict negative first-order gradient direction
    (`Papers.arxiv_2604_00340.detuningUpdate_firstOrder_descent`), strictly contracts estimation error whenever
    $0 < \alpha_\omega \kappa \lVert u_{k-1}^{\mathrm{fwd}} \rVert_2^2 \le \omega_{1/2}$ and
    $|\Delta\omega|, |\hat\Delta\omega_{k-1}| < \omega_{1/2}$ (`Papers.arxiv_2604_00340.abs_detuningUpdate_sub_lt`),
    and converges geometrically to $\Delta\omega$ (`Papers.arxiv_2604_00340.tendsto_detuningTrajectory`,
    specialized to the Table I–II LANSCE parameters in `Papers.arxiv_2604_00340.detuningTrajectory_lansce_converges`).

## Source & Attribution

- **Title**: *Extended State Observer for Localized Fault Awareness in RF Accelerating Structures*
- **Authors**: Luke S. Baker, Sungil Kwon, Kwame Jyamfi, Quinten Cole, Isaac Roybal, AJ Garcia, Phil Torrez, and Lawrence Castellano (Accelerator Operations and Technology Division, Los Alamos National Laboratory, Los Alamos, NM, USA)
- **Copyright & Provenance**: Copyright © 2026 Luke S. Baker, Sungil Kwon, Kwame Jyamfi, Quinten Cole, Isaac Roybal, AJ Garcia, Phil Torrez, and Lawrence Castellano, retained under CC BY 4.0 (Los Alamos National Laboratory Report No. LA-UR-26-22463, Contract No. 89233218CNA000001).
- **Source**: https://arxiv.org/abs/2604.00340 — formalized version `arXiv:2604.00340v3` (`IEEE.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original source work is provided without warranties of any kind, as set forth in Section 5 of Creative Commons Attribution 4.0 International (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 files `Papers/arxiv_2604_00340/*.lean`, together with `README.md`, are an AI-generated formalization adapted from `arXiv:2604.00340v3` that translates the mathematical definitions, equations, derivations, and analytical claims of the preprint into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors, Los Alamos National Laboratory, or copyright holders is implied.

## Mathematical Scope

- **Analytical vs. Empirical Simulation Scope**: This formalization covers all analytical models, definitions, matrix and ODE equivalences, steady-state coupler-port identities, sensitivity derivatives, extended state and drift/detuning observers, deadbeat feedforward and one-step linear-quadratic feedback control laws, amplitude/phase error and false-localization probability functionals, steady-state receiver-drift phase-bias contrasts, multi-channel fault-identifiability and single-pickup aliasing theorems, and LANSCE 805 MHz parameter verifications across Sections II–V and Tables I–II of `arXiv:2604.00340v3`. The empirical 10,000-realization randomized Monte Carlo simulation plots in Section V (Figures 3–5) are numerical experiments outside formal theorem scope.
- **Formalization Note (`## Formalization Notes`)**: In Section III-C, Eq. (16) writes $+\alpha_\omega (r_k^{\mathrm{refl}})' J u_{k-1}^{\mathrm{fwd}}$ for first-order gradient descent on $\lVert u_k^{\mathrm{refl}} - \hat u_k^{\mathrm{refl}} \rVert_2^2$. Because the first-order sensitivity derivative has sign $+\frac{2\kappa}{\omega_{1/2}} (r_k^{\mathrm{refl}})' J u_{k-1}^{\mathrm{fwd}}$, the $+\alpha_\omega$ update steps in the positive gradient (ascent) direction for $\kappa > 0, \omega_{1/2} > 0, \alpha_\omega > 0$, whereas replacing $+\alpha_\omega$ by $-\alpha_\omega$ yields genuine first-order gradient descent and global geometric convergence across the open cavity half-bandwidth $|\Delta\omega|, |\hat\Delta\omega_0| < \omega_{1/2}$. Both the printed update (with counterexamples on the Table I–II LANSCE parameters) and the repaired gradient-descent update are formalized; see `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`IEEE.tex`) | Lean Module | Mathematical Contents |
|:--- |:--- |:--- |
| Section II (Eqs. (1)–(9)), Table I | `Papers/arxiv_2604_00340/BasebandModel.lean` | Complex-to-IQ real linear isomorphism `iqEquiv`, physical RF voltage envelope, forward/pickup phase-drift envelopes, cavity detuning and loaded half-bandwidth, skew rotation `iqRotJ`, exact planar rotation `iqExactRot` vs. small-angle approximation `iqSmallAngleRot` (with Taylor derivative and exact squared-error formula), continuous-time complex-to-IQ ODE equivalence and time-varying Lyapunov energy decay, forward-Euler discrete matrices `eulerStateMat`/`eulerControlMat` with Schur stability and invertibility criteria, `discreteBasebandTrajectory`, and LANSCE 805 MHz Table I parameters (`lansceHalfBandwidth = 50000 * π`). |
| Section III-A (Eqs. (10)–(12)), Section III-B (Eqs. (13)–(14)), Section III-D (Eqs. (17)–(18)), Table II | `Papers/arxiv_2604_00340/DriftObservers.lean` | Standard ESO prediction (Eq. (10)), innovation (Eq. (11)), state/disturbance updates (Eq. (12)), control-invariant estimation-error recurrence, Jury/Schur stability characterization of the $2 \times 2$ and $4 \times 4$ ESO error matrices (verified on both proposed and standard Table II gains), planar orientation `planarAngle` with exact rotation recovery, forward/receiver drift integrators, and controller-frame vs. drifted-frame innovation alignment (`alignedInnovationCtrl`, `alignedInnovationDrifted`). |
| Section III-C (Eq. (15), Eq. (16)), Table II | `Papers/arxiv_2604_00340/DetuningObserver.lean` | Linear coupler port model, nonsingularity of `detuningResolvMat` (`ωHalf ≠ 0`), steady-state cavity derivation of `reflectedWaveEstimate` (Eq. (15)) and global detuning injectivity, exact derivatives of `reflectedObjSq`, closed-form projection identity for $(r_k^{\mathrm{refl}})' J u_{k-1}^{\mathrm{fwd}}$, LANSCE counterexample to the $+\alpha_\omega$ sign in Eq. (16), and repaired gradient-descent update `detuningUpdate` with convex sub-bandwidth invariance, strict contraction, and geometric convergence (`tendsto_detuningTrajectory`, `detuningTrajectory_lansce_converges`). |
| Section IV (Eqs. (19)–(22)), Table I | `Papers/arxiv_2604_00340/ControlLaw.lean` | One-step deadbeat `feedforwardCommand` (Eq. (19)) with prediction uniqueness and exact noiseless plant tracking, nominal feedforward error reduction, `oneStepLqrCost` (Eq. (21)), `oneStepLqrGain` (Eq. (22)) bridged to `Matrix.lqrGain`, disjunctive $Q \succ 0 \lor R \succ 0$ Hessian positive definiteness, completion of squares, unique global optimality (`IsLeast`), closed-form $2 \times 2$ adjugate and scalar-denominator isotropic FPGA formulas, and LANSCE Table I closed-loop Schur stability. |
| Section V (Section V-B Eq. (23), Section V-C), Tables I–II | `Papers/arxiv_2604_00340/FaultLocalization.lean` | Cavity amplitude and phase error metrics (`amplitudeError`, `phaseError`), proof that uncompensated standard ESO equilibrium incurs steady-state phase error $-\varphi^{\mathrm{rec}}$ under receiver drift while aligned ESO achieves zero amplitude and phase error, `[NeZero]`-guarded `timeAvgAbsError` and `falseLocalizationProb`, global injectivity of the proposed three-channel steady-state observation map `multiChannelSteadyObs` vs. explicit three-channel fault trajectory aliasing in the single-pickup standard ESO, and joint LANSCE 805 MHz benchmark `lansce805MHz_observer_fault_benchmark`. |
