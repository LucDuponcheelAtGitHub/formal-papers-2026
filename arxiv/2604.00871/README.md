# Lean 4 Formalization of *Analytical characterisation of the Mi- and To-phases in HeMiTo dynamics: exponential growth and logistic saturation of toxic prion-like proteins* (`arXiv:2604.00871v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies and formalization notes identified in
the compiled LaTeX source
(`2026_Borgqvist_HeMiTo_exponential_logistic_arxiv.tex`,
`arXiv:2604.00871v1`), together with compiling counterexamples on genuine intended-domain
systems and the corresponding amended statements in `Papers.arxiv_2604_00871`.

### 1. Omitted Front Factor $c_2$ in the Derivative of $u_{\mathrm{He}}(\tau)$ (Section 3.2, Equation (24) (`eq:u_He_increasing`), line 293)

- **Compiled claim**: For $u_{\mathrm{He}}(\tau) = \frac{c_1}{c_2} - \left(\frac{c_1}{c_2} - u_0\right) e^{-c_2 \tau}$ (`eq:u_He`, line 205), Equation (24) (`eq:u_He_increasing`, line 293) writes
  $$\frac{\mathrm{d}u_{\mathrm{He}}}{\mathrm{d}\tau} = \left(\frac{c_1}{c_2} - u_0\right) e^{-c_2 \tau} > 0.$$
- **Why the literal identity fails**: Differentiating $u_{\mathrm{He}}(\tau)$ with respect to $\tau$ brings down a factor of $c_2$ from $e^{-c_2 \tau}$:
  $$\frac{\mathrm{d}u_{\mathrm{He}}}{\mathrm{d}\tau} = c_2 \left(\frac{c_1}{c_2} - u_0\right) e^{-c_2 \tau}.$$
  For $c_2 > 0$ and $u_0 < c_1 / c_2$, the positivity conclusion $\mathrm{d}u_{\mathrm{He}}/\mathrm{d}\tau > 0$ remains valid, whereas the exact derivative formula differs from Eq. (24) whenever $c_2 \ne 1$ and $u_0 \ne c_1 / c_2$.
- **Counterexample (`Papers.arxiv_2604_00871.erratum_eq21_missing_c2_counterexample`)**: Taking the standing biological parameters $c_1 = 3$, $c_2 = 2$, $u_0 = 1/2$ ($0 < u_0 < c_1 / c_2 = 3/2$), at $\tau = 0$ we have $\mathrm{d}u_{\mathrm{He}}/\mathrm{d}\tau|_{\tau=0} = 2$, whereas $(c_1 / c_2 - u_0) e^{-c_2 \cdot 0} = 1 \ne 2$.
- **Formalization**: `Papers.arxiv_2604_00871.hasDerivAt_outerHealthy_explicit` proves $\mathrm{d}u_{\mathrm{He}}/\mathrm{d}\tau = c_2 (c_1 / c_2 - u_0) e^{-c_2 \tau}$, from which `strictMono_outerHealthy`, `strictConcaveOn_outerHealthy`, and `asymptotic_matching_healthy_max` follow.

### 2. Exact $\mathrm{d}u/\mathrm{d}\tau$ Identity at $\tau = 0$ vs. $\tau > 0$ in Lemma 1 (Section 3.4, Lemma 1 (`lemma:quasi`), Equation (37) (`eq:u_TSS`), lines 423–480)

- **Compiled claim**: Assuming that the toxic steady state $\mathrm{TSS} = (u_2^\star, v_2^\star)$ exists and is stable in the sense of Eq. (8) and that $u_0 = u_2^\star$, Lemma 1 states that *for all $\tau \ge 0$*,
  $$\frac{\mathrm{d}u}{\mathrm{d}\tau} = \varepsilon \left(v_2^\star - \frac{v f(v)}{f(v_2^\star)}\right),$$
  and deduces $\mathrm{d}u/\mathrm{d}\tau = \mathcal{O}(\varepsilon)$ when $v_2^\star - v f(v)/f(v_2^\star) = \mathcal{O}(1)$.
- **Why the literal identity fails for $\tau > 0$**: In the proof (line 458), $u(\tau)$ is replaced by $u_0 = u_2^\star = 1 / f(v_2^\star)$. Because $u(\tau)$ solves $\mathrm{d}u/\mathrm{d}\tau = c_1 - c_2 u - \varepsilon u v f(v)$, the exact algebraic identity for all $\tau \ge 0$ (`Papers.arxiv_2604_00871.healthyField_eq_of_root`) includes the linear restoring term:
  $$\frac{\mathrm{d}u}{\mathrm{d}\tau} = \varepsilon \left(v_2^\star - \frac{v(\tau) f(v(\tau))}{f(v_2^\star)}\right) - \bigl(c_2 + \varepsilon v(\tau) f(v(\tau))\bigr)\bigl(u(\tau) - u_2^\star\bigr).$$
  The restoring term vanishes at $\tau = 0$ (where $u(0) = u_0 = u_2^\star$), so Eq. (37) holds exactly at $\tau = 0$ (`lemma_quasi_at_zero`) and identically at the steady state $(u_2^\star, v_2^\star)$ (`lemma_quasi_at_tss`). However, whenever $v_0 \ne v_2^\star$ with $v_0 f(v_0) \ne v_2^\star f(v_2^\star)$, $\mathrm{d}u/\mathrm{d}\tau|_{\tau=0} \ne 0$ pushes $u(\tau)$ off $u_2^\star$ for $\tau > 0$, making the restoring term nonzero while keeping $|u(\tau) - u_2^\star| = \mathcal{O}(\varepsilon \tau)$ and $|\mathrm{d}u/\mathrm{d}\tau| = \mathcal{O}(\varepsilon)$.
- **Counterexample (`Papers.arxiv_2604_00871.erratum_lemma1_pos_time_counterexample`)**: On the genuine nonlinear heterodimer system $c_1 = 3/2$, $c_2 = 1$, $\varepsilon = 1/2$, $f(v) = 2 / (1 + v^2)$ (which has $\mathrm{TSS} = (1, 1)$ satisfying all stability hypotheses of Eq. (8) via `nonlinear_isStableToxicSteadyState`), every local solution $(u, v)$ initialized at $u(0) = u_2^\star = 1$ and $v(0) = 1/2$ satisfies $\mathrm{d}u/\mathrm{d}\tau|_{\tau=0} = 1/10 > 0$, hence $u(\tau) > 1 = u_2^\star$ and $\mathrm{d}u/\mathrm{d}\tau < \varepsilon (v_2^\star - v(\tau) f(v(\tau)) / f(v_2^\star))$ for all sufficiently small $\tau > 0$.
- **Formalization**: `lemma_quasi_at_zero` establishes Eq. (37) at $\tau = 0$, `lemma_quasi_at_tss` establishes exact stationarity at $(u_2^\star, v_2^\star)$, and `lemma_quasi_gronwall_bound` proves the uniform $\mathcal{O}(\varepsilon)$ slow-manifold bounds $|u(\tau) - u_2^\star| \le \varepsilon M \tau$ and $|\mathrm{d}u/\mathrm{d}\tau| \le \varepsilon M (1 + (c_2 + \varepsilon B)\tau)$ on $[0, T]$.

### 3. Reduced Scalar QSSA Trajectory vs. Unreduced 2D Trajectory Initialized at $u_0 = u_2^\star$ in Theorem 3 (Section 3.4, Theorem 3 (`thm:logistic`), Equation (47) (`eq:logistic`), lines 500–619)

- **Compiled claim**: Theorem 3 is stated for solutions $(u, v)$ of the full two-dimensional heterodimer ODE system (Eqs. 1–3) initialized at $u_0 = u_2^\star$ with $v_0$ near $v_2^\star$, asserting that as $\tau \to 0$,
  $$v(\tau) = \frac{\kappa}{1 + \left(\frac{\kappa - v_0}{v_0}\right) e^{-\gamma \tau}} + \mathcal{O}(\tau^3).$$
- **Why the literal $\mathcal{O}(\tau^3)$ remainder fails for the unreduced 2D system**: In the proof (lines 529–539), $u(\tau)$ is replaced by the algebraic quasi steady-state manifold $u_{\mathrm{QSSA}}(v) = \frac{c_1}{c_2 + \varepsilon v f(v)}$, reducing the dynamics to the scalar QSSA ODE $\mathrm{d}v/\mathrm{d}\tau = \varepsilon v \Psi(v)$. For solutions of this reduced scalar QSSA ODE, the first and second time derivatives at $\tau = 0$ match those of the logistic curve $v_{\log}(\tau)$, yielding $v_{\mathrm{QSSA}}(\tau) - v_{\log}(\tau) = \mathcal{O}(\tau^3)$. By contrast, for the unreduced 2D trajectory initialized at $u(0) = u_2^\star = 1 / f(v_2^\star)$, at $\tau = 0$ we have $u(0) \ne u_{\mathrm{QSSA}}(v_0)$ whenever $v_0 f(v_0) \ne v_2^\star f(v_2^\star)$, producing a nonzero initial velocity discrepancy of order $\mathcal{O}(\varepsilon^2 |v_0 - v_2^\star|)$:
  $$v'_{2\mathrm{D}}(0) - v'_{\log}(0) = \varepsilon v_0 \left(\frac{f(v_0)}{f(v_2^\star)} - \frac{c_1 f(v_0)}{c_2 + \varepsilon v_0 f(v_0)}\right) \ne 0.$$
  Consequently, for the full 2D system initialized at $u(0) = u_2^\star$, $v_{2\mathrm{D}}(\tau) - v_{\log}(\tau)$ is $\mathcal{O}(\varepsilon^2 \tau)$ rather than $\mathcal{O}(\tau^3)$.
- **Counterexample (`Papers.arxiv_2604_00871.erratum_theorem3_full2d_counterexample`)**: On the same nonlinear system $c_1 = 3/2$, $c_2 = 1$, $\varepsilon = 1/2$, $f(v) = 2 / (1 + v^2)$ with linearly stable $\mathrm{TSS} = (1, 1)$, any local 2D solution $(u, v)$ initialized at $u(0) = u_2^\star = 1$ and $v(0) = 9/10$ satisfies $v'_{2\mathrm{D}}(0) = 171/3620 \ne 261/5420 = v'_{\log}(0)$ (difference $-45/49051 \ne 0$), so $\tau \mapsto v(\tau) - v_{\log}(\tau)$ is not $\mathcal{O}(\tau^3)$ as $\tau \to 0$.
- **Formalization**: `Papers.arxiv_2604_00871.qssaToxicSol_sub_logisticApprox_isBigO` proves $v_{\mathrm{QSSA}}(\tau) - v_{\log}(\tau) = \mathcal{O}(\tau^3)$ as $\tau \to 0$ for every local solution of the reduced scalar QSSA ODE (`IsQssaToxicSolOn`), while `full2DTrajectory_sub_logisticApprox_bound` proves a quantitative Grönwall bound comparing the unreduced 2D trajectory $(u, v)$ initialized at $u(0) = u_2^\star$ against $v_{\log}(\tau)$ on $[0, T]$ with explicit $\mathcal{O}(\varepsilon \tau + T^2 \tau)$ Grönwall error bound combining the $\mathcal{O}(\varepsilon)$ QSSA coupling error and the $\mathcal{O}(T^2)$ logistic Taylor remainder.

## Source & Attribution

- **Title**: *Analytical characterisation of the Mi- and To-phases in HeMiTo dynamics: exponential growth and logistic saturation of toxic prion-like proteins*
- **Author(s)**: Johannes G. Borgqvist
- **Copyright**: Copyright © 2026 Johannes G. Borgqvist (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.00871 (`arXiv:2604.00871v1`); arXiv q-bio.QM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, perturbation expansions, asymptotic matching analyses, quasi steady-state reductions, theorems, and lemma proofs in Johannes G. Borgqvist, *Analytical characterisation of the Mi- and To-phases in HeMiTo dynamics: exponential growth and logistic saturation of toxic prion-like proteins* (`arXiv:2604.00871v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Dimensionless heterodimer ODE system, steady states, and outer He-phase solutions** (`HeterodimerModel.lean`):
  - Coupled ODEs $\mathrm{d}u/\mathrm{d}\tau = c_1 - c_2 u - \varepsilon u v f(v)$ and $\mathrm{d}v/\mathrm{d}\tau = \varepsilon v (u f(v) - 1)$, solution predicates, and local Picard–Lindelöf existence (`exists_local_heterodimerSol`).
  - Equilibrium verification and linearization at the healthy steady state $\mathrm{HSS} = (c_1 / c_2, 0)$ (saddle instability, `heterodimerJacobian_healthySteadyState_det_neg` and `not_isLyapunovStable_healthySteadyState`) and at a toxic steady state $\mathrm{TSS} = (u_2^\star, v_2^\star) = (1 / f(v_2^\star), (1 / \varepsilon)(c_1 - c_2 / f(v_2^\star)))$ satisfying the stability curve conditions $f(v) > g(v)$ on $[0, v_2^\star)$, $f(v_2^\star) = g(v_2^\star)$, and $f'(v_2^\star) \le 0$ (Hurwitz stability and local asymptotic stability, `heterodimerJacobian_toxicSteadyState_hurwitz` and `isLocallyAsymptoticallyStable_toxicSteadyState`).
  - Leading-order $\varepsilon = 0$ outer solutions $u_{\mathrm{He}}(\tau) = c_1 / c_2 - (c_1 / c_2 - u_0) e^{-c_2 \tau}$ and $v_{\mathrm{He}}(\tau) = v_0$, uniqueness on $[0, T]$, and limits as $\tau \to \infty$.
- **Inner Mi-phase solutions and asymptotic matching** (`MiPhaseInner.lean`):
  - Extraction of the $\mathcal{O}(\varepsilon)$ inner ODEs from the perturbation ansätze, rigorous Grönwall $\mathcal{O}(\varepsilon^2 \tau)$ remainder bound (`perturbation_ansatz_gronwall_bound`), general integration-constant solution family, exact inner solutions $u_{\mathrm{Mi}}(\tau)$ and $v_{\mathrm{Mi}}(\tau)$ (Theorem 1, `inner_theorem_one`), uniqueness on $[0, T]$ (`inner_unique_on_Icc`), strict monotonicity and concavity of $u_{\mathrm{He}}$, strict decrease of $u_{\mathrm{Mi}}$ on $[0, \infty)$, and attainment of the healthy steady-state maximum $c_1 / c_2$ at the matching interface (`asymptotic_matching_healthy_max`).
- **Exponential growth approximation in the Mi-phase** (`MiPhaseExponential.lean`):
  - Growth rate $\lambda = f(v_0) u_0 - 1$, explicit third-order Taylor remainder bounds and `Asymptotics.IsBigO` $\mathcal{O}(\tau^2)$ approximation $v_{\mathrm{Mi}}(\tau) = v_0 e^{\lambda \tau} + \mathcal{O}(\tau^2)$ as $\tau \to 0$ with explicit quadratic discrepancy coefficient (Theorem 2, `innerToxic_theorem_two`), and the positivity equivalence $\lambda > 0 \iff u_0 > 1 / f(v_0)$ (`toxicGrowthRate_pos_iff`).
- **Quasi steady-state reduction and logistic saturation in the To-phase** (`ToPhaseLogistic.lean`):
  - Exact algebraic decomposition around $\mathrm{TSS}$, stationarity at $\mathrm{TSS}$, and Grönwall $\mathcal{O}(\varepsilon)$ slow-manifold bounds when $u(0) = u_2^\star$ (Lemma 1, `lemma_quasi_at_zero`, `lemma_quasi_at_tss`, `lemma_quasi_gronwall_bound`).
  - Reduced scalar QSSA ODE $\mathrm{d}v/\mathrm{d}\tau = \varepsilon v \Psi(v)$ with $\Psi(v) = \frac{c_1 f(v)}{c_2 + \varepsilon v f(v)} - 1$, non-degeneracy $\Psi'(v_2^\star) < 0$ and positivity of $\gamma, \kappa$ near $v_2^\star$ (`exists_nhds_tss_qssaPsi_deriv_neg`), identification of the logistic curve with the canonical Bernoulli–Verhulst solution (`logisticApprox_eq_bernoulliVerhulstSol`), $\mathcal{O}(\tau^3)$ local logistic approximation for the QSSA scalar ODE (Theorem 3, `qssaToxicSol_sub_logisticApprox_isBigO`), and a full 2D coupling bound (`full2DTrajectory_sub_logisticApprox_bound`).
- **Intended-domain witnesses, figure benchmarks, and formalization notes counterexamples** (`ExamplesAndErrata.lean` and `## Formalization Notes`):
  - Non-vacuity witness on the smooth nonlinear system $c_1 = 3/2$, $c_2 = 1$, $\varepsilon = 1/2$, $f(v) = 2 / (1 + v^2)$ (`nonlinear_intended_domain_witness`), numerical parameter verification for Figures 2 and 3 (`fig23_benchmark_witness`), and compiling counterexamples for three statement discrepancies in `arXiv:2604.00871v1` (`## Formalization Notes`).

## Module Structure & Source Correspondence

- **`Papers/arxiv-2604.00871.lean`**: Root umbrella module re-exporting all five submodules.
- **`Papers/arxiv-2604.00871/HeterodimerModel.lean`** (Section 2 (`sec:math`), Eqs. 1–13):
  - `healthyField`, `toxicField`, `heterodimerField`, `IsHeterodimerSolOn`, `IsHeterodimerSol`, `exists_local_heterodimerSol`.
  - `healthySteadyState`, `heterodimerField_healthySteadyState`, `toxicSteadyStateU`, `toxicSteadyStateV`, `toxicSteadyState`, `IsToxicSteadyStateRoot`, `heterodimerField_toxicSteadyState`.
  - `stabilityBoundCurve`, `IsStableToxicSteadyState`, `heterodimerJacobian`, `heterodimerJacobian_healthySteadyState_det_neg`, `not_isLyapunovStable_healthySteadyState`, `heterodimerJacobian_toxicSteadyState_hurwitz`, `isLocallyAsymptoticallyStable_toxicSteadyState`.
  - `outerHealthy`, `outerToxic`, `isHeterodimerSol_outer`, `outer_unique_of_eps_zero`, `tendsto_outerHealthy_atTop`, `tendsto_outerToxic_atTop`.
- **`Papers/arxiv-2604.00871/MiPhaseInner.lean`** (Sections 3.1–3.2, Theorem 1 (`thm:inner_sol`), Eqs. 14–22):
  - `innerHealthyField`, `innerToxicField`, `hasDerivAt_healthyField_perturbation_zero`, `hasDerivAt_toxicField_perturbation_zero`, `perturbation_ansatz_gronwall_bound`.
  - `innerHealthyWithConst`, `innerToxicWithConst`, `innerHealthy`, `innerToxic`, `innerToxicAlt`, `innerToxic_eq_innerToxicAlt`, `IsInnerSolOn`, `IsInnerSol`, `isInnerSol_inner`, `inner_unique_on_Icc`, `inner_theorem_one`.
  - `hasDerivAt_outerHealthy_explicit`, `strictMono_outerHealthy`, `outerHealthy_lt_steadyState`, `strictConcaveOn_outerHealthy`, `hasDerivAt_innerHealthy_explicit`, `deriv_innerHealthy_neg_of_nonneg`, `strictAntiOn_innerHealthy_Ici`, `innerHealthy_le_steadyState`, `asymptotic_matching_healthy_max`.
- **`Papers/arxiv-2604.00871/MiPhaseExponential.lean`** (Section 3.3, Theorem 2 (`thm:exp`), Eqs. 23–31):
  - `toxicGrowthRate`, `innerToxicExpApprox`, `innerToxicExpApprox_zero`, `hasDerivAt_innerToxicExpApprox`.
  - `innerToxic_second_order_bound`, `innerToxic_second_order_expansion`, `innerToxicExpApprox_second_order_bound`, `innerToxicExpApprox_second_order_expansion`, `innerToxic_sub_expApprox_second_order_bound`, `innerToxic_sub_expApprox_second_order_coeff`, `innerToxic_sub_expApprox_bound`, `innerToxic_sub_expApprox_isBigO`, `innerToxic_theorem_two`.
  - `toxicGrowthRate_pos_iff`, `strictMono_innerToxicExpApprox`, `tendsto_innerToxicExpApprox_atTop`.
- **`Papers/arxiv-2604.00871/ToPhaseLogistic.lean`** (Section 3.4, Lemma 1 (`lemma:quasi`), Theorem 3 (`thm:logistic`), Eqs. 37–47):
  - `healthyField_eq_of_root`, `lemma_quasi_at_zero`, `lemma_quasi_at_tss`, `lemma_quasi_gronwall_bound`.
  - `qssaHealthy`, `qssaPsi`, `qssaToxicField`, `toxicField_qssaHealthy_eq`, `IsQssaToxicSolOn`, `IsQssaToxicSol`, `exists_local_qssaToxicSol`, `qssaPsi_tss_eq_zero`, `deriv_qssaPsi_tss_neg`, `exists_nhds_tss_qssaPsi_deriv_neg`.
  - `logisticGrowthRate`, `logisticCarryingCapacity`, `logisticApprox`, `logisticApprox_eq_bernoulliVerhulstSol`, `hasDerivAt_logisticApprox`, `qssaToxicSol_sub_logisticApprox_isBigO`, `full2DTrajectory_sub_logisticApprox_bound`.
- **`Papers/arxiv-2604.00871/ExamplesAndErrata.lean`** and **`## Formalization Notes`**:
  - `nonlinearConversionFn`, `nonlinear_isStableToxicSteadyState`, `nonlinear_intended_domain_witness`, `fig23_benchmark_witness`, `erratum_eq21_missing_c2_counterexample`, `erratum_lemma1_pos_time_counterexample`, `erratum_theorem3_full2d_counterexample`.
