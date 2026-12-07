# Adjoint-Compatible Surrogates of the Expected Information Gain for Optimal Experimental Design

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Luc de Montella and Sebastian Sager**,
*"Adjoint-Compatible Surrogates of the Expected Information Gain for Optimal Experimental Design"* (`arXiv:2603.26431v3`, 2026).

## Formalization Notes

1. **Minimization sign in Section 5.3 Eq. (30) and Section 5.4 Eq. (32) (`sections/in_practice.tex`) of `arXiv:2603.26431v3`**:
   - **Observation**: In Section 5.3 (`sections/in_practice.tex`), the Dirac-quadrature information gain
     $$J_{\mathrm{inst}}(w, u) = -\int_0^T \left[\sum_{k,q,\eta} m_k\,s_q\,\pi_\eta(w(t))\,\log\mathcal{L}_{kq}^\eta(t) + \sum_{d=1}^{n_{\mathrm{exp}}} w_d(t)\,H(\varepsilon_d)\right]\mathrm{d}t$$
     already carries the leading minus sign that makes $J_{\mathrm{inst}}(w, u) \ge 0$ a nonnegative mutual-information approximation to be maximized (confirmed in exact integral form by `Papers.arxiv_2603_26431.hybridMutualInfoRate_diracMixtureMeasure_eq`). Section 5.3 Eq. (30) and Section 5.4 Eq. (32) write $\min_{u, w}$ while retaining that leading minus sign, so the literal objective minimizes $+J_{\mathrm{inst}}(w, u)$ (respectively $+J_{\mathrm{tilt}}(w, u)$) rather than $-J_{\mathrm{inst}}(w, u)$.
   - **Counterexample**: `Papers.arxiv_2603_26431.signCounterexample_inst_and_tilt_minimization_reversal` (`Papers/arxiv_2603_26431/SignCounterexample.lean`) constructs a controlled linear ODE $\dot{x}_k = \theta_k$ on $[0, 1]$ with budget $K = 1$, standard normal sensor noise $\mathcal{N}(0, 1)$, exact two-point Gauss–Hermite quadrature, sensitivity $\dot{G} = I_1$, accumulated Fisher information `continuousAccumulatedFIM`, and symmetric tilted weights solving the replicator ODE. Under all standing assumptions of Section 5, the literal $\min_{u, w}$ objective is nonnegative on every measurable admissible policy $w(t) \in [0, 1]$, attains its global minimum $0$ at the completely inactive policy $w \equiv 0$, and takes a strictly positive value $> 0$ at the active policy $w \equiv 1$.
   - **Formalization**: Dropping the outer minus sign (`instDiracQuadMinObjective` and `tiltDiracQuadMinObjective` in `Papers/arxiv_2603_26431/DiracQuadratureControl.lean`) minimizes $-J_{\mathrm{inst}}(w, u)$ (respectively $-J_{\mathrm{tilt}}(w, u)$), attaining its strictly negative global minimum at $w \equiv 1$ on the witness above and satisfying budget-constrained measurable bang–bang optimality (`exists_bangBang_optimal_instDiracQuadObjective` in `Papers/arxiv_2603_26431/BangBangOptimalControl.lean`).

## Source & Attribution

- **Title**: *Adjoint-Compatible Surrogates of the Expected Information Gain for Optimal Experimental Design*
- **Author(s)**: Luc de Montella, Sebastian Sager
- **Copyright**: Copyright © 2026 Luc de Montella, Sebastian Sager (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.26431 (`arXiv:2603.26431v3`, `arXiv:2603.26431`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, structural identities, lemmas, propositions, optimal-control state
equations, state-space dimension formulas, and benchmark dynamical-system models in Sections 2–6
and Appendix A of `arXiv:2603.26431v3` are formalized inside `namespace Papers.arxiv_2603_26431`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external megatheorems or unproven conjecture hypotheses.

For Section 6 (*Numerical Results*), the coupled harmonic oscillator on $[0, 10]$ and the
controlled Lotka–Volterra system on $[0, 12]$ together with their additive-noise sensor observation
channels are formalized and proved globally well-posed (including strict positivity invariance of
the controlled Lotka–Volterra state trajectories), whereas the empirical Python/`CasADi`
optimization runs and 1,000-trial Monte Carlo parameter-estimation boxplots (Figures 1–4) are
computational experiments outside formal theorem scope.

In Sections 2.1, 3, and 4, the paper's standing discrete-time sampling-policy convention
$w_{i, d} \in \{0, 1\}$ (`sections/general_settings.tex`) and standing finiteness/integrability of
information quantities are stated explicitly in theorem signatures where used; results that extend
verbatim to Bernoulli-relaxed policies $w_{i, d} \in [0, 1]$ (including the chain-rule
decomposition, the instantaneous redundancy identity, and the $1 / K_{\mathrm{time}}(w)$ lower
bound) are proved in that broader generality as well. In Sections 5.3–5.4, Eq. (30) and Eq. (32)
write $\min_{u, w}$ while retaining the leading minus sign of the Dirac-quadrature information-gain
integrand; both the literal positive information-gain objectives and the repaired minimization
objectives $-J_{\mathrm{inst}}$, $-J_{\mathrm{tilt}}$ are formalized (see
`## Formalization Notes`).

## Module Structure & Paper Mapping

| Paper Section | Lean Module | Main Mathematical Results |
|:--- |:--- |:--- |
| §2.1 & §5.1 (Controlled ODE & cemetery sensor model) | `Papers.arxiv_2603_26431.ObservationModel` | Carathéodory state trajectories `controlledStateTraj`, additive-noise channels `additiveNoiseKernel` and `controlledObsKernel`, cemetery space `SensorObs`, configuration recovery `obsConfig`, Bernoulli product weights `configWeight`, relaxed stage kernels `stageObsKernel` with likelihood density factorization, and trajectory/prefix kernels `trajObsKernel`, `prefixObsKernel` |
| §2.2 & §3.1 (Expected information gain & chain rule) | `Papers.arxiv_2603_26431.ChainRuleEIG` | Expected information gain `eigObjective` / `eigObjectiveReal`, predictive and posterior-to-prior KL representations, conditional mutual information `condMutualInfo`, two-order chain rules, stage increments `stageCondMI`, exact $M$-stage chain rule, and zero-weight stage vanishing |
| §3.2 & §4.1 (Instantaneous surrogate & redundancy bounds) | `Papers.arxiv_2603_26431.InstantaneousSurrogate` | Instantaneous mutual information `instStageMI`, additive objective `instSurrogateObjective`, observation-history redundancy `obsRedundancyMI`, the exact redundancy identity $I_{\mathrm{inst}} - I_{\mathrm{cond}} = I(Y_i; Y_{1:i-1}) \ge 0$ (Lemma 1), active-stage count `activeStageCount`, $1 / K_{\mathrm{time}}(w)$ and $1 / K$ sandwich bounds (Proposition 1), and lower/upper tightness witnesses |
| §3.2 & Appendix A (Gaussian tilting & $W_2$ technical lemmas) | `Papers.arxiv_2603_26431.TiltedConvergence`, `Papers.arxiv_2603_26431.LinearGaussianEntropy`, `Papers.arxiv_2603_26431.LinearGaussianDenominator` | Quadratic tilting factor `gaussianTiltFactor`, partition function `tiltPartitionZ`, tilted surrogate posterior `tiltedMeasure` (Eq. (12)), exact Gaussian precision update $(\Sigma_0^{-1} + F)^{-1}$, $2$-Wasserstein convergence of tilted expectations (Lemma 2), and locally uniform convergence plus uniform quadratic bounds for expected negative log-predictive marginals (Lemma 3) |
| §3.2 & §4.2 (Linear–Gaussian exactness & $W_2$ consistency) | `Papers.arxiv_2603_26431.LinearGaussianKernels`, `Papers.arxiv_2603_26431.LinearGaussianConsistency` | Discrete FIM increments `stageFIMIncrement`, sensitivity chain rule `hasFDerivAt_obs_comp_traj`, accumulated FIM `accumulatedFIM`, Gaussian tilting objective `tiltSurrogateObjectiveReal`, exact multi-stage Gaussian Bayes posterior precision recursion, closed-form linear–Gaussian EIG, and exactness plus $2$-Wasserstein consistency of $J_{\mathrm{tilt}}$ (Proposition 2) |
| §2.2, §5.2–§5.4 & §6 (Optimal control, entropy, bang–bang & benchmarks) | `Papers.arxiv_2603_26431.TiltedOptimalControl`, `Papers.arxiv_2603_26431.HybridEntropyControl`, `Papers.arxiv_2603_26431.DiracQuadratureControl`, `Papers.arxiv_2603_26431.SignCounterexample`, `Papers.arxiv_2603_26431.BangBangOptimalControl` | Continuous-time sensitivity and FIM ODEs (Eq. (6)), hybrid cemetery-space entropy decomposition (Eq. (27)) and configuration-entropy cancellation, Dirac-mixture tilting (Eq. (31)), replicator ODE (Eq. (32)), auxiliary multi-center tilting generalization with $N_{\mathrm{ref}} = 1$ reduction, Dirac-quadrature control objectives (Eqs. (30), (32)), continuous-noise quadrature bridge, sign-reversal witness, multilinear hypercube and measurable time-integrated bang–bang optimality (Remark 2), augmented state-space `Module.finrank` dimensions (Section 6.4 Table 2), and global well-posedness of the coupled harmonic oscillator and positive controlled Lotka–Volterra benchmark systems |
