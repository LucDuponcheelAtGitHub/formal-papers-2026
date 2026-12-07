# Teacher Knows It Best (`arXiv:2607.24304v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Teacher Knows It Best: Spontaneous Symmetry Breaking and Tipping Points in Networked Langevin Dynamics AI Sycophancy* by Sayantari Ghosh, Saumik Bhattacharya, and Partha Pratim Chakrabarti (`arXiv:2607.24304v1`).

## Formalization Notes

1. **Intermediate cutoff factor in the scale-free tail first moment (`main.tex`, Section 2.1, line 483 of `arXiv:2607.24304v1`)**:
   - **Source text**: In the multi-step display for $\omega_{\mathrm{SF}}$ (`main.tex` lines 483–484), the first line writes
     $$\omega_{\mathrm{SF}} = \frac{f}{\langle k \rangle} \int_{K_{\mathrm{pool}}}^\infty k P(k)\,dk = \frac{f}{\langle k \rangle}\left[\frac{\gamma - 1}{\gamma - 2} m^{\gamma - 1}\right],$$
     omitting the factor $K_{\mathrm{pool}}^{2 - \gamma}$ from the upper-tail integral of $k P(k) = (\gamma - 1) m^{\gamma - 1} k^{1 - \gamma}$. The immediately following line (`main.tex` line 484) restores this factor after dividing by $\langle k \rangle = m \frac{\gamma - 1}{\gamma - 2}$, arriving at the mathematically exact expression $f (m / K_{\mathrm{pool}})^{\gamma - 2} = f^{1 / (\gamma - 1)} \rho^{(\gamma - 2) / (\gamma - 1)}$.
   - **Counterexample and formalization**: On $(m, \gamma, f, \rho) = (2, 3, 1/2, 1/8)$ (satisfying $m > 0$, $\gamma > 2$, and $0 < \rho < f \le 1$, with $K_{\mathrm{pool}} = 4$ and $\langle k \rangle = 4$), the normalized tail integral equals $1/4$, whereas $\frac{f}{\langle k \rangle}\left[\frac{\gamma - 1}{\gamma - 2} m^{\gamma - 1}\right] = 1$; see `Papers.arxiv_2607_24304.errata_line483_counterexample` in `ScaleFreeTopology.lean`. Both the repaired intermediate tail first-moment identity (`integral_mul_scaleFreeDensity_Ici` and `normalized_tail_first_moment_eq`) and the exact conclusion on line 484 (`scaleFree_edge_fraction_eq_omegaSF`) are proved in `ScaleFreeTopology.lean`.

## Source & Attribution

- **Title**: *Teacher Knows It Best: Spontaneous Symmetry Breaking and Tipping Points in Networked Langevin Dynamics AI Sycophancy*
- **Author(s)**: Sayantari Ghosh, Saumik Bhattacharya, Partha Pratim Chakrabarti
- **Copyright**: Copyright © 2026 Sayantari Ghosh, Saumik Bhattacharya, Partha Pratim Chakrabarti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.24304 (`arXiv:2607.24304v1`); arXiv physics.soc-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, derivations, and theorems in `Papers.arxiv_2607_24304` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved conjecture hypotheses.

- **Analytical derivations formalized**:
  - Partition of finite undirected networks (`SimpleGraph V`) into regular (`S_R`) and aware (`S_A`) populations, topological fraction $\rho = N_A / N$, degree-weighted edge incidence $\omega = (\langle k \rangle_A / \langle k \rangle)\rho$ on `SimpleGraph.avgDegree`, and homogeneous Erdős–Rényi reduction $\omega_{\mathrm{ER}}(\rho) = \rho$ (Section 2.1).
  - Unilateral constant-velocity driving ODE $\frac{dH_A}{dt} = -v \iff H_A(t) = H_A(0) - vt$, asymmetric bistable intrinsic drift $h(H)$, coupled microscopic network equations via `SimpleGraph.adjMatrix ℝ`, zero-mean ensemble expectation, and Kronecker–Dirac integrated white-noise covariance with $1 / |S_R|$ regular-population variance scaling on `ProbabilityTheory.IsIndepPreBrownian` (Section 2.1).
  - Continuous power-law scale-free degree distribution $P(k) = (\gamma - 1) m^{\gamma - 1} k^{-\gamma}$ on $[m, \infty)$ modeled via `ProbabilityTheory.paretoPDFReal` and `ProbabilityTheory.paretoMeasure`, global average degree $\langle k \rangle = m \frac{\gamma - 1}{\gamma - 2}$, hub pool cutoff inversion $K_{\mathrm{pool}} = m (\rho / f)^{-1 / (\gamma - 1)}$, effective topological weight $\omega_{\mathrm{SF}}(\rho, \gamma, f) = f^{1 / (\gamma - 1)} \rho^{(\gamma - 2) / (\gamma - 1)}$, strict hub amplification $\rho < \omega_{\mathrm{SF}}(\rho, \gamma, f) < f$, the ultra-heterogeneous limit $\lim_{\gamma \to 2^+} \omega_{\mathrm{SF}}(\rho, \gamma, f) = f$, and the homogeneous steep-tail limit $\lim_{\gamma \to \infty} \omega_{\mathrm{SF}}(\rho, \gamma, f) = \omega_{\mathrm{ER}}(\rho)$ (Section 2.1).
  - Second-order ensemble Taylor expansion $\langle h(H_i) \rangle = h(m_R) + \frac{1}{2} h''(m_R)\sigma^2 + O(\langle |H_i - m_R|^3 \rangle)$ on `Finset.expect` and `ProbabilityTheory.empiricalVariance` specialized to `intrinsicDrift`, degree-weighted strong-conformity reduction, and macroscopic mean-field drift $F(m_R, t)$ (Section 2.2).
  - Hyperbolic phase-shift identities with $\phi = \mathrm{artanh}\!\left(\frac{r_2 - r_1}{r_1 + r_2}\right) = \frac{1}{2}\ln\!\left(\frac{r_2}{r_1}\right)$, dimensionless resilience constant $C(\omega) = \frac{a - J \langle k \rangle \omega}{2\sqrt{r_1 r_2}}$, sharp real-critical-point criterion $C(\omega) \ge 1$, upper-branch critical state $m_R^*(\omega) = \mathrm{arcosh}(C(\omega)) - \phi$, closed-form deterministic critical tipping time $t_c(\omega, v)$, pre-/at-/post-tipping equilibrium collision and annihilation, baseline $\omega = 0$ delusional trapping, connection to `Bifurcation.IsBifurcationPoint`, velocity and intrinsic-bias monotonicity of $t_c$, and universal master-curve collapse in $C$ across network topologies (Sections 2.3–2.4, Section 3).
  - Fixed-budget optimization under $B = \omega v$: single-variable objective $t_c(\omega)$, exact derivative $\frac{d\Phi}{dC} = m_R^*(\omega)$, parameter-cancelled analytical gradient $\frac{dt_c}{d\omega} = \frac{H_A(0) - m_R^*(\omega)}{B}$ and parameter-decoupling congruence, strict convexity of $t_c(\omega)$, sharp sign-dependent monotonicity ($m_R^*(\omega) < H_A(0)$ vs. $H_A(0) < m_R^*(\omega)$), budget-tier monotonicity, strict dominance of concentrated high-velocity hub interventions over distributed slow interventions, and the $\omega \to 0^+$ infimum limit (Section 2.5, Sections 3–4).
- **Non-theorem empirical content**: Finite-network stochastic simulation figures in Section 3 (`Fig0.png`, `Fig1.png`, `Fig2.png`) and qualitative clustering commentary on Watts–Strogatz graphs are empirical illustrations outside theorem scope; all analytical master curves and iso-cost formulas plotted in those figures are formalized here.

## Module Map

- `Papers/arxiv_2607_24304.lean` — Top-level umbrella re-exporting all modules of the formalization.
- `Papers/arxiv_2607_24304/MicroscopicNetwork.lean` — Finite `SimpleGraph` partition, topological weights, aware-node ODE, coupled microscopic drift, Kronecker–Dirac white-noise covariance, second-order ensemble Taylor expansion, and macroscopic mean-field drift $F(m_R, t)$ (Sections 2.1–2.2).
- `Papers/arxiv_2607_24304/ScaleFreeTopology.lean` — Continuous power-law scale-free degree density, mean degree $\langle k \rangle$, hub pool cutoff $K_{\mathrm{pool}}$, effective weight $\omega_{\mathrm{SF}}$, hub amplification, and $\gamma \to 2^+$ / $\gamma \to \infty$ limits (Section 2.1).
- `Papers/arxiv_2607_24304/SaddleNodeCritical.lean` — Hyperbolic phase-shift calculus, resilience constant $C(\omega)$, critical state $m_R^*(\omega)$, positivity criterion, and loss-of-stability characterization (Section 2.3).
- `Papers/arxiv_2607_24304/SaddleNodeTipping.lean` — Closed-form critical tipping time $t_c(\omega, v)$, dynamical saddle-node bifurcation regimes, baseline $\omega = 0$ trapping, velocity/bias scaling, and universal collapse in $C$ (Section 2.4, Section 3).
- `Papers/arxiv_2607_24304/BudgetOptimization.lean` — Fixed-budget objective $t_c(\omega)$, exact analytical gradient $\frac{dt_c}{d\omega} = \frac{H_A(0) - m_R^*(\omega)}{B}$, strict convexity and sharp monotonicity, optimality of concentrated rapid hub interventions, and concrete intended-domain non-vacuity benchmarks (Section 2.5, Sections 3–4).
- `## Formalization Notes` — Formalization note on an intermediate typographical omission in `main.tex` line 483 (`arXiv:2607.24304v1`).
