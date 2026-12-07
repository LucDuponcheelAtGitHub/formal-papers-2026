# An Efficient 0D-Space Conservative and Positivity-Preserving Battery Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

* **Authors**: S. Clain, M.C. Lucas, M.T. Malheiro, and C. M. Costa
* **Title**: *An efficient 0D-space conservative and positivity preserving battery model*
* **arXiv**: `arXiv:2609.28121v1` (2026-09-23, `math.NA`)
* **Umbrella module**: `Papers.arxiv_2609_28121` (`Papers/arxiv_2609_28121.lean`)
* **Axiom footprint**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero custom axioms, zero `megatheorem`s, and zero open-conjecture hypotheses.

## Main Results

* **Proposition A.1 ($b$-hyperbolic factorizations, symmetries, and derivatives)**:
  * `Real.bsinh_eq_exp_mul_sinh`, `Real.bcosh_eq_exp_mul_cosh`, `Real.bsinh_one_sub`,
    `Real.bcosh_one_sub`, `Real.hasDerivAt_bsinh`, `Real.hasDerivAt_bcosh`
    (`Papers/arxiv_2609_28121/BHyperbolic.lean`).
* **Theorem A.2 (sharp global bijectivity and smooth inverse of $\mathrm{bsinh}$)**:
  * `Real.bijective_bsinh_of_mem_Ioo`, `Real.bijective_bsinh_iff`, `Real.bsinh_argBsinh`,
    `Real.argBsinh_bsinh` (`Papers/arxiv_2609_28121/BHyperbolic.lean`).
* **Proposition 5.1 (steady-state equilibrium current existence and uniqueness)**:
  * `DoyleFullerNewman.existsUnique_residualPotential_eq_zero`,
    `DoyleFullerNewman.CellParams.steadyResidualPotential_eq_zero_of_circuit_balance`
    (`Papers/arxiv_2609_28121/PotentialEquilibrium.lean`).
* **Section 6.1.2 (diffusion-limited current bounds and spatial electrolyte positivity)**:
  * `DoyleFullerNewman.CellParams.forall_omegaCell_elecConcProfile_nonneg_iff`,
    `DoyleFullerNewman.CellParams.forall_omegaCell_elecConcProfile_pos_iff`
    (`Papers/arxiv_2609_28121/PolynomialReduction.lean`).
* **Section 6.1.1 (discrete forward-Euler lithium mass conservation)**:
  * `DoyleFullerNewman.CellParams.eulerSolid_step_mass_conservation`,
    `DoyleFullerNewman.CellParams.eulerSolid_seq_mass_conservation`
    (`Papers/arxiv_2609_28121/CoupledScheme.lean`).

## Formalization Notes

The notes below record mathematical statement discrepancies and modeling clarifications identified
while formalizing S. Clain, M.C. Lucas, M.T. Malheiro, and C. M. Costa, *An efficient 0D-space
conservative and positivity preserving battery model* (`arXiv:2609.28121v1`, 2026-09-23; compiled
LaTeX source in the source archive). Each discrepancy cites the exact compiled source location,
provides a compiling Lean 4 counterexample on canonical carriers satisfying the standing physical
assumptions of the paper, and points to the sharp amended theorem.

---

### 1. Boundary Values $\beta \in \{0, 1\}$ in Global Bijectivity of $\mathrm{bsinh}(\cdot, \beta)$

* **Source location**: `secA_annexes.tex` (`arXiv:2609.28121v1`,
  Appendix A, Theorem A.2 and proof, lines 27–37; cf. Definition A.1 on line 4 and Section 2.4 on
  line 133 of `sec2_P2Dmodel.tex`).
* **Source statement**: For any $\beta \in [0, 1]$, the map $x \mapsto \mathrm{bsinh}(x, \beta)$ is
  stated to be a bijection from $\mathbb{R}$ onto $\mathbb{R}$, deduced from strict positivity of
  its derivative $\mathrm{bsinh}'(x, \beta) = \exp((2\beta - 1)x)[\beta \exp(x) + (1 - \beta)\exp(-x)] > 0$.
* **Note**: While $\mathrm{bsinh}'(x, \beta) > 0$ (and hence strict monotonicity and
  injectivity) holds on the full closed interval $\beta \in [0, 1]$, a strictly increasing real
  function need not be surjective onto $\mathbb{R}$. At the two endpoints:
  $$\mathrm{bsinh}(x, 0) = \frac{1 - \exp(-2x)}{2} < \frac{1}{2} \quad (\text{range } (-\infty, 1/2)),$$
  $$\mathrm{bsinh}(x, 1) = \frac{\exp(2x) - 1}{2} > -\frac{1}{2} \quad (\text{range } (-1/2, +\infty)),$$
  so neither map is surjective onto $\mathbb{R}$. Accordingly, the formalization narrows the
  bijectivity domain from $\beta \in [0, 1]$ to the exact maximal domain $\beta \in (0, 1)$.
* **Lean counterexamples**:
  * `Real.bsinh_zero_right_lt_half`, `Real.not_surjective_bsinh_zero`,
  * `Real.neg_half_lt_bsinh_one_right`, `Real.not_surjective_bsinh_one`,
  * `Real.not_forall_mem_Icc_bijective_bsinh` (`Papers/arxiv_2609_28121/BHyperbolic.lean`),
  * `DoyleFullerNewman.erratum1_bsinh_endpoint_nonbijective` (`Papers/arxiv_2609_28121/Benchmark.lean`).
* **Sharp amended theorems**:
  * `Real.strictMono_bsinh_of_mem_Icc`: strict monotonicity holds for all $\beta \in [0, 1]$.
  * `Real.bijective_bsinh_of_mem_Ioo` and `Real.bijective_bsinh_iff`: for arbitrary $\beta \in \mathbb{R}$,
    $x \mapsto \mathrm{bsinh}(x, \beta)$ is bijective on $\mathbb{R}$ if and only if
    $\beta \in (0, 1)$.

---

### 2. Asymmetric Cathode Butler–Volmer Inversion and Exchange-Amplitude Exponents

* **Source location**: `sec5_steady-state.tex` (`arXiv:2609.28121v1`,
  Section 5.2, lines 105–111 (the $\iota_n$ and $\iota_p$ definitions) and line 123; repeated in
  `sec6_numerical.tex`, Section 6.3, lines 125–128).
* **Source statement**:
  1. Eliminating $\eta_{en}$ and $\eta_{ep}$ from $I = +\iota_n\,\mathrm{bsinh}(f\eta_{en}/2, \alpha_n)$
     and $I = -\iota_p\,\mathrm{bsinh}(f\eta_{ep}/2, \alpha_p)$ into
     $\Phi_{cp} - \Phi_{cn} = U_{ep} + \eta_{ep} - U_{en} - \eta_{en} - R_{\mathrm{int}} I - \Delta_c$
     is written as
     $$g(I, R_{\mathrm{ext}}) = (R_{\mathrm{ext}} + R_{\mathrm{int}})I + \frac{2}{f}\left[\mathrm{arg\,bsinh}\left(\frac{I}{\iota_n}\right) + \mathrm{arg\,bsinh}\left(\frac{I}{\iota_p}\right)\right]$$
     with the transfer parameter omitted from $\mathrm{arg\,bsinh}$.
  2. The Section 5.2 definitions of $\iota_n$ and $\iota_p$ specify
     $\iota_k(\overline{c}_k, \overline{c}_{ek}) = 2 F A L_k a_k r_k (\overline{c}_{ek})^{\alpha_k} (\overline{c}_k (c_k^{\max} - \overline{c}_k))^{1 - \alpha_k}$.
* **Note**:
  1. Because $\mathrm{bsinh}(x, 1 - \beta) = -\mathrm{bsinh}(-x, \beta)$ (Proposition A.1),
     $\mathrm{bsinh}(\cdot, \alpha_p)$ is odd only when $\alpha_p = 1/2$. For general
     $\alpha_p \in (0, 1)$, solving $\mathrm{bsinh}(f\eta_{ep}/2, \alpha_p) = -I / \iota_p$ gives
     $$\eta_{ep} = \frac{2}{f}\mathrm{arg\,bsinh}\left(-\frac{I}{\iota_p}, \alpha_p\right) = -\frac{2}{f}\mathrm{arg\,bsinh}\left(\frac{I}{\iota_p}, 1 - \alpha_p\right),$$
     so the second inverse $b$-hyperbolic term in $\eta_{en} - \eta_{ep}$ carries parameter
     $1 - \alpha_p$ rather than $\alpha_p$, differing strictly whenever
     $\alpha_p \in (0, 1) \setminus \{1/2\}$ and $I \neq 0$.
  2. In Section 2.4 (`sec2_P2Dmodel.tex`, line 131) and Section 4.8 (`sec4_0Dmodel.tex`,
     lines 256–257), the volumetric exchange current density is
     $j_{ek}^0 = a_k F r_k c_k^{\alpha_k} c_{ek}^{1 - \alpha_k} (c_k^{\max} - c_k)^{1 - \alpha_k}$,
     whereas the Section 5.2 definitions of $\iota_n$ and $\iota_p$ transpose the exponents $\alpha_k$ and
     $1 - \alpha_k$ between $\overline{c}_k$ and $\overline{c}_{ek}$. Both formulas agree at the
     symmetric value $\alpha_k = 1/2$ used in Table 2, and differ when $\alpha_k \neq 1/2$ and
     $\overline{c}_k \neq \overline{c}_{ek}$.
* **Lean counterexamples**:
  * `Real.argBsinh_one_sub_ne_self` (`Papers/arxiv_2609_28121/BHyperbolic.lean`),
  * `DoyleFullerNewman.overpotential_diff_ne_unflipped_argBsinh`,
    `DoyleFullerNewman.CellParams.iotaNeg_ne_two_mul_exchangeCurrentVol`,
    `DoyleFullerNewman.CellParams.iotaPos_ne_two_mul_exchangeCurrentVol`
    (`Papers/arxiv_2609_28121/PotentialEquilibrium.lean`),
  * `DoyleFullerNewman.erratum2_table2Asymmetric_overpotential_and_iota_discrepancy` on the
    physically admissible Table 2 cell variant `DoyleFullerNewman.table2AsymmetricParams` with
    $(\alpha_n, \alpha_p) = (2/5, 3/5) \in (0, 1)^2$ (`Papers/arxiv_2609_28121/Benchmark.lean`).
* **Sharp amended theorems**:
  * `DoyleFullerNewman.overpotential_diff_of_bv_balance` and
    `DoyleFullerNewman.CellParams.steadyResidualPotential_eq_zero_of_circuit_balance` (exact
    elimination with parameter pair $(\alpha_n, 1 - \alpha_p)$),
  * `DoyleFullerNewman.existsUnique_residualPotential_eq_zero` (proved for arbitrary
    $(\beta_n, \beta_p) \in (0, 1)^2$, covering both $(\alpha_n, 1 - \alpha_p)$ and
    $(\alpha_n, \alpha_p)$),
  * `DoyleFullerNewman.CellParams.iotaNeg_eq_two_mul_exchangeCurrentVol_of_alphaNeg_eq_half` and
    `DoyleFullerNewman.CellParams.iotaPos_eq_two_mul_exchangeCurrentVol_of_alphaPos_eq_half`.

---

### 3. Collector-Subscript Interchange in Diffusion-Limited Current Prose

* **Source location**: `sec6_numerical.tex` (`arXiv:2609.28121v1`,
  Section 6.1.2, bullet items on lines 43–44 vs. displayed formula on line 51).
* **Source statement**: Line 43 states that in the discharge case ($I > 0$), $\hat{c}_{en,c}(I)$ is
  a decreasing function of intensity with upper limit $I_e^+ \ge 0$ satisfying
  $\hat{c}_{en,c}(I_e^+) = 0$ (producing negative concentration at the cathode collector for
  $I > I_e^+$), and line 44 states that in the charge case ($I < 0$), $\hat{c}_{ep,c}(I)$ is an
  increasing function of intensity with lower limit $I_e^- \le 0$ satisfying
  $\hat{c}_{en,c}(I_e^-) = 0$. Line 51 then displays
  $$I_e^- = \frac{c_e^0}{c_e^0 - \hat{c}_{en,c}(1)} < 0, \qquad I_e^+ = \frac{c_e^0}{c_e^0 - \hat{c}_{ep,c}(1)} > 0.$$
* **Note**: For every physically admissible cell parameter tuple ($t^+ < 1$, positive
  dimensions, porosities, diffusivities, and $c_e^0 > 0$), the affine collector concentrations
  satisfy
  $$\frac{d\hat{c}_{en,c}}{dI} > 0 \quad (\text{strictly increasing}), \qquad \frac{d\hat{c}_{ep,c}}{dI} < 0 \quad (\text{strictly decreasing}).$$
  Thus $\hat{c}_{en,c}(I) \ge c_e^0 > 0$ has no nonnegative root and vanishes at $I_e^- < 0$ (anode
  collector depletion under charging), whereas $\hat{c}_{ep,c}(I)$ vanishes at $I_e^+ > 0$ (cathode
  collector depletion under discharging). The displayed formulas on line 51 and the physical
  collector attributions in Section 6.1.2 and Section 7 (line 83) are accurate; only the subscripts
  on $\hat{c}_{en,c}$ and $\hat{c}_{ep,c}$ in the prose bullets on lines 43–44 are interchanged.
* **Lean counterexamples**:
  * `DoyleFullerNewman.CellParams.not_antitone_collectorElecNeg`,
    `DoyleFullerNewman.CellParams.not_monotone_collectorElecPos`,
    `DoyleFullerNewman.not_antitone_sampleCellParams_collectorElecNeg`,
    `DoyleFullerNewman.not_monotone_sampleCellParams_collectorElecPos`
    (`Papers/arxiv_2609_28121/PolynomialReduction.lean`),
  * `DoyleFullerNewman.erratum3_table2_collector_monotonicity_and_roots` on `table2Params`
    (`Papers/arxiv_2609_28121/Benchmark.lean`).
* **Sharp amended theorems**:
  * `DoyleFullerNewman.CellParams.strictMono_collectorElecNeg`,
    `DoyleFullerNewman.CellParams.strictAnti_collectorElecPos`,
  * `DoyleFullerNewman.CellParams.diffusionLimitNeg_neg`,
    `DoyleFullerNewman.CellParams.diffusionLimitPos_pos`,
  * `DoyleFullerNewman.CellParams.collectorElecNeg_diffusionLimitNeg`,
    `DoyleFullerNewman.CellParams.collectorElecPos_diffusionLimitPos`,
  * `DoyleFullerNewman.CellParams.forall_omegaCell_elecConcProfile_nonneg_iff` and
    `DoyleFullerNewman.CellParams.forall_omegaCell_elecConcProfile_pos_iff`.

---

### Modeling Scope Clarifications

* **Fixed-concentration setting in Proposition 5.1 (`Papers/arxiv_2609_28121/PotentialEquilibrium.lean`)**:
  In `DoyleFullerNewman.existsUnique_residualPotential_eq_zero`, the concentration-dependent
  quantities ($V_{00}$, $\Delta_c$, and the positive exchange amplitudes $\iota_n, \iota_p > 0$)
  are treated as fixed parameters independent of $I$, matching the fixed-concentration steady-state
  setting of Section 5.2 (Remark 9).
* **Open-endpoint dichotomy convergence (`Papers/arxiv_2609_28121/CoupledScheme.lean`)**:
  The dichotomy (bisection) convergence results for the discharge and charge algorithms are stated
  for a continuous residual on the half-open diffusion-limited intervals $[0, I_e^+)$ and
  $(I_e^-, 0]$, reflecting that the coupled logarithmic potential drop $\Delta_c(I)$ is undefined at
  the singular endpoints $I = I_e^\pm$.

---

### Minor Typographical Notes

* **Cathode electrolyte conductivity subscript (`sec4_0Dmodel.tex`, Section 4.6.1, line 137)**:
  the intermediate quadratic-plus-logarithmic cathode potential display writes $\sigma_{en}$ in the
  denominator, whereas the immediately following cathode potential-drop equation $\Delta_{ep}$
  (Section 4.6.1, line 143) and internal resistance $R_{\mathrm{int}}$
  (`sec5_steady-state.tex`, line 85) use the cathode electrolyte conductivity $\sigma_{ep}$
  (`DoyleFullerNewman.electrolyte_potential_pos_profile`).
* **Newton-step iterate subscript (`secA_annexes.tex`, Appendix A, lines 51 and 53)**: the
  denominator of the displayed Newton step omits the iterate subscript $p$ on $X_p$
  (`Real.bsinhNewtonStep`, `Real.bsinhNewtonStep_eq_mul`).
* **Illustrative milliamperes values (`sec6_numerical.tex`, Section 6.1.2, line 60)**: exact
  evaluation of line 51 on the rational Table 2 parameters (`sec7_simulations.tex`) yields
  $I_e^- = -21230324071 / 3147446737500\,\mathrm{A} \approx -6.75\,\mathrm{mA}$ and
  $I_e^+ = 21230324071 / 2106024297500\,\mathrm{A} \approx +10.08\,\mathrm{mA}$
  (`DoyleFullerNewman.table2Params_diffusionLimitNeg_eq`,
  `DoyleFullerNewman.table2Params_diffusionLimitPos_eq`), matching the Section 7 C-rate regimes
  (where halving diffusivity in Scenario HALF yields $I_e^+ \approx 5.04\,\mathrm{mA} \approx 4.2\mathrm{C}$,
  consistent with Section 7 line 72) rather than the illustrative text values $7.0\,\mathrm{mA}$ and
  $-7.7\,\mathrm{mA}$ on line 60.

## Source & Attribution

- **Title**: *An efficient 0D-space conservative and positivity preserving battery model*
- **Author(s)**: S. Clain, M.C. Lucas, M.T. Malheiro, C. M. Costa
- **Copyright**: Copyright © 2026 S. Clain, M.C. Lucas, M.T. Malheiro, C. M. Costa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28121 (`arXiv:2609.28121v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical model reduction, conservation laws, positivity bounds,
nonlinear equilibrium theory, time-discretized numerical algorithms, and benchmark diffusivity
scenarios of `arXiv:2609.28121v1` across Sections 1–8 and Appendix A:

1. **Asymmetric $b$-hyperbolic trigonometry and Butler–Volmer inversion (Section 2.4 & Appendix A)**:
   * Exponential definitions and hyperbolic factorizations of $\mathrm{bsinh}(x, \beta)$,
     $\mathrm{bcosh}(x, \beta)$, and $\chi(\eta) = 2\,\mathrm{bsinh}(f\eta / 2, \beta)$, recovering
     classical $\sinh$, $\cosh$, and $\mathrm{arsinh}$ at $\beta = 1/2$.
   * Reflection identities, derivatives, strict monotonicity on $\beta \in [0, 1]$, sharp global
     bijectivity onto $\mathbb{R}$ if and only if $\beta \in (0, 1)$, smooth inverse
     $\mathrm{arg\,bsinh}(y, \beta)$ with strictly positive derivative, and the exponential equation
     $X^{\alpha + 1} - 2y - X^{\alpha - 1} = 0$ ($\alpha = 2\beta - 1$) with its Newton step.
2. **P2D Doyle–Fuller–Newman conservation laws and spatial-radial averaging (Sections 2, 3 & 4.1)**:
   * Cell geometry $\Omega = \Omega_n \cup \Omega_s \cup \Omega_p$ and physical cell parameters
     `DoyleFullerNewman.CellParams` (`DoyleFullerNewman.CellParams.IsPhysical`).
   * Exact spherical radial averaging of solid-particle Fickian diffusion under zero-center and
     Butler–Volmer surface-flux boundary conditions ($a_k R_k = 3\varepsilon_k$), spatial interval
     averaging over $\Omega_n$ and $\Omega_p$, and global $\mathrm{Li}^+$ mass conservation
     $\varepsilon_n L_n \overline{c}_{en} + \varepsilon_s L_s \overline{c}_{es} + \varepsilon_p L_p \overline{c}_{ep} = M^0$.
   * Exact integral formulas for electronic currents and collector potentials via the step kernels
     $\lambda^u$ and $\lambda^\ell$, homogeneous Neumann electrolyte potential conditions at the
     current collectors, and reference-state Butler–Volmer exchange current identities.
   * Explicit $O((x_2 - x_1)^2)$ error bounds for midpoint, trapezoidal, nonlinear composition, and
     product averages on compact intervals $[x_1, x_2]$.
3. **Forced polynomial spatial profiles and diffusion-limited current bounds (Sections 4.2–4.8, 5.1 & 6.1.2)**:
   * Bidirectional differential-equation characterizations proving that spatially constant electrode
     Butler–Volmer rates and quasi-steady electrolyte diffusion uniquely force affine electronic and
     ionic currents, quadratic solid potentials, piecewise quadratic/affine electrolyte
     concentrations, and quadratic-plus-logarithmic electrolyte potentials.
   * Unique solvability and closed-form solution of the $3 \times 3$ linear conservation system for
     $(\hat{c}_{en}(I), \hat{c}_{es}(I), \hat{c}_{ep}(I))$ and interface/collector traces.
   * Explicit diffusion-limited current densities $I_e^- < 0 < I_e^+$ and exact equivalence:
     $$\bigl(\forall x \in [x_{cn}, x_{cp}],\; c_e(x, I) \ge 0\bigr) \iff I \in [I_e^-, I_e^+],$$
     $$\bigl(\forall x \in [x_{cn}, x_{cp}],\; c_e(x, I) > 0\bigr) \iff I \in (I_e^-, I_e^+).$$
4. **Macroscopic potential decomposition, steady-state solvability, and singular limits (Sections 5.2–5.4 & 6.2)**:
   * Telescopic derivation of $\Phi_{cp} - \Phi_{cn} = U_{ep} + \overline{\eta}_{ep} - U_{en} - \overline{\eta}_{en} - R_{\mathrm{int}} I - \Delta_c$
     and equivalence of the three-logarithm and single-logarithm expressions for $\Delta_c$.
   * Continuity, differentiability, strict decrease, coercive $\pm\infty$ limits, and global
     existence and uniqueness of the equilibrium intensity $\overline{I}$ solving
     $V_{\mathrm{res}}(\overline{I}, R_{\mathrm{ext}}) = 0$ for every $R_{\mathrm{ext}} \ge 0$.
   * Critical-state asymptotics ($g(I_0, R_{\mathrm{ext}}) \to +\infty$ and $\overline{I} \to 0$ as
     $\iota_n \to 0^+$ or $\iota_p \to 0^+$) and open-circuit charge/discharge target-intensity
     achievability via $R_{\mathrm{ext}} = V_0 / I_0$ vs. short-circuit clamping $I_{\mathrm{Max}}$.
5. **Time-discretized forward-Euler scheme, coupled single-step model, and dichotomy convergence (Sections 6.1.1 & 6.3)**:
   * Exact multi-step solid lithium mass conservation, step-wise electrolyte mass conservation, and
     explicit step-intensity solid capacity bounds for the forward-Euler discretization.
   * Coupled single-step residual $V_{\mathrm{res}}[k](I, R_{\mathrm{ext}})$, strict monotonicity
     and logarithmic blow-up $\Delta_c(I) \to \pm\infty$ as $I \to I_e^\pm$ when $t^+ < 1/2$,
     global uniqueness in the quasi-stationary ($\Delta t = 0$) limit, and iterate-wise spatial
     electrolyte positivity, $2^{-\ell}$ bracket contraction, root convergence, and finite-tolerance
     termination for the discharge and charge dichotomy algorithms.
6. **Table 2 lithium-ion cell benchmark and diffusivity scaling scenarios (Section 7)**:
   * Exact rational instantiation of Table 2 (`DoyleFullerNewman.table2Params`), linear homogeneity
     $I_e^\pm(\kappa D_e) = \kappa I_e^\pm(D_e)$ under uniform diffusivity scaling $\kappa > 0$, and
     formal verification of $5\mathrm{C}$ ($6\,\mathrm{mA}$) and $15\mathrm{C}$ ($18\,\mathrm{mA}$)
     eligibility and collector-depletion thresholds across Scenarios THREE ($\kappa = 3$), ONE
     ($\kappa = 1$), and HALF ($\kappa = 1/2$), together with steady-state equilibria and smooth
     spatially varying P2D field witnesses. (Simulated time-series plots in Figures 2–6 are
     captured analytically through these parameter bounds, regime theorems, and scheme invariants.)

## Section-to-Module Mapping

| Paper section | Source file | Lean module |
|:--- |:--- |:--- |
| §2.4 ($\chi_{ek}$ definition, Remark 3) & Appendix A ($b$-hyperbolic functions) | `sec2_P2Dmodel.tex`, `secA_annexes.tex` | `Papers/arxiv_2609_28121/BHyperbolic.lean` |
| §2, §3 & §4.1 (P2D equations, radial/spatial averaging, conservation, $O(h^2)$ quadrature bounds) | `sec2_P2Dmodel.tex`, `sec3_averageModel.tex`, `sec4_0Dmodel.tex` | `Papers/arxiv_2609_28121/AveragingP2D.lean` |
| §4.2–4.8, §5.1 & §6.1.2 (polynomial ODE reductions, $3 \times 3$ concentration system, $I_e^\pm$ positivity) | `sec4_0Dmodel.tex`, `sec5_steady-state.tex`, `sec6_numerical.tex` | `Papers/arxiv_2609_28121/PolynomialReduction.lean` |
| §5.2–5.4 & §6.2 ($R_{\mathrm{int}}$, $\Delta_c$, $V_{\mathrm{res}}$, Proposition 5.1, critical limits, target intensity) | `sec5_steady-state.tex`, `sec6_numerical.tex` | `Papers/arxiv_2609_28121/PotentialEquilibrium.lean` |
| §6.1.1 & §6.3 (forward-Euler conservation, coupled single-step model, dichotomy algorithm) | `sec6_numerical.tex` | `Papers/arxiv_2609_28121/CoupledScheme.lean` |
| §7 (Table 2 benchmark cell, Scenarios ONE/HALF/THREE, C-rate bounds, non-vacuity & formalization notes witnesses) | `sec7_simulations.tex`, `sec6_numerical.tex` | `Papers/arxiv_2609_28121/Benchmark.lean` |
