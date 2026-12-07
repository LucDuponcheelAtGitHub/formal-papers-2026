# Limits of the Inverse Scattering Problem (`arXiv:2608.13105v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **arXiv:2608.13105v1** (*Limits of the inverse
scattering problem*, Matvei Fedin, Kirill Gubarev, and Andrey Morozov) inside namespace
`Papers.arxiv_2608_13105`, verified strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

This formalization covers every mathematical definition, analytical theorem, exact and
perturbative scattering expansion, filtered-backprojection inversion identity,
critical-velocity threshold, hypothetical general relation test, evaluation metric, loss
functional, energy-scale diagnostic, and synthetic potential-field construction in the
compiled manuscript `Tomography.tex` (with the two included
PGFPlots coordinate files containing empirical plots only). Five local formula
discrepancies in `Tomography.tex` are formally disproved by counterexample and repaired
throughout the formalization; see [Formalization Notes](#formalization-notes). Pure CUDA/PyTorch training
experiments, RK4 numerical simulations, and prose-only discussion sections carry numerical
results rather than deductive theorems and are not asserted as axioms.

## Source & Attribution

- **Title**: *Limits of the inverse scattering problem*
- **Author(s)**: Matvei Fedin, Kirill Gubarev, Andrey Morozov
- **Copyright**: Copyright © 2026 Matvei Fedin, Kirill Gubarev, Andrey Morozov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13105 (`arXiv:2608.13105v1`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All public declarations live in `namespace Papers.arxiv_2608_13105` across the leaf modules under
`Papers/arxiv_2608_13105/`.

| Module | Paper Section(s) | Key Formalized Contents |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2608_13105/Defs.lean) | §§2, 3, 4.2, 5.1, 6, 7.1 | Chord geometry (`unitNormal`, `unitTangent`, `chordLength`, `chordEntry`, `chordExit`), launch frame (`launchPoint`, `launchVelocity`), `xrayTransform2D`, `vecRadonTransform`, `scalarFilteredBackprojection`, `vecFilteredBackprojection`, `vectorRayIntegral`, `infVectorRayIntegral`, `pinnedGreenOp`, `pertY1`/`pertT1`/`pertY2`/`pertT2`/`pertQ`/`pertP`, and `hypotheticalJInf`. |
| [RadonAndNewton.lean](Papers/arxiv_2608_13105/RadonAndNewton.lean) | §§2, 3, 3.1 | Equivalence of 2D unit-disk X-ray/vector ray integrals with planar Radon transforms, Fourier slice theorem, scalar/vector FBP inversion, potential gauge invariance (`conservativeForce_add_const`), dimensionless Newton ODE (`newton_rescaled_ode`), and infinite-speed asymptotic convergence (`tendsto_vectorRayIntegral_atTop`, full nonzero-force ODE witness `exists_newton_infinite_speed_witness`). |
| [Perturbation.lean](Papers/arxiv_2608_13105/Perturbation.lean) | §3.2 | Pinned Green-operator BVP and uniqueness (`ode_bvp_repr`, `pinnedGreenOp_unique`, `pertY1_bvp`, `pertY2_bvp`), `T²` expansion (`time_sq_expansion`), ODE source check & Note 1 (`pertY2Source_eq_ode_rhs`, `erratum_pertY2Source_coeff_counterexample`), initial-speed and time conditions (`pert_initial_velocity_expansion`, `pertT1_eq_arcLength_integral`, `pertT2_from_speed_cond`), and Taylor/compactness estimates. |
| [PerturbationInversion.lean](Papers/arxiv_2608_13105/PerturbationInversion.lean) | §3.2 | Effective reconstructed field `effectiveField`, linearized FBP expansion (`effectiveField_expansion`), first- and second-order single-speed iteration (`singleSpeed_first_iteration_cancel`, `secondOrder_iteration_cancel`), two- and three-speed extrapolations (`twoSpeed_extrapolation_error`, `threeSpeed_quadratic_extrapolation`), critical speed `criticalSpeed_eq_sqrt_two_div_mass`, and the footnote counterexample (`erratum_criticalSpeed_footnote_counterexample`). |
| [PerturbationExpansion.lean](Papers/arxiv_2608_13105/PerturbationExpansion.lean) | §3.2 | Main second-order expansion and coefficient-matching theorem `pert_Jv_expansion`, and full ODE/expansion non-vacuity witness `exists_pert_Jv_expansion_witness`. |
| [HarmonicOrbits.lean](Papers/arxiv_2608_13105/HarmonicOrbits.lean) | §4.1 | Harmonic force `harmonicForce`, energy condition `harmonic_energy_condition_iff`, closed-form shoot orbit and polar ellipse (`harmonicOrbit_polar_eq`), exit time/angle (`harmonicExitTime`, `harmonicExitAngle`), infinite-speed limit, low-speed two-to-one arc (`harmonicExitAngle_lowSpeed_image`, `harmonicExitAngle_lowSpeed_two_preimages`), high-speed bijection (`harmonicExitAngleExt_highSpeed_bijOn`), critical-speed formula and Note 2 (`harmonicExitAngle_critical_eq`, `harmonicExitAngle_critical_tendsto`, `erratum_harmonic_critical_limit_ne_zero`). |
| [HarmonicPotential.lean](Papers/arxiv_2608_13105/HarmonicPotential.lean) | §§4.2–4.3 | Infinite-speed integral (`harmonic_infVectorRayIntegral`), exact finite-speed chord orbit and traversal time `harmonicChordTime`, exact `harmonicExactJv`, `O(v⁻⁸)` expansion (`harmonicExactJv_series_bound`, `harmonicExactJv_order_two_tendsto`, `harmonicExactJv_order_four_tendsto`), Maclaurin series convergence (`iteratedDeriv_halfArcsin_eq`, `harmonic_series_converges_of_disc`, uniform convergence for `v > √2` in `harmonic_series_converges_above_critical`), and open-set divergence below `v_c = √2` (`harmonic_criticalVelocity_peak`, `harmonic_series_diverges_below_critical`). |
| [HarmonicPotentialInversion.lean](Papers/arxiv_2608_13105/HarmonicPotentialInversion.lean) | §4.3 | Polynomial/Chebyshev evaluation of `pinnedGreenOp` and `pertP`, proofs of `harmonic_pertQ_eq_zero`, `harmonic_pertG1_eq_zero`, `harmonic_pertP_eq`, `harmonic_pertG2_eq`, exact FBP of `J_∞³` (`vecFilteredBackprojection_harmonicJInf_cube`), inversion bound `harmonic_effectiveField_inversion_bound`, and single-iteration `O(v⁻⁸)` cancellation (`harmonic_single_iteration_cancel`). |
| [ConstantForce.lean](Papers/arxiv_2608_13105/ConstantForce.lean) | §5 | Exact constant-force trajectory, traversal time `constForceTime`, repaired `constForce_Jv_exact` (Note 3: `erratum_constForce_Jv_extra_factor`), repaired `y₁`/`Q`/`P` and `O(v⁻⁶)` series (`constForce_pertQ`, `constForce_pertP`, `constForce_Jv_series_bound`; Note 4: `erratum_constForce_series_coeffs`, `erratum_constForce_Jv_series_counterexample`), and fixed-length vs. global critical velocity (Note 5: `constForce_global_critical_velocity`, `erratum_constForce_critical_velocity_general`). |
| [GeneralJ.lean](Papers/arxiv_2608_13105/GeneralJ.lean) | §6 | Exact verification of `hypotheticalJInf` for harmonic (`harmonicOrbit_hypotheticalJInf`) and constant force (`constForce_hypotheticalJInf`), removable `0/0` denominator singularity witness (`constForce_hypotheticalJInf_singularity_witness`, `hypotheticalJInfUnrationalized`), exact counterexample $U(x,y) = -g_0 x + y^2$ (`generalPotential_hypotheticalJInf_counterexample`), and perturbative incompatibility for general potentials (`hypotheticalJInf_pert_compat_eq_zero`, `quadraticPotential_no_asymptotic_hypotheticalJInf`). |
| [MetricsAndFields.lean](Papers/arxiv_2608_13105/MetricsAndFields.lean) | §7, App. A | $256 \times 256$ launch grid, nondimensional `A / v₀²` invariance (`trajectory_nondim_scaling`), channels `D₁`–`D₃` (`measChannel1`–`measChannel3`), `amplitudeGrid`, inner disk $\Omega_{0.85}$ metrics (`relMAE`, `relL2`, `fieldGain`, `relRMS`, `fieldPearsonCorr`), DC-shift and scaling properties (`radon_amplitude_blindness`), `ffpmResBlock`, `ffpmGeneratorLoss`, `patchNCELoss_nonneg`, energy ratio `κ`, potential scales `potScale1`–`potScale5`, and accessibility partition `accessibleFraction_add_inaccessibleFraction`. |
| [SyntheticFields.lean](Papers/arxiv_2608_13105/SyntheticFields.lean) | App. B | RBF and Matérn Gaussian process covariance kernels and laws (`rbfField_gp_law`, `maternField_gp_law`), smooth `fourierPotential` and `gmmPotential`, Perlin quintic-fade partition of unity (`sum_perlinWeight`) and octave bounds (`abs_perlinPotential_le`), `C⁰` compact harmonic wells with non-`C¹` boundary witness (`not_differentiableAt_compactHarmonicPotential_boundary`), normalized anisotropic Gaussian wells (`anisoGaussianPotential`), and `tanh`-masked conservative pipeline (`contDiff_processedPotential`, `processedForce_eq`). |

## Reused Mathematical Infrastructure

The formalization builds directly on canonical shared definitions and theorems from
`Mathlib`, `TauCeti`, and `PaperLib`, including:

- `PaperLib.Analysis.RadonTransform.RealPlanar`
- `PaperLib.Analysis.RadonTransform.FilteredBackprojectionExt`
- `PaperLib.Analysis.Complex.HilbertTransform.Basic`
- `PaperLib.Analysis.Complex.HilbertTransform.ChebyshevWeight`
- `PaperLib.Statistics.Dependence.Correlation`
- `PaperLib.Statistics.GaussianProcess.Kernel`
- `PaperLib.Statistics.GaussianProcess.Calibration`
- `PaperLib.Analysis.Fourier.MaternSobolev`
- `PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian`

## Formalization Notes

Five local formula/parameter discrepancies in `Tomography.tex` (`arXiv:2608.13105v1`) are
documented below, witnessed by explicit counterexamples, and repaired in the downstream Lean
development, followed by two additional formalization notes on Eq. (6.1) (§6) and channel $D_2$
(§7.2):

1. **Second-order Green source factor and critical-speed footnote** (`Tomography.tex:499–504, 619`).
2. **Harmonic critical-speed tangential exit-angle limit** (`Tomography.tex:687`).
3. **Extra `v / g` factor in Eq. (5.8)** (`Tomography.tex:869–871`).
4. **Signs and $O(v^{-4})$ coefficients in Eq. (5.10)** (`Tomography.tex:883–892`).
5. **Fixed-length vs. global critical velocity in §5.2** (`Tomography.tex:898`).

This section records statement discrepancies identified while formalizing
`arXiv:2608.13105v1` (*Limits of the inverse scattering problem*, Matvei Fedin,
Kirill Gubarev, and Andrey Morozov; compiled source
`Tomography.tex`). All refutation theorems and
repaired statements below are formally verified in Lean 4 inside namespace
`Papers.arxiv_2608_13105` strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Second-Order Source Factor and Critical-Speed Footnote (§3.2)

- **Source location**: `Tomography.tex:499–504` (Eq. (3.18), specifically lines 501 and 503,
  immediately following Eq. (3.17) at `Tomography.tex:494–497`) and `Tomography.tex:619`
  (footnote in Section 3.2), `arXiv:2608.13105v1`.
- **Printed claims**:
  1. In Eq. (3.18) (`Tomography.tex:501, 503`), the Green-function solution for
     $\mathbf{y}_2(\chi)$ prints $2\frac{T_1}{L}\mathbf{F}_0(\eta)$ inside the integral instead of
     $2\frac{T_1}{T_0}\mathbf{F}_0(\eta) = 2\sqrt{\frac{\delta U}{m}}\frac{T_1}{L}\mathbf{F}_0(\eta)$
     as required by the second-order ODE Eq. (3.17) at `Tomography.tex:495`.
  2. In the footnote at `Tomography.tex:619`, the critical speed solving
     $\epsilon_c = \frac{\delta U}{m v^2} = \frac{1}{2}$ is printed as
     $\sqrt{2\delta U m}$ rather than $\sqrt{2\delta U / m}$.
- **Formal refutations**:
  - `Papers.arxiv_2608_13105.erratum_pertY2Source_coeff_counterexample` exhibits the
    explicit admissible instance $m = 1$, $\delta U = 4$, $L = 1$,
    $\mathbf{F} \equiv \boldsymbol{\tau}(0)$, where $T_0 = 1/2 \neq 1 = L$,
    $T_1 = -1/16$, $2 T_1 / T_0 \neq 2 T_1 / L$, and the printed source differs from
    the ODE source both pointwise and after applying `pinnedGreenOp` at $\chi = 1/2$.
  - `Papers.arxiv_2608_13105.erratum_criticalSpeed_footnote_counterexample` exhibits
    $\delta U = 1$, $m = 4$, where $\sqrt{2\delta U m} = \sqrt{8}$ gives
    $\epsilon = 1/32 \neq 1/2$, whereas $\sqrt{2\delta U / m} = \sqrt{1/2}$ satisfies
    $\epsilon = 1/2$.
- **Repaired formalization**:
  - `Papers.arxiv_2608_13105.pertY2Source` and `Papers.arxiv_2608_13105.pertY2` use
    `2 * pertT1 ... / pertZeroOrderTime m δU L`, proved to match the exact ODE right-hand
    side (`pertY2Source_eq_ode_rhs`), solve the pinned BVP (`pertY2_bvp`), and deliver the
    second-order expansion (`pert_Jv_expansion`).
  - `Papers.arxiv_2608_13105.criticalSpeed_eq_sqrt_two_div_mass` establishes
    $\epsilon = 1/2 \iff v = \sqrt{2\delta U / m}$ for $m, \delta U, v > 0$.

---

### 2. Critical-Speed Tangential Exit-Angle Limit for the Harmonic Potential (§4.1)

- **Source location**: `Tomography.tex:687` (Section 4.1,
  third bullet), `arXiv:2608.13105v1`.
- **Printed claim**: At the critical velocity $v = v_c = \sqrt{2}$, the exit angle is
  described as satisfying $\Phi \to 0$ as the injection angle approaches tangential
  incidence ($\alpha \to (\pi/2)^-$).
- **Discrepancy**: Substituting $v = \sqrt{2}$ into the exact scattering formula
  `Tomography.tex:673`, $\tan\Phi = \sin(2\alpha) / (-\cos(2\alpha) - 2/v^2)$, gives
  $\Phi(\sqrt{2}, \alpha) = \pi - \alpha$ for all $\alpha \in [0, \pi/2)$. Consequently,
  $\lim_{\alpha \to (\pi/2)^-} \Phi(\sqrt{2}, \alpha) = \pi/2 \neq 0$. (The limit
  $\Phi \to 0$ instead holds in the high-speed regime $v > \sqrt{2}$.)
- **Formal refutation**:
  - `Papers.arxiv_2608_13105.erratum_harmonic_critical_limit_ne_zero`.
- **Repaired formalization**:
  - `Papers.arxiv_2608_13105.harmonicExitAngle_critical_eq`
    ($\Phi(\sqrt{2}, \alpha) = \pi - \alpha$ on $[0, \pi/2)$),
  - `Papers.arxiv_2608_13105.harmonicExitAngle_critical_tendsto`
    ($\lim_{\alpha \to (\pi/2)^-} \Phi(\sqrt{2}, \alpha) = \pi/2$), and
  - `Papers.arxiv_2608_13105.harmonicExitAngle_highSpeed_tendsto`
    ($\lim_{\alpha \to (\pi/2)^-} \Phi(v, \alpha) = 0$ for $v > \sqrt{2}$).

---

### 3. Extra Factor in the Exact Constant-Force Ray Integral (§5.1)

- **Source location**: `Tomography.tex:869–871` (Section 5.1,
  Eq. (5.8)), `arXiv:2608.13105v1`.
- **Printed claim**: The exact constant-force vector ray integral is printed as
  $$\mathbf{J}_v(L) = \frac{\sqrt{2}\,v^2}{g}\sqrt{v^2 + L g_\parallel - \sqrt{(v^2 + L g_\parallel)^2 - g^2 L^2}}\;\frac{\mathbf{g}}{g}.$$
- **Discrepancy**: Because $T = \frac{\sqrt{2}}{g}\sqrt{v^2 + L g_\parallel - \sqrt{(v^2 + L g_\parallel)^2 - g^2 L^2}}$
  (`Tomography.tex:861`) and $\mathbf{J}_v(L) = v T\,\mathbf{g}$ (`Tomography.tex:865`),
  replacing $\mathbf{g}$ by $g \cdot (\mathbf{g}/g)$ cancels the $g^{-1}$ in $T$, leaving a
  scalar prefactor $\sqrt{2}\,v$, not $\sqrt{2}\,v^2 / g$. The printed formula carries an
  extra factor $v / g$ and diverges linearly like $v L (\mathbf{g}/g)$ rather than tending
  to $L\mathbf{g}$ as $v \to \infty$.
- **Formal refutations**:
  - `Papers.arxiv_2608_13105.constForce_Jv_printed_eq_mul` (proving the general factor
    `v / ‖g‖` between printed Eq. (5.8) and `vectorRayIntegral 1 v v_in v_out`), and
  - `Papers.arxiv_2608_13105.erratum_constForce_Jv_extra_factor` (explicit witness at
    $\mathbf{g} = \boldsymbol{\tau} = (1, 0)$, $L = 2$, $v = 2$).
- **Repaired formalization**:
  - `Papers.arxiv_2608_13105.constForce_Jv_exact` (with prefactor $\sqrt{2}\,v$) and
  - `Papers.arxiv_2608_13105.constForce_Jv_tendsto_atTop` ($\lim_{v\to\infty}\mathbf{J}_v(L) = L\mathbf{g}$).

---

### 4. Signs and Coefficients in the Constant-Force Perturbative Expansion (§5.2)

- **Source location**: `Tomography.tex:883–892` (Section 5.2,
  Eq. (5.10) and following paragraph), `arXiv:2608.13105v1`.
- **Printed claims** (with $m = \delta U = 1$):
  1. `Tomography.tex:892` states $\mathbf{y}_1(s) = \frac{1}{2} s(L - s)\,\mathbf{g}$.
  2. `Tomography.tex:883, 890, 892` state $\mathbf{Q}[\mathbf{F}] (L) = +\frac{L^2}{2} g_\parallel \mathbf{g}$
     (with a sign flip at the end of line 892 when evaluating $-\frac{\mathbf{J}_\infty}{L}\int_0^L (L-u) g_\parallel\,du$).
  3. `Tomography.tex:884` prints the $v^{-4}$ coefficient in Eq. (5.10) as
     $\frac{L^3}{8 v^4}(3 g_\parallel^2 - g_\perp^2)\,\mathbf{g}$.
- **Discrepancies**:
  1. The pinned BVP gives $\mathbf{y}_1(s/L) = -\frac{1}{2} s(L - s)\,\mathbf{g} = \frac{1}{2} s(s - L)\,\mathbf{g}$.
  2. Both the exact expansion of `constForce_Jv_exact` and `pertQ` give
     $\mathbf{Q}[\mathbf{F}] (L) = -\frac{L^2}{2} g_\parallel \mathbf{g}$.
  3. Both the exact $v^{-2}$ expansion of `constForce_Jv_exact` and `pertP` give
     $\mathbf{P}[\mathbf{F}] (L) = +\frac{L^3}{8}(4 g_\parallel^2 + g_\perp^2)\,\mathbf{g}$,
     so the $v^{-4}$ coefficient is $+\frac{L^3}{8}(4 g_\parallel^2 + g_\perp^2)\,\mathbf{g}$.
- **Formal refutations**:
  - `Papers.arxiv_2608_13105.erratum_constForce_pertY1_sign`,
  - `Papers.arxiv_2608_13105.erratum_constForce_pertQ_sign`,
  - `Papers.arxiv_2608_13105.erratum_constForce_series_coeffs`, and
  - `Papers.arxiv_2608_13105.erratum_constForce_Jv_series_counterexample` (explicit
    witness at $L = 2, v = 2$ for both parallel and perpendicular field orientations).
- **Repaired formalization**:
  - `constForce_pertY1`, `constForce_pertY1_neg_form`, `constForce_pertQ`,
    `constForce_pertT2`, `constForce_pertP`, `constForce_Jv_series_bound`,
    `constForce_Jv_series_expansion`, `constForce_Jv_order_two_tendsto`, and
    `constForce_Jv_order_four_tendsto`.

---

### 5. Fixed-Length vs. Global Critical Velocity for Constant Force (§5.2)

- **Source location**: `Tomography.tex:898` (Section 5.2),
  `arXiv:2608.13105v1`.
- **Printed claim**: States that maximizing $\sqrt{L(g - g_\parallel)}$ over all chords
  $(\rho, \theta)$ gives $v_c = \max_{\rho,\theta}\sqrt{L(g - g_\parallel)} = \sqrt{2 L g}$.
- **Discrepancy**: Here $L = L(\rho) = 2\sqrt{1 - \rho^2}$ varies with $\rho \in [-1, 1]$
  and attains its maximum $L(0) = 2$ along unit-disk diameters. Thus $\sqrt{2 L g}$ is the
  maximum over $\theta$ at a *fixed* chord length $L$, whereas the global critical velocity
  over all chords in the unit disk is
  $$v_c = \max_{|\rho|\le 1,\,\theta} \sqrt{L(\rho)(g - g_\parallel)} = 2\sqrt{g}.$$
  For any $0 < L < 2$ and any speed $\sqrt{2 L g} < v < 2\sqrt{g}$, the diameter along
  $\boldsymbol{\tau}(\theta) = -g^{-1}\mathbf{g}$ has strictly negative discriminant
  $(v^2 + L(0) g_\parallel)^2 - g^2 L(0)^2 < 0$.
- **Formal refutations**:
  - `Papers.arxiv_2608_13105.erratum_constForce_critical_velocity_general` (every
    $\mathbf{g} \neq \mathbf{0}$ and $0 < v < 2\sqrt{\|\mathbf{g}\|}$ fails the diameter
    discriminant condition), and
  - `Papers.arxiv_2608_13105.erratum_constForce_critical_velocity_counterexample`
    (explicit witness $\mathbf{g} = (1, 0)$, $\rho_1 = \sqrt{3}/2$, $L(\rho_1) = 1$,
    $v = \sqrt{3} \in (\sqrt{2}, 2)$).
- **Repaired formalization**:
  - `constForce_fixed_length_max_vel`, `constForce_global_critical_velocity`, and
    `constForce_uniform_discriminant_pos` ($v > 2\sqrt{\|\mathbf{g}\|}$ guarantees positive
    discriminant uniformly on all unit-disk chords).

### Formalization Note on Removable $0/0$ Singularity in Eq. (6.1) (§6)

In `Tomography.tex:903–909`, Eq. (6.1) expresses $\mathbf{J}_\infty$
via a rationalized fraction whose denominator
$\sqrt{4 - (\mathbf{J}_v\cdot\mathbf{n})^2/v^4} - \mathbf{J}_v\cdot\boldsymbol{\tau}/v^2$
and numerator $2(1 - \|\mathbf{J}_v\|^2/(4v^4))$ simultaneously vanish along certain forward-forced
chords (a removable $0/0$ singularity). In `GeneralJ.lean`,
`hypotheticalJInf_eq_hypotheticalJInfUnrationalized` cancels the conjugate factor away from the
vanishing denominator, `constForce_hypotheticalJInfUnrationalized` recovers $\mathbf{J}_\infty$ on
the full discriminant domain $v^2 > L(\|\mathbf{g}\| - g_\parallel)$, and
`constForce_hypotheticalJInf_singularity_witness` exhibits the exact singular point ($L = 4$,
$\mathbf{g} = \boldsymbol{\tau} = \mathbf{e}_1$, $v = 1$) where totalized division returns $0$ for
`hypotheticalJInf` while `hypotheticalJInfUnrationalized` returns $\mathbf{J}_\infty = 4\mathbf{e}_1$.

### Formalization Note on Energy Conservation in Channel $D_2$ (§7.2)

In `Tomography.tex:993`, the manuscript notes that under conservative scattering the
boundary value of the potential relates to channel $D_2 = \mathrm{clip}_{[-1,1]}(2\|\mathbf{V}\|/v_0 - 1)$,
giving $D_2$ little information content. In `MetricsAndFields.lean`,
`measChannel2_of_energy_conservation` establishes the exact general expression in terms of
$U(\mathbf{x}_{\mathrm{in}}) - U(\mathbf{x}_{\mathrm{out}})$, and
`measChannel2_eq_one_of_energy_const` shows that when $U$ is constant on the boundary,
$\|\mathbf{V}\| = v_0$ and $D_2 \equiv 1$ identically.

## Verification

From the repository root, the full formalization can be built, linted, and audited for
module hygiene and axiom usage via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_13105'
lake exe axioms --root Papers
```
