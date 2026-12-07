# Formalization of `arXiv:2606.15803v1`: Quantum Vortex in a Fluid Flow

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records three verified algebraic and sign discrepancies identified while formalizing S. V. Talalov, *Quantum vortex in a fluid flow: negative effective mass and a novel mechanism for turbulence formation*, `arXiv:2606.15803v1` (`Talalov_14_June_26.tex`). Each discrepancy is accompanied by a formal witness and an adjusted formulation proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2606_15803/`.

---

### 1. Poisson Bracket Sign for `(p_i, q_j)` vs. Hamiltonian Flow (`Talalov_14_June_26.tex`, line 261)

- **Printed statement (`Talalov_14_June_26.tex`, lines 261–285)**:
  The paper specifies the nonzero Poisson brackets
  $$\{p_i, q_j\} = \delta_{ij} \quad (i, j = x, y, z), \qquad \{\varpi, \chi\} = \frac{1}{\mathcal{E}_0 t_0},$$
  together with the conditional Hamiltonian (Eq. (10), line 268)
  $$H^\# = \frac{\boldsymbol{p}^2}{2\mu_0} + \frac{\mathcal{E}_0 \omega}{2}(\varpi^2 + \chi^2)$$
  and flow formulas (lines 276 and 285):
  $$e^{-t^\#\{H^\#, \dots\}}\chi(0) = \chi(t^\#) = \frac{\Delta R}{R_f}\cos\left(\phi_0 + \frac{\omega t^\#}{t_0}\right), \qquad \boldsymbol{q}(t^\#) = \boldsymbol{q}(0) + \frac{\boldsymbol{p}}{\mu_0}\,t^\#.$$
- **Note**:
  Under the evolution convention $\frac{df}{dt^\#} = -\{H^\#, f\} = \{f, H^\#\}$, the printed oscillator bracket $\{\varpi, \chi\} = 1 / (\mathcal{E}_0 t_0)$ yields $\frac{d\chi}{dt^\#} = -\frac{\omega}{t_0}\varpi$ and $\frac{d\varpi}{dt^\#} = +\frac{\omega}{t_0}\chi$, matching $\chi(t^\#)$. However, under the same convention, $\{p_i, q_j\} = \delta_{ij}$ gives $\{q_j, H^\#\} = -p_j / \mu_0$, producing backward spatial drift $\boldsymbol{q}(t^\#) = \boldsymbol{q}(0) - \frac{\boldsymbol{p}}{\mu_0}t^\#$ whenever $\boldsymbol{p} \neq 0$, opposite in sign to line 285.
- **Formalized check and adjustment (`Papers/arxiv_2606_15803/ClassicalModel.lean`)**:
  - `Papers.arxiv_2606_15803.erratum_printed_poisson_bracket_sign_contradicts_flow`: proves that for *any* symplectic form on `PhaseSpace` satisfying $\{p_i, q_j\} = \delta_{ij}$ and vanishing cross brackets $\{\varpi, q_j\} = \{\chi, q_j\} = 0$, $\{q_j, H^\#\} = -p_j / \mu_0 \neq p_j / \mu_0$ whenever $p_j \neq 0$.
  - `Papers.arxiv_2606_15803.erratum_printed_sign_counterexample_on_sampleMedium`: exhibits the explicit symplectic form `printedSignSymplecticForm` on `sampleMedium` satisfying all printed brackets and evolving `((0, (1, 0, 0)), (0, 0))` to $q_0(1) = -1/500000 \neq 1/500000$.
  - **Formalization**: `vortexSymplecticForm` sets $\{q_j, p_i\} = \delta_{ji}$ (i.e., $\{p_i, q_j\} = -\delta_{ij}$) while keeping $\{\varpi, \chi\} = 1 / (\mathcal{E}_0 t_0)$, verified by `poissonBracket_q_p`, `poissonBracket_p_q`, `poissonBracket_varpi_chi`, `hasDerivAt_hamiltonianFlow`, and `conditionalHamiltonian_conserved_along_flow` to reproduce both the oscillator rotation and forward drift $\boldsymbol{q}(t^\#) = \boldsymbol{q}(0) + \frac{\boldsymbol{p}}{\mu_0} t^\#$.

---

### 2. Missing Factor of `2` in Eq. (13) and Eq. (22) (`Talalov_14_June_26.tex`, lines 331 and 462)

- **Printed statements (`Talalov_14_June_26.tex`, lines 317–464)**:
  - Eq. (12) (lines 317–318): $\hat{\chi} = \sigma_{\mathrm{ph}} \frac{\hat{b} + \hat{b}^+}{\sqrt{2}}$, $\hat{\varpi} = \sigma_{\mathrm{ph}} \frac{\hat{b} - \hat{b}^+}{i\sqrt{2}}$, with $[\hat{b}, \hat{b}^+] = \hat{I}_b$ and $\sigma_{\mathrm{ph}} = \sqrt{\hbar / (\mathcal{E}_0 t_0)}$.
  - Eq. (13) (line 331): replaces $1 + \varpi^2 + \chi^2$ by $\hat{I} + \sigma_{\mathrm{ph}}^2 (\hat{b}^+ \hat{b} + 1/2)$, leading to $1 + \sigma_{\mathrm{ph}}^2(n + 1/2)$ in Eq. (16) (line 366) and $R_n^2 = R_f^2(1 + \sigma_{\mathrm{ph}}^2(n + 1/2))$ in Eq. (21) (line 455).
  - Eq. (17) (line 378): $E^\#_{m,n}(p) = \frac{p_\hbar^2}{2\mu_0}(\kappa^2 + (\zeta_m^{(0)})^2) + \frac{\hbar\omega}{t_0}(n + 1/2)$.
  - Eq. (21) and Eq. (22) (lines 455 and 462): define $E_{m,n}(p) = \frac{t_0 |\Gamma_{m,n}(p)|}{4\pi R_n^2} E^\#_{m,n}(p) = E_\hbar \mathcal{E}_{m,n}(\kappa, \kappa_0)$ and print $\mathcal{E}_{m,n}(\kappa, \kappa_0)$ with numerator factor $\omega(n + 1/2) + \sigma_{\mathrm{ph}}^2(\kappa^2 + (\zeta_m^{(0)})^2)$.
- **Note**:
  1. From Eq. (12) and $[\hat{b}, \hat{b}^+] = \hat{I}_b$, the squared oscillator operators satisfy
     $$\hat{\chi}^2 + \hat{\varpi}^2 = \sigma_{\mathrm{ph}}^2 (\hat{b}\hat{b}^+ + \hat{b}^+\hat{b}) = 2\sigma_{\mathrm{ph}}^2\left(\hat{b}^+ \hat{b} + \frac{1}{2}\right),$$
     which differs from the printed expression $\sigma_{\mathrm{ph}}^2(\hat{b}^+\hat{b} + 1/2)$ in Eq. (13) by a factor of `2` (and hence replaces $\sigma_{\mathrm{ph}}^2$ by $2\sigma_{\mathrm{ph}}^2$ in $1 + \sigma_{\mathrm{ph}}^2(n + 1/2)$ throughout Eq. (16) and $R_n^2$ if propagated from Eq. (12)).
  2. Even keeping the printed Eq. (16) (`circulationEigenvalue`) and $R_n^2 = R_f^2(1 + \sigma_{\mathrm{ph}}^2(n + 1/2))$ (`quantizedRadiusSq`) fixed, the identity $t_0 = 2 R_0 / v_0$ and $\sigma_{\mathrm{ph}}^2 = \hbar / (\mu_0 v_0^2 t_0) = \hbar / (2\mu_0 v_0 R_0)$ gives $\frac{p_\hbar^2}{2\mu_0} = \frac{\hbar}{t_0}(2\sigma_{\mathrm{ph}}^2)$. Consequently, substituting Eq. (16) and Eq. (17) directly into Eq. (21) produces the numerator factor
     $$\omega\left(n + \frac{1}{2}\right) + 2\sigma_{\mathrm{ph}}^2\left(\kappa^2 + (\zeta_m^{(0)})^2\right)$$
     rather than $\omega(n + 1/2) + \sigma_{\mathrm{ph}}^2(\kappa^2 + (\zeta_m^{(0)})^2)$ as written in Eq. (22).
- **Formalized check and adjustment (`Papers/arxiv_2606_15803/{Defs,Quantization,StationaryPoints,PairTurbulence}.lean`)**:
  - `Papers.arxiv_2606_15803.quantizedChiCLM_sq_sub_quantizedVarpiAuxCLM_sq` and `erratum_oscillator_factor_two_discrepancy`: prove on Schwartz space $\mathcal{S}(\mathbb{R}, \mathbb{R})$ that $(\hat{\chi}^2 + \hat{\varpi}^2)|n\rangle = 2\sigma_{\mathrm{ph}}^2(n + 1/2)|n\rangle \neq \sigma_{\mathrm{ph}}^2(n + 1/2)|n\rangle$ whenever $\sigma_{\mathrm{ph}} \neq 0$.
  - `Papers.arxiv_2606_15803.restored_energy_eq_repairedTrueEnergy`, `repairedTrueEnergy_sub_trueEnergy_pos`, and `erratum_trueEnergy_factor_two_counterexample`: prove that Eq. (21) evaluates exactly to `repairedTrueEnergy` (with $2\sigma_{\mathrm{ph}}^2$ in the numerator while retaining the printed denominator `1 + σ_ph² (n + 1/2)`), which strictly exceeds the printed `trueEnergy` for all `PipeMedium` and $m \ge 1$ (certified concretely on `sampleMedium` at $m = 1, n = 0, p = p_0 = 0$).
  - **Formalization**: `repairedDimensionlessEnergy` and `repairedTrueEnergy` restore the factor of `2` in Eq. (22), while the unified four-parameter family `energyModel` in `StationaryPoints.lean` and `PairTurbulence.lean` proves all downstream stationary-point, effective-mass, and pair-limit theorems simultaneously for both `dimensionlessEnergy` (`trueEnergy`) and `repairedDimensionlessEnergy` (`repairedTrueEnergy`) as well as the uniform $\sigma_{\mathrm{ph}}^2 \mapsto 2\sigma_{\mathrm{ph}}^2$ substitution (`energyModel A (2 * σ_ph²) ...`).

---

### 3. Factor `4π` vs. `4π²` and Omitted Absolute Value in Eq. (29) (`Talalov_14_June_26.tex`, line 658)

- **Printed statement (`Talalov_14_June_26.tex`, lines 647–659)**:
  Combining Eq. (26) (line 591), `p_ℏ = ℏ / R₀` (line 373), `E_ℏ = ℏ² / (4 π M₀ Rf²)` (line 457), `M₀ = π ϱ₀ Rf² R₀` (line 371), and Eq. (28) (`v_min max |M^(+)_eff + M^(-)_eff| ≃ ℏ / R₀`, line 647), Eq. (29) (line 658) writes:
  $$\mathsf{Re}_q \equiv \frac{\varrho_0 v R_f^4}{\hbar} \ge \frac{[\mathcal{E}^{(III)}(\kappa_c)]^2}{4\pi \mathcal{E}^{(IV)}(\kappa_c)} \equiv \mathfrak{R}_q^c.$$
- **Note**:
  Substituting `M₀ = π ϱ₀ Rf² R₀` into `E_ℏ` gives $\frac{p_\hbar^2}{E_\hbar} = \frac{4\pi^2 \varrho_0 R_f^4}{R_0}$ (`momentumScale_sq_div_quantumEnergyScale`). Together with the magnitude in Eq. (28), the pair velocity threshold $v \cdot \frac{p_\hbar^2}{E_\hbar} \frac{|c_4|}{c_3^2} \ge \frac{\hbar}{R_0}$ (where $c_3 = \mathcal{E}^{(III)}(\kappa_c)$ and $c_4 = \mathcal{E}^{(IV)}(\kappa_c)$) is algebraically equivalent (`quantumReynolds_ge_corrected_iff`) to
  $$\mathsf{Re}_q = \frac{\varrho_0 v R_f^4}{\hbar} \ge \frac{c_3^2}{4\pi^2 |c_4|}.$$
  The printed ratio `c₃² / (4 π c₄)` in Eq. (29) omits one factor of $\pi$ in the denominator (`4π` instead of `4π²`) and drops the absolute value `|c₄|` arising from Eq. (28). At every physical inflection point of `energyModel` (`0 < A, B, D, z`, including both upper `Δ₁ > 0` and lower `Δ₁ < 0` double-root bifurcations, proved in `fourthDeriv_energyModel_pos_of_upper_inflection` and `fourthDeriv_energyModel_pos_of_lower_inflection`), `c₄ > 0` holds unconditionally (so `|c₄| = c₄`), meaning on physical parameters Eq. (29) misses the factor of $\pi$ (`4π` vs. `4π²`) while omitting `|·|` leaves the formal algebraic quotient unsigned for general nonzero `c₄` (verified for both cases in `erratum_criterion_pi_and_abs_discrepancy`).
- **Formalized check and adjustment (`Papers/arxiv_2606_15803/PairTurbulence.lean`)**:
  - `Papers.arxiv_2606_15803.erratum_criterion_pi_and_abs_discrepancy`: proves that whenever $c_3 \neq 0$, $c_4 \neq 0$, and $v_{\min} \cdot \mathrm{pairMassLimit}\,P\,c_3\,c_4 = \hbar / R_0$, $\mathsf{Re}_q(v_{\min}) = c_3^2 / (4\pi^2 |c_4|) \neq c_3^2 / (4\pi c_4)$, and when $c_4 > 0$, every flow velocity $v \in (v_{\min}, \pi v_{\min})$ satisfies both the derived threshold and corrected criterion while failing printed Eq. (29).
  - `Papers.arxiv_2606_15803.erratum_criterion_counterexample_on_sampleMedium`: constructs an explicit physical witness on `sampleMedium` at its critical inflection point $(\kappa_{0,c}, \kappa_c)$ with $\kappa_{0,c} \in (3, 12)$, $c_3 > 0$, $c_4 > 0$, and $v = 2 v_{\min}$ that satisfies the derived pair bound and corrected Reynolds threshold while violating Eq. (29).
  - **Formalization**: `correctedCriticalReynoldsRatio c₃ c₄ := c₃ ^ 2 / (4 * π ^ 2 * |c₄|)` with equivalence `quantumReynolds_ge_corrected_iff`.

## Source & Attribution

- **Title**: *Quantum vortex in a fluid flow: negative effective mass and a novel mechanism for turbulence formation*
- **Author(s)**: S. V. Talalov
- **Copyright**: Copyright © 2026 S. V. Talalov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.15803 (`arXiv:2606.15803v1`); arXiv physics.flu-dyn (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All definitions, mathematical results, parameter certifications, formalization notes checks, and adjustments from Sections 1–5 of `Talalov_14_June_26.tex` (`arXiv:2606.15803v1`) are formalized in Lean 4 inside `namespace Papers.arxiv_2606_15803` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three minor algebraic/sign discrepancies in the compiled preprint (`{p_i, q_j}` Poisson bracket sign, factor of `2` in Eq. (13) and Eq. (22), and `4π` vs. `4π²|c₄|` in Eq. (29)) are verified via concrete standard-Lean-axiom witnesses and documented in `## Formalization Notes`. All downstream stationary-point, effective-mass, pair-limit, and Reynolds-criterion results are proved uniformly across both the printed and repaired energy formulas via `energyModel`. Note that `schwartz_heisenberg_uncertainty` is proved on real-valued Schwartz functions $\mathcal{S}(\mathbb{R}, \mathbb{R})$ (whose mean momentum vanishes), and `criticalReynoldsInf` is defined abstractly via `sInf` over an arbitrary critical-Reynolds family (instantiated with `correctedCriticalReynoldsRatio` in `criticalReynoldsInf_corrected_nonneg`). Visual heuristic remarks regarding Figure 4 monotonicity at `p_c` and general heuristic physics discussion in Section 5 remain prose commentary in the source, while all mathematical formulas and regimes across Figures 1–5 are formalized.

## Module Structure

- [`Papers/arxiv_2606_15803.lean`](Papers/arxiv_2606_15803/) — Root export module re-exporting all submodules.
- [`Papers/arxiv_2606_15803/Defs.lean`](Papers/arxiv_2606_15803/Defs.lean) — `PipeMedium` parameters, pipe domain `D₃` and wall, physical/quantum scales (`t₀`, `ℰ₀`, `M₀`, `p_ℏ`, `E_ℏ`, `v_ℏ`, `σ_ph`), LIA equation RHS (Eq. (3)), exact helical-circular solution (Eq. (4)), oscillator coordinates, conditional Hamiltonian (Eq. (10)), circulation and energy spectra (printed and repaired), inverse effective mass (Eq. (23)), critical Reynolds ratios (Eq. (29)), and concrete witness `sampleMedium`.
- [`Papers/arxiv_2606_15803/ClassicalModel.lean`](Papers/arxiv_2606_15803/ClassicalModel.lean) — Section 1 verification of the exact LIA solution, pipe containment, Biot–Savart canonical momentum integral (Eq. (5), Eq. (7)), oscillator constraint (Eq. (9)), `TauCeti.SymplecticForm` phase space, Poisson brackets, Hamiltonian flow and conservation, comparison with LIA drift, and Note 1 check and adjustment.
- [`Papers/arxiv_2606_15803/Quantization.lean`](Papers/arxiv_2606_15803/Quantization.lean) — Section 2 Fock ladder operators (Eq. (12)), operator identity `χ̂² + ϖ̂² = 2 σ_ph² (b⁺ b + 1/2)` on Schwartz space, `L²` harmonic oscillator (`TauCeti.harmonicOscillator1D`), globally `C^∞` cylindrical Bessel eigenmodes with Dirichlet boundary vanishing (Eq. (15)), 2D/3D `TauCeti.laplacian` eigenproblems, circulation and energy spectral problems (Eq. (13), Eq. (14), Eq. (16), Eq. (17)), real-time restoration (Eq. (19), Eq. (21), Eq. (22)), Note 2 checks, and Marchenko–Parshin positivity at `p = p₀ = 0`.
- [`Papers/arxiv_2606_15803/StationaryPoints.lean`](Papers/arxiv_2606_15803/StationaryPoints.lean) — Section 3 unified energy family `energyModel`, stationary cubic reduction (`stationaryCubic`), Cardano discriminant bridge (`cardanoDiscr`), effective mass signs at the three stationary roots (`r₁ < r₂ < r₃` with `M_eff⁻¹(r₂) < 0`), unique-root (`P.discr < 0`) and upper/lower/triple-root bifurcation regimes (`P.discr = 0`), velocity branches (Eq. (24), Eq. (25)), tight Bessel zero enclosure `2 < ζ^{(0)}_1 < 5/2`, and parameter-regime certifications for `ω = 10⁻⁹` (Figs. 2–3) and `ω = 10⁻³` (Fig. 5).
- [`Papers/arxiv_2606_15803/PairTurbulence.lean`](Papers/arxiv_2606_15803/PairTurbulence.lean) — Sections 4–5 fourth-order Taylor pair effective-mass limit (Eq. (26)), opposite-sign pair existence around upper/lower inflection points, positivity of `c_4` at both upper and lower double-root bifurcations, Schwartz Heisenberg uncertainty and pair velocity threshold (Eq. (27), the unnumbered velocity lower bound in Section 4, Eq. (28)), corrected quantum Reynolds criterion and Note 3 checks (Eq. (29)), multi-vortex tensor and Fock spaces (the Fock-space equation in Section 5), tensorial effective mass, and critical Reynolds infimum.
- [Formalization Notes](#formalization-notes) — Detailed documentation of the three verified source discrepancies, standard-Lean-axiom witnesses, and adjustments.

## Reused Upstream Carriers

- `EuclideanSpace ℝ (Fin 3)`, `crossProduct`, and `MeasureTheory.integral` (`Mathlib`).
- `TauCeti.SymplecticForm`, `TauCeti.stdSymplecticForm`, `hamiltonianVectorField`, and `poissonBracket` (`TauCeti.Geometry.Symplectic`).
- `TauCeti.hermiteAnnihilationCLM`, `hermiteCreationCLM`, `hermiteOscillatorCLM`, `hermiteFunctionLp`, and `harmonicOscillator1D` (`TauCeti.Analysis.SpecialFunctions.Hermite`, `PaperLib.Analysis.UnboundedOperator.HarmonicOscillator1D`).
- `TauCeti.laplacian` (`TauCeti.Analysis.InnerProductSpace.Laplacian.Basic`).
- `Real.besselJ`, `Real.besselJZero`, and `Real.besselJ_zero_ode` (`PaperLib.Analysis.RadonTransform.BesselZero`).
- `Cubic ℝ`, `Cubic.discr`, and `Cubic.realRoot1`/`2`/`3` (`Mathlib.Algebra.CubicDiscriminant`, `PaperLib.Analysis.Polynomial.CubicRoots.Basic`).
- `PiTensorProduct` Hilbert tensor products and `lp` direct-sum Fock space (`PaperLib.Analysis.InnerProductSpace.PiTensorProduct`, `Mathlib.Analysis.InnerProductSpace.l2Space`).
