# Electromagnetic Characterization of Magnetic Ring: Case of Circular Cross-Section Shape

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the two-dimensional analytical electromagnetic model of a toroidal magnetic ring with circular cross-section from `arXiv:2606.18270v1`.

## Formalization Notes

The notes below record mathematical discrepancies and modeling details identified during the Lean 4 formalization of:

* Taha El Hajji, Lars Sjöberg, *Electromagnetic Characterization of Magnetic Ring: Case of Circular Cross-Section Shape*, `arXiv:2606.18270v1` (`main.tex`).

### 1. Circuit Admittance Separation of Hysteresis and Eddy-Current Losses (`main.tex`, Section 4.7, Eq. (28) and Table 1)

* **Compiled source statement**: In Section 4.7 (*Alternative Circuit Admittance Method*, `main.tex`, Eqs. (27)–(28)) and Table 1, the complex core admittance is defined as
  $$Y_{\mathrm{core}} = \frac{1}{Z_{\mathrm{core}}} = G_{\mathrm{core}} - j B_{\mathrm{core}},$$
  and the zero-conductivity limit of the core conductance is defined by Eq. (27):
  $$G_h = \mathrm{Re}\!\left(\frac{1}{j\omega \mu_c \frac{N_1^2 A}{l_m}}\right).$$
  Equation (28) states that for general operating frequency $\omega > 0$ and core conductivity $\sigma > 0$, the volume-integrated hysteresis loss $P_h$ (Eq. (26)) and eddy-current loss $P_e$ (Eq. (25)) satisfy
  $$P_h = |E_{1,\mathrm{rms}}|^2 G_h \qquad \text{and} \qquad P_e = |E_{1,\mathrm{rms}}|^2 (G_{\mathrm{core}} - G_h).$$

* **Note**: Under the paper's standing assumptions ($\omega > 0$, $\sigma > 0$, $\mu' > 0$, $\mu'' > 0$, $N_1 \ge 1$, $I \ne 0$, $a > 0$, $l_m > 0$), the total core loss identity holds exactly:
  $$P_e + P_h = \mathrm{Re}(Z_{\mathrm{core}})\,|I|^2 = |E_{1,\mathrm{rms}}|^2 G_{\mathrm{core}}.$$
  However, the individual circuit-branch formulas $|E_{1,\mathrm{rms}}|^2 G_h$ and $|E_{1,\mathrm{rms}}|^2 (G_{\mathrm{core}} - G_h)$ are **strictly smaller** and **strictly larger**, respectively, than the true volume-integrated losses $P_h$ and $P_e$:
  $$|E_{1,\mathrm{rms}}|^2 G_h < P_h \qquad \text{and} \qquad P_e < |E_{1,\mathrm{rms}}|^2 (G_{\mathrm{core}} - G_h).$$
  Concretely, using $|E_{1,\mathrm{rms}}|^2 = \omega^2 N_1^2 |\Phi|^2$ and $G_h = \frac{l_m \mu''}{\omega N_1^2 A |\mu_c|^2}$, the circuit-branch formula simplifies to
  $$|E_{1,\mathrm{rms}}|^2 G_h = \frac{\omega \mu'' l_m}{A |\mu_c|^2} |\Phi|^2 = \frac{4\pi l_m \omega \mu''}{a^2} \left|\int_0^a \rho H_z(\rho)\,\mathrm{d}\rho\right|^2,$$
  whereas the volume-integrated hysteresis loss (Eq. (26)) is
  $$P_h = 2\pi l_m \omega \mu'' \int_0^a \rho |H_z(\rho)|^2\,\mathrm{d}\rho.$$
  By the Cauchy–Schwarz inequality on $(0, a)$ with respect to the weighted measure $\rho\,\mathrm{d}\rho$,
  $$\left|\int_0^a \rho H_z(\rho)\,\mathrm{d}\rho\right|^2 \le \left(\int_0^a \rho\,\mathrm{d}\rho\right)\left(\int_0^a \rho |H_z(\rho)|^2\,\mathrm{d}\rho\right) = \frac{a^2}{2}\int_0^a \rho |H_z(\rho)|^2\,\mathrm{d}\rho,$$
  with equality if and only if $H_z(\rho)$ is constant on $(0, a)$. Since $k^2 = -j\omega\mu_c\sigma \ne 0$, the radial profile $H_z(\rho) = H_{\mathrm{surf}} J_0(k\rho)/J_0(ka)$ is non-constant (its Taylor expansion around $\rho = 0$ is $1 - \frac{1}{4}k^2\rho^2 + O(\rho^4)$), so Cauchy–Schwarz is strict whenever $\mu'' > 0$. Physically, skin-effect flux crowding concentrates $|H_z(\rho)|^2$ near $\rho = a$, increasing the volume average of $|H_z|^2$ above the square of the spatial average $|\Phi / (\mu_c A)|^2$; keeping $G_h$ fixed at its $\sigma \to 0^+$ value ignores skin-effect enhancement of hysteresis loss and attributes that excess to $P_e$.

* **Formalization and counterexample**:
  * `Papers.arxiv_2606_18270.circuitHysteresisLoss_lt_hysteresisLoss`: proves $|E_{1,\mathrm{rms}}|^2 G_h < P_h$ for every toroidal core and harmonic excitation with $0 < \mu'$, $0 < \mu''$, $0 < \omega$, $0 < N_1$, and $I \ne 0$ (which, combined with `Papers.arxiv_2606_18270.normSq_inducedEmf_mul_coreConductance`, $|E_{1,\mathrm{rms}}|^2 G_{\mathrm{core}} = P_e + P_h$, implies $P_e < |E_{1,\mathrm{rms}}|^2 (G_{\mathrm{core}} - G_h)$).
  * `Papers.arxiv_2606_18270.compliantCoreWitness_circuitHysteresisLoss_lt`: explicit counterexample instantiated on `compliantCoreWitness` ($a = 2\,\mathrm{mm}$, $D_m = 50\,\mathrm{mm}$, $\mu' = 500\mu_0$, $\mu'' = 50\mu_0$, $\sigma = 900\,\mathrm{S/m}$, $N_1 = 60$, $f = 100\,\mathrm{kHz}$, $I = 1\,\mathrm{A}$), which satisfies every geometric and material assumption of Section 4.2.
  * **Sharp regimes of validity (`Papers.arxiv_2606_18270.circuitHysteresisLoss_eq_of_muLoss_eq_zero`, `Papers.arxiv_2606_18270.tendsto_circuitHysteresisLoss_div_hysteresisLoss_nhdsGT_zero`)**: equality $|E_{1,\mathrm{rms}}|^2 G_h = P_h$ holds identically when $\mu'' = 0$ (both sides vanish), and for $\mu'' > 0$ the ratio $(|E_{1,\mathrm{rms}}|^2 G_h) / P_h$ converges to $1$ in the low-conductivity (uniform-field) limit $\sigma \to 0^+$.

### 2. Geometric Aspect Ratio of the Table 2 Simulation Ring (`main.tex`, Section 4.2 and Table 2)

* **Observation**: Section 4.2 lists the geometric operational constraints $OD/ID \le 1.2$ and $D_m > 10d$ (where $d = 2a$). For the numerical specimen in Table 2 ($a = 2.5\,\mathrm{mm}$, $D_m = 50\,\mathrm{mm}$), one has $d = 5\,\mathrm{mm}$, $ID = 45\,\mathrm{mm}$, and $OD = 55\,\mathrm{mm}$, so $OD/ID = 11/9 \approx 1.222 > 1.2$ and $D_m = 10d$ (at the boundary of the strict inequality). The formalization therefore records both the Table 2 parameter witness (`Papers.arxiv_2606_18270.simulationCoreWitness`) and a strictly compliant witness (`Papers.arxiv_2606_18270.compliantCoreWitness`, with $a = 2\,\mathrm{mm}$ and $D_m = 50\,\mathrm{mm}$, giving $OD/ID = 27/23 < 1.2$ and $D_m = 12.5 d > 10d$).

## Source & Attribution

- **Title**: *Electromagnetic Characterization of Magnetic Ring: Case of Circular Cross-Section Shape*
- **Author(s)**: Taha El Hajji, Lars Sjöberg
- **Copyright**: Copyright © 2026 Taha El Hajji, Lars Sjöberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.18270 (`arXiv:2606.18270v1`); arXiv physics.comp-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate derivations, and main analytical formulas in Sections 2–6 of `arXiv:2606.18270v1` (`main.tex`) are formalized inside `namespace Papers.arxiv_2606_18270` and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Section 6 (`Results and Analysis`) evaluates the analytical formulas across a discrete 500-point frequency sweep from $10\,\mathrm{Hz}$ to $1\,\mathrm{MHz}$ and plots numerical curves; the formalization proves the exact closed-form formulas, non-degenerate concrete parameter instantiations (both the Table 2 parameters and a strictly aspect-ratio-compliant core), and the analytical low-frequency and skin-effect behaviors described in Sections 6.1–6.3 (`μ_app → μ'` as `ω → 0⁺`, `P_h ~ ω`, `P_e ~ ω²`, and strict Cauchy–Schwarz separation between volume-integrated and constant-conductance circuit losses).

## Module Map

- [`Papers/arxiv_2606_18270.lean`](Papers/arxiv_2606_18270/) — Top-level umbrella importing all four paper modules.
- [`Papers/arxiv_2606_18270/Geometry.lean`](Papers/arxiv_2606_18270/Geometry.lean) — Toroidal core dimensions (`ID`, `OD`, `a`, `d`, `D_m`, `A`, `l_m`, `V`), complex permeability (`μ_c = μ' - j μ'' = |μ_c| e^{-jθ}`), electrical conductivity `σ`, wave number relation `k^2 = -j ω μ_c σ`, primary/secondary winding parameters (`N_1`, `N_2`, `R_DC`, `L_leak`, `r_w`, `δ_w`, `ξ`), operational constraints (`OD/ID ≤ 1.2`, `D_m > 10 d`), and concrete domain witnesses.
- [`Papers/arxiv_2606_18270/MaxwellReduction.lean`](Papers/arxiv_2606_18270/MaxwellReduction.lean) — Vector-calculus curl-of-curl identity `∇ × (∇ × H) = ∇(∇ · H) - Δ H`, reduction of the quasi-static time-harmonic Maxwell system to the complex Helmholtz/diffusion equation `Δ H - j ω μ_c σ H = 0`, cylindrical symmetry equivalence with the order-zero Bessel differential equation, and global `C^∞` smoothness of the Bessel field solutions across `ρ = 0`.
- [`Papers/arxiv_2606_18270/BesselFields.lean`](Papers/arxiv_2606_18270/BesselFields.lean) — General solution `C_1 J_0(kρ) + C_2 Y_0(kρ)` to the order-zero radial Bessel ODE, Wronskian completeness, singularity of `Y_0(kρ)` as `ρ → 0⁺`, energy-identity boundary non-vanishing `J_0(ka) ≠ 0` and BVP uniqueness, internal fields `H_z(ρ)`, `B_z(ρ)`, `E_φ(ρ)`, Bessel integral identity `(z J_1(z))' = z J_0(z)`, and two-dimensional/polar magnetic flux `Φ`.
- [`Papers/arxiv_2606_18270/ImpedanceAndLosses.lean`](Papers/arxiv_2606_18270/ImpedanceAndLosses.lean) — Induced EMF `E_1`, core impedance `Z_core`, Kelvin-function winding AC resistance `R_winding`, total impedance `Z`, time-harmonic transformer circuit equations, winding/eddy/hysteresis power losses (`P_w`, `P_e`, `P_h`), exact complex Poynting energy balance `Re(Z_core) |I|^2 = P_e + P_h`, core admittance `Y_core` and zero-conductivity limit `G_h`, discrepancy analysis and adjusted formulation for Eq. (28), apparent permeability `μ_app`, and low-frequency limits.
- `## Formalization Notes` — Mathematical discrepancy in the circuit-admittance hysteresis separation formula (Eq. (28)) with formal counterexample and adjusted formulation, plus the Table 2 aspect-ratio note.

### Supporting Library Module

- [`PaperLib/Analysis/SpecialFunctions/Kelvin.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/Kelvin.lean) — Real Kelvin functions `Real.kelvinBer` and `Real.kelvinBei`, order-zero power series, `C^∞` smoothness, coupled fourth-order/second-order Kelvin differential equations, Wronskian-energy integral identity, denominator positivity, and small-argument skin-effect limit `kelvinSkinFactor x → 1` as `x → 0⁺`.
