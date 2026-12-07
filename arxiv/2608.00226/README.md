# Analytical Charge Density Profile of Vortex Core in Weak-Coupling Superconductor

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chi-Ken Lu, *Analytical Charge Density Profile of Vortex Core in
Weak-Coupling Superconductor* (`arXiv:2608.00226v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`vortex_density_arxiv.tex` (`arXiv:2608.00226v1`, Chi-Ken Lu,
*Analytical Charge Density Profile of Vortex Core in Weak-Coupling Superconductor*, 2026) and how
each is resolved in the Lean 4 formalization.

---

### 1. Near-Axis Quadratic Onset Coefficient (`vortex_density_arxiv.tex:627` vs. `910`)

- **Compiled location**: `vortex_density_arxiv.tex`, Section III.A,
  line 627 (compared against Section IV.B, line 910).
- **Note**: Expanding $J_0(x) = 1 - x^2 / 4 + O(x^4)$ around $x = 0$, line 627
  states that
  $$\frac{\delta n(r)}{\langle C^2\rangle} = 1 - J_0^2(k_{\mathrm{F}} r) \approx \frac{(k_{\mathrm{F}} r)^2}{4},$$
  omitting the factor of $2$ produced by squaring $J_0(x) = 1 - x^2/4 + O(x^4)$:
  $$1 - J_0^2(x) = 1 - \left(1 - \frac{x^2}{4} + O(x^4)\right)^2 = \frac{1}{2}x^2 + O(x^4).$$
  Later in the same manuscript (Section IV.B, line 910), the author states the coefficient
  correctly as $\tfrac{1}{2}(k_{\mathrm{F}} r)^2$.
- **Counterexample & Lean resolution**:
  - `Papers.arxiv_2608_00226.near_axis_quarter_counterexample` (`ChargeDensity.lean`) proves that
    for every $0 < x \le 1$ (e.g., $x = 1/2$), $1 - J_0^2(x) \ne x^2 / 4$.
  - `Papers.arxiv_2608_00226.tendsto_one_sub_besselJ_zero_sq_div_sq` and
    `Papers.arxiv_2608_00226.tendsto_innerChargeDensity_div_sq` (`ChargeDensity.lean`) prove the
    exact small-radius limit
    $$\lim_{r \to 0} \frac{\delta n_{\mathrm{in}}(r)}{\langle C^2\rangle (k_{\mathrm{F}} r)^2} = \frac{1}{2}.$$

---

### 2. Factor of $1/2$ in the Intermediate Expression for $\kappa_\mu$ (`vortex_density_arxiv.tex:380` vs. `435`)

- **Compiled location**: `vortex_density_arxiv.tex`, Section II.A,
  Eq. `\eqref{eq:kappa_xi}` at line 380 (compared against the caption of Fig. 1(c) at line 435).
- **Note**: Using $\xi = 2 E_{\mathrm{F}} / (\pi k_{\mathrm{F}} \Delta_\infty)$
  (line 298) and $\xi_1'(x_c) = \tfrac{1}{2}\sin\eta_c$ (line 388), the relation between $\kappa_\mu$
  and $\xi_1'(x_c)$ is
  $$\kappa_\mu = \xi_1'(x_c)\frac{k_{\mathrm{F}} \Delta_\infty}{E_{\mathrm{F}}} = \frac{\sin\eta_c}{\pi \xi}$$
  (equivalently $\kappa_\mu = \tfrac{1}{2}\sin\eta_c \cdot (k_{\mathrm{F}} \Delta_\infty / E_{\mathrm{F}})$,
  as written in the Fig. 1(c) caption at line 435). Equation `\eqref{eq:kappa_xi}` at line 380
  prints an extra factor of $2$ in the denominator of the intermediate expression,
  $\xi_1'(x_c)(k_{\mathrm{F}} \Delta_\infty / 2 E_{\mathrm{F}})$, which would equal
  $\sin\eta_c / (2\pi\xi)$ rather than $\sin\eta_c / (\pi\xi)$.
- **Lean resolution**: `Papers.arxiv_2608_00226.outerDecayRate_eq_xi1_deriv`
  (`Wavefunctions.lean`) formalizes the exact identity
  $$\left(\frac{1}{2}\sin\eta_c\right)\frac{k_{\mathrm{F}}\Delta_\infty}{E_{\mathrm{F}}} = \frac{\sin\eta_c}{\pi\xi}.$$

---

### 3. Dimensional Factor $2m/\hbar^2$ in the Radial BdG Equation (`vortex_density_arxiv.tex:225` vs. `332`)

- **Compiled location**: `vortex_density_arxiv.tex`, Section II.A,
  Eq. `\eqref{eq:radial}` at line 225 (compared against Eq. `\eqref{eq:inner_bessel}` at line 332).
- **Note**: Equation `\eqref{eq:radial}` places $+\kF^2 + \sigma_z E$ inside the
  bracket multiplied by $\sigma_z \hbar^2 / (2m)$, omitting the factor $2m/\hbar^2$ multiplying $E$
  (equivalently adopting units $\hbar^2/(2m) = 1$, as in the numerical parameters $m = 1/2$,
  $\hbar = 1$ of Figs. 1–3). When $\hbar^2/(2m) \ne 1$, matching $E_{\mathrm{F}} = \hbar^2 k_{\mathrm{F}}^2 / (2m)$
  and $q = k_{\mathrm{F}} E / (2 E_{\mathrm{F}}) = m E / (\hbar^2 k_{\mathrm{F}})$ gives
  $k_\pm^2 = (k_{\mathrm{F}} \pm q)^2 = k_{\mathrm{F}}^2 \pm (2m/\hbar^2) E + q^2$.
- **Lean resolution**: `Papers.arxiv_2608_00226.innerElectronWavefn_bessel_ode` and
  `Papers.arxiv_2608_00226.innerHoleWavefn_bessel_ode` (`Wavefunctions.lean`) prove that
  $f_\pm(r) = C_\mu J_{\mu \mp 1/2}(k_\pm r)$ satisfy the exact radial Bessel differential equation
  with radial wavevectors $k_\pm$ (`innerWavevectorPlus`, `innerWavevectorMinus`), and
  `innerWavevectorPlus_sq` / `innerWavevectorMinus_sq` record the expansion
  $k_\pm^2 = k_{\mathrm{F}}^2 \pm 2 k_{\mathrm{F}} q + q^2$.

## Source & Attribution

- **Title**: *Analytical Charge Density Profile of Vortex Core in Weak-Coupling Superconductor*
- **Author(s)**: Chi-Ken Lu
- **Copyright**: Copyright © 2026 Chi-Ken Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00226 (`arXiv:2608.00226v1`); arXiv cond-mat.supr-con (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical definitions, differential-equation verifications, special-function identities,
asymptotic error bounds, and Supplemental Material derivations in `arXiv:2608.00226v1` are
formalized in Lean 4 and proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Numerical quadrature and second-order finite-difference plots
(Figs. 1–5 of the source manuscript) are empirical numerical illustrations rather than formal
mathematical claims; every analytical benchmark formula tested by those figures is formalized
rigorously.

## Module Map

| Module | Source Coverage | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2608_00226.Wavefunctions` | Section II (`eq:radial`–`eq:Iout`) | Half-integer CdGM angular momenta, exact inner Bessel wavefunctions $J_{\mu \mp 1/2}(k_\pm r)$ solving the radial Bessel ODEs, vortex-axis boundary values, BKJT slow-mode coordinate $x_c = \sqrt{4/\pi^2 - b^2}$, exact interior envelope ODEs, small-$b$ expansion $\eta_c'(0) = -(\pi^2 - 4)/(2\pi)$, outer decay rate $\kappa_\mu = \sin\eta_c / (\pi\xi)$, and WKB cycle-averaged normalization integrals $I_{\mathrm{in}}, I_{\mathrm{out}}$. |
| `Papers.arxiv_2608_00226.ChargeDensity` | Section III (`eq:parseval`–`eq:outer`) | Bessel–Parseval half-sum identity $J_0^2(x) + 2\sum_{\nu=1}^\infty J_\nu^2(x) = 1$, closed-form in-core bound-state density $\langle C^2\rangle(1 - J_0^2(k_{\mathrm{F}} r))$, near-axis quadratic onset with limit $1/2$ (and disproof of the $1/4$ typo), large-argument $2k_{\mathrm{F}}$ Friedel oscillation asymptotic bound, outer BKJT hole mode (`outerHoleMode`, $m=0$ closed form, phase quadrature) and mode-summed envelope, and factorization at $\kappa_m \xi = 1/\pi$ to $2\langle C^2\rangle \xi/(\pi r)\,e^{-2(r-\xi)/(\pi\xi)}$. |
| `Papers.arxiv_2608_00226.ScreenedPoisson` | Section IV & Supplemental Material S1, S3 (`eq:poisson_bare`–`eq:screened_charge`, `eq:sm_lap`–`eq:sm_orders`) | Equivalence of bare and Thomas–Fermi screened 2D radial Poisson equations, two-term replacement potential, exact cancellation of smooth components on `innerChargeDensityAsymp` plus $O((k_{\mathrm{F}} r)^{-2})$ end-to-end bound for `innerChargeDensity` leaving the reduced $2k_{\mathrm{F}}$ ripple, metallic surviving-fraction bounds $[1/2, 25/34] \subset [1/2, 3/4]$, radial Helmholtz action on modulated envelopes $\Psi(r)e^{iqr}$ and $e^{iqr}/r$, validity criteria (`eq:sm_crit`), and $O(r^{-2})$ modulus protection of the replacement trick. |
| `Papers.arxiv_2608_00226.UniformDiscBenchmark` | Supplemental Material S2 (`eq:sm_disc`–`eq:sm_layer`) | Exact piecewise $I_0$/$K_0$ screened Poisson solution for a uniform disc source (reusing `radialLaplacian`), $C^1$ interface matching across the rim via $I_0(z)K_1(z) + I_1(z)K_0(z) = 1/z$, finite-$z$ boundary-layer bound, exact strong-screening limit $\lim_{z\to\infty} z K_1(z) I_0(z-\delta) = \frac{1}{2}e^{-\delta}$ (and $1/2$ at the rim $\delta = 0$), and weak-screening breakdown as $k_{\mathrm{TF}} a \to 0^+$. |
| `Papers.arxiv_2608_00226` | Top-level export | Re-exports all four modules above. |
