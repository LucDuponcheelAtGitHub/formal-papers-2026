# Lower Boundary Conditions for Ekman Flows (`arXiv:2607.29261v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Christian Puntini and Luigi Roberti, *A note on the lower boundary condition for Ekman flows*, `arXiv:2607.29261v2`.

## Formalization Notes

1. **Complex hyperbolic tangent bound in the WKB subleading term (`manuscript.tex`, Section 3, lines 319–323)**:
   - **Compiled statement**: In estimating the ratio of the subleading prefactor derivative term to the leading-order term of $U'(z)$, the paper applies the inequality
     $$\left|\frac{1}{2}\frac{\kappa'(z)}{\kappa(z)^2}\tanh(I(z))\right| \le \left|\frac{\kappa'(z)}{2\kappa(z)^2}\right|$$
     for the complex phase integral $I(z) = \int_{-H}^z \kappa(s)\,\mathrm{d}s$.
   - **Discrepancy and counterexample**: For a complex argument $w = x + \mathrm{i} y \in \mathbb{C}$,
     $$\|\tanh(w)\|^2 = \frac{\sinh^2 x + \sin^2 y}{\sinh^2 x + \cos^2 y}.$$
     Hence $\|\tanh(w)\| \le 1$ holds if and only if $\sin^2 y \le \cos^2 y$ (equivalently $\cos(2y) \ge 0$). Whenever $\sin^2 y > \cos^2 y$ and $x > 0$—which occurs along the ray $I(z) = (1 + \mathrm{i})x$ whenever $\tan^2 x > 1$—one instead has $1 < \|\tanh(w)\| \le \coth(x)$. In particular, at $w = (1 + \mathrm{i})\frac{\pi}{2}$ (which arises, e.g., for constant $f, \rho, \mathfrak{m} > 0$ at $z = -H + \frac{\pi}{2}\sqrt{2\mathfrak{m}/(f\rho)}$, or for any non-constant $\rho$ with $\int_{-H}^z \mu(s)\,\mathrm{d}s = \frac{\pi}{2}$ and $\rho'(z) \neq 0$), $\mathrm{Re}(w) = \frac{\pi}{2} > 0$ while $\|\tanh(w)\| = \coth(\frac{\pi}{2}) > 1$ (formalized in `Papers.arxiv_2607_29261.norm_tanh_gt_one_at_half_pi`, and for $\kappa \neq 0, \kappa' \neq 0$ in `wkb_subleading_term_ratio_counterexample`).
   - **Formalization**: `Papers.arxiv_2607_29261.norm_tanh_le_one` and `wkb_subleading_term_ratio_bound` formalize the bound under the sharp phase condition $\sin^2(\mathrm{Im}\,w) \le \cos^2(\mathrm{Im}\,w)$, while `norm_tanh_le_coth_re` and `wkb_subleading_term_ratio_bound_of_re_pos` establish the unconditional bound $\|\tanh(w)\| \le \cosh(\mathrm{Re}\,w)/\sinh(\mathrm{Re}\,w)$ for all $\mathrm{Re}(w) > 0$. Because $I(-H) = 0$ and $\sinh(0) = 0$, the subleading term vanishes identically at $z = -H$, so the exact boundary derivative $U_{\mathrm{WKB}}'(-H)$ and all downstream stress estimates remain unaffected.

2. **Linear-density numerical example (`manuscript.tex`, Section 3, lines 337–351)**:
   - **Compiled statement**: For $H = 1000\,\mathrm{m}$, $D = 100\,\mathrm{m}$, $\mathfrak{m} = 10^{-3}\,\mathrm{kg\,m^{-1}\,s^{-1}}$, $f = 10^{-4}\,\mathrm{s}^{-1}$, and linear density from $\rho(-D) = 1020\,\mathrm{kg\,m^{-3}}$ to $\rho(-H) = 1050\,\mathrm{kg\,m^{-3}}$, the manuscript rounds $\sqrt{f/(2\mathfrak{m})} = \sqrt{1/20} \approx 0.223607$ up to $0.23$, reporting $30 \cdot 0.23 = 6.9$, $J \approx 6700\,(1 + \mathrm{i})$, and $|U'(-H)| \lesssim 35\,|U_D|\,10^{-2910}$.
   - **Discrepancy and counterexample**: Because $0.23$ rounds $\sqrt{1/20}$ upward, the exact unrounded phase integral satisfies $\mathrm{Re}(J) = 20\sqrt{1/20}(1050^{3/2} - 1020^{3/2}) \approx 6474.32 < 6500$ (proved in `Papers.arxiv_2607_29261.wkb_linear_density_example_totalPhase_re_lt`), and whenever $U_D \neq 0$, $\|U_{\mathrm{WKB}}'(-1000)\| \approx 3.5 \cdot 10^{-2811}\|U_D\| > 35\,\|U_D\|\,10^{-2910}$ (proved in `Papers.arxiv_2607_29261.wkb_linear_density_example_bottom_deriv_norm_gt`).
   - **Formalization**: `Papers.arxiv_2607_29261.wkb_linear_density_example_totalPhase_re_gt` and `wkb_linear_density_example_bottom_deriv_norm_le` prove the valid rigorous bounds $6400 < \mathrm{Re}(J)$ and $\|U_{\mathrm{WKB}}'(-1000)\| \le \|U_D\| \cdot 10^{-2700}$, confirming the paper's qualitative conclusion that the bottom shear at abyssal depth is negligibly small.

3. **Physically implicit hypotheses and domain conventions in Theorem 1 (`manuscript.tex`, Section 2, lines 199–248)**:
   - Theorem 1 implicitly assumes a non-trivial wind forcing $\boldsymbol{\tau} \neq 0$ (noted in Section 1.1, `manuscript.tex:183`; for $\boldsymbol{\tau} = 0$, the zero flow $U \equiv 0$ solves the BVP), positive continuous eddy viscosity $m(z) > 0$ and density $\rho(z) > 0$ on $[-H, 0]$, and classical $C^1$ regularity of $U$ on $[-H, 0]$. These are stated explicitly in `theorem_1_speed_profile`, `theorem_1_angle_profile_northern_hemisphere`, and `theorem_1_unoriented_angle_profile`. Note that $f \neq 0$ is not separately hypothesized in `theorem_1_speed_profile` because it follows from $\boldsymbol{\tau} \neq 0$ and the boundary-value problem, and `ekman_phase_deriv_identity` and `ekman_phase_deriv_sign` use the within-interval derivative `derivWithin (ekmanPhase D U) (Icc (-H) 0)` so that no external extension or endpoint-continuity assumptions outside $[-H, 0]$ are needed.

4. **Non-asymptotic constant-density WKB bound (`manuscript.tex`, Section 3, lines 334–336)**:
   - For constant $\rho(z) \equiv \rho_0 > 0$, the paper writes the asymptotic approximation $|U'(-H)| \approx 2\sqrt{2}\,\frac{|U_D|}{\delta}\,e^{(D-H)/\delta}$. `Papers.arxiv_2607_29261.wkb_constant_density_bottom_deriv_norm` proves the exact non-asymptotic upper bound $2\sqrt{2}\,\frac{\|U_D\|}{\delta}\,\frac{e^{(D-H)/\delta}}{1 - e^{2(D-H)/\delta}}$ valid for all $D < H$, which coincides with the asymptotic expression when $(H - D)/\delta \gg 1$.

## Source & Attribution

- **Title**: *A note on the lower boundary condition for Ekman flows*
- **Author(s)**: Christian Puntini, Luigi Roberti
- **Copyright**: Copyright © 2026 Christian Puntini, Luigi Roberti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.29261 (`arXiv:2607.29261v2`); arXiv physics.flu-dyn (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All theorems and proofs in `manuscript.tex` (`arXiv:2607.29261v2`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Governing Equations & Ekman Transport** (`Papers.arxiv_2607_29261.GoverningEquations`):
   - Real two-component $f$-plane Ekman equations $(m(z) u'(z))' = -f\rho(z) v(z)$, $(m(z) v'(z))' = f\rho(z) u(z)$ on $(-H, 0)$, surface wind-stress boundary condition $m(0)(u'(0), v'(0)) = (\tau_x, \tau_y)$, and mid-depth stress-free condition $(u'(-D), v'(-D)) = (0, 0)$.
   - Exact equivalence `ekmanReal_iff_ekmanComplex` with the complex velocity boundary-value problem $(m(z) U'(z))' = \mathrm{i} f \rho(z) U(z)$, $m(0) U'(0) = \boldsymbol{\tau}$, $U'(-D) = 0$ under $U = u + \mathrm{i} v$ and $\boldsymbol{\tau} = \tau_x + \mathrm{i} \tau_y$.
   - Hydrostatic pressure balance `hasDerivAt_hydrostaticPressure` and depth-integrated Ekman transport evaluations `ekmanTransportReal_eq`, `ekmanTransportComplex_eq`, `ekmanTransport_inner_windStress`, and `ekmanTransport_perp_of_stressFree`.

2. **Reverse Ekman Spiral — Theorem 1** (`Papers.arxiv_2607_29261.ReverseEkmanSpiral`):
   - Complex energy identity `ekman_energy_identity` on $[-H, 0]$ and nonvanishing `ekman_ne_zero_of_wind_ne_zero` of $U(z)$ across $[-H, 0]$ whenever $\boldsymbol{\tau} \neq 0$ (via Gronwall uniqueness for $(m U')' = \mathrm{i} f \rho U$ at $z = -D$).
   - Radial derivative identity `ekman_radial_deriv_identity` and continuous lifted phase identity `ekman_phase_deriv_identity`, yielding the derivative sign laws `ekman_radial_deriv_sign` and `ekman_phase_deriv_sign`.
   - Monotonicity and strict global extremum results (`theorem_1_speed_profile`, `theorem_1_angle_profile_northern_hemisphere`, `theorem_1_unoriented_angle_profile`): for $-H < -D < 0$ and $\boldsymbol{\tau} \neq 0$, $|U(z)|$ strictly decreases with depth down to a strict global minimum at $z = -D$ and strictly increases for $z \in [-H, -D)$, while in the Northern Hemisphere ($f > 0$) the clockwise deflection angle from $\boldsymbol{\tau}$ strictly increases with depth to a strict global maximum at $z = -D$ and strictly decreases below $z = -D$.
   - Concrete non-degeneracy witness `exists_satisfiesMidDepthStressFreeBVP_nondegenerate` constructing the explicit constant-viscosity, constant-density Ekman spiral solution on $[-H, 0]$.

3. **WKB Bottom Layer Analysis** (`Papers.arxiv_2607_29261.WKBBottomLayer`):
   - Local wave-number $\kappa(z) = (1 + \mathrm{i})\sqrt{f\rho(z)/(2\mathfrak{m})}$, dispersion relation `wkbWaveNumber_sq`, and logarithmic-derivative WKB validity relation `norm_wkbWaveNumber_deriv_div_sq`.
   - Two-point boundary-value WKB profile `wkbBottomSolution` matching $U_{\mathrm{WKB}}(-H) = 0$ and $U_{\mathrm{WKB}}(-D) = U_D$, its derivative `hasDerivAt_wkbBottomSolution`, subleading-term ratio bounds (`norm_tanh_le_one`, `norm_tanh_le_coth_re`, `norm_tanh_gt_one_at_half_pi`, `wkb_subleading_term_ratio_bound`, `wkb_subleading_term_ratio_bound_of_re_pos`, `wkb_subleading_term_ratio_counterexample`), and exact boundary derivative `deriv_wkbBottomSolution_bottom`.
   - Upper bound `norm_deriv_wkbBottomSolution_bottom_le` on $\|U_{\mathrm{WKB}}'(-H)\|$, Ekman transport orthogonality error estimate `ekmanTransport_inner_windStress_bound`, constant-density specialization `wkb_constant_density_bottom_deriv_norm`, and linear-stratification phase integral and parameter bounds (`wkb_linear_density_phase_integral`, `wkb_linear_density_example_totalPhase_re_gt`, `wkb_linear_density_example_totalPhase_re_lt`, `wkb_linear_density_example_bottom_deriv_norm_le`, `wkb_linear_density_example_bottom_deriv_norm_gt`).

## Module Map

- `Papers/arxiv_2607_29261/GoverningEquations.lean` — Governing differential equations, real/complex equivalence, hydrostatic pressure, and Ekman transport.
- `Papers/arxiv_2607_29261/ReverseEkmanSpiral.lean` — Proof of Theorem 1 (reverse Ekman spiral) and non-degeneracy witness.
- `Papers/arxiv_2607_29261/WKBBottomLayer.lean` — WKB approximation in the deep bottom boundary layer, derivative bounds, and constant/linear density specializations.
