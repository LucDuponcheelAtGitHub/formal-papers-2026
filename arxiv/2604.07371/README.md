# Electromagnetic Wave Propagation in Static Black Hole Spacetimes (`arXiv:2604.07371v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Electromagnetic wave propagation in static black hole spacetimes: an effective refractive index description in Schwarzschild geometry*
- **Author(s)**: Abdullah Guvendi, Omar Mustafa, Semra Gurtas Dogan, Hassan Hassanabadi
- **Copyright**: Copyright © 2026 Abdullah Guvendi, Omar Mustafa, Semra Gurtas Dogan, Hassan Hassanabadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.07371 (`arXiv:2604.07371v2`); DOI: https://doi.org/10.1088/1402-4896/ae8726; Phys. Scr. 101 (2026) 285302
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying Formalization Notes below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization in Lean 4 (`v4.36.0`, strictly inside `namespace Papers.arxiv_2604_07371`) of the compiled mathematical content of `clean-revised.tex` (`arXiv:2604.07371v2`, up to `\end{document}`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Every compiled equation, transformation, asymptotic regime, and consistency claim in Sections 1–4 is formalized on canonical shared manifold, spherical-harmonic, and Schwarzschild carriers (`TauCeti.Manifold.ContMDiffNondegenerateMetric`, `IsLorentzianMetric`, `TimeOrientation`, `chartVolumeDensity`, `SphericalHarmonic.sphericalHarmonic`, `Geometry.Sphere.colatLaplacian`, and `TauCeti.schwarzschildMetricCoeff`):

1. **Covariant Maxwell Theory & Parity Sectors (Section 2, Eqs. (1)–(14))**:
   - Lorentzian exterior chart `(staticSphericalDomain, staticSphericalMetric)` with metric $\mathrm{diag}(-f(r), f(r)^{-1}, r^2, r^2\sin^2\theta)$, determinant $-r^4\sin^2\theta$, volume density $\sqrt{-g} = r^2\sin\theta$, Bianchi identity, gauge invariance, and the general covariant divergence identity $\nabla_\mu F^{\mu\nu} = \frac{1}{\sqrt{-g}}\partial_\mu(\sqrt{-g}\,F^{\mu\nu})$ proved via the Levi-Civita connection and frame-change bridge (Eqs. (1)–(5)).
   - Spherical harmonics $Y^{\ell m}(\theta, \phi)$, angular Laplacian eigenvalue $\Delta_{S^2} Y^{\ell m} = -\ell(\ell+1)Y^{\ell m}$, parity transformations $(\theta,\phi)\mapsto(\pi-\theta,\phi+\pi)$, and opposite parity pullbacks for the axial and polar four-potentials (Eqs. (6)–(7)).
   - Complete reduction of both axial (odd-parity) and polar (even-parity) Maxwell equations, gauge invariance of the polar master variable $b(r,t)$, exact decoupling to the common master equation, Liouville field redefinition $\psi(r) = b(r) = \chi(r)/\sqrt{f(r)}$ to the Helmholtz equation Eq. (11), and axial–polar isospectrality (Eqs. (8)–(14)).
2. **Schwarzschild Effective Potential & Optical Analogy (Sections 3–4, Eqs. (15)–(30))**:
   - Specialization to the Schwarzschild exterior `(schwSpacetimeDomain M, schwMetric M)`, effective potential $V_{\mathrm{EM}}^{\mathrm{Schw}}(r)$, far-field $r^{-2}$ and horizon $(r-2M)^2 \to -1/4$ asymptotics, and effective refractive index $n_{\mathrm{Schw}}(r, \omega)$ (Eqs. (15)–(22)).
   - Exact end-to-end equivalence linking the intrinsic covariant divergence on `(schwSpacetimeDomain M, schwMetric M)` to $\chi''(r) + \omega^2 n_{\mathrm{Schw}}^2(r, \omega)\chi(r) = 0$ for both axial and polar harmonic modes.
   - Near-horizon divergence of $n_{\mathrm{Schw}}$ and optical path length $\mathcal{L}_{\mathrm{opt}}(r_0 \to R)$ (Eqs. (23)–(24)), far-field expansion (Eq. (25)), propagation vs. evanescence sign criteria (Eqs. (26)–(27)), low- and high-frequency limits (Eqs. (28)–(29)), turning-point existence around the photon sphere $r = 3M$, and local linear expansion at turning points (Eq. (30)).
3. **Figure 1 & Joint Non-Vacuity**:
   - The nine $(\ell, \omega)$ regimes of Figure 1 and strict multipole monotonicity are proved in `fig1_nine_regimes` and `fig1_multipole_ordering_witness`. Section 5 is a prose summary of Sections 2–4.
   - Non-degenerate joint inhabitation of all Lorentzian Maxwell and Helmholtz hypotheses is established in `joint_axial_schwarzschild_maxwell_nonvacuous`, `joint_polar_schwarzschild_maxwell_nonvacuous`, and `joint_harmonic_helmholtz_minkowski_nonvacuous`.

## Module Map

| File | Scope |
| :--- | :--- |
| [Papers/arxiv_2604_07371.lean](Papers/arxiv_2604_07371/) | Umbrella module re-exporting all submodules |
| [HarmonicsAndParity.lean](Papers/arxiv_2604_07371/HarmonicsAndParity.lean) | Physics-convention spherical harmonics $Y^{\ell m}$, $\Delta_{S^2}$ eigenvalue, parity pullbacks, axial/polar ansätze (Eqs. (6)–(7)) |
| [Spacetime.lean](Papers/arxiv_2604_07371/Spacetime.lean) | Static spherically symmetric Lorentzian manifold, metric/determinant/density, $F_{\mu\nu}$, Bianchi, gauge invariance, covariant divergence (Eqs. (1)–(5)) |
| [CovariantBridge.lean](Papers/arxiv_2604_07371/CovariantBridge.lean) | Frame-change Jacobian and volume-density bridge identifying intrinsic `covariantDivAntisymChart` with `SatisfiesMaxwellEquations` |
| [SchwarzschildOptics.lean](Papers/arxiv_2604_07371/SchwarzschildOptics.lean) | Schwarzschild exterior geometry, $V_{\mathrm{EM}}^{\mathrm{Schw}}$, $n_{\mathrm{Schw}}(r,\omega)$, near-horizon/far-field asymptotics, turning points (Sections 3–4, Eqs. (15)–(30)) |
| [AxialSector.lean](Papers/arxiv_2604_07371/AxialSector.lean) | Shared coordinate derivative calculus and odd-parity Maxwell reduction to the repaired master PDE/ODE (Eqs. (8)–(10)) |
| [PolarSector.lean](Papers/arxiv_2604_07371/PolarSector.lean) | Even-parity Maxwell system, gauge-invariant master variable $b(r,t)$, decoupling, and axial–polar radial equivalence (Eqs. (12)–(14)) |
| [HelmholtzReduction.lean](Papers/arxiv_2604_07371/HelmholtzReduction.lean) | Liouville transformation $\chi/\sqrt{f}$, Helmholtz equation (Eq. (11)), isospectrality, and end-to-end covariant Schwarzschild optical bridge |
| [ErrataWitnesses.lean](Papers/arxiv_2604_07371/ErrataWitnesses.lean) | Standard-Lean-axioms counterexamples for D1–D6, Figure 1 regimes & multipole ordering, and joint non-vacuity witnesses |

## Formalization Notes

All items below concern compiled LaTeX in `clean-revised.tex` (up to `\end{document}`) of Abdullah Guvendi, Omar Mustafa, Semra Gurtas Dogan, and Hassan Hassanabadi, *Electromagnetic wave propagation in static black hole spacetimes: an effective refractive index description in Schwarzschild geometry* (`arXiv:2604.07371v2`). Six localized typographical and analytical discrepancies (D1–D6), together with a prose sign-reversal note in the discussion of Figure 1, are refuted on explicit Schwarzschild or static-lapse solutions under standard Lean axioms in [ErrataWitnesses.lean](Papers/arxiv_2604_07371/ErrataWitnesses.lean) and paired with their sharp repaired forms throughout the formalization.

### D1. Axial $\nu = \theta$ Radial Term in Eq. (8)

- **Compiled source**: Section 2.1, Eq. (8) of `clean-revised.tex` prints
  $$-\frac{1}{f(r)}\partial_t^2 A_\theta + \partial_r f(r)\,\partial_r A_\phi + \frac{1}{r^2\sin^2\theta}\partial_\phi(\partial_\phi A_\theta - \partial_\theta A_\phi) = 0.$$
- **Statement discrepancy**: The middle term prints $A_\phi$ (without outer parentheses around $f(r)\,\partial_r A_\theta$) instead of $\partial_r\big(f(r)\,\partial_r A_\theta\big)$.
- **Formalized counterexample**: `Papers.arxiv_2604_07371.errata_D1_axial_theta_witness` proves that on the genuine 4D Schwarzschild exterior `(schwSpacetimeDomain 1, schwMetric 1)` at $x = (0, 3, \pi/4, 0)$, the nontrivial axial solution with $\psi(r,t) = r^2$ and $Y^{1,1}$ satisfies both `covariantDivAntisymChart (schwMetric 1)` and `SatisfiesMaxwellEquations`, whereas both the operator-grouped ($\partial_r(f\partial_r A_\phi)$) and literal-product ($(\partial_r f)\partial_r A_\phi$) readings of the printed equation fail to vanish.
- **Sharp repair**: `maxwellDensityDiv_two_of_temporal_radial_zero` and `maxwellDensityDiv_axial_components` ([AxialSector.lean](Papers/arxiv_2604_07371/AxialSector.lean)) derive the exact $\nu = \theta$ component $-\frac{1}{f(r)}\partial_t^2 A_\theta + \partial_r\big(f(r)\,\partial_r A_\theta\big) + \frac{1}{r^2\sin^2\theta}\partial_\phi(\partial_\phi A_\theta - \partial_\theta A_\phi) = 0$ from $\nabla_\mu F^{\mu\theta} = 0$.

### D2. Missing $f(r)^{-1}$ Temporal Factor in Eq. (9)

- **Compiled source**: Section 2.1, Eq. (9) of `clean-revised.tex` prints
  $$-\partial_t^2\psi(r,t) + \partial_r\big(f(r)\partial_r\psi(r,t)\big) - \frac{\ell(\ell+1)}{r^2}\psi(r,t) = 0.$$
- **Statement discrepancy**: The temporal term omits the factor $f(r)^{-1}$, inconsistent with Eq. (8) and with the harmonic radial Eq. (10).
- **Formalized counterexamples**:
  - `Papers.arxiv_2604_07371.errata_D2_schwarzschild_axial_t0_witness` exhibits a Schwarzschild ($M = 1, \ell = 1$) axial Maxwell solution $\psi_2(r, t) = r^3 + \frac{1}{2}t^2 f(r)(4r - 6)$ solving `covariantDivAntisymChart (schwMetric 1)`, `SatisfiesMaxwellEquations`, and `axialMasterPDE` at $(0, 3, \pi/4, 0)$, for which printed Eq. (9) evaluates to $4 \neq 0$.
  - `Papers.arxiv_2604_07371.errata_D2_global_constant_lapse_witness` exhibits a global spherical-Bessel Maxwell solution for constant lapse $f(r) = 1/3$, $\ell = 1$, $\omega = 1/3$ solving Maxwell's equations everywhere on $r > 0$, $\theta \in (0, \pi)$, for which printed Eq. (9) fails at $r = \pi$.
- **Sharp repair**: `axialMasterPDE` and `axialPotential_satisfiesMaxwellEquations_iff` ([AxialSector.lean](Papers/arxiv_2604_07371/AxialSector.lean)) formalize $-f(r)^{-1}\partial_t^2\psi + \partial_r(f(r)\partial_r\psi) - \frac{\ell(\ell+1)}{r^2}\psi = 0$.

### D3. Angular Sign Reversal in Polar Radial Eq. (14)

- **Compiled source**: Section 2.2, Eq. (14) of `clean-revised.tex` prints
  $$\partial_r f(r)\partial_r b(r) + \left[\frac{\omega^2}{f(r)} + \frac{\ell(\ell+1)}{r^2}\right] b(r) = 0.$$
- **Statement discrepancy**: The centrifugal term carries $+\frac{\ell(\ell+1)}{r^2}$ instead of $-\frac{\ell(\ell+1)}{r^2}$, inconsistent with the first-order polar system Eq. (13) and the Liouville Helmholtz Eq. (11).
- **Formalized counterexample**: `Papers.arxiv_2604_07371.errata_D3_polar_sign_witness` constructs a static ($M = 1, \ell = 1, \omega = 0$) $K = 0$-gauge Schwarzschild polar solution ($Q_1(r,t) = -2(r - 2)$, $Q_2 = K = 0$, $Y^{1,0}$) recovering $b(r,t) = r^2$ and solving `polarRadialODE`, `polarFirstOrderSystem`, `polarMaxwellSystem`, `SatisfiesMaxwellEquations`, and `covariantDivAntisymChart (schwMetric 1)` at $(0, 3, \pi/4, 0)$, whereas both the operator-grouped ($= 4 \neq 0$) and literal-product ($= 10/3 \neq 0$) readings of printed Eq. (14) fail.
- **Sharp repair**: `polarRadialODE`, `polarMaxwellSystem_decouples_to_axialMasterPDE`, `axialRadialODE_iff_polarRadialODE` ([PolarSector.lean](Papers/arxiv_2604_07371/PolarSector.lean)), and `polarRadialODE_liouville_iff` ([HelmholtzReduction.lean](Papers/arxiv_2604_07371/HelmholtzReduction.lean)) use $-\frac{\ell(\ell+1)}{r^2}$, establishing exact equivalence with the axial sector.

### D4. Near-Horizon Limit of $n_{\mathrm{Schw}}(r, \omega)$ (Section 4)

- **Compiled source**: The near-horizon discussion following Eq. (22) in Section 4 of `clean-revised.tex` states that near $r = 2M + \epsilon$ the curvature-induced terms scale more weakly than $\epsilon^{-2}$ and concludes $n(r, \omega) \simeq 1/f(r)$, independent of $\omega$.
- **Statement discrepancy**: In Eq. (22), the term $+\frac{M^2}{\omega^2 r^4 f(r)^2}$ inside $-V_{\mathrm{EM}}^{\mathrm{Schw}}(r)/\omega^2$ diverges at order $\epsilon^{-2}$ alongside $f(r)^{-2}$. Consequently $f(r)n_{\mathrm{Schw}}(r, \omega)$ never tends to $1$ as $r \to 2M^+$ for $M > 0, \omega \neq 0$. (The logarithmic divergence of the optical path length as $r_0 \to 2M^+$ in Eqs. (23)–(24) remains valid and is proved in `tendsto_opticalPathLength_horizon`.)
- **Formalized counterexample**: `Papers.arxiv_2604_07371.errata_D4_near_horizon_limit_ne_one` proves $\neg\,\mathrm{Tendsto}\big(r \mapsto f(r)n_{\mathrm{Schw}}(r, \omega)\big)\,(\mathcal{N}_>(2M))\,(\mathcal{N}\,1)$ for all $M > 0$, $\omega \neq 0$, and $\ell$.
- **Sharp repair**: `tendsto_sub_sq_mul_schwRefractiveIndexSq_horizon` and `tendsto_lapse_mul_schwRefractiveIndex_horizon` ([SchwarzschildOptics.lean](Papers/arxiv_2604_07371/SchwarzschildOptics.lean)) establish $(r - 2M)^2 n_{\mathrm{Schw}}^2(r,\omega) \to 4M^2 + \frac{1}{4\omega^2}$ and $f(r)n_{\mathrm{Schw}}(r,\omega) \to \sqrt{1 + \frac{1}{16M^2\omega^2}} > 1$ as $r \to 2M^+$.

### D5. Omitted Redshift Terms in Far-Field Expansion in Eq. (25)

- **Compiled source**: Section 4, Eq. (25) of `clean-revised.tex` writes
  $$n_{\mathrm{Schw}}(r, \omega) \to 1 - \frac{\ell(\ell+1)}{2\omega^2 r^2} + \mathcal{O}\!\left(\frac{1}{r^3}\right) \qquad (r \to \infty).$$
- **Statement discrepancy**: Expanding $f(r)^{-2} = (1 - 2M/r)^{-2}$ in Eq. (22) yields leading gravitational-redshift contributions $+\frac{2M}{r} + \frac{4M^2}{r^2}$ in $n_{\mathrm{Schw}}(r, \omega)$; the printed remainder holds only when $M = 0$.
- **Formalized counterexample**: `Papers.arxiv_2604_07371.errata_D5_far_field_missing_redshift` proves that $n_{\mathrm{Schw}}(r, \omega) - \left(1 - \frac{\ell(\ell+1)}{2\omega^2 r^2}\right) \neq \mathcal{O}(r^{-3})$ as $r \to \infty$ for every $M \neq 0$, $\omega \neq 0$, and $\ell$.
- **Sharp repair**: `schwRefractiveIndex_isBigO_atTop` and `schwRefractiveIndex_zero_mass_isBigO_atTop` ([SchwarzschildOptics.lean](Papers/arxiv_2604_07371/SchwarzschildOptics.lean)) establish the exact expansion $n_{\mathrm{Schw}}(r,\omega) = 1 + \frac{2M}{r} + \left(4M^2 - \frac{\ell(\ell+1)}{2\omega^2}\right)\frac{1}{r^2} + \mathcal{O}(r^{-3})$.

### D6. Missing $f(r)^2$ Factor in Propagation/Evanescence Criterion in Eqs. (26)–(27)

- **Compiled source**: Section 4, Eqs. (26)–(27) of `clean-revised.tex` state that $n_{\mathrm{Schw}}^2 > 0$ when $\omega^2 > V_{\mathrm{EM}}(r)$ and $n_{\mathrm{Schw}}^2 < 0$ when $\omega^2 < V_{\mathrm{EM}}(r)$.
- **Statement discrepancy**: From $n^2(r,\omega) = f(r)^{-2} - V_{\mathrm{EM}}(r)/\omega^2$ (Eq. (21)), the exact sign boundary is $\omega^2 \gtrless f(r)^2 V_{\mathrm{EM}}(r)$ rather than $\omega^2 \gtrless V_{\mathrm{EM}}(r)$.
- **Formalized counterexample**: `Papers.arxiv_2604_07371.errata_D6_threshold_missing_lapse_sq` proves that at $(M, \ell, r, \omega) = (1, 1, 3, 1/2)$, $f(3) = 1/3 > 0$ and $\omega^2 = 1/4 < 1/3 = V_{\mathrm{EM}}^{\mathrm{Schw}}(3)$, yet $f(3)^2 V_{\mathrm{EM}}^{\mathrm{Schw}}(3) = 1/27 < 1/4$ and $n_{\mathrm{Schw}}^2(3, 1/2) = 23/3 > 0$.
- **Sharp repair**: `effectiveRefractiveIndexSq_pos_iff` and `effectiveRefractiveIndexSq_neg_iff` ([SchwarzschildOptics.lean](Papers/arxiv_2604_07371/SchwarzschildOptics.lean)) prove $n^2 > 0 \iff f(r)^2 V_{\mathrm{EM}}(r) < \omega^2$ and $n^2 < 0 \iff \omega^2 < f(r)^2 V_{\mathrm{EM}}(r)$.

### Figure 1 Prose Note (Section 4)

- **Compiled source**: The Section 4 prose discussing Figure 1 in `clean-revised.tex` remarks that higher $\ell$ produces `"more pronounced positive n^2(r,\omega) peaks at intermediate radii"`.
- **Formalization note**: Increasing $\ell$ strictly increases $V_{\mathrm{EM}}^{\mathrm{Schw}}(r)$ (`schwEffectivePotential_strictMono_ell`), which strictly *decreases* $n_{\mathrm{Schw}}^2(r,\omega) = f(r)^{-2} - V_{\mathrm{EM}}^{\mathrm{Schw}}(r)/\omega^2$ for every $r > 2M$ and $\omega \neq 0$ (producing deeper negative evanescent troughs as shown in Figure 1 itself). This is proved in `schwRefractiveIndexSq_strictAnti_ell` and `fig1_multipole_ordering_witness` ($26/3 > 22/3 > 16/3$ at $(M, r, \omega) = (1, 3, 1)$ for $\ell = 1, 2, 3$) in [ErrataWitnesses.lean](Papers/arxiv_2604_07371/ErrataWitnesses.lean).
