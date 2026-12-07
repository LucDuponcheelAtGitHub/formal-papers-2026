# Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges (`arXiv:2608.11553`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper by **Hugo Beirão da Veiga** and **Jiaqi Yang** (`arXiv:2608.11553`, August 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems, and corollaries in `main.tex`:

- **Section 1 (`thm:main`, `cor:curve`)**: Main theorem (`main_theorem`) establishing loss of boundedness at $t \uparrow T$ for forced three-dimensional incompressible Navier--Stokes and Stokes flows in the unit circular cylinder $D = B_2(0, 1) \times (0, 1)$ under $f \in L^q(0, T; L^p(D)) \cap L^1(0, T; L^2(D))$ whenever $1 \le p, q < \infty$ and $1/p + 1/q > 1$, together with Corollary `corollary_curve` covering $q = 1$ for all $p \ge 1$, the subcritical curve $2/q + 3/p = 7/2$ ($1 \le p \le 2$, including $(p, q) = (2, 1)$), and prescribed $v \in L^\sigma(0, T; L^m(D))$ with $\lim_{t \uparrow T} \|v(t)\|_{L^\infty(D)} = \infty$.
- **Section 2 (`sec:LH`, `sec:reduction`)**: Solenoidal function spaces $\mathscr{V}$, $H$, and $V$ on the unit circular cylinder $D$ with no-slip on $\Gamma_V$ and free-slip on $\Gamma_H$, Leray--Hopf weak formulation, and pure-swirl reduction $v(x, t) = W(r, t) e_\theta$, $f(x, t) = F(r, t) e_\theta$, $P(r, t) = \int_0^r \frac{W(\ell, t)^2}{\ell}\,d\ell$ with $(v \cdot \nabla)v + \nabla P = 0$.
- **Section 3 (`sec:profile`, `lem:profile`)**: Annular cutoff profile $A \in C_c^\infty((a, b))$, cancellation $\int_0^\infty e^{-\ell^2/2} k(\ell)\,d\ell = 0$, smoothness $\phi_0 \in C^\infty([0, \infty))$, similarity ODE, inner/outer exact formulas, pointwise decay bounds, and self-similar rescaling $\phi(r, t), h(r, t)$.
- **Section 4 (`sec:construction`, `lem:force-rate`, `lem:velocity-rates`, `lem:velocity-mixed`, `prop:extension`)**: Explicit construction of $(v, P, f)$, two-sided temporal blow-up rates for $\|f(t)\|_{L^m(D)}$, $\|v(t)\|_{L^\infty(D)}$, and $\|\nabla v(t)\|_{L^2(D)}^2$, uniform $L^2(D)$ energy bound, three-regime spatial $L^m(D)$ asymptotics, exact mixed-norm classifications for both $f$ and $v$ (including $L^\infty_t L^m_x$ and $L^\sigma_t L^\infty_x$ endpoints), strong $L^m(D)$ convergence to the singular terminal profile $v_T(x) = W_T(r) e_\theta$, energy equality on $[0, T]$, Leray--Hopf weak solution verification, weak--strong difference inequality, and uniqueness in the Leray--Hopf class.

## Module Map

All declarations live in `namespace Papers.arxiv_2608_11553` and are re-exported by [`Papers/arxiv_2608_11553.lean`](Papers/arxiv_2608_11553/):

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2 (`\eqref{eq:NS}`--`\eqref{eq:scalar-standard}`) | [`Domain.lean`](Papers/arxiv_2608_11553/Domain.lean) | `cylinderSet`, `verticalBoundary`, `horizontalBoundary`, `IsClassicalNSOnCylinder`, `IsClassicalStokesOnCylinder`, `pureSwirlVec`, `pureSwirlPressure`, `pureSwirl_reduces_NS_and_Stokes` |
| Sec. 3 (`lem:profile`, `\eqref{eq:ab-choice}`--`\eqref{eq:phi-pointwise}`) | [`Profile.lean`](Papers/arxiv_2608_11553/Profile.lean) | `AnnularBump`, `AnnularBump.canonical`, `AnnularBump.contDiff_phi0`, `AnnularBump.phi0_ode`, `AnnularBump.phi0_inner_zero`, `AnnularBump.phi0_outer`, `AnnularBump.phi0_bounds`, `AnnularBump.scaledPhi_pde` |
| Sec. 2 ($\mathscr{V}, H, V$) | [`WeakSpaces.lean`](Papers/arxiv_2608_11553/WeakSpaces.lean) | `scriptV`, `CylH`, `CylV`, `weakGrad`, `cylH1GradInner`, `cylH1GradSq`, `cylH1Value`, `h1ToL2` |
| Sec. 2 & 4 (cylinder IBP) | [`CylinderIBP.lean`](Papers/arxiv_2608_11553/CylinderIBP.lean) | `setIntegral_inner_gradient_eq_zero_of_scriptV`, `setIntegral_inner_gradient_eq_zero_of_mem_H`, `setIntegral_inner_laplacian_eq_neg_velGradPairing_of_scriptV`, `setIntegral_inner_laplacian_eq_neg_velGradPairing_of_mem_V` |
| Sec. 2 (`\eqref{eq:weak-form}`) | [`WeakFormulation.lean`](Papers/arxiv_2608_11553/WeakFormulation.lean) | `setIntegral_convectiveDifference_eq_neg_convPairing`, `abs_setIntegral_convPairing_le_eLpNorm_top`, `IsAdmissibleTestField`, `IsLerayHopfSolution` |
| Sec. 4 (`\eqref{eq:W-def}`--`\eqref{eq:F-def}`) | [`Construction.lean`](Papers/arxiv_2608_11553/Construction.lean) | `swirlAmp`, `forceAmp`, `swirlVel`, `swirlPress`, `swirlForce`, `memMixedLp_cyl_iff_of_ae_memLp`, `swirl_isClassicalNS_and_Stokes` |
| Sec. 4 (`lem:force-rate`) | [`ForceRates.lean`](Papers/arxiv_2608_11553/ForceRates.lean) | `force_eLpNorm_upper`, `force_eLpNorm_lower`, `force_eLpNorm_rate`, `force_memMixedLp_iff`, `force_memMixedLp_one_two` |
| Sec. 4 (`lem:velocity-rates`) | [`VelocityRates.lean`](Papers/arxiv_2608_11553/VelocityRates.lean) | `velocity_eLpNorm_top_rate`, `tendsto_eLpNorm_top_swirlVel_atTop`, `enstrophy_rate` |
| Sec. 4 (`lem:velocity-mixed`, rates) | [`VelocityMixedNorms.lean`](Papers/arxiv_2608_11553/VelocityMixedNorms.lean) | `velocity_eLpNorm_subcritical_rate`, `velocity_eLpNorm_two_uniform`, `velocity_eLpNorm_critical_rate`, `velocity_eLpNorm_supercritical_rate`, `velocity_eLpNorm_rate` |
| Sec. 4 (`lem:velocity-mixed`, $v_T$) | [`TerminalProfile.lean`](Papers/arxiv_2608_11553/TerminalProfile.lean) | `velocity_memMixedLp_iff`, `velocity_memMixedLp_top_left_iff`, `velocity_memMixedLp_top_right_iff`, `terminalSwirlVel`, `terminalSwirlVel_memLp_iff`, `tendsto_eLpNorm_sub_terminalSwirlVel` |
| Sec. 4 (`prop:extension`, trace & energy) | [`Extension.lean`](Papers/arxiv_2608_11553/Extension.lean) | `swirlVelExt`, `swirlVel0`, `contDiff_swirlVel0`, `swirlVelExtL2_continuousOn`, `swirlVelExtV`, `swirlVelExt_energy_equality` |
| Sec. 4 (`prop:extension`, test slices) | [`WeakTestFields.lean`](Papers/arxiv_2608_11553/WeakTestFields.lean) | `continuousOn_testFieldH1Slice`, `swirlVelExt_convective_zero_slice`, `integrable_force_inner_testField`, `integrable_swirlVelExt_inner_deriv_testField`, `integrable_grad_pairing_testField` |
| Sec. 4 (`prop:extension`, Leray--Hopf) | [`WeakSolution.lean`](Papers/arxiv_2608_11553/WeakSolution.lean) | `swirlVelExt_isLerayHopfSolution` |
| Sec. 4 (`prop:extension`, weak--strong id.) | [`WeakStrongIdentity.lean`](Papers/arxiv_2608_11553/WeakStrongIdentity.lean) | `cutoffFn`, `cutoffSwirlTestField_isAdmissible`, `swirlVelExt_weak_strong_identity` |
| Sec. 4 (`prop:extension`, uniqueness) | [`Uniqueness.lean`](Papers/arxiv_2608_11553/Uniqueness.lean) | `swirlVelExt_weak_strong_estimate`, `swirlVelExt_unique_lerayHopf` |
| Sec. 1 (`thm:main`, `cor:curve`) | [`MainResults.lean`](Papers/arxiv_2608_11553/MainResults.lean) | `MainConstructionConclusion`, `main_theorem`, `corollary_curve` |

## Source & Attribution

- **Title**: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
- **Authors**: Hugo Beirão da Veiga, Jiaqi Yang
- **Source**: `arXiv:2608.11553v1` (August 2026), <https://arxiv.org/abs/2608.11553>
- **Copyright**: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of warranties**: Provided as-is without warranties (see Section 5 of CC BY 4.0).
- **Adaptation notice**: AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-endorsement**: The original authors do not endorse this adapted work.
