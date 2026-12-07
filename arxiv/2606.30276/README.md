# Action on the Sphere: An Interfering Mean-Field Propagator for the Bose-Hubbard Dimer

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2606.30276v2` (*Action on the Sphere: An Interfering Mean-Field
Propagator for the Bose-Hubbard Dimer*, Elana F Todd-Miller and Eva-Maria Graefe; `RESUMBIT.tex`,
J. Phys. A 59 (2026) 395302).

## Source & Attribution

- **Title**: *Action on the Sphere: An Interfering Mean-Field Propagator for the Bose-Hubbard Dimer*
- **Author(s)**: Elana F Todd-Miller, Eva-Maria Graefe
- **Copyright**: Copyright © 2026 Elana F Todd-Miller, Eva-Maria Graefe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.30276 (`arXiv:2606.30276v2`); DOI: https://doi.org/10.1088/1751-8121/aea277; J. Phys. A 59 (2026) 395302
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructions, identities, equations of motion, asymptotic limits,
and analytical theorems compiled in `RESUMBIT.tex`
(`arXiv:2606.30276v2`, Sections 1–5 and Appendices A–F) are formalized inside
`namespace Papers.arxiv_2606_30276` under standard Lean axioms.

- **Numerical plots and analytic geometry**: Numerical MATLAB `ode45` trajectory integrations,
  time-dependent Wigner heatmaps, and least-squares scaling-factor fits (`fig1`–`fig4`,
  `fig6`–`fig9`, `fig11`, `figE1`, and the empirical numerical values in Appendix F Table 1) lie outside theorem scope as floating-point simulations. Instead, the
  formalization proves the underlying analytical equations, polynomial exactness and $t = 0$
  identity property of the spherical Gauss–Legendre × equispaced azimuthal quadrature scheme, the
  global smooth Bloch-sphere ODE flow and analytic phase-space geometry in `fig5`
  (`\label{BH_meanfield_traj}`: all four fixed points, energy conservation, and forward-invariant
  self-trapping islands), and the asymptotic $j \to \infty$ saddle-point and $M \to \infty$
  time-slicing scaling curve in `fig10`, together with an auxiliary
  exact finite-$N$ pure-Kerr scaling ratio (`finiteJKappaRatio`) whose crossing at $N = 6$ ($j = 3$)
  matches and closely approximates Appendix F Table 1's optimal scaling fit.
- **Formalization notes**: Four typographical/notational discrepancies in `RESUMBIT.tex` are logged
  in [Formalization Notes](#formalization-notes), each paired with a formal counterexample theorem
  and repaired theorems under standard Lean axioms.

## Module Map

| Module | Coverage (`RESUMBIT.tex`) | Key Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv_2606_30276.lean](Papers/arxiv_2606_30276/) | Root export | Re-exports all 10 submodules |
| [JordanSchwinger.lean](Papers/arxiv_2606_30276/JordanSchwinger.lean) | Sec. 2 (lines 59–97), Kerr Eq. (260), App. A (`\label{firstapp}`, lines 560–588) | `TwoModeFock`, `SpinSpace`, `fockSpinEquiv`, `condensedState`, `condensedState_eq_sum_fockBasisVec`, `Jx`/`Jy`/`Jz`, `isSl2Triple_spinMatrices`, `boseHubbardFockHam`, `boseHubbardHam`, `kerrHam`, `boseHubbardFockHam_conj_eq`, `boseHubbardFockHam_kappa_eq_N_mul_c_counterexample` |
| [CoherentStates.lean](Papers/arxiv_2606_30276/CoherentStates.lean) | Sec. 2.1 (lines 99–118), App. A (`\label{firstapp}`, lines 560–588) | `unnormCoherentState`, `coherentState`, `sphereCoherentState`, `fockSpinEquiv_condensedState_eq_sphereCoherentState`, `resolution_of_identity_sphere`, `resolution_of_identity_plane` |
| [CoherentExpectations.lean](Papers/arxiv_2606_30276/CoherentExpectations.lean) | Sec. 2.1–2.2 (lines 120–132, 181–190), App. B (`\label{sec-CS-expval}`, lines 592–666) | `hadamard_*`, `coherentExp`, `sphereCoherentExp`, `coherentExp_{Jx,Jy,Jz}`, `coherentExp_comp_J*`/`J*_comp`, `expJkA_main_tex_counterexample`, `coherentExp_sq_*`, `sphereCoherentExp_boseHubbardHam` |
| [VariationalDynamics.lean](Papers/arxiv_2606_30276/VariationalDynamics.lean) | Sec. 2.2 (lines 137–177), App. C (`\label{sec-appendix-TDVP}`, lines 667–743) | `hasDerivAt_coherentAnsatz`, `IsDiracFrenkelAt`, `isDiracFrenkelAt_iff_tdvp`, `tdvp_c_deriv_eq_wirtinger`, `cEOMwithzeta_sign_counterexample`, `deltamucoeff_typo_counterexample`, `sphere_tdvp_iff_zeta_tdvp`, `classicalActionSphere`, `classicalActionStereo_eq_classicalActionSphere`, `tdvp_action_phase_solves_cEOM` |
| [SaddlePointAsymptotics.lean](Papers/arxiv_2606_30276/SaddlePointAsymptotics.lean) | Sec. 3.1 (lines 306–344), Sec. 4 (lines 478–493), App. D (`\label{app-saddle}`, lines 744–804) | `imfKernel`, `tendsto_imfKernel_{top,bot,interior,rational}`, `tendsto_ts_largeJ_factor`, `effective_scaling_eq`, `hasDerivAt_imfKernel_zero`, `tendsto_ts_finiteJ_factor`, `finiteJ_effective_scaling_six` |
| [InterferingPropagator.lean](Papers/arxiv_2606_30276/InterferingPropagator.lean) | Sec. 3, 3.1, 3.2 (lines 201–372), App. D (`\label{app-saddle}`, lines 744–804) | `imfPropagator`, `trueKerrPropagator`, `imfKerrPropagator`, `imfKerrPropagator_matrix`, `tendsto_imfKerrPropagator_{interior,pole}_matrix`, `imfKerrPropagator_not_isometry`, `sphereGLNodes`, `sphereGLWeights`, `imfPropagatorQuad`, `imfPropagatorQuad_zero_eq_id` |
| [WignerFunction.lean](Papers/arxiv_2606_30276/WignerFunction.lean) | App. E (`\label{sec-appendix-wigner}`, lines 805–846) | `physSphericalHarmonic`, `sphereProbInner_physSphericalHarmonic`, `clebschGordanSpin_even_eq_wigner3j`, `irreducibleTensorOp`, `stratonovichWeylKernel`, `spinWignerFunction`, `spinWignerFunction_sphere_integral` |
| [LinearSpinDynamics.lean](Papers/arxiv_2606_30276/LinearSpinDynamics.lean) | Sec. 2.2, 3 (lines 177, 196, 204, 208, 258) | `linearSpinHam`, `singleParticleFlow`, `exp_linearSpinHam_fockSpinEquiv_condensedState`, `exp_linearSpinHam_sphereCoherentState`, `linearSpin_solves_diracFrenkel`, `linearSpin_solves_sphere_tdvp`, `unitary_propagator_coherent_integral`, `imfPropagator_linearSpinHam_eq` |
| [BoseHubbardBlochFlow.lean](Papers/arxiv_2606_30276/BoseHubbardBlochFlow.lean) | Sec. 2.2, 3, 3.1, 3.2, 4 (lines 189–196, 214–240, 269–273, 385–388, 433) | `bh_tdvp_eoms`, `bhMeanFieldHam`, `tendsto_sphereCoherentExp_boseHubbardHam_div`, `bhMeanFieldEOM_iff`, `kerr_meanField_solves_eoms`, `bhBlochVectorField`, `existsUnique_globalForward_bhBloch`, `bhBlochVectorField_eq_zero_iff_of_mem_sphere`, `bhBlochTangentDet_*`, `bhSelfTrappingIslandPos`, `bhSelfTrappingIslandNeg`, `bhSelfTrappingIslandPos_nonempty`, `bhSelfTrappingIslandNeg_nonempty`, `bhBlochEnergy_le_of_equator`, `bhSelfTrappingIsland_forwardInvariant` |
| [TimeSlicedPropagator.lean](Papers/arxiv_2606_30276/TimeSlicedPropagator.lean) | Sec. 4 (`\label{sec-TS}`, lines 429–493; + aux. pure-Kerr comparison with App. F `\label{sec-appendix-Scaling}` Table 1 `\label{table!!}`, lines 847–893) | `tsImfPropagator`, `tsImfKerrPropagator`, `tsImfKerrPropagator_matrix`, `largeJKappaRatio`, `finiteJKappaRatio`, `tendsto_tsImfKerrPropagator_matrix`, `tendsto_norm_tsImfKerrPropagator`, `tsLargeJLimit`, `ts_largeJ_missing_t_counterexample` |

## Upstream Foundations Reused

- `PaperLib.Analysis.SymmetricFock.Basic`: symmetric $N$-boson Fock sector
  `SymmetricFock.SymSector (EuclideanSpace ℂ (Fin 2)) N`, `symPow`, `createSector`, and
  `annihilSector`.
- `TauCeti.Analysis.Complex.Wirtinger.Basic`: Wirtinger derivatives `TauCeti.wirtingerDeriv` and
  `TauCeti.conjWirtingerDeriv`.
- `PaperLib.Analysis.ODE.CompactExit`: global forward ODE existence and uniqueness under
  compact trapping (`ODE.existsUnique_globalForwardODESol_of_compact_trap`).
- `PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto`: Gauss–Legendre nodes and
  positive polynomial-exact quadrature weights on $[0, 1]$.
- `PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.{Orthogonality,Wigner3j}`:
  spherical harmonics (via `Orthogonality`), sphere $L^2$ inner product/orthogonality, and Wigner
  $3j$ symbols.
- `Mathlib`: `EuclideanSpace ℂ (Fin _)`, `IsSl2Triple`, `NormedSpace.exp`, `Complex.betaIntegral`,
  `Stirling.stirlingSeq`, and `integral_gaussian_complex`.

## Formalization Notes

This section records four typographical and notational discrepancies observed in the compiled LaTeX
source `RESUMBIT.tex` (`arXiv:2606.30276v2`) during formalization
in Lean 4. All counterexamples and repaired formulations below are verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Interaction parameter scaling in the Jordan–Schwinger Bose–Hubbard mapping (`RESUMBIT.tex:64, 93, 96`)

- **Compiled text**: `RESUMBIT.tex:64` defines
  $$\hat{H}_{BH} = \varepsilon(\hat{n}_1 - \hat{n}_2) + \nu(\hat{a}_1^\dagger \hat{a}_2 + \hat{a}_1 \hat{a}_2^\dagger) + c\bigl(\hat{n}_1(\hat{n}_1 - 1) + \hat{n}_2(\hat{n}_2 - 1)\bigr).$$
  `RESUMBIT.tex:93, 96` rewrite this on the fixed-$N$ subspace ($j = N/2$) as
  $2\varepsilon\hat{J}_z + 2\nu\hat{J}_x + 2\frac{\kappa}{j}\hat{J}_z^2$ up to terms proportional
  to $\hat{N}$, introducing $\kappa = N c$.
- **Mathematical note**: Using $\hat{n}_1 = \frac{1}{2}\hat{N} + \hat{J}_z$ and
  $\hat{n}_2 = \frac{1}{2}\hat{N} - \hat{J}_z$, one obtains
  $c(\hat{n}_1(\hat{n}_1 - 1) + \hat{n}_2(\hat{n}_2 - 1)) = 2c\hat{J}_z^2 + c(\frac{1}{2}\hat{N}^2 - \hat{N})$.
  Equating $2c = 2\kappa / j$ gives $\kappa = j c = \frac{1}{2} N c$ rather than $\kappa = N c$
  (setting $\kappa = N c$ yields $4c\hat{J}_z^2$, differing by a factor of $2$).
- **Counterexample**: `Papers.arxiv_2606_30276.boseHubbardFockHam_kappa_eq_N_mul_c_counterexample`
  in [JordanSchwinger.lean](Papers/arxiv_2606_30276/JordanSchwinger.lean) exhibits the factor-of-$2$ discrepancy for
  $\kappa = N c$ at $N = 2$, $\varepsilon = 0$, $\nu = 0$, $c = 1$, $\kappa = 2$, even modulo any
  scalar shift $\lambda\hat{I}$.
- **Repair**: `Papers.arxiv_2606_30276.boseHubbardFockHam_conj_eq` proves the exact
  Jordan–Schwinger conjugation identity with $\kappa = \mathrm{spinVal}\,N \cdot c = \frac{1}{2} N c$.

### 2. Swapped Wirtinger derivatives in product coherent expectations (`RESUMBIT.tex:661–663`, Appendix B)

- **Compiled text**: `RESUMBIT.tex:661–663` (`\label{expJkA}`, Appendix B `\label{sec-CS-expval}`)
  state for an arbitrary operator $\hat{A}$ and $k \in \{x, y, z, +, -\}$:
  $$\langle \hat{A}\hat{J}_k \rangle = \langle \hat{J}_k \rangle\langle \hat{A} \rangle + \frac{(1 + |\zeta|^2)^2}{2j}\frac{\partial\langle \hat{J}_k \rangle}{\partial \zeta}\frac{\partial\langle \hat{A} \rangle}{\partial \zeta^*}, \qquad \langle \hat{J}_k\hat{A} \rangle = \langle \hat{J}_k \rangle\langle \hat{A} \rangle + \frac{(1 + |\zeta|^2)^2}{2j}\frac{\partial\langle \hat{J}_k \rangle}{\partial \zeta^*}\frac{\partial\langle \hat{A} \rangle}{\partial \zeta}.$$
- **Mathematical note**: The Wirtinger derivatives $\partial_\zeta$ and $\partial_{\zeta^*}$ are
  interchanged between the two equations. In $\langle \zeta | \hat{A} \hat{J}_- | \zeta \rangle$,
  acting with $\hat{J}_- |\zeta\rangle = (\partial_\zeta + \frac{j\zeta^*}{1+|\zeta|^2})|\zeta\rangle$
  places $\partial_\zeta$ on the ket factor inside $\langle\hat{A}\rangle$, while the companion
  factor $\partial_{\zeta^*}$ comes from $\langle\hat{J}_-\rangle$; symmetrically,
  $\langle\hat{J}_-\hat{A}\rangle$ places $\partial_{\zeta^*}$ on $\langle\hat{A}\rangle$ and
  $\partial_\zeta$ on $\langle\hat{J}_-\rangle$.
- **Counterexample**: `Papers.arxiv_2606_30276.expJkA_main_tex_counterexample` in
  [CoherentExpectations.lean](Papers/arxiv_2606_30276/CoherentExpectations.lean) refutes both printed identities at
  $N = 2$, $\zeta = 0$, $\hat{J}_k = \hat{J}_x$, $\hat{A} = \hat{J}_y$.
- **Repairs**: `Papers.arxiv_2606_30276.coherentExp_comp_Jminus`, `coherentExp_Jminus_comp`,
  `coherentExp_comp_Jplus`, `coherentExp_Jplus_comp`, `coherentExp_comp_Jz`, `coherentExp_Jz_comp`,
  `coherentExp_comp_Jx`, `coherentExp_Jx_comp`, `coherentExp_comp_Jy`, and `coherentExp_Jy_comp` in
  [CoherentExpectations.lean](Papers/arxiv_2606_30276/CoherentExpectations.lean) prove the exact formulas with the aligned
  Wirtinger assignment.

### 3. Sign reversal and misprints in stereographic SCS-TDVP $\dot{c}$ equations (`RESUMBIT.tex:152, 174, 721, 727, 740`, Section 2.2 & Appendix C)

- **Compiled text**: `RESUMBIT.tex:721` (`\label{cdotequation}`, Appendix C `\label{sec-appendix-TDVP}`)
  gives
  $$\mathrm{i}\dot{c} = c \langle\hat{H}\rangle + \mathrm{i}\frac{c j}{1+|\zeta|^2}\bigl[\zeta\dot{\zeta}^* - \zeta^*\dot{\zeta}\bigr],$$
  whereas `RESUMBIT.tex:152` (`\label{cEOMwithzeta}`, Section 2.2) and `RESUMBIT.tex:740`
  (`\label{cEOMwithzeta-app}`, Appendix C) print the opposite sign
  $(\zeta^*\dot{\zeta} - \zeta\dot{\zeta}^*)$ in the phase term (note that in `RESUMBIT.tex:174`
  for $S(t; \zeta_0)$ with $c = c_0 e^{\mathrm{i} S}$, the minus sign from
  $\dot{S} = -\mathrm{i}\dot{c}/c$ renders $(\zeta^*\dot{\zeta} - \zeta\dot{\zeta}^*)$ consistent
  with `RESUMBIT.tex:175`, modulo the argument misprint $\dot{\zeta}^*(r')$ for $\dot{\zeta}^*(t')$ at
  `RESUMBIT.tex:174`), and `RESUMBIT.tex:727` prints
  $\zeta\dot{\zeta}^* + \zeta\dot{\zeta}^*$ instead of $\zeta^*\dot{\zeta} + \zeta\dot{\zeta}^*$.
- **Mathematical note**: Substituting $\zeta(t) = \sqrt{(1-z)/(1+z)}\,e^{\mathrm{i}\phi}$ into
  $\frac{\mathrm{i}j}{1+|\zeta|^2}(\zeta\dot{\zeta}^* - \zeta^*\dot{\zeta})$ gives
  $j\dot{\phi}(1 - z)$, matching `RESUMBIT.tex:166` and `RESUMBIT.tex:175`, whereas
  $(\zeta^*\dot{\zeta} - \zeta\dot{\zeta}^*)$ gives the negated sign $-j\dot{\phi}(1 - z)$ and
  disagrees with exact Schrödinger evolution even for $\hat{H} = 2\hat{J}_z$.
- **Counterexamples**: `Papers.arxiv_2606_30276.cEOMwithzeta_sign_counterexample` (exact
  Schrödinger trajectory on $N = 2$, $\hat{H} = 2\hat{J}_z$, $c(t) = e^{-2\mathrm{i}t}$,
  $\zeta(t) = e^{2\mathrm{i}t}$ at $t = 0$) and
  `Papers.arxiv_2606_30276.deltamucoeff_typo_counterexample` in
  [VariationalDynamics.lean](Papers/arxiv_2606_30276/VariationalDynamics.lean).
- **Repairs**: `Papers.arxiv_2606_30276.isDiracFrenkelAt_iff_tdvp`,
  `Papers.arxiv_2606_30276.tdvp_c_deriv_eq_wirtinger`,
  `Papers.arxiv_2606_30276.sphere_tdvp_iff_zeta_tdvp`, and
  `Papers.arxiv_2606_30276.classicalActionStereo_eq_classicalActionSphere` in
  [VariationalDynamics.lean](Papers/arxiv_2606_30276/VariationalDynamics.lean).

### 4. Omitted time factor $t$ in the time-sliced Kerr limit (`RESUMBIT.tex:487`, Section 4)

- **Compiled text**: `RESUMBIT.tex:487` writes the large-$j$, $M \to \infty$ limit of
  `RESUMBIT.tex:478–479` as
  $$\hat{U}^{TS}_{n,n'}(t) = \delta_{nn'} e^{-2\mathrm{i}\kappa(1 + \frac{1}{2j})n^2/j} e^{\mathrm{i}\kappa t}.$$
- **Mathematical note**: The time variable $t$ is omitted from the exponent of the first exponential
  factor; taking $M \to \infty$ in `RESUMBIT.tex:478–479` produces
  $e^{-2\mathrm{i}\kappa(1 + \frac{1}{2j})n^2 t / j} e^{\mathrm{i}\kappa t}$ (as reflected in the
  subsequent ratio $\kappa_{\mathrm{eff}}/\kappa$ at `RESUMBIT.tex:491`).
- **Counterexamples**: `Papers.arxiv_2606_30276.ts_largeJ_missing_t_counterexample` and
  `Papers.arxiv_2606_30276.ts_largeJ_missing_t_not_tendsto` in
  [TimeSlicedPropagator.lean](Papers/arxiv_2606_30276/TimeSlicedPropagator.lean) verify disagreement at
  $\kappa = 1, j = 1, m = 1$ for both $t = 0$ and $t = \pi$.
- **Repairs**: `Papers.arxiv_2606_30276.tendsto_ts_largeJ_factor` in
  [SaddlePointAsymptotics.lean](Papers/arxiv_2606_30276/SaddlePointAsymptotics.lean) and
  `Papers.arxiv_2606_30276.tsLargeJLimit`, `Papers.arxiv_2606_30276.tendsto_tsLargeJLimit`,
  and exact finite-$N$ limit `Papers.arxiv_2606_30276.tendsto_tsImfKerrPropagator_matrix` in
  [TimeSlicedPropagator.lean](Papers/arxiv_2606_30276/TimeSlicedPropagator.lean).
