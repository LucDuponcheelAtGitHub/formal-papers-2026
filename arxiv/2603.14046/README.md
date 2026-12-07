# Further Results on Null and Force-Free Electromagnetic Fields (`arXiv:2603.14046v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Govind Menon and Rakshak Adhikari, *Further Results on Null and Force-Free Electromagnetic Fields* (`arXiv:2603.14046v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Further Results on Null and Force-free Electromagnetic Fields*
- **Author(s)**: Govind Menon, Rakshak Adhikari
- **Copyright**: Copyright © 2026 Govind Menon, Rakshak Adhikari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.14046 (`arXiv:2603.14046v1`); arXiv gr-qc (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every theorem in [`Papers.arxiv_2603_14046`](Papers/arxiv_2603_14046/) and the supporting paper-independent Lorentzian geometry modules in `PaperLib/Geometry/Lorentzian/` is verified in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatizations.

All formalizable definitions, propositions, theorems, corollaries, examples, appendix calculations, and decision-tree dichotomies in the active compiled source (`Arxiv_macro.tex`, lines 1–880 ending at `\end{document}`) are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (smooth manifolds `IsManifold I ∞ M`, nondegenerate pseudo-Riemannian / Lorentzian metrics `ContMDiffNondegenerateMetric` and `IsLorentzianMetric 3 g`, Levi-Civita connection `g.leviCivitaConnection`, smooth differential forms `SmoothForm`, and rank-2 smooth foliations `TauCeti.Foliation`). Eight statement discrepancies and printed sign/factor typos in `arXiv:2603.14046v1`—together with compiling genuine-carrier counterexamples and their sharp repaired statements—are documented under [Formalization Notes](#formalization-notes) below.

## Module Map

### Target Paper (`Papers.arxiv_2603_14046`)

| Module | Source Coverage (`Arxiv_macro.tex`) | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2603_14046/Defs.lean) | §2 Defs. 1–5, Eqs. (1), (3)–(4); App. 5.3 Eqs. (17)–(20) | `SatisfiesMaxwellEquations`, `IsNullForceFreeSolution`, `fieldSheetFoliation`, `IsNullFoliation`, `IsFoliationAdaptedFrame`, `nullMeanCurvature`, `AdmitsEquipartition`, `IsNullFieldSheetFoliation`, `AdmitsUniformEquipartition`, `npRho_re_eq_neg_nullMeanCurvature`, `npSigma_eq_zero_iff_uniformEquipartition` |
| [`PreviousResults.lean`](Papers/arxiv_2603_14046/PreviousResults.lean) | §2 Eqs. (2), (5), Thm. 1, Cor. 1, Thm. 2 | `AdaptedNullChart`, `AdaptedNullChart.alpha_flat_eq`, `AdaptedNullChart.l_flat_eq`, `adaptedNullChart_exists`, `theorem1_existunifianl_iff`, `corollary1_nullFieldSheetFoliation_forward`, `corollary1_nullFieldSheetFoliation_converse`, `theorem2_hatsoltheo`, `theorem2_hatsoltheo_foliation` |
| [`PreviousResultsLocal.lean`](Papers/arxiv_2603_14046/PreviousResultsLocal.lean) | §2 Cor. 1 local restriction & kernel helpers | `lorentzian_null_kernel_pointwise`, `fieldKernelSubmodule_mpullback_subtype_val`, `isForceFreeEMField_mpullback_subtype_val`, `mextDeriv_smul_wedge_flat_vlu`, `mkOpenSec` |
| [`Equipartition.lean`](Papers/arxiv_2603_14046/Equipartition.lean) | §3.1 Thm. 3, Eqs. (6)–(7) | `rotated_equipartition_iff`, `rotated_equipartition_iff_tan_eq`, `theorem3_equigen_pointwise`, `theorem3_equigen_smooth_local`, `errata_rotangle_sign_counterexample`, `errata_theorem3_umbilic_no_smooth_frame` |
| [`Involutivity.lean`](Papers/arxiv_2603_14046/Involutivity.lean) | §3.2 Thm. 4, Eqs. (8)–(10) | `g_mlieBracket_rotated_alpha_raw`, `transversePrecessionRate`, `rotated_involutive_iff_transport`, `GeneratesFlowboxNullFFEFamily`, `theorem4_involthem`, `theorem4_distinct_foliations`, `AdmitsLocalTwoVarNullFFEFamily` |
| [`ShearAndCurrent.lean`](Papers/arxiv_2603_14046/ShearAndCurrent.lean) | §3.3–3.4 Cor. 2, Thms. 5–7, Eq. (11), Robinson vacuum, Fig. 2 | `corollary2_equipartition_iff_shear_pullback_zero`, `theorem5_shearFree_of_congruence`, `l_alpha_involutive_iff_cross_zero`, `theorem6_shearFree_iff_l_alpha_involutive`, `theorem7_current_along_l_iff_shearFree`, `isShearFree_of_isVacuum_null`, `flowchart_nonShearFree_candidate_dichotomy`, `errata_theorem6_cylindrical_counterexample` |
| [`BlackHoleExamples.lean`](Papers/arxiv_2603_14046/BlackHoleExamples.lean) | §3.1 Example 1 (Schwarzschild ingoing EF) | `schwarzschildEFMetric`, `schwarzschildEF_orthonormal`, `isNullGeodesicField_schwarzschildEFL`, `schwarzschildEF_rotated_equipartition`, `schwarzschildEF_involutive_iff_c1_zero` |
| [`KerrGeometry.lean`](Papers/arxiv_2603_14046/KerrGeometry.lean) | §3.1 Example 2 (Kerr Boyer–Lindquist geometry) | `kerrBLMetric`, `kerrBLMetric_isLorentzianMetric`, `kerrBL_orthonormal`, `kerrBLL_isNullGeodesicField`, `errata_kerr_printed_alpha_not_orthonormal` |
| [`KerrExample.lean`](Papers/arxiv_2603_14046/KerrExample.lean) | §3.1 Example 2 (Kerr rotation & non-involutivity) | `kerrBL_l_alpha_involutive`, `kerrBL_not_shearFree`, `kerrBL_rotated_equipartition`, `kerrBL_rotated_shear_nonzero`, `kerrBL_neither_rotated_involutive_witness`, `errata_kerr_printed_rotangle_not_equipartition` |
| [`MinkowskiWaveExample.lean`](Papers/arxiv_2603_14046/MinkowskiWaveExample.lean) | §3.2 Example 3 (Minkowski 3+2-function family) | `minkowskiMetric`, `ex3_isNullTetrad`, `ex3_isShearFree`, `ex3_rotated_isNullFieldSheetFoliation`, `ex3FieldForm_isClosed`, `ex3FieldForm_isNull`, `ex3FieldForm_isForceFree`, `ex3FieldForm_isNullForceFreeSolution` |
| [`MinkowskiShearingExample.lean`](Papers/arxiv_2603_14046/MinkowskiShearingExample.lean) | §3.4 Example 4, Eqs. (12)–(14) & App. 5.1, Eqs. (15)–(16) | `ex4_isNullFieldSheetFoliation`, `ex4_nullShearTensor_eq`, `ex4_not_isShearFree`, `ex4_rotated_isNullFieldSheetFoliation_unique`, `ex4FieldForm_isForceFree`, `ex4FieldForm_emCurrentVec_sTilde_eq`, `ex4FieldForm_isVacuum_imp`, `errata_ex4_shearyj_counterexample`, `errata_ex4_eq15_l_flat_counterexample` |
| [`CMetricGeometry.lean`](Papers/arxiv_2603_14046/CMetricGeometry.lean) | App. 5.2 C-metric setup | `cMetric`, `cMetric_isNullTetrad`, `cMetric_isNullGeodesicField`, `cMetric_isShearFree`, `cMetric_isNullFieldSheetFoliation` |
| [`CMetricExample.lean`](Papers/arxiv_2603_14046/CMetricExample.lean) | App. 5.2 C-metric optical coord & 3+2 FFE family | `cMetricBeta`, `cMetric_mvfderiv_beta_l`, `cMetricFieldForm`, `cMetricFieldForm_isClosed`, `cMetricFieldForm_isNull`, `cMetricFieldForm_isForceFree`, `cMetricFieldForm_isNullForceFreeSolution`, `errata_cMetric_printed_not_closed` |

### Supporting `PaperLib` Modules

Reusable, paper-independent 4D Lorentzian and exterior-calculus infrastructure added in `PaperLib/Geometry/Lorentzian/`:

- `PaperLib.Geometry.Lorentzian.VolumeForm`: exterior-power duals, `metricVolumeForm`, musical flat `flatForm`, and wedge evaluation.
- `PaperLib.Geometry.Lorentzian.HodgeStar`: pointwise `fiberHodgeStar`, smooth `hodgeStarForm`, and 4D Lorentzian null-tetrad Hodge dual identities.
- `PaperLib.Geometry.Lorentzian.NullTetrad`: `IsNullGeodesicField`, `IsNullTetrad`, Sachs optical scalars/tensors (`nullExpansionScalar`, `nullTwistTensor`, `nullShearTensor`, `IsShearFree`), screen-independent `IsShearFreeNullCongruence`, local null-tetrad completion, and Newman–Penrose `npRho` / `npSigma`.
- `PaperLib.Geometry.Lorentzian.NullFlowbox`: `flowboxPoint` and `FlowboxTransportChart` (flowbox ODE solver $l(\Theta) = g$ with 3-variable transverse initial data on 4-manifolds).
- `PaperLib.Geometry.Lorentzian.CoordSpacetime`: coordinate-chart vector fields, metrics, coordinate orientation, and Koszul Levi-Civita evaluation on open subsets of $\mathbb{R}^4$.
- `PaperLib.Geometry.Lorentzian.ExteriorMaxwell`: electromagnetic invariants `emInvariantSq`, `IsNullEMFieldAt`, Maxwell current `emCurrentForm` / `emCurrentVec`, `IsForceFreeEMField`, `IsVacuumEMField`, Cartan involutivity, and tetrad wedge current formulas.

## Summary of Formalized Results

- **Section 2 (Previous Results)**: Smooth rank-2 characteristic foliations from closed null force-free 2-forms (`fieldSheetFoliation`), adapted Frobenius charts $(x^1, \dots, x^4)$ with Eq. (5) 1-form expansions and factor $\kappa = (\alpha_3 l_4 - \alpha_4 l_3)^{-1}$ (`AdaptedNullChart`, `AdaptedNullChart.alpha_flat_eq`, `AdaptedNullChart.l_flat_eq`, `adaptedNullChart_exists`), Theorem 1 (`theorem1_existunifianl_iff`), Corollary 1 (`corollary1_nullFieldSheetFoliation_forward`, and local Lorentzian existential construction `corollary1_nullFieldSheetFoliation_converse` deriving degeneracy, pregeodesicity, and local affine reparameterization), and Theorem 2 (`theorem2_hatsoltheo`).
- **Section 3.1 (Equipartition & Examples 1–2)**: Rotated screen equipartition formulas (`rotated_equipartition_iff`, repaired `rotated_equipartition_iff_tan_eq`), pointwise Theorem 3 everywhere (`theorem3_equigen_pointwise`), smooth local Theorem 3 away from isolated umbilics (`theorem3_equigen_smooth_local`), explicit Schwarzschild ingoing Eddington–Finkelstein calculations (`BlackHoleExamples.lean`), and Kerr Boyer–Lindquist calculations (`KerrGeometry.lean`, `KerrExample.lean`).
- **Section 3.2 (Involutivity & Example 3)**: Six-term bracket expansion (`g_mlieBracket_rotated_alpha_raw`), transport equation $l(\Theta) = -\Gamma_l$ (`rotated_involutive_iff_transport`), Theorem 4 generating a 3-variable family of distinct foliations (mod $\pi$) each supporting a local 2-variable family of null force-free fields (`theorem4_involthem`, `theorem4_distinct_foliations`), and the global Minkowski 3+2-function solution in Example 3 (`MinkowskiWaveExample.lean`).
- **Sections 3.3–3.4 & Figure 2 (Shear, Current, Example 4)**: Equivalence of equipartition with vanishing leaf pullback of $\sigma$ (`corollary2_equipartition_iff_shear_pullback_zero`), shear-free foliation generation (`theorem5_shearFree_of_congruence`), repaired Theorem 6 (`theorem6_shearFree_iff_l_alpha_involutive`), Theorem 7 characterizing current alignment $j^\sharp \in \mathrm{span}\{l\}$ by $\sigma = 0$ (`theorem7_current_along_l_iff_shearFree`), Robinson vacuum necessity (`isShearFree_of_isVacuum_null`), the non-shear-free Minkowski Example 4 with rotating propagation direction and non-aligned current (`MinkowskiShearingExample.lean`), and the Figure 2 flowchart classification (`flowchart_nonShearFree_candidate_dichotomy`, `flowchart_no_nullFieldSheetFoliation_of_neither_involutive`).
- **Appendices 5.1–5.3**: Adapted coordinates $(x, y, \Phi, z)$ and current vector for Example 4 (`MinkowskiShearingExample.lean`), the C-metric shear-free congruence and repaired 3+2-function null force-free solution (`CMetricGeometry.lean`, `CMetricExample.lean`), and the Newman–Penrose dictionary identifying equipartition with $\mathrm{Re}\,\sigma = 0$ and uniform equipartition with $\sigma = 0$ (`Defs.lean`).

## Formalization Notes

Eight statement discrepancies and printed formula typos observed when formalizing `arXiv:2603.14046v1` (`Arxiv_macro.tex`, active document lines 1–880 ending at `\end{document}`) are recorded below, each accompanied by a compiling genuine-carrier counterexample theorem inside `Papers.arxiv_2603_14046` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and a sharp repaired formalization, followed by minor printed notation slips.

### 1. Missing Minus Sign in the Equipartition Rotation Angle (Eq. (7), `Arxiv_macro.tex:351`)

- **Printed statement (`Arxiv_macro.tex:351`)**:
  $$\tan(2\Theta) = \frac{g(\nabla_s l, s) - g(\nabla_\alpha l, \alpha)}{g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s)}.$$
- **Discrepancy**: Expanding $g(\nabla_{\hat{s}} l, \hat{s}) - g(\nabla_{\hat{\alpha}} l, \hat{\alpha}) = 0$ for $\hat{s} = \cos\Theta\, s + \sin\Theta\,\alpha$ and $\hat{\alpha} = -\sin\Theta\, s + \cos\Theta\,\alpha$ gives
  $$\cos(2\Theta)\bigl(g(\nabla_s l, s) - g(\nabla_\alpha l, \alpha)\bigr) + \sin(2\Theta)\bigl(g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s)\bigr) = 0.$$
  When $g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s) \neq 0$, the exact condition is
  $$\tan(2\Theta) = -\frac{g(\nabla_s l, s) - g(\nabla_\alpha l, \alpha)}{g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s)},$$
  carrying a minus sign omitted on the right-hand side of Eq. (7).
- **Counterexample theorem**: `Papers.arxiv_2603_14046.errata_rotangle_sign_counterexample` ([`Equipartition.lean`](Papers/arxiv_2603_14046/Equipartition.lean)). On the smooth 4D Lorentzian spacetime `(umbilicDomain, umbilicMetric)` with metric $g = -2\,dx^0 dx^1 + (1 + x^1 x^2)(dx^2)^2 + 2x^1 x^3\,dx^2 dx^3 + (1 - x^1 x^2)(dx^3)^2$ and null geodesic congruence `umbilicL = ∂/∂x¹`, at `q₀ = (0, 0, 2, 2)` both $A = g(\nabla_s l, s) - g(\nabla_\alpha l, \alpha) = 2$ and $B = g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s) = 2$ are nonzero. Choosing $\Theta_{\mathrm{prt}} = \pi/8$ satisfies $\tan(2\Theta_{\mathrm{prt}}) = 1 = A/B$ yet fails equipartition, whereas $\Theta = -\pi/8$ satisfies $\tan(2\Theta) = -A/B = -1$ and achieves equipartition.
- **Repaired formalization**: `Papers.arxiv_2603_14046.rotated_equipartition_iff_tan_eq` and `Papers.arxiv_2603_14046.exists_equipartition_angle` ([`Equipartition.lean`](Papers/arxiv_2603_14046/Equipartition.lean)).

### 2. Smoothness Obstruction at Isolated Umbilics in Theorem 3 (`Arxiv_macro.tex:308–357`)

- **Printed statement (`Arxiv_macro.tex:308–312`)**: *"Let $l$ be a null geodesic congruence. There are always local orthonormal vector fields $s$ and $\alpha$ both orthogonal to $l$ such that $g(\nabla_s l, s) - g(\nabla_\alpha l, \alpha) = 0$."*
- **Discrepancy**: Pointwise orthonormal screen vectors achieving equipartition always exist (`theorem3_equigen_pointwise`), and smooth local orthonormal vector fields exist around every non-umbilic point (where the shear tensor is nonzero) and around every point with locally vanishing shear (`theorem3_equigen_smooth_local`). However, around an isolated umbilic point where the shear vanishes to first order with odd winding index, the equipartition condition defines an unoriented line field rotating by $\pi$ around loops encircling the umbilic, so no continuous or smooth local vector-field frame $(s, \alpha)$ satisfying equipartition exists on any open neighborhood of the umbilic.
- **Counterexample theorem**: `Papers.arxiv_2603_14046.errata_theorem3_umbilic_no_smooth_frame` ([`Equipartition.lean`](Papers/arxiv_2603_14046/Equipartition.lean)). On `(umbilicDomain, umbilicMetric, umbilicL)`, along circles $(0, 0, r\cos\varphi, r\sin\varphi)$ around `umbilicOrigin = (0, 0, 0, 0)`, equipartition forces $(s_2^2 - s_3^2)\cos\varphi + 2 s_2 s_3 \sin\varphi = 0$, giving a complex phase $(s_2 + i s_3)^2 e^{-i\varphi} \in i\mathbb{R}$ whose lift $u(\varphi)e^{-i\varphi/2}$ flips sign upon $\varphi \mapsto \varphi + 2\pi$. Hence no open neighborhood `V` of `umbilicOrigin` carries continuous or smooth orthonormal screen vector fields satisfying equipartition.
- **Repaired formalization**: `Papers.arxiv_2603_14046.theorem3_equigen_pointwise` (everywhere pointwise on open neighborhoods) and `Papers.arxiv_2603_14046.theorem3_equigen_smooth_local` (smooth local frames on the non-umbilic and locally shear-free loci) ([`Equipartition.lean`](Papers/arxiv_2603_14046/Equipartition.lean)).

### 3. Radical Factor Typo in Example 2 Kerr Frame Vector $\alpha$ (`Arxiv_macro.tex:415–416`)

- **Printed statement (`Arxiv_macro.tex:415–416`)**:
  $$\alpha = \frac{1}{(\rho^2)^{3/2}}\left(\frac{2aMr\sqrt{(\rho^2)^2 + 4Ma^2 r\sin^2\theta}}{\Delta}\,\partial_t - a\sin\theta(\rho^2 - 4Mr)\,\partial_r - \frac{\rho^2 - 2Mr}{\Delta\sin\theta}\sqrt{(\rho^2)^2 + 4Ma^2 r\sin^2\theta}\,\partial_\varphi\right).$$
- **Discrepancy**: The coefficient under the radical in $\alpha$ is printed as $4Ma^2 r\sin^2\theta$ instead of $8Ma^2 r\sin^2\theta$, and the $\partial_t$ component omits the overall $\sin\theta$ factor required for orthonormality with $l$ (Eq. on line 411) and unit norm.
- **Counterexample theorem**: `Papers.arxiv_2603_14046.errata_kerr_printed_alpha_not_orthonormal` ([`KerrGeometry.lean`](Papers/arxiv_2603_14046/KerrGeometry.lean)). At Kerr parameters $M = 1, a = 1$, Boyer–Lindquist coordinates $(t, r, \theta, \varphi) = (0, 3, \pi/6, 0) \in \mathrm{kerrBLDomain}\;1\;1$, and $f \equiv 1$, the printed field `kerrBLAlphaPrinted` satisfies both $g(l, \alpha_{\mathrm{prt}}) \neq 0$ and $g(\alpha_{\mathrm{prt}}, \alpha_{\mathrm{prt}}) = 2922723 / 3084588 \neq 1$.
- **Repaired formalization**: `kerrBLAlpha` replaces $4Ma^2 r\sin^2\theta$ under the radical by $8Ma^2 r\sin^2\theta$ and restores the $\sin\theta$ factor in $\partial_t$, satisfying exact tetrad orthonormality (`Papers.arxiv_2603_14046.kerrBL_orthonormal`, `Papers.arxiv_2603_14046.kerrBL_isNullTetrad`) on all of `kerrBLDomain M a` ([`KerrGeometry.lean`](Papers/arxiv_2603_14046/KerrGeometry.lean)).

### 4. Sign Error in Example 2 Kerr Equipartition Rotation Angle (`Arxiv_macro.tex:423`)

- **Printed statement (`Arxiv_macro.tex:423`)**:
  $$\tan 2\Theta = (a^2 \cos^2\theta - 3r^2) / (4ar\cos\theta).$$
- **Discrepancy**: Propagating the sign omission in Eq. (7), the right-hand side of line 423 has the opposite sign. Using the orthonormal Kerr tetrad,
  $$g(\nabla_s l, s) - g(\nabla_\alpha l, \alpha) \propto a^2\cos^2\theta - 3r^2, \qquad g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s) \propto 4ar\cos\theta,$$
  so equipartition $g(\nabla_{\hat{s}} l, \hat{s}) = g(\nabla_{\hat{\alpha}} l, \hat{\alpha})$ holds if and only if
  $$\tan(2\Theta) = \frac{3r^2 - a^2\cos^2\theta}{4ar\cos\theta}.$$
- **Counterexample theorem**: `Papers.arxiv_2603_14046.errata_kerr_printed_rotangle_not_equipartition` ([`KerrExample.lean`](Papers/arxiv_2603_14046/KerrExample.lean)). At $M = 1, a = 1/2$, $(t, r, \theta, \varphi) = (0, 3, \pi/4, 0) \in \mathrm{kerrBLRotDomain}\;1\;(1/2)$, and $f \equiv 1$, the printed angle `kerrBLPrintedAngle` gives $\tan(2\Theta_{\mathrm{prt}}) = (a^2\cos^2\theta - 3r^2)/(4ar\cos\theta)$ yet $g(\nabla_{\hat{s}} l, \hat{s}) \neq g(\nabla_{\hat{\alpha}} l, \hat{\alpha})$.
- **Repaired formalization**: `kerrBLRotAngle` and `Papers.arxiv_2603_14046.kerrBL_rotated_equipartition` ([`KerrExample.lean`](Papers/arxiv_2603_14046/KerrExample.lean)).

### 5. Omitted Equipartition Hypothesis in Theorem 6 (`Arxiv_macro.tex:561–563`)

- **Printed statement (`Arxiv_macro.tex:561–563`)**: *"Let $(s, l, \alpha, n)$ be a foliation-adapted frame for a null foliation $\mathcal{F}_{2,N}$. Then the null geodesic congruence $l$ associated to this foliation is shear-free if and only if $(l, \alpha)$ is also an involutive pair."*
- **Discrepancy**: The proof at lines 564–575 checks only that for an adapted frame of $\mathrm{span}\{l, s\}$, involutivity of $(l, \alpha)$ is equivalent to the vanishing cross-shear component $g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s) = 0$. Without equipartition $g(\nabla_s l, s) = g(\nabla_\alpha l, \alpha)$ (i.e. assuming $\mathcal{F}_{2,N}$ is a null field sheet foliation rather than an arbitrary null foliation), both $(l, s)$ and $(l, \alpha)$ can be involutive while the diagonal shear $\frac{1}{2}\bigl(g(\nabla_s l, s) - g(\nabla_\alpha l, \alpha)\bigr)$ is nonzero.
- **Counterexample theorem**: `Papers.arxiv_2603_14046.errata_theorem6_cylindrical_counterexample` ([`ShearAndCurrent.lean`](Papers/arxiv_2603_14046/ShearAndCurrent.lean)). On the open Minkowski region $U = \{(t, x, y, z) \in \mathbb{R}^4 \mid x > 0\}$, the outgoing cylindrical null congruence $l = \partial_t + (x/r)\partial_x + (y/r)\partial_y$ with $s = -(y/r)\partial_x + (x/r)\partial_y$, $\alpha = \partial_z$, and $n = \frac{1}{2}(\partial_t - (x/r)\partial_x - (y/r)\partial_y)$ ($r = \sqrt{x^2 + y^2}$) satisfies `[l, s] = -(1/r) s` and `[l, α] = 0`, so both $\mathrm{span}\{l, s\}$ and $\mathrm{span}\{l, \alpha\}$ are involutive, while $g(\nabla_s l, s) = 1/r \neq 0 = g(\nabla_\alpha l, \alpha)$ gives `¬ IsShearFree`.
- **Repaired formalization**: `Papers.arxiv_2603_14046.l_alpha_involutive_iff_cross_zero` (for any `IsFoliationAdaptedFrame`) and `Papers.arxiv_2603_14046.theorem6_shearFree_iff_l_alpha_involutive` (assuming `IsNullFieldSheetFoliation`) ([`ShearAndCurrent.lean`](Papers/arxiv_2603_14046/ShearAndCurrent.lean)).

### 6. Sign and $y$-Dependent Term in Appendix 5.1 Current Formula (Eq. (16), `Arxiv_macro.tex:782–794`)

- **Printed statement (`Arxiv_macro.tex:782–794`)**:
  $$j = f(x^3, z)\bigl(\zeta\,l - \xi'(z)\,\tilde{s}\bigr), \quad \zeta = \frac{\xi'(z)(x\cos\xi(z) - y\sin\xi(z))\,\partial_{x^3} f(x^3, z) - u(x^3, z)\tan\xi(z)\,y - \partial_z f(x^3, z)}{f(x^3, z)}.$$
- **Discrepancy**: Computing $j^\sharp = (\star d \star F)^\sharp$ for $F = f(\Phi, z)(dt \wedge dz - \sin\xi(z)\,dx \wedge dz - \cos\xi(z)\,dy \wedge dz)$ with $\tilde{s} = -s + \frac{2}{\sin(2\xi(z))}\,l$ gives
  $$j^\sharp = \Bigl(-\partial_z f(\Phi, z) + \xi'(z)(x\cos\xi(z) - y\sin\xi(z))\,\partial_\Phi f(\Phi, z) - f(\Phi, z)\,\xi'(z)\cot\xi(z)\Bigr)\,l + f(\Phi, z)\,\xi'(z)\,\tilde{s}$$
  (or equivalently $j^\sharp = \bigl(-\partial_z f(\Phi, z) + \xi'(z)(x\cos\xi(z) - y\sin\xi(z))\,\partial_\Phi f(\Phi, z) + f(\Phi, z)\,\xi'(z)\tan\xi(z)\bigr)\,l - f(\Phi, z)\,\xi'(z)\,s$). Compared with lines 782–794, the printed $\tilde{s}$ coefficient has the opposite sign ($-\xi'(z)\tilde{s}$ instead of $+\xi'(z)\tilde{s}$), and the middle numerator term in $f\zeta$ prints $-u\,\tan\xi(z)\,y$ in place of $-f\,\xi'(z)\cot\xi(z)$.
- **Counterexample theorem**: `Papers.arxiv_2603_14046.errata_ex4_shearyj_counterexample` ([`MinkowskiShearingExample.lean`](Papers/arxiv_2603_14046/MinkowskiShearingExample.lean)). On `ex4AppDomain id contDiff_id` with $\xi(z) = z$, $f \equiv 1$, and $p_0 = (0, 0, 2, \pi/4)$, the actual current is $j^\sharp(p_0) = -l + \tilde{s}$ (independent of $y$), whereas the printed formula gives $j_{\mathrm{prt}} = -y\,l - \tilde{s} = -2\,l - \tilde{s}$, satisfying $j_{\mathrm{prt}} \neq j^\sharp$ and $j_{\mathrm{prt}} \neq -j^\sharp$.
- **Repaired formalization**: `Papers.arxiv_2603_14046.ex4FieldForm_emCurrentVec_sTilde_eq` and `Papers.arxiv_2603_14046.ex4FieldForm_emCurrentVec_eq` ([`MinkowskiShearingExample.lean`](Papers/arxiv_2603_14046/MinkowskiShearingExample.lean)).

### 7. Differentiation Variable Typo in Appendix 5.2 C-Metric Integrand (Appendix 5.2, `Arxiv_macro.tex:827`)

- **Printed statement (`Arxiv_macro.tex:825–829`)**:
  $$B(\beta, x, \varphi) = \int \Bigl[(2AMx^3 + x^2 - 1)\,\partial_\varphi A(\beta, x, \varphi) + (3AMx^2 + x)\,A(\beta, x, \varphi)\Bigr]\,d\varphi + \tilde{B}(\beta, x).$$
- **Discrepancy**: For $F = (x + y)\bigl(l^\flat \wedge (A(\beta, x, \varphi)\,\alpha^\flat + B(\beta, x, \varphi)\,s^\flat)\bigr)$, the closure condition $dF = 0$ equates $\partial_\varphi B$ with $(2AMx^3 + x^2 - 1)\,\partial_x A + (3AMx^2 + x)\,A$, requiring the partial derivative $\partial_x A(\beta, x, \varphi)$ rather than $\partial_\varphi A(\beta, x, \varphi)$ inside the $\varphi$-integral.
- **Counterexample theorem**: `Papers.arxiv_2603_14046.errata_cMetric_printed_not_closed` ([`CMetricExample.lean`](Papers/arxiv_2603_14046/CMetricExample.lean)). At $A = 1$, $M = 1/10$, $(y_1, y_2) = (3/2, 5/2)$, $A_0(\beta, x, \varphi) = x$, $\tilde{B} = 0$, and $p_0 = (0, 0, 2, 0)$ in coordinates $(t, x, y, \varphi)$, the printed 2-form `cMetricFieldFormPrinted` satisfies $dF_{p_0}(\partial_t, \partial_x, \partial_\varphi) = -1 \neq 0$, so `¬ F.IsClosed`.
- **Repaired formalization**: `cMetricB0` and `cMetricFieldForm` using $\partial_x A_0$ satisfy `cMetricFieldForm_isClosed`, `cMetricFieldForm_isNull`, `cMetricFieldForm_current_mem_span`, and `cMetricFieldForm_isForceFree` ([`CMetricExample.lean`](Papers/arxiv_2603_14046/CMetricExample.lean)).

### 8. Sign Error in Appendix 5.1 Adapted $l^\flat$ Coefficient (Eq. (15), `Arxiv_macro.tex:762–779`)

- **Printed statement (`Arxiv_macro.tex:762–779`)**: Eq. (15) writes the adapted-coordinate component $l_4 = (x\cos\xi(z) - y\sin\xi(z))\xi'(z)$, i.e.,
  $$l^\flat = -d\Phi + (x\cos\xi(z) - y\sin\xi(z))\xi'(z)\,dz \qquad (\Phi = t - x\sin\xi(z) - y\cos\xi(z)).$$
- **Discrepancy**: For $l = \partial_t + \sin\xi(z)\,\partial_x + \cos\xi(z)\,\partial_y$ and $\Phi = t - x\sin\xi(z) - y\cos\xi(z)$, we have $d\Phi = dt - \sin\xi(z)\,dx - \cos\xi(z)\,dy - (x\cos\xi(z) - y\sin\xi(z))\xi'(z)\,dz$, while $l^\flat = -dt + \sin\xi(z)\,dx + \cos\xi(z)\,dy$. Hence
  $$l^\flat = -d\Phi + (-x\cos\xi(z) + y\sin\xi(z))\xi'(z)\,dz,$$
  so the printed $dz$-coefficient $l_4$ has the opposite sign.
- **Counterexample theorem**: `Papers.arxiv_2603_14046.errata_ex4_eq15_l_flat_counterexample` ([`MinkowskiShearingExample.lean`](Papers/arxiv_2603_14046/MinkowskiShearingExample.lean)). On `ex4Domain id contDiff_id` with $\xi(z) = z$ and $p_0 = (0, 1, 0, 0)$, evaluating at $v = \partial_z$ gives the true value $l^\flat_{p_0}(\partial_z) = 0$ whereas the printed Eq. (15) expression evaluates to $+2$.
- **Repaired formalization**: `Papers.arxiv_2603_14046.ex4_l_flat_eq_adapted` proves the corrected identity with $(-x\cos\xi(z) + y\sin\xi(z))\xi'(z)$ ([`MinkowskiShearingExample.lean`](Papers/arxiv_2603_14046/MinkowskiShearingExample.lean)).

### Minor Printed Formula Slips

- **Eq. (14) ordering (`Arxiv_macro.tex:599–600`)**: Line 599 writes $F = (u\cdot\kappa)\, l^\flat \wedge \alpha^\flat$ whereas line 600 writes the coordinate form $+\alpha^\flat \wedge l^\flat = -l^\flat \wedge \alpha^\flat$ (matching Theorem 1, line 207); `ex4FieldForm` adopts $\alpha^\flat \wedge l^\flat$.
- **Sachs shear trace subtraction (`Arxiv_macro.tex:531,535`)**: Lines 531 and 535 print $\frac{1}{2}\theta h_{\mu\nu}$ in 2D screen space, inconsistent by a factor of $1/2$ with $\theta = \frac{1}{2} h^{\mu\nu} B_{\mu\nu}$ (Eq. (4)) and trace-free Eq. (11) ($\sigma_{\mu\nu} = B_{(\mu\nu)} - \theta h_{\mu\nu}$); `nullShearTensor` implements the trace-free Eq. (4)/Eq. (11) definition.
- **Example 1 $\hat\alpha$ sign (`Arxiv_macro.tex:384`)**: Line 384 prints $\hat{\alpha} = (s - \alpha)/\sqrt{2}$ for $\Theta = \pi/4$, whereas the rotation convention $\hat{\alpha} = -\sin\Theta\, s + \cos\Theta\,\alpha$ (Eq. (6)) yields $\hat{\alpha} = (-s + \alpha)/\sqrt{2}$; `schwarzschildEFRotatedAlpha` uses the Eq. (6) rotation (`rotatedAlpha` at $\Theta = \pi/4$).

