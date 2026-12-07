# Formalization of *On continuous 2-frieze patterns* (`arXiv:2603.19872v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Serge Tabachnikov's preprint *On continuous 2-frieze patterns*
(`arXiv:2603.19872v1`, compiled LaTeX source `Draft5.tex`).

## Source & Attribution

- **Title**: *On continuous 2-frieze patterns*
- **Author(s)**: Serge Tabachnikov
- **Copyright**: Copyright © 2026 Serge Tabachnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.19872 (`arXiv:2603.19872`, `arXiv:2603.19872v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved inside `namespace Papers.arxiv_2603_19872` unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems and no open-conjecture hypotheses.

The formalization covers every compiled definition, lemma, proposition, theorem, corollary, and concrete example across Sections 1–5 of `Draft5.tex`, using canonical carriers from `Mathlib`, `TauCeti` (`TauCeti.Diff` and `AddCircle` lifts), and `PaperLib` (`Projectivization.projectiveQuadric`, `Dynamics.schwarzian`, and `Real.signedCbrt`). Two verified sign discrepancies in `Draft5.tex` (Section 4 line 575 and Example 14) are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv-2603.19872.lean`](Papers/arxiv_2603_19872/) | Umbrella export | Re-exports all 11 modules |
| [`Defs.lean`](Papers/arxiv_2603_19872/Defs.lean) | §2–4 (Def. 1, Def. 2, Def. 3, Lem. 4) | `partialX`, `partialY`, `wronskianDet`, `IsContinuousFrieze`, `IsClosedContinuousFrieze`, `sineFrieze`, `IsContinuousTwoFrieze`, `IsClosedContinuousTwoFrieze`, `IsPositiveClosedContinuousTwoFrieze`, `IsContinuousSL3Tiling`, `IsTameContinuousSL3Tiling`, `cosineTwoFrieze`, `IsContinuousSL3Tiling.isContinuousTwoFrieze`, `IsClosedContinuousTwoFrieze.isContinuousSL3Tiling`, `IsContinuousSL3Tiling.isTameContinuousSL3Tiling` |
| [`SymplecticCore.lean`](Papers/arxiv_2603_19872/SymplecticCore.lean) | §2 & §5 analytic core | `planarWronskian`, `dirDerivLogY1`, `dirDerivWronskian`, `dirDerivLogWronskian`, `deriv_deform_logDeriv_y1`, `deriv_deform_logDeriv_planarWronskian`, `agdMatrix`, `agdSymplecticIntegral`, `div_triple_zero_double_zero_smooth`, `clusterTwoFormSummand`, `clusterLatticeSummand`, `tendsto_cluster_exhaustion_agdSymplecticIntegral` |
| [`ContinuousFrieze.lean`](Papers/arxiv_2603_19872/ContinuousFrieze.lean) | §2 (Thm. 1, affine formula, `Diff_+(S^1)`) | `IsFriezeCurveLift`, `projCurveOfLift`, `trigLift`, `reparamFriezeLift`, `SL2LiftEquiv`, `hillPotential`, `IsClosedAntiPeriodicHillPotential`, `friezeOfLift`, `liftOfFrieze`, `friezeCurveEquiv`, `affineFrieze`, `isContinuousFrieze_affineFrieze`, `IsOrientationPreservingCircleDiff`, `exists_isFriezeCurveLift_of_circleDiff` |
| [`ProjectiveCurves.lean`](Papers/arxiv_2603_19872/ProjectiveCurves.lean) | §4 (Lem. 5, Prop. 6, Lem. 7) | `det3`, `dualSL3Act`, `IsUnimodularLift3`, `IsLocallyConvexLift3`, `unimodularNormalize3`, `dualLift3`, `odeCoeffQ3`, `odeCoeffR3`, `IsUnimodularLift3.ode_eq_zero`, `ode3_unique`, `tilingFromCurves`, `isTameContinuousSL3Tiling_iff_exists_tilingFromCurves`, `existsUnique_sl3_of_tilingFromCurves_eq`, `twoFriezePartner_tilingFromCurves`, `isContinuousTwoFrieze_tilingFromCurves` |
| [`ClosedFriezeCorrespondence.lean`](Papers/arxiv_2603_19872/ClosedFriezeCorrespondence.lean) | §4 (Prop. 8, Cor. 9, Thm. 3) | `IsClosedUnimodularLift3`, `IsClosedLocallyConvexProjCurve3`, `dualProjCurve3`, `isClosedContinuousTwoFrieze_tilingFromCurves_iff`, `IsClosedContinuousTwoFrieze.eq_swap`, `IsConvexUnimodularLift3`, `IsConvexProjCurve3`, `isPositiveClosedContinuousTwoFrieze_tilingFromCurves_iff`, `closedTwoFriezeCurveEquiv`, `positiveClosedTwoFriezeCurveEquiv` |
| [`ConicSelfDuality.lean`](Papers/arxiv_2603_19872/ConicSelfDuality.lean) | §4 (Ex. 10, Ex. 11, Lem. 12, affine 2-frieze) | `conicEllipseLift`, `conicEllipseQuadric`, `projCurve3OfClosedLift_conicEllipseLift_mem_projectiveQuadric`, `powerCurveLift`, `powerTwoFrieze`, `quadraticPowerTwoFrieze`, `projLengthInvariant`, `isClosedLocallyConvexProjCurve3_selfDual_iff_conic`, `IsClosedContinuousTwoFrieze.selfDual_iff_exists_conic`, `affineTwoFrieze`, `isClosedContinuousTwoFrieze_affineTwoFrieze` |
| [`FriezeReduction.lean`](Papers/arxiv_2603_19872/FriezeReduction.lean) | §4 (Eq. (6), Lem. 13, Ex. 14) | `projCurvaturePotential`, `reparamUnimodularLift3`, `projCurvaturePotential_reparam_comm`, `closedUnimodularLift3_reparam_projCurvaturePotential`, `continuousFrieze_from_sl3Tiling_ode`, `closedContinuousFrieze_from_positiveTwoFrieze_ode`, `eulerFriezeLift`, `eulerPowerFrieze`, `powerCurve_frieze_ode_sign_counterexample`, `powerCurve_discriminant_pos`, `powerCurve_repaired_frieze_ode` |
| [`SymplecticGauge.lean`](Papers/arxiv_2603_19872/SymplecticGauge.lean) | §5 flag & $\mathfrak{sl}_3$ gauge slice | `IsFlagNormalizedLift3`, `frameMatrix3`, `flagNormSL3`, `existsUnique_sl3_flagNormalized`, `y1_pos_of_isConvex_isFlagNormalized`, `planarWronskian_pos_of_isConvex_isFlagNormalized`, `exists_positive_ode_basis_of_isConvexUnimodularLift3`, `IsUnimodularTangentVec`, `IsGaugeFixedTangentVec`, `exists_smooth_unimodular_deformation`, `gaugeFixTangentVec`, `existsUnique_sl3_gaugeFix` |
| [`Symplectic.lean`](Papers/arxiv_2603_19872/Symplectic.lean) | §5 (Lem. 15, Lem. 16, Eq. (10), Thm. 4) | `tilingVarF`, `tilingVarG`, `deriv_deform_tilingFromCurves_F`, `deriv_deform_tilingFromCurves_G`, `curve_deriv_logDeriv_y1`, `curve_deriv_logDeriv_planarWronskian`, `agdCurveSymplecticForm`, `ModuliTangentPair3`, `agdModuliSymplecticForm`, `clusterSymplectic_continuous_limit_eq_agdCurveSymplecticForm`, `flagCircleLift`, `agdCurveSymplecticForm_flagCircleLift_eq` |
| [`FriezeSymplecticGauge.lean`](Papers/arxiv_2603_19872/FriezeSymplecticGauge.lean) | §2 planar gauge & deformations | `IsFriezeFlagLift2`, `frameMatrix2`, `friezeFlagNormSL2`, `existsUnique_sl2_friezeFlagNormalized`, `IsFriezeTangentVec`, `virasoroCurveVec`, `eq_virasoroCurveVec_of_isFriezeTangentVec`, `IsFriezeGaugeFixed`, `friezeGaugeFixTangentVec`, `existsUnique_sl2_friezeGaugeFix`, `friezeVar`, `deriv_deform_friezeOfLift`, `exists_smooth_frieze_deformation` |
| [`FriezeSymplectic.lean`](Papers/arxiv_2603_19872/FriezeSymplectic.lean) | §2 (Thm. 2) | `div_double_zero_simple_zero_smooth`, `hillVar`, `deriv_deform_hillPotential`, `kirillovVirasoroForm`, `kirillovCurveSymplecticForm`, `friezeLogSymplecticIntegral`, `friezeClusterSummand`, `friezeCluster_continuous_limit_eq_kirillov`, `FriezeModuliTangentPair`, `kirillovModuliSymplecticForm`, `circleDiff_friezeCluster_continuous_limit_eq_kirillov`, `trigLift_kirillov_eq` |

## Statement Correspondence (`Draft5.tex`)

| Source Item (`Draft5.tex`) | Primary Lean Formalization |
| --- | --- |
| Discrete frieze & 2-frieze diamond limits (§2–3) | `deriv_deriv_friezeDiamondDiff_zero`, `deriv_deriv_twoFriezeDiamondDiff_zero` |
| Def. 1 (closed continuous frieze), $y-x$, $\sin(y-x)$ | `IsContinuousFrieze`, `IsClosedContinuousFrieze`, `isClosedContinuousFrieze_sineFrieze` |
| Thm. 1 (frieze–curve correspondence), Hill eq., affine formula | `friezeCurveEquiv`, `IsFriezeCurveLift.hillEquation`, `isContinuousFrieze_affineFrieze` |
| Thm. 2 (Kirillov symplectic limit), `Diff_+(S^1)/SL_2(ℝ)` | `friezeCluster_continuous_limit_eq_kirillov`, `circleDiff_friezeCluster_continuous_limit_eq_kirillov`, `kirillovModuliSymplecticForm`, `trigLift_kirillov_ne_zero` |
| Def. 2 (continuous 2-frieze) & Def. 3 (continuous $\mathrm{SL}_3$-tiling), $1 - \cos(x-y)$ | `IsContinuousTwoFrieze`, `IsClosedContinuousTwoFrieze`, `IsPositiveClosedContinuousTwoFrieze`, `IsContinuousSL3Tiling`, `isPositiveClosedContinuousTwoFrieze_cosineTwoFrieze` |
| Lem. 4 (2-friezes and $\mathrm{SL}_3$-tilings) & tameness | `IsContinuousSL3Tiling.isContinuousTwoFrieze`, `IsClosedContinuousTwoFrieze.isContinuousSL3Tiling`, `IsContinuousSL3Tiling.isTameContinuousSL3Tiling` |
| Lem. 5 (dual curve lift) | `dualLift3`, `IsUnimodularLift3.dualLift3`, `IsUnimodularLift3.dualLift3_dualLift3` |
| Prop. 6 (tilings from curve pairs) & uniqueness | `isTameContinuousSL3Tiling_iff_exists_tilingFromCurves`, `existsUnique_sl3_of_tilingFromCurves_eq` |
| Lem. 7 (partner tiling formula) | `twoFriezePartner_tilingFromCurves`, `isContinuousTwoFrieze_tilingFromCurves` |
| Prop. 8 (closedness and positivity) & Cor. 9 (symmetry) | `isClosedContinuousTwoFrieze_tilingFromCurves_iff`, `IsClosedContinuousTwoFrieze.eq_swap` |
| Thm. 3 (2-frieze–curve correspondence) | `closedTwoFriezeCurveEquiv`, `positiveClosedTwoFriezeCurveEquiv` |
| Ex. 10 (conic) & Ex. 11 (power-law family) | `projCurve3OfClosedLift_conicEllipseLift_mem_projectiveQuadric`, `tilingFromCurves_powerCurveLift_eq_powerTwoFrieze`, `not_isDoublyPeriodic_quadraticPowerTwoFrieze` |
| Lem. 12 (self-dual 2-friezes as conics) & affine 2-frieze | `IsClosedContinuousTwoFrieze.selfDual_iff_exists_conic`, `isClosedContinuousTwoFrieze_affineTwoFrieze` |
| Eq. (6) (projective curvature reduction), Lem. 13 (reduced frieze ODE), Ex. 14 (power-curve frieze) | `closedUnimodularLift3_reparam_projCurvaturePotential`, `continuousFrieze_from_sl3Tiling_ode`, `closedContinuousFrieze_from_positiveTwoFrieze_ode`, `powerCurve_repaired_frieze_ode` |
| Lem. 15 (directional derivatives), Lem. 16 (AGD symplectic form), Eq. (10) (wedge form) | `curve_deriv_logDeriv_y1`, `curve_deriv_logDeriv_planarWronskian`, `agdCurveSymplecticForm_eq_expanded`, `agdCurveSymplecticForm_eq_formDensity_integral` |
| Thm. 4 (cluster symplectic limit) | `clusterSymplectic_continuous_limit_eq_agdCurveSymplecticForm`, `agdModuliSymplecticForm`, `agdCurveSymplecticForm_flagCircleLift_ne_zero` |

## Formalization Notes

This document records verified mathematical sign slips in the compiled LaTeX source
`Draft5.tex` (`arXiv:2603.19872v1`) identified during formalization
in Lean 4.

### 1. Sign of the determinant formulas for $q$ and $r$ in Section 4 (`Draft5.tex`, line 575)

- **Source location**: `Draft5.tex`, Section 4 (Continuous 2-friezes and projective curves),
  line 575, following the 3rd-order ODE (line 571).
- **Compiled text**: For a unimodular lift $\Gamma(x) \subset \mathbb{R}^3$ satisfying
  $\det(\Gamma, \Gamma', \Gamma'') = 1$ and $\Gamma'''(x) + q(x)\,\Gamma'(x) + r(x)\,\Gamma(x) = 0$,
  line 575 states:
  $$\det(\Gamma, \Gamma'', \Gamma''') = -q, \qquad \det(\Gamma', \Gamma'', \Gamma''') = r.$$
- **Mathematical correction**: Substituting $\Gamma''' = -q\Gamma' - r\Gamma$ and using
  $\det(\Gamma, \Gamma'', \Gamma') = -\det(\Gamma, \Gamma', \Gamma'') = -1$ and
  $\det(\Gamma', \Gamma'', \Gamma) = \det(\Gamma, \Gamma', \Gamma'') = +1$ gives
  $$\det(\Gamma, \Gamma'', \Gamma''') = +q, \qquad \det(\Gamma', \Gamma'', \Gamma''') = -r.$$
  (The subsequent Cramer elimination on lines 601–613 solves $F_{xxx} + q F_x + r F = F_{xxxy} + q
  F_{xy} + r F_y = 0$ directly and obtains the exact expression for $-q$ on line 605; consequently,
  line 621 and Lemma 13 (lines 626–639) are unaffected.)
- **Formalization & witness**:
  - `Papers.arxiv_2603_19872.odeCoeffQ3`, `Papers.arxiv_2603_19872.odeCoeffR3`, and
    `Papers.arxiv_2603_19872.IsUnimodularLift3.ode_eq_zero` in
    [`ProjectiveCurves.lean`](Papers/arxiv_2603_19872/ProjectiveCurves.lean) formalize the exact relations
    $q = \det(\Gamma, \Gamma'', \Gamma''')$ and $r = -\det(\Gamma', \Gamma'', \Gamma''')$.
  - `Papers.arxiv_2603_19872.powerCurve_euler_ode` and
    `Papers.arxiv_2603_19872.powerCurve_det3_odeCoeffQ3` in
    [`FriezeReduction.lean`](Papers/arxiv_2603_19872/FriezeReduction.lean) verify on the power-law curve
    $\Gamma(x) = (x^a/(b-c), x^b/(c-a), x^c/(a-b))$ ($a + b + c = 3$, pairwise distinct) that
    $\Gamma''' + \frac{ab + bc + ca - 2}{x^2}\Gamma' + \frac{-abc}{x^3}\Gamma = 0$ while
    $\det(\Gamma, \Gamma'', \Gamma''') = +\frac{ab + bc + ca - 2}{x^2} = +q$.

### 2. Sign slip and extraneous condition in Example 14 (lines 652–667)

- **Source location**: `Draft5.tex`, Section 4 (Continuous 2-friezes and projective curves),
  Example 14, lines 652–667.
- **Compiled text**: For $F(x, y) = \frac{x^a y^{2-a}}{(a-b)(a-c)} + \frac{x^b y^{2-b}}{(b-c)(b-a)} +
  \frac{x^c y^{2-c}}{(c-a)(c-b)}$ and $\Gamma(x) = (x^a/(b-c), x^b/(c-a), x^c/(a-b))$ with
  $a + b + c = 3$ and $ab + bc + ca > 1$, lines 654–667 write $-q = \det(\Gamma, \Gamma'',
  \Gamma''') = \frac{ab + bc + ca - 2}{x^2}$, hence $\frac{H_{xx}}{H} = \frac{ab + bc + ca - 2}{4
  x^2}$, with general solution $H(x, y) = C_1(y) x^{\alpha_1} + C_2(y) x^{\alpha_2}$ where
  $\alpha_{2,1} = \frac{1 \pm \sqrt{ab + bc + ca - 1}}{2}$.
- **Counterexample under all standing assumptions**: Substituting $\det(\Gamma, \Gamma'',
  \Gamma''') = +q$ from Section 1 reverses the sign of the quotient in Lemma 13 (Section 4).
  Theorem
  `Papers.arxiv_2603_19872.powerCurve_frieze_ode_sign_counterexample` in
  [`FriezeReduction.lean`](Papers/arxiv_2603_19872/FriezeReduction.lean) evaluates $(a, b, c) = (3/2, 1, 1/2)$ and
  $(x, y) = (1, 2)$, where $a, b, c$ are pairwise distinct, $a + b + c = 3$,
  $ab + bc + ca = 11/4 > 1$, $x > 0$, $y > 0$, and
  $\det \begin{pmatrix} F & F_x \\ F_y & F_{xy} \end{pmatrix} = F(y, x) = 6\sqrt{2} - 8 > 0$.
  At this point, the exact right-hand side of Lemma 13 equals $-3/16$, whereas the printed display
  $\frac{ab + bc + ca - 2}{4 x^2}$ equals $+3/16 \ne -3/16$.
- **Sharp repair**:
  - `Papers.arxiv_2603_19872.powerCurve_frieze_ode_rhs` proves the exact identity
    $$\frac{1}{4}\frac{\det \begin{pmatrix} F & F_{xxx} \\ F_y & F_{xxxy} \end{pmatrix}}
      {\det \begin{pmatrix} F & F_x \\ F_y & F_{xy} \end{pmatrix}}
      = \frac{2 - (ab + bc + ca)}{4 x^2}$$
    whenever $a, b, c$ are pairwise distinct, $a + b + c = 3$, $x, y > 0$, and $F(y, x) \ne 0$.
  - Setting $\frac{H_{xx}}{H} = \frac{2 - (ab + bc + ca)}{4 x^2}$ yields the indicial equation
    $\beta(\beta - 1) = \frac{2 - (ab + bc + ca)}{4}$, whose discriminant
    $$3 - (ab + bc + ca) = \frac{(a - b)^2 + (b - c)^2 + (c - a)^2}{6}$$
    is strictly positive for *every* pairwise distinct triple $(a, b, c)$ with $a + b + c = 3$
    (`Papers.arxiv_2603_19872.powerCurve_discriminant_pos`), rendering the extra assumption
    $ab + bc + ca > 1$ unnecessary.
  - Theorem `Papers.arxiv_2603_19872.powerCurve_repaired_frieze_ode` verifies that
    `eulerPowerFrieze β₁ β₂` with $\beta_{1,2} = \frac{1 \mp \sqrt{3 - (ab + bc + ca)}}{2}$
    satisfies the exact ODE of Lemma 13 together with the frieze diamond identity and upper boundary
    conditions (`eulerPowerFrieze_ode_and_frieze`, `eulerPowerFrieze_boundary`).
