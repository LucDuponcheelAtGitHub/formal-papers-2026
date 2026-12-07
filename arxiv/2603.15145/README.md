# The moment of inertia tensor of an oloid (`arXiv:2603.15145`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The moment of inertia tensor of an oloid* by Sander G. Huisman (`paper.tex`).

## Source & Attribution

- **Title**: *The moment of inertia tensor of an oloid*
- **Author(s)**: Sander G. Huisman
- **Copyright**: Copyright © 2026 Sander G. Huisman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.15145 (`arXiv:2603.15145v1`, Publication Date `2026-03-16`); arXiv math.MG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, geometric symmetry arguments, parametric surface and solid change-of-variables reductions, geometric outward-normal and intrinsic 2D Hausdorff boundary surface integrals, divergence-theorem derivations, closed-form elliptic integral evaluations, Gauss arithmetic-geometric mean (AGM) representations, certified numerical bounds, and the intrinsic Hausdorff surface-area evaluation ($A = 4\pi$) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms.

Notes on specific parts of `paper.tex`:
- **Appendix area calculation (`paper.tex:186`)**: Line 186 omits a factor of $2$ on the constant $+1$ term when distributing $2$ into the surface area integrand. Both the exact $2\pi \ne 4\pi$ evaluation of the printed integral and the repaired $4\pi$ derivation are proved under standard Lean axioms; see [Formalization Notes](#formalization-notes).
- **Sign convention on $I_{xy}$ display (`paper.tex:68`)**: The symmetry discussion displays $I_{xy} = \iiint_V x y\,\mathrm{d}V$ without the leading minus sign from the general tensor definition ($I_{ij} = \iiint_V \rho(x_k x_k \delta_{ij} - x_i x_j)\,\mathrm{d}V$). On the symmetric unit oloid both sides equal $0$, which is verified explicitly in `Papers.arxiv_2603_15145.integral_unitOloid_xy_zero` and `Papers.arxiv_2603_15145.unitOloidInertia_01_eq_pos_integral`.
- **Empirical numerical checks (`paper.tex:130`)**: The paper's passing remarks referencing floating-point numerical quadrature of `eq:finaleqxx`/`eq:finaleqyy` and a $10^6$-sample Monte Carlo estimate (to 2 decimal places) describe empirical simulation checks rather than mathematical claims; instead, the paper's 14- and 20-decimal-place bounds are formally certified from Gauss's AGM iteration and 20-digit $\pi$ bounds in `InertiaEvaluation.lean`.

## Canonical Carriers & Upstream Reuse

- **Ambient 3D space & oloid body**: `EuclideanSpace ℝ (Fin 3)` and `convexHull ℝ (circle₁ ∪ circle₂)` (`unitOloid`, `oloid r`), using Lebesgue volume measure on `EuclideanSpace ℝ (Fin 3)` and Carathéodory / Haar measure infrastructure (`TauCeti.Analysis.Convex.Caratheodory`).
- **Rigid-body mass, center of mass & inertia tensor**: Canonical `Dynamics.setMass`, `Dynamics.setCOM`, `Dynamics.setInertiaTensor`, and `Dynamics.setInertiaTensor_transpose` (`PaperLib.Dynamics.RigidBody.ContinuousInertia`) with `Matrix.diagonal` on `Matrix (Fin 3) (Fin 3) ℝ` (`unitOloidVolume`, `oloidVolume`, `unitOloid_setCOM_zero`, `unitOloidInertia`).
- **Parametric surface geometry & Hausdorff surface area**: Canonical `InnerProductGeometry.cross3` (`PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix`), `ParametricSurface.normalCross`, `ParametricSurface.unitNormal`, `ParametricSurface.surfaceAreaElement`, `ParametricSurface.euclideanHausdorffMeasure_image_eq_lintegral_surfaceAreaElement`, and `ParametricSurface.integral_biUnion_eq_sum_integral_surfaceAreaElement` (`PaperLib.Geometry.DifferentialGeometry.ParametricSurface.{Basic,Area}`), together with 2D Euclidean Hausdorff measure `μHE[2]` (`TauCeti.Geometry.Euclidean.Volume.Measure`), `LipschitzOnWith.euclideanHausdorffMeasure_image_le` (`TauCeti.MeasureTheory.Measure.Haar.Lipschitz`), and planar coordinates `EuclideanGeometry.{planarPoint,planarMeasurableEquiv}` (`PaperLib.Geometry.Euclidean.SquareDiskArea.Basic`).
- **Elliptic integrals & AGM**: `TauCeti.Real.legendreK`, `TauCeti.Real.legendreEc`, `TauCeti.Real.legendreF`, `TauCeti.Real.legendreE`, `TauCeti.Real.legendreK_eq_pi_div_two_mul_agm`, `TauCeti.Real.hasSum_legendreEc_agm`, `TauCeti.Real.legendreEc_eq_agm_tsum`, `NNReal.agm`, `NNReal.agmSequences`, and `Real.pi_gt_d20`/`Real.pi_lt_d20`, bridged from TauCeti's modulus $k = \sqrt{3}/2$ to Huisman's parameter $m = k^2 = 3/4$.

## Module Structure

- [`Papers/arxiv_2603_15145.lean`](Papers/arxiv_2603_15145/): Root module exporting all ten formalization modules.
- [`Geometry.lean`](Papers/arxiv_2603_15145/Geometry.lean): Convex-hull construction of `unitOloid` and `oloid r`, compactness, measurability, reflection symmetries, `Dynamics.setMass`/`Dynamics.setCOM`/`Dynamics.setInertiaTensor` definitions, vanishing off-diagonal inertia components, $I_{yy} = I_{zz}$, and $r^3 / r^5$ scaling laws.
- [`EllipticIntegrals.lean`](Papers/arxiv_2603_15145/EllipticIntegrals.lean): Parameter-to-modulus bridge ($m = k^2 = 3/4$) and fundamental theorem of calculus evaluations of the definite trigonometric integrals for $V$, $I_{xx}$, and $I_{yy}$.
- [`SurfaceParametrization.lean`](Papers/arxiv_2603_15145/SurfaceParametrization.lean): Ruled surface parametrization $P_\pm(m, t)$ (`\eqref{eq:para}`), open-rectangle chart maps `oloidChartPlus` / `oloidChartMinus`, tangent derivatives, `InnerProductGeometry.cross3` / `ParametricSurface.normalCross` normal (`\eqref{eq:cross}`), and polynomial $m$-integrations reducing `\eqref{eq:finaleqxx}` and `\eqref{eq:finaleqyy}`.
- [`SolidParametrization.lean`](Papers/arxiv_2603_15145/SolidParametrization.lean): 3D solid parametrization $\Psi(s, m, t)$ on $(-1, 1) \times (0, 1) \times (-2\pi/3, 2\pi/3)$, injectivity, supporting hyperplanes, boundary decomposition (`unitOloid_frontier_decomp`), and null-boundary equivalence to `unitOloid`.
- [`SolidReduction.lean`](Papers/arxiv_2603_15145/SolidReduction.lean): Jacobian determinant computation and 3D change-of-variables reduction of $V$, $I_{xx}$, and $I_{yy}$ to 1D $t$-integrals.
- [`SurfaceArea.lean`](Papers/arxiv_2603_15145/SurfaceArea.lean): Frontier membership (`oloidParamPlus_mem_frontier_unitOloid`, `oloidParamMinus_mem_frontier_unitOloid`), sheet injectivity `Set.InjOn`, `μHE[2]`-a.e. coverage of `frontier unitOloid`, intrinsic Hausdorff surface area `unitOloidSurfaceArea := (μHE[2] (frontier unitOloid)).toReal` = $4\pi$, and standard-Lean-axioms evaluation/refutation of the printed `paper.tex:186` integral (`2\pi \ne 4\pi`).
- [`BoundarySurface.lean`](Papers/arxiv_2603_15145/BoundarySurface.lean): Geometric outward unit normal predicate `IsOloidOutwardNormal` and field `oloidOutwardNormal`, uniqueness against `ParametricSurface.unitNormal`, and reduction of intrinsic 2D Hausdorff boundary surface integrals $\int_{p \in \mathrm{frontier\ unitOloid}} \langle F(p), \nu(p) \rangle\,\mathrm{d}\mu_{HE}[2](p)$ to 2D parametric integrals for `reflectZ`-equivariant fields.
- [`BoxDivergence.lean`](Papers/arxiv_2603_15145/BoxDivergence.lean): Analytic box-divergence limit (`piola_divergence_limit`) and Fubini interchange (`swap_double_integral_oloid`) over exhausting parameter boxes.
- [`DivergenceBridge.lean`](Papers/arxiv_2603_15145/DivergenceBridge.lean): Divergence-theorem reduction of $I_{xx}$ and $I_{yy}$ connecting the 3D volume integrals, intrinsic 2D Hausdorff boundary surface integrals (`unitOloidInertia_xx_eq_boundary_integral`, `unitOloidInertia_yy_eq_boundary_integral`), and parametric double integrals `\eqref{eq:intixx}`--`\eqref{eq:finaleqyy}`.
- [`InertiaEvaluation.lean`](Papers/arxiv_2603_15145/InertiaEvaluation.lean): Main closed-form formulas, Gauss AGM series and quadratic convergence bound, and certified numerical decimal bounds.

## Key Theorems

- Volume, center of mass, and scaling: `Papers.arxiv_2603_15145.unitOloid_setCOM_zero`, `Papers.arxiv_2603_15145.unitOloidVolume_eq_elliptic`, `Papers.arxiv_2603_15145.unitOloidVolume_eq_param_elliptic`, `Papers.arxiv_2603_15145.oloidVolume_eq_elliptic`.
- Surface area (intrinsic 2D Hausdorff measure): `Papers.arxiv_2603_15145.unitOloidSurfaceArea_eq_four_pi`, `Papers.arxiv_2603_15145.euclideanHausdorffMeasure_frontier_unitOloid`.
- Intrinsic boundary surface integral & divergence-theorem links: `Papers.arxiv_2603_15145.unitOloidInertia_xx_eq_boundary_integral`, `Papers.arxiv_2603_15145.boundary_integral_xx_eq_surface_double_integral`, `Papers.arxiv_2603_15145.unitOloidInertia_yy_eq_boundary_integral`, `Papers.arxiv_2603_15145.boundary_integral_yy_eq_surface_double_integral`.
- Principal inertia moments (both via the divergence theorem and via 3D solid reduction):
  - `Papers.arxiv_2603_15145.unitOloidInertia_xx_eq_elliptic_via_divergence`, `Papers.arxiv_2603_15145.unitOloidInertia_xx_eq_elliptic`
  - `Papers.arxiv_2603_15145.unitOloidInertia_yy_eq_elliptic_via_divergence`, `Papers.arxiv_2603_15145.unitOloidInertia_yy_eq_elliptic`
  - `Papers.arxiv_2603_15145.unitOloidInertia_zz_eq_elliptic`
  - `Papers.arxiv_2603_15145.unitOloidInertia_eq_closed_form_diagonal`, `Papers.arxiv_2603_15145.oloidInertia_eq_closed_form_diagonal`
- Gauss AGM representation & convergence: `Papers.arxiv_2603_15145.legendreK_sqrt_three_div_two_eq_agm`, `Papers.arxiv_2603_15145.legendreEc_sqrt_three_div_two_eq_agm_tsum`, `Papers.arxiv_2603_15145.agmSequences_oloid_quadratic_bound`.
- Certified decimal bounds:
  - `Papers.arxiv_2603_15145.unitOloidVolume_bounds` ($3.05241846842437 < V < 3.05241846842438$)
  - `Papers.arxiv_2603_15145.unitOloidInertia_xx_bounds` ($0.76535025749314262939 < I_{xx} < 0.76535025749314262940$)
  - `Papers.arxiv_2603_15145.unitOloidInertia_yy_bounds` ($1.45551287346920034498 < I_{yy} < 1.45551287346920034499$)
  - `Papers.arxiv_2603_15145.unitOloidInertia_zz_bounds` ($1.45551287346920034498 < I_{zz} < 1.45551287346920034499$)

## Formalization Notes

Formalization notes for *The moment of inertia tensor of an oloid* by Sander G. Huisman (`paper.tex`, `arXiv:2603.15145`).

### 1. Missing factor of 2 on the constant term in the Appendix surface area integrand (`paper.tex:186`)

- **Source location**: `paper.tex:185--189` (Section *Appendix: Area calculation*).
- **Statement discrepancy**: Line 185 writes the total surface area as
  $$A = 2 \int_0^1 \int_{-2\pi/3}^{2\pi/3} \left\Vert \frac{\mathrm{d}P}{\mathrm{d}m} \times \frac{\mathrm{d}P}{\mathrm{d}t} \right\Vert \mathrm{d}t\,\mathrm{d}m,$$
  where the Euclidean norm of the cross product for $0 \le m \le 1$ and $-2\pi/3 < t < 2\pi/3$ simplifies to
  $$\left\Vert \frac{\mathrm{d}P}{\mathrm{d}m} \times \frac{\mathrm{d}P}{\mathrm{d}t} \right\Vert = \frac{(2 - 3m)\cos(t) + 1}{\cos(t/2)\sqrt{2\cos(t) + 1}}.$$
  When distributing the outer factor of $2$ into the numerator on line 186, the paper prints $((4 - 6m)\cos(t) + 1)$ instead of $((4 - 6m)\cos(t) + 2)$:
  $$\text{Line 186 (printed): } \int_0^1 \int_{-2\pi/3}^{2\pi/3} \frac{(4 - 6m)\cos(t) + 1}{\cos(t/2)\sqrt{2\cos(t) + 1}} \mathrm{d}t\,\mathrm{d}m.$$
  Integrating the printed expression over $m \in [0, 1]$ gives $(\cos(t) + 1) / (\cos(t/2)\sqrt{2\cos(t) + 1}) = 2\cos(t/2)/\sqrt{2\cos(t) + 1}$, which integrates over $t \in [-2\pi/3, 2\pi/3]$ to $2\pi \ne 4\pi$, whereas lines 187--188 have the correct numerator $((4 - 6m)\cos(t) + 2)$ yielding $\cos(t) + 2$ after the $m$-integral and total area $4\pi$.
- **Lean refutation & repair (proved under standard Lean axioms in [`SurfaceArea.lean`](Papers/arxiv_2603_15145/SurfaceArea.lean))**:
  - Printed line-186 integral evaluation and refutation (`= 2\pi` and `\ne 4\pi`, in both integration orders):
    - `Papers.arxiv_2603_15145.integral_appendix_line186_eq_two_pi`
    - `Papers.arxiv_2603_15145.integral_appendix_line186_ne_four_pi`
    - `Papers.arxiv_2603_15145.integral_appendix_line186_iterated_dm_eq_two_pi`
    - `Papers.arxiv_2603_15145.integral_appendix_line186_iterated_dm_ne_four_pi`
  - Repaired integrand identity and intrinsic Hausdorff surface-area proof (`= 4\pi`):
    - `Papers.arxiv_2603_15145.norm_oloidNormalPlus`
    - `Papers.arxiv_2603_15145.two_mul_norm_oloidNormalPlus`
    - `Papers.arxiv_2603_15145.unitOloidSurfaceArea_eq_trig_integral`
    - `Papers.arxiv_2603_15145.unitOloidSurfaceArea_eq_four_pi`
    - `Papers.arxiv_2603_15145.euclideanHausdorffMeasure_frontier_unitOloid`
