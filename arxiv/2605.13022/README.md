# A necessary condition for cylindrical curves in terms of curvature and torsion (`arXiv:2605.13022`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rafael López, *"A necessary condition for cylindrical curves in terms of curvature and torsion"* (`arXiv:2605.13022`, compiled from `cylindrical-curve-revised.tex`).

## Formalization Notes

All discrepancies below refer to the compiled LaTeX source `cylindrical-curve-revised.tex` (`arXiv:2605.13022`).

1. **Arc-length derivative of curvature $\kappa'(s)$ for Viviani's curve** (`cylindrical-curve-revised.tex`, line 592)
   - **Printed formula**:
     $$\kappa'(s) = \frac{\dot{\kappa}(t)}{v(t)} = \frac{3\sqrt{2}\sin t (7 + \cos t)}{2\rho^2 (3 + \cos t)^3 \sqrt{13 + 3\cos t}}.$$
   - **Note**: Differentiating $\kappa(t) = \frac{\sqrt{13 + 3\cos t}}{\rho (3 + \cos t)^{3/2}}$ with respect to $t$ yields
     $$\dot{\kappa}(t) = \frac{3\sin t \big((13 + 3\cos t) - (3 + \cos t)\big)}{2\rho (3 + \cos t)^{5/2} \sqrt{13 + 3\cos t}} = \frac{3\sin t (5 + \cos t)}{\rho (3 + \cos t)^{5/2} \sqrt{13 + 3\cos t}},$$
     where the factor of $2$ in the denominator cancels against $(13 + 3\cos t) - (3 + \cos t) = 2(5 + \cos t)$. Dividing by $v(t) = \rho\sqrt{(3 + \cos t)/2}$ gives $(5 + \cos t)$ instead of $(7 + \cos t)$ and no factor of $2$ in the denominator (note that equation `(31)` on line 598 of the same section already uses the corrected numerator factor $5 + \cos t$).
   - **Formalization**: For all $\rho > 0$ and $t \in \mathbb{R}$,
     $$\kappa'(s) = \frac{\dot{\kappa}(t)}{v(t)} = \frac{3\sqrt{2}\sin t (5 + \cos t)}{\rho^2 (3 + \cos t)^3 \sqrt{13 + 3\cos t}},$$
     defined as `vivianiKappaArcDeriv` and proved in `viviani_kappaArcDeriv_repair` ([Errata.lean](Papers/arxiv_2605_13022/Errata.lean)) via `hasDerivAt_vivianiKappa_div_speed` ([Examples.lean](Papers/arxiv_2605_13022/Examples.lean)).
   - **Formal counterexample**: `viviani_kappaArcDeriv_counterexample` ([Errata.lean](Papers/arxiv_2605_13022/Errata.lean)) verifies all standing Section 4.2 regularity, cylinder-inclusion, and biregularity assumptions for `vivianiCurve 1` ($\rho = 1$) at $t = \pi/2$ and shows that the true arc-length derivative $5\sqrt{2}/(9\sqrt{13})$ differs from the printed expression `printedVivianiKappaArcDeriv 1 (Real.pi / 2)` ($7\sqrt{2}/(18\sqrt{13})$).

2. **Squared sphere radius for Viviani's curve** (`cylindrical-curve-revised.tex`, line 594)
   - **Printed formula**: `"Moreover, r^2 = 2\rho."`
   - **Note**: As stated on line 566 of the source, Viviani's curve lies on the origin-centered sphere of radius $r = 2\rho$, so its squared radius and spherical invariant equal $r^2 = (2\rho)^2 = 4\rho^2$, rather than $2\rho$.
   - **Formalization**: For all $\rho > 0$ and all $t \in \mathbb{R}$ with $\cos(t/2) \neq 0$,
     $$\|\mathbf{r}(t)\|^2 = \frac{1}{\kappa^2} + \left(\frac{\kappa'}{\kappa^2\tau}\right)^2 = 4\rho^2,$$
     proved in `viviani_sphereRadiusSq_repair` ([Errata.lean](Papers/arxiv_2605_13022/Errata.lean)) from `norm_vivianiCurve_eq` and `viviani_sphericalInvariant_eq` ([Examples.lean](Papers/arxiv_2605_13022/Examples.lean)).
   - **Formal counterexample**: `viviani_sphereRadiusSq_counterexample` ([Errata.lean](Papers/arxiv_2605_13022/Errata.lean)) verifies all standing assumptions on `vivianiCurve 1` at $t = \pi/2$, proves that both $\|\mathbf{r}(\pi/2)\|^2$ and `sphericalInvariant` equal $4$, and shows that $4\rho^2 \neq 2\rho$ for every $\rho > 0$ with $\rho \neq 1/2$ (in particular $4 \neq 2$ at $\rho = 1$).

## Source & Attribution

- **Title**: *A necessary condition for cylindrical curves in terms of curvature and torsion*
- **Author(s)**: Rafael López
- **Copyright**: Copyright © 2026 Rafael López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.13022v1 (`arXiv:2605.13022v1`); arXiv math.DG (2026), `cylindrical-curve-revised.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

Every compiled mathematical definition, construction, lemma, proposition, theorem, corollary, remark, and explicit curve example in Sections 1–4 of `cylindrical-curve-revised.tex` is proved completely in Lean 4 inside `namespace Papers.arxiv_2605_13022` using **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems or external conjecture hypotheses.

The formalization builds directly on canonical shared Euclidean space (`EuclideanSpace ℝ (Fin 3)`) Frenet–Serret, generalized-helix, and rigidity theory from `PaperLib.Geometry.DifferentialGeometry` together with Mathlib's Sylvester resultant and inverse-function theorems. Two typographical discrepancies in Section 4.2 (Viviani's curve) are amended in `Examples.lean` and documented with compiling counterexamples in `Errata.lean` and `## Formalization Notes`.

## Module Map

| File | Mathematical Content |
|:--- |:--- |
| [Papers/arxiv-2605.13022.lean](Papers/arxiv_2605_13022/) | Top-level module umbrella re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2605_13022/Defs.lean) | Circular cylinders (`circularCylinder`, `circularCylinderAt`), Frenet direction cosines, fundamental function `fundamentalPsi`, degree-8 polynomial `cylindricalPoly`, differential polynomial `cylindricalDiffPoly`, resultant ODE `cylindricalElimODE` (with non-vanishing witness `cylindricalElimODE_one_ne_zero`), first-order ODE predicates, and `sphericalInvariant` |
| [FrenetFrame.lean](Papers/arxiv_2605_13022/FrenetFrame.lean) | Direction-cosine Frenet expansion and derivatives, radial projection coefficients $A$ and $B$, regularity/differentiability of $\kappa$ and $\tau$, and the coupled direction-cosine ODE |
| [FrenetCharacterization.lean](Papers/arxiv_2605_13022/FrenetCharacterization.lean) | Line and planarity degeneracies ($\psi \equiv 0, 1$), first- and second-order ODEs for $\psi$, vanishing of the degree-8 compatibility polynomial, resultant elimination theorem (`theorem1_cylindricalCurve_ode`, `theorem1_cylindricalCurve_exists_psi`), and root-product remark |
| [SymmetryAndSphere.lean](Papers/arxiv_2605_13022/SymmetryAndSphere.lean) | Algebraic reflection symmetry under $\tau \mapsto -\tau$, orthogonal reflection `reflectXY`, limiting $\psi \equiv 1$ reduction, and classical necessary spherical conditions (`sphericalInvariant_eq_of_mem_sphere`, `spherical_frenet_ode`) |
| [ExactTorsion.lean](Papers/arxiv_2605_13022/ExactTorsion.lean) | Constant-curvature torsion ODE predicates (`constCurvatureTorsionSqODE`, `constCurvatureTorsionODE`), elliptic integral reduction (`elliptic_integral_of_constCurvatureTorsionODE`), and exact closed-form integration and verification for $\kappa_0 = 1/\rho$ (`cor34_torsion_eq_of_sqODE`, `cor34TorsionSigned_satisfies_sqODE`) |
| [ConstantCurvature.lean](Papers/arxiv_2605_13022/ConstantCurvature.lean) | Circular helices (`proposition31_circularHelix_radius`, `unitSpeedHelix_cylindrical_witness`), Lancret curves (`isGeneralizedHelixOn_cylindrical_eq`), constant-curvature dichotomy (`theorem2_constCurvature_cylindricalCurve`), bridges to elliptic integrals and exact $\kappa_0 = 1/\rho$ solutions, and joint non-vacuity checks |
| [Examples.lean](Papers/arxiv_2605_13022/Examples.lean) | Planar $\tau = 0$ integration, ellipse cylinder-radius recovery (`ellipse_radius_eq_minor_semiaxis`), explicit `tiltedEllipse`, and verification of Viviani's curve (`vivianiCurve`), including an arc-length-parametrized $C^4$ witness (`viviani_theorem1_witness`) |
| [Errata.lean](Papers/arxiv_2605_13022/Errata.lean) | Compiling counterexamples on `vivianiCurve 1` at $t = \pi/2$ and adjusted formulations for the two Section 4.2 formula discrepancies |
