# Classification of Solutions to the Liouville Equation with a Nonlinear Robin Boundary Condition on the Unit Disk (`arXiv:2609.12847`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jingbo Dou, Yunyun Hu, and Keqing Peng, *Classification of solutions to the Liouville equation with a nonlinear Robin boundary condition on the unit disk* (`arXiv:2609.12847`).

## Formalization Notes

See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Classification of solutions to the Liouville equation with a nonlinear Robin boundary condition on the unit disk*
- **Author(s)**: Jingbo Dou, Yunyun Hu, Keqing Peng
- **Copyright**: Copyright © 2026 Jingbo Dou, Yunyun Hu, Keqing Peng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12847 (`arXiv:2609.12847v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, corollary, and mathematical remark in the paper is formalized in `namespace Papers.arxiv_2609_12847` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or external axioms.

The formalization models smooth solutions $u \in C^\infty(\overline{\mathbb{D}})$ of the Liouville–Robin boundary value problem
$$-\Delta u = e^{2u} \quad \text{in } \mathbb{D}, \qquad \frac{\partial u}{\partial \nu} + \lambda = e^u \quad \text{on } \mathbb{S}^1$$
directly on Mathlib's Euclidean Laplacian on $\mathbb{C}$, `ContDiffOn ℝ ∞`, `TauCeti`'s Wirtinger derivatives, Hardy space $H^2(\mathbb{D})$ and multiplier algebra, unit-disk automorphism group `TauCeti.unitDiscAut`, and $2 \times 2$ positive-semidefinite matrix functional calculus.

## Section-to-Module Mapping

| Source Section / Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 (Problem `\eqref{Onofri-E-L}`, Thm 1.1(i), root analysis), §2.1 (Lemma 2.1) | `Papers/arxiv_2609_12847/Basic.lean` | `IsLiouvilleRobinSol`, `IsAInfty`, `IsRadial`, `radialBubble`, `radialParamEq`, `p_diff_identity`, `p_zz_add_projPotential_mul`, `isAInfty_projPotential`, `not_isLiouvilleRobinSol_of_nonpos`, `isLiouvilleRobinSol_radialBubble`, `radialParamEq_unique_of_pos_le_two` |
| §2.1 (Prop 2.2 existence, `\eqref{eq-q-u}`) | `Papers/arxiv_2609_12847/NormalizedLift.lean` | `odeSeriesFun`, `holo_ode_unique_expansion`, `exists_normalized_lift`, `radialDeriv_vecNormSq_of_lift`, `projCoeff_eq_neg_projPotential` |
| §2.1 (Prop 2.2 `SU(2)` uniqueness, Prop 2.3 converse, Remark 2.4) | `Papers/arxiv_2609_12847/LiftProperties.lean` | `normalized_lift_unique_su2`, `isLiouvilleRobinSol_of_normalized_lift`, `developingMap`, `schwarzianDeriv`, `deriv_developingMap_eq`, `exp_u_eq_developingMap`, `schwarzianDeriv_developingMap_eq` |
| §2.2 (Lemma 2.6 outer factor) | `Papers/arxiv_2609_12847/OuterFactor.lean` | `outerLog`, `outerFactor`, `outer_factor_exists_unique`, `outerFactor_unique`, `RapidDecay`, `powerSeriesSum` |
| §2.2 (Lemma 2.5, Prop 2.7, Prop 2.8) | `Papers/arxiv_2609_12847/BoundaryHardy.lean` | `eulerDeriv`, `eulerPhi`, `hermInner_eulerDeriv_on_circle`, `gram_eulerDeriv_on_circle`, `eulerPhi_mul_F_on_circle`, `im_eulerPhi_on_circle`, `eulerPhi_eq_mul_eulerDeriv_spinorOuterLog`, `taylorCoeff_one_spinorOuterFactor_eq_zero`, `exact_hardy_eq`, `wronskianDet_spinorInnerFactor`, `spinor_first_moment_identity`, `spinor_second_moment_identity` |
| §2.3 (Lemma 2.9, Prop 2.10) | `Papers/arxiv_2609_12847/HardyMajorization.lean` | `IsColumnInnerMultiplier`, `spectral_majorization_partial`, `spectral_majorization_weighted`, `spectral_majorization_eq_partial`, `first_moment_identity`, `second_moment_identity` |
| §2.4 (Thm 2.11, affine-to-radial), §4.2 (radial PDE classification, Cor 1.6) | `Papers/arxiv_2609_12847/SpinorRigidity.lean` | `spinor_is_affine_of_pos_le_two`, `affine_spinor_radial_classification`, `projPotential_eq_zero_of_isRadial`, `isRadial_sol_eq_radialBubble`, `radial_classification_all_lambda` |
| §3 (Thm 1.3 critical bubbles, converse, rotation uniqueness, Remark 1.4) | `Papers/arxiv_2609_12847/CriticalCase.lean` | `criticalRadius`, `criticalBubble`, `sphericalBubble`, `affine_spinor_critical_classification`, `isLiouvilleRobinSol_criticalBubble`, `criticalBubble_eq_iff_rotation`, `exists_criticalBubble_of_sphericalBubble`, `exists_sphericalBubble_of_criticalBubble` |
| §4.1–§4.2 (Thm 4.1 including `a = 2` endpoint, Prop 4.2) | `Papers/arxiv_2609_12847/QuadraticObstruction.lean` | `summable_quadratic_tail`, `quadratic_obstruction`, `quadratic_obstruction_spinorOuterFactor`, `projCoeff_zero_eq`, `projCoeff_zero_ne_zero_of_not_affine` |
| §1 Headline theorems (Thms 1.1, 1.3, 1.5, Remark 1.4, non-vacuity) | `Papers/arxiv_2609_12847/MainTheorems.lean` | `radial_rigidity`, `radial_rigidity_nonpos`, `radial_rigidity_pos`, `critical_classification`, `critical_classification_forward`, `critical_classification_spherical`, `pde_quadratic_dichotomy`, `pde_quadratic_nonradial_of_gt_one_add_sqrt_two` |
| Umbrella module | `Papers/arxiv_2609_12847.lean` | Exports all ten modules |
