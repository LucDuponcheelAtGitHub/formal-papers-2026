# Formalization of `arXiv:2609.28278`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Naito--Okuda--Ouyang Biconcave Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force Residues*
- **Author(s)**: Hao Wu
- **Copyright**: Copyright © 2026 Hao Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28278 (`arXiv:2609.28278v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All declarations live in `namespace Papers.arxiv_2609_28278`, exported through `Papers/arxiv_2609_28278.lean`. Every theorem and lemma is proved `sorry`-free using only **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external postulates. All results are formalized directly on canonical `Mathlib` and `TauCeti` carriers (`EuclideanSpace ℝ (Fin 2)`, `EuclideanSpace ℝ (Fin 3)`, `TauCeti.Wkp`, `HolderOnWith`, `LipschitzOnWith`, `Distribution` `𝓓'(Ω, ℝ)`, `TestFunction` `𝓓(Ω, ℝ)`, `HasStrictFDerivAt.implicitFunctionOfProdDomain`).

This formalization covers every compiled mathematical definition, equation, lemma, proposition, and theorem across Sections 2–3 and Appendices A–C of `JCP_rev10b-3-2-2.tex` (and geometric tangent-angle convention illustrated in `RBC_cross_section.pdf`). Qualitative biophysical modeling commentary in Sections 4–5 (Discussion and Conclusion) is non-theorem prose; the analytical stress-flux convergence and bounds from Appendix C are proved explicitly (`nooFlux_neg_one_one`, `tendsto_nooFlux`, `abs_nooFlux_neg_one_one_sub_le`).

## Formalization Notes

None.

## Module Map

- **`Defs.lean`**: 1D NOO profile (`nooLog`, `nooQ`, `nooCosPsi`, `nooZPrime`, `nooHeight`), ODE uniqueness (`eq_nooHeight_of_hasDerivAt_Ico`, `eq_nooHeight_of_hasDerivAt`), and 2D immersion geometry (`Plane2`, `Space3`, `immersionMetric`, `areaDensity`, `unitNormal`, `secondFundMatrix`, `shapeMatrix`, `twoMeanCurvature`, `meanCurvature`, `gaussCurvature`, `secondFundNormSq`, `immersionLaplaceBeltrami`, `eulerLagrangeCH`, `helfrichEnergy`, `surfaceArea`, `orientedVolume`, `nooCartesianHeight`, `nooGraphImmersion`, `nooAreaMeasure`).
- **`SphereAndSign.lean`**: Outward sphere principal curvatures and Gauss--Bonnet integral check (`4π`), together with equivalence of the sign-flipped mean curvature convention (`H_old = -H`).
- **`SurfaceVariation.lean`**: First-variation formulas for induced metric, inverse metric, area density, mean curvature, and `helfrichEnergy` along smooth compactly supported normal variations.
- **`PlaneDivergence.lean`**: Planar divergence identities (`planeDiv`, Stokes/Gauss--Green vanishing for compactly supported fields) and integration by parts for `immersionLaplaceBeltrami`.
- **`ProfileAsymptotics.lean`**: Log-power integrability (`r * |log r|^p`), exact primitives, near-axis height and energy asymptotics (`O(r⁴ |log r|³)` and `O(ε⁴ |log ε|⁴)`), and Appendix C numerical stress-flux convergence (`tendsto_nooFlux`, `abs_nooFlux_neg_one_one_sub_le`).
- **`IsothermalBranching.lean`**: Section 3.2 isothermal coordinates (`isothermalRadius`, `isothermalConformalFactor`), positive conformal limit `exp(λ) → C⁻¹`, branch multiplicity `n = 1` (`branchMultiplicity_eq_one`, `branchMultiplicity_nat_eq_one`), flat polar metric remark, Appendix B absence of cone defect, and Gauss--Bonnet branch term (`branchedGaussBonnet_rhs_eq_two_pi_mul_euler`).
- **`AxisymInterior.lean`**: Axisymmetric geometric formulas (`c₁`, `c₂`, `2H`, `K`, shape ODE), exact punctured NOO interior calculations (`c₁ = c₀(L + 1)`, `c₂ = c₀ L`, `Δ_g(2H) = -2 c₀ K`, `E_CH = 0`), and `C²` axis umbilicity obstruction (`noo_not_contDiffAt_two_height`, `noo_not_contDiffAt_two_cartesianHeight`).
- **`DiffeomorphismCovariance.lean`**: Full-rank Jacobian covariance under planar diffeomorphisms and lifted Cartesian graph identities on `Metric.ball 0 R \ {0}` (including `nooGraphImmersion_eulerLagrangeCH_eq_zero`).
- **`GraphHessian.lean`**: Exact `C¹` graph immersion on `Metric.ball 0 R`, rank-2 differential (`finrank_range_fderiv_nooGraphImmersion_eq_two`), and Cartesian Hessian eigenvalues and logarithmic bounds.
- **`GraphSobolev.lean`**: Sobolev `TauCeti.Wkp volume Ω p 2` membership for `nooCartesianHeight` and all three immersion coordinates for every finite `1 ≤ p < ∞` (`exists_wkp_nooCartesianHeight`, `exists_wkp_nooGraphImmersion_coord`).
- **`GraphRegularity.lean`**: `C^{1,α}` Hölder regularity for all `0 < α < 1` via Morrey embedding (`exists_holderOnWith_fderiv_nooGraphImmersion`), failure of `C^{1,1}`, `C²`, and `W^{2,∞}`, finite total squared curvature (`integrableOn_and_integral_nooGraphImmersion_secondFundNormSq`), and local energy decay (`tendsto_helfrichEnergy_nooGraphImmersion_zero`).
- **`AnnulusDivergence.lean`**: Polar/annulus Green identities and `O(1/r)` flux asymptotics on `Metric.ball 0 R \ Metric.closedBall 0 ε`.
- **`NooAreaMeasure.lean`**: Properties of the induced area measure `nooAreaMeasure`, local integrability of `K`, `H`, and nonlinear Helfrich terms, and punctured divergence-integral estimates.
- **`DistributionalResidue.lean`**: Proposition 2.1 (`distLaplaceBeltramiTwoMeanCurvature_eq`, `distEulerLagrangeCH_eq`) in `𝓓'(Ω, ℝ)` and Lebesgue-decomposition non-cancellation (`area_volume_multipliers_cannot_cancel_residue`).
- **`FirstVariationIntegrals.lean`**, **`HelfrichVariation.lean`**, **`AdditiveVariationDomination.lean`**, **`TangentialNormalVariation.lean`**: Tangential--normal decomposition, dominated convergence, and second-order integral differentiation for additive `C²` variations of NOO.
- **`AdditiveFirstVariation.lean`**: Exact additive first variation `4π κ c₀ ⟨V(0), n(0)⟩`, free non-stationarity (`nooGraphImmersion_not_free_critical_point`), point-force magnitude (`abs_pointForce_eq`), point-forced stationarity (`forcedHelfrichEnergy_stationary_of_normalForce`, `forcedHelfrichEnergy_normal_stationary_iff`), and pinned-point stationarity (`hasDerivAt_helfrichEnergy_pinned_additiveVariation_noo`).
- **`ConstraintMap.lean` & `ConstrainedVariation.lean`**: Three-parameter area/volume constraint map, constraint Jacobian matrix `constraintMatrix`, Lemma 2.2 (`constrained_variation_residue_detection`) via `HasStrictFDerivAt.implicitFunctionOfProdDomain`, and unconditional rank-two instantiation (`exists_invertible_constraintMatrix_nooGraphImmersion`, `exists_constrained_rank_two_nooGraphImmersion`).
- **`DimpleClassification.lean`**: Opposite-pole ambient cancellation with nonzero local residues (`ambient_pole_cancellation_zero_local_nonzero`), Gauss--Bonnet multiplicity-1 specialization (`branchedGaussBonnet_rhs_noo_eq`), Theorem 3.1 (`classification_of_logarithmic_dimple`), and unconditional concrete parameter witness (`nonvacuity_classification_of_logarithmic_dimple`).
