# On convex bodies with rotationally symmetric planar projections

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On convex bodies with rotationally symmetric planar projections*
- **Author(s)**: Sergii Myroshnychenko, Dmitry Ryabogin, Christos Saroglou
- **Copyright**: Copyright © 2026 Sergii Myroshnychenko, Dmitry Ryabogin, Christos Saroglou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.27192 (`arXiv:2609.27192v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of every compiled definition, construction, lemma, proposition, remark, theorem, and proof in `RotTransSC2_revised.tex` (`arXiv:2609.27192v1`). All declarations live strictly inside `namespace Papers.arxiv_2609_27192` and are verified **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external axiomatized theorems.

## Canonical Carriers

The formalization builds on canonical convex-body, spherical-harmonic, Fourier, and `SO(3)`/`SU(2)` representation carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- `PaperLib.Geometry.Convex.{JohnUniqueness,PolarSection,SupportFunction,Tomography.Basic,MixedVolume.SupportCalculus}` (`ConvexBody`, `ConvexBody.closedBall`, `innerSupportFun`, `IsSmooth`, `IsC2Plus`, `HasConstantWidth`, `Convex.IsEllipsoid`, `Convex.IsCentrallySymmetric`)
- `PaperLib.Geometry.Sphere.LinearIsometry` (`isPretransitive_unitSphere`)
- `PaperLib.MeasureTheory.Group.SpecialOrthogonal` (`Matrix.specialOrthogonalGroup (Fin 3) ℝ`, `haarProbMeasure`, `actSphere`, `stabilizerEmb`, `so2Rotation`, `northPole`)
- `TauCeti.RingTheory.MvPolynomial.{Harmonic,Harmonic.Orthogonal}`, `TauCeti.Analysis.MvPolynomial.Sphere`, `TauCeti.Analysis.Fourier.AddCircle`
- `PaperLib.Analysis.MvPolynomial.{SphericalHarmonic,FunkHecke}` (`sphericalHarmonicSubmodule`, `sphericalHarmonicLpSubmodule`, `orthogonal_iSup_sphericalHarmonicLpSubmodule_eq_bot`, `finrank_harmonicSubmodule_fin_three`)
- `PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.{Legendre,Harmonics}` (`Polynomial.legendre`, `Real.assocLegendre`, `SphericalHarmonic.sphericalHarmonic`)
- `PaperLib.RepresentationTheory.SU2.RotationDescent` (`TauCeti.SU2.so3SymPowerModel`, `existsUnique_nonempty_equiv_so3SymPowerModel`, `character_so3SymPowerModel_toSO3_torusExp_Icc`) and `TauCeti.RepresentationTheory.*` (`ContRepresentation`, `isotypicProjector`, `isotypicKernel`, `IsUnitary`)

## Module Map

| File | Mathematical scope & role |
| :--- | :--- |
| [`Papers/arxiv_2609_27192.lean`](Papers/arxiv_2609_27192/) | Top-level module re-exporting all 11 components |
| [`PlanarProjection.lean`](Papers/arxiv_2609_27192/PlanarProjection.lean) | Complete orthogonal subgroups $G \le O(P)$, plane rotations by angle $\theta$, orthogonal projections $K \mid P$, $h_{K \mid P}(u) = h_K(u)$, complete projection symmetry |
| [`GreatCircleFourier.lean`](Papers/arxiv_2609_27192/GreatCircleFourier.lean) | Great circles, circle Fourier coefficients, trigonometric polynomials, Lemma 3.1 (mode parity) |
| [`RotationalSymmetryModes.lean`](Papers/arxiv_2609_27192/RotationalSymmetryModes.lean) | Allowed circle modes $\mathcal{A}_q$, Fourier characterizations of $q$-fold rotational symmetry up to translation on equators and $K \mid P$ (mode set $\mathcal{A}$, eqs. (1) and (11)) |
| [`CircleModes.lean`](Papers/arxiv_2609_27192/CircleModes.lean) | `SO(3)` actions on $C(S^2,\mathbb{C})$ and $L^2(S^2)$, subspaces $V_{\mathcal{A}^c}, V_{2,3}, \mathcal{V}_{\mathcal{A}^c}, \mathcal{V}_{2,3}$, closedness/invariance (Definitions 4.1, 4.2, 4.5; Lemmas 4.3, 4.4, 4.6), cubic function $u_0 u_1 u_2$ (Proposition 5.1 & Remarks 5.2–5.3) |
| [`NonSphericalBody.lean`](Papers/arxiv_2609_27192/NonSphericalBody.lean) | Positively $1$-homogeneous support function $H_\varepsilon$ and convex body $K_\varepsilon$ for $\lvert \varepsilon \rvert < 1/20$: tangential Hessian coercivity, smoothness, strict convexity, constant width $2$, non-sphericity |
| [`StandardHarmonicPoly.lean`](Papers/arxiv_2609_27192/StandardHarmonicPoly.lean) | Exact criterion $P_\ell^r(0) \neq 0 \iff \lvert r \rvert \le \ell \wedge 2 \mid (\ell - \lvert r \rvert)$ and explicit complex harmonic polynomial realization of $Y_\ell^r$ |
| [`ComplexSphericalHarmonics.lean`](Papers/arxiv_2609_27192/ComplexSphericalHarmonics.lean) | Complex spherical harmonics $\mathcal{H}_\ell(S^2) \le C(S^2,\mathbb{C})$ and $\mathcal{H}_\ell^{L^2}(S^2) \le L^2(S^2)$, dimension $2\ell + 1$, orthogonality, and $L^2$-completeness |
| [`SO3HarmonicIrrep.lean`](Papers/arxiv_2609_27192/SO3HarmonicIrrep.lean) | Continuous and unitary `SO(3)` representations on $\mathcal{H}_\ell(S^2)$, axial torus weight vectors, $SO(2)$-invariant bound $\le 1$, irreducibility, isomorphism with `so3SymPowerModel ℓ` |
| [`HarmonicProjection.lean`](Papers/arxiv_2609_27192/HarmonicProjection.lean) | $L^2$ harmonic projection $\Pi_\ell$, character-integral formula, Lemma 4.8, Lemma 4.10 |
| [`EquatorHarmonics.lean`](Papers/arxiv_2609_27192/EquatorHarmonics.lean) | Lemma 4.11, dual representation irreducibility and orbit spanning, Lemma 4.12, and $\mathcal{H}_\ell(S^2) \cap V_{2,3} = \{0\}$ for $\ell \ge 2$ |
| [`MainTheorems.lean`](Papers/arxiv_2609_27192/MainTheorems.lean) | Theorem 1.4, Theorem 1.3, Theorem 5.4 ($K_\varepsilon$ projection symmetry), Theorem 1.2, negative $j=2$ witness for Question 1.1, and non-vacuity witnesses |

## Source Correspondence

| Source item (`RotTransSC2_revised.tex`) | Formalized declarations (`Papers.arxiv_2609_27192`) |
| :--- | :--- |
| §1 Definitions (complete subgroup, complete symmetry, lines 132–134) | `IsCompleteOrthogonalSubgroup`, `isCompleteOrthogonalSubgroup_top`, `isCompleteOrthogonalSubgroup_zpowers_finTwo`, `HasCompleteProjectionSymmetry` |
| §1 Question 1.1 (lines 136–138; $j=2$ non-symmetric answer) | `exists_nonSpherical_hasCompleteProjectionSymmetry` |
| §1, §5.2 Theorem 1.2 (eq. (11), lines 142–153) | `theorem_cor_main_inner`, `theorem_cor_main_affirmative`, `theorem_cor_main_exceptional_q3`, `theorem_cor_main`, `nonvacuous_theorem_cor_main` |
| §1, §5 Theorem 1.3 (eq. (1), lines 159–168) | `theorem_corMain_inner`, `theorem_corMain_affirmative`, `theorem_corMain`, `nonvacuous_theorem_FC1_corMain` |
| §1, §5 Theorem 1.4 (lines 173–176, 856–922) | `theorem_FC1_inner`, `theorem_FC1`, `nonvacuous_theorem_FC1_corMain` |
| §2 Support function of $K \mid P$ (lines 248–268) | `orthogonalProj`, `innerSupportFun_orthogonalProj` |
| §3, §4.5 Lemma 3.1 (lines 309–320, 685–711) | `eval_greatCircleVec_parity`, `circleFourierCoeff_eval_greatCircleVec_eq_zero` |
| §4.1 Mode characterization & mode set $\mathcal{A}$ (lines 303, 344–370) | `allowedCircleModes`, `planeRotation_add_inner_eq_iff_circleFourierCoeff`, `exists_planeRotation_add_inner_eq_iff_circleFourierCoeff`, `planeRotation_vadd_orthogonalProj_eq_iff`, `exists_planeRotation_vadd_orthogonalProj_eq_iff` |
| §4.1 Definitions 4.1, 4.2, inclusion (lines 372–393) | `allowedModeContSubmodule`, `vanishingMode23ContSubmodule`, `allowedModeContSubmodule_le_vanishingMode23` |
| §4.3 Linearity, invariance & closedness (Lemma 4.3, Lemma 4.4, Definition 4.5, Lemma 4.6, lines 443–536) | `isClosed_allowedModeContSubmodule`, `isClosed_vanishingMode23ContSubmodule`, `so3ActCont_mem_allowedModeContSubmodule`, `so3ActCont_mem_vanishingMode23ContSubmodule`, `allowedModeLpClosure`, `vanishingMode23LpClosure`, `so3ActLp_mem_allowedModeLpClosure`, `so3ActLp_mem_vanishingMode23LpClosure` |
| §4.4 Spectral projections: Lemma 4.8 & Lemma 4.10 (lines 583–678) | `harmonicProj`, `harmonicProj_eq_character_integral`, `harmonicProj_mem_of_isClosed_so3Invariant`, `harmonicProj_mem_vanishingMode23LpClosure`, `harmonicProj_mem_vanishingMode23ContSubmodule` |
| §4.6 Equator restriction: Lemma 4.11 (lines 732–763) | `assocLegendre_zero_ne_zero_iff`, `circleFourierCoeff_equator_standardHarmonicSphereFun_ne_zero`, `circleFourierCoeff_equator_sphericalHarmonic_ne_zero` |
| §4.7 Equator nonvanishing: Lemma 4.12 (lines 767–841) | `isIrreducible_dual_of_isIrreducible`, `dualOrbitSubmodule_eq_top`, `exists_greatCircle_circleFourierCoeff_ne_zero_of_sphericalHarmonic`, `eq_zero_of_mem_sphericalHarmonicCSubmodule_inter_vanishingMode23` |
| §5.1 Proposition 5.1 & Remarks 5.2–5.3 (lines 938–1014) | `cubicSphereFun`, `cubicSphereFun_greatCircle_modes`, `cubicSphereFun_dihedral_three`, `cubicSphereFun_threeFold_not_affine` |
| §5.2 Theorem 5.4 (Non-spherical examples for $q=3$, lines 1023–1059) | `cubicSupportFun`, `cubicSupportBody`, `cubicSupportBody_orthogonalProj_threeFold`, `theorem_cubicBody_projections` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2609_27192
```

## Formalization Notes

None.
