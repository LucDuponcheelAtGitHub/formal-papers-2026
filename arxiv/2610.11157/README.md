# Uniformity Theory of Weighted Composites (`arXiv:2610.11157v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marcelo Epstein and Mohammadjavad Javadi, *"Uniformity theory of weighted
composites"* (`arXiv:2610.11157v1`). All definitions, constructions, propositions, remarks,
examples, and geometric/cost extension models in the compiled preprint are formalized inside
`namespace Papers.arxiv_2610_11157` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero additional axioms or external assumptions.

## Formalization Notes

The notes below record a mathematical statement discrepancy encountered while formalizing Marcelo Epstein
and Mohammadjavad Javadi, *"Uniformity theory of weighted composites"* (`arXiv:2610.11157v1`).

### 1. Section 3.1, Prose Following Remark 3.1 (`weighted_4.tex`, line 229): Unisymmetry of Weighted-Uniform Composites

- **Source statement (`weighted_4.tex`, line 229)**: Discussing a weighted `n`-ary elastic composite
  with spatially varying positive volume fractions `k_α(X) > 0` summing to `1` (Definition 3.1)
  that satisfies weighted uniformity (Definition 3.2, `\label{def:weightedunif}`), the prose states:
  > *"Moreover, the symmetry groups of the composite constitutive function turn out to be mutually
  > conjugate. Such materials, regardless of whether they are composites or not, are called
  > unisymmetric and have been studied in [9]."*

- **Mathematical analysis**: Under weighted uniformity, for every pair of points `X₁, X₂ ∈ B`
  there exists a shared constituent material isomorphism `P₁₂ ∈ ⋂_α P^α_{12}`. Conjugation by
  `P₁₂` always maps the **joint constituent symmetry group** `⋂_α G^{(α)}_{X₁}` onto
  `⋂_α G^{(α)}_{X₂}`, and `⋂_α G^{(α)}_X` is always contained in the symmetry group `G^{comp}_X` of
  the total composite constitutive function `T(F, X) = ∑_α k_α(X) f_α(F, X)`. However, at
  particular spatial values of the volume fractions `k_α(X)`, anisotropic terms of distinct
  constituents can cancel in the weighted sum `∑_α k_α(X) f_α(F, X)`, enlarging `G^{comp}_X`
  strictly beyond `⋂_α G^{(α)}_X` at one point without enlarging it at another point with different
  volume fractions. Consequently, `G^{comp}_{X₁}` and `G^{comp}_{X₂}` need not be conjugate in
  `GL(3, ℝ)` (or even isomorphic as abstract groups).

- **Counterexample on smooth 3D carriers (`Papers/arxiv-2610.11157/MaterialGroupoids.lean`)**:
  `gradedOrthotropicComposite` defines a smooth (`C^∞`) binary weighted composite on
  `EuclideanSpace ℝ (Fin 3)` with positive logistic volume fractions
  `k₀(X) = exp(X₀)/(1 + exp(X₀))` and `k₁(X) = 1/(1 + exp(X₀))` (`contDiff_weight_gradedOrthotropicComposite`)
  and homogeneous frame-indifferent symmetric-tensor-valued constituents
  `f₀(F) = (det F)² F Fᵀ + F diag(1, 2, 3) Fᵀ` and `f₁(F) = (det F)² F Fᵀ + F diag(5, 4, 3) Fᵀ`:
  1. Both constituents are uniform and `1 ∈ GL(3, ℝ)` is a common constituent material isomorphism
     between all pairs of points, so `isWeightedUniform_gradedOrthotropicComposite` holds.
  2. At `X₁ = 0` (`k₀ = k₁ = 1/2`), the anisotropic parts combine to `3 I₃`, so the cyclic
     coordinate permutation `cycle3GL` of order `3` (`cycle3GL_sq_ne_one`) lies in
     `materialSymmetryGroup gradedOrthotropicComposite.totalLaw 0`
     (`cycle3GL_mem_materialSymmetryGroup_zero`).
  3. At `X₂ = gradedLogThreePoint` (`(log 3, 0, 0)`, where `k₀ = 3/4, k₁ = 1/4`), the combined
     tensor has distinct principal weights `(2, 5/2, 3)`, forcing every element `G` of
     `materialSymmetryGroup gradedOrthotropicComposite.totalLaw gradedLogThreePoint` to satisfy
     `G ^ 2 = 1` (`sq_eq_one_of_mem_materialSymmetryGroup_logThree`).
  4. Hence the composite symmetry groups at `0` and `gradedLogThreePoint` are neither isomorphic
     (`isEmpty_mulEquiv_materialSymmetryGroup_gradedOrthotropic`) nor conjugate in `GL(3, ℝ)`
     (`not_isUnisymmetric_gradedOrthotropicComposite`).

- **Amended statements formalized (`Papers/arxiv-2610.11157/MaterialGroupoids.lean`)**:
  - `WeightedComposite.jointSymmetryGroup_eq_map_conj`: under `IsWeightedUniform`, the joint
    constituent symmetry subgroups `⋂_α G^{(α)}_X` are unconditionally mutually conjugate across
    all pairs of points `X₁, X₂ ∈ B` (and always embed into `materialSymmetryGroup C.totalLaw X`
    by `WeightedComposite.jointSymmetryGroup_le_totalLaw`).
  - `WeightedComposite.isUnisymmetric_totalLaw_of_eq_jointSymmetryGroup`: when no accidental
    linear-combination symmetries arise (`materialSymmetryGroup C.totalLaw X = C.jointSymmetryGroup X`
    for all `X ∈ B`), weighted uniformity implies `IsUnisymmetric C.totalLaw`.

## Source & Attribution

- **Title**: *Uniformity theory of weighted composites*
- **Author(s)**: Marcelo Epstein, Mohammadjavad Javadi
- **Copyright**: Copyright © 2026 Marcelo Epstein, Mohammadjavad Javadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.11157 (`arXiv:2610.11157v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Map

### Shared Category-Theoretic Prerequisites (`PaperLib`)

- `PaperLib.CategoryTheory.HigherDimensional.DoubleGroupoid`: strict double groupoids
  (`CategoryTheory.DoubleGroupoid`) extending `CategoryTheory.StrictDoubleCategory` and
  `CategoryTheory.Groupoid`, horizontal side groupoids (`CategoryTheory.HorGroupoid`), automatic
  preservation of horizontal and square inverses by strict double functors, double-source corner
  filling (`CategoryTheory.DoubleGroupoid.HasFillingCondition`) and slimness
  (`CategoryTheory.DoubleGroupoid.IsSlim`), coarse double groupoids (`CategoryTheory.CoarseDouble`),
  commuting-square double groupoids of wide subgroupoid pairs (`CategoryTheory.CommutingSubdouble`),
  and the Brown–Mackenzie core groupoid (`CategoryTheory.CoreGroupoid`) together with its
  identification with the wide intersection subgroupoid `H ⊓ V` on `CommutingSubdouble`.
- `PaperLib.CategoryTheory.HigherDimensional.DoubleGroupoidExtension`: slim frames and square
  cross-sections of arbitrary double groupoids (`CategoryTheory.DoubleFrame`), pullback double
  groupoids along base maps (`CategoryTheory.PullbackDouble`) with four-corner fibre bijections
  and section lifts, and trivial abelian-group kernel non-slim extensions
  (`CategoryTheory.AbelianKernelDouble`).

### Paper Formalization (`Papers/arxiv-2610.11157/`)

- **`Papers/arxiv-2610.11157/MaterialGroupoids.lean`** (Sections 2 and 3.1):
  - Symmetric Cauchy-stress constitutive equations `ElasticConstitutiveLaw B` over
    `Matrix.GeneralLinearGroup (Fin 3) ℝ`, material isomorphisms `IsMaterialIso`, equivalence
    relation `SameMaterial`, material groupoid `MaterialPoint f`, transitivity characterization of
    uniform bodies (`isUniformBody_iff_isTransitiveGroupoid`), vertex symmetry subgroups
    `materialSymmetryGroup`, conjugation transport (`materialSymmetryGroup_eq_map_conj`), and wide
    subgroupoid embedding `materialSubgroupoid` into the ambient `GL(3, ℝ)` gauge groupoid.
  - Weighted `n`-ary elastic composites `WeightedComposite B n`, weighted uniformity
    `WeightedComposite.IsWeightedUniform`, reduction to ordinary uniformity under spatially
    constant volume fractions (`WeightedComposite.isUniformBody_totalLaw_of_const_weight`),
    unconditional conjugation of joint constituent symmetry groups
    (`WeightedComposite.jointSymmetryGroup_eq_map_conj`), repaired composite unisymmetry
    (`WeightedComposite.isUnisymmetric_totalLaw_of_eq_jointSymmetryGroup`), and a smooth
    three-dimensional counterexample `gradedOrthotropicComposite` on
    `EuclideanSpace ℝ (Fin 3)` showing that weighted uniformity implies neither ordinary
    uniformity nor unconditional unisymmetry of the composite constitutive law (see `## Formalization Notes`).
- **`Papers/arxiv-2610.11157/CompositeDoubleGroupoids.lean`** (Sections 3.2, 3.3, 4.1, 4.2, 4.4):
  - Binary composite material double groupoid `MaterialDoubleGroupoid C`, commutation law
    `nonempty_sq_materialDoubleGroupoid_iff`, coarse inclusion `materialDoubleToAmbientCoarse`,
    and Proposition 3.1 (`isWeightedUniform_iff_isTransitiveGroupoid_core`) equating weighted
    uniformity with transitivity of the core groupoid `CoreGroupoid (MaterialDoubleGroupoid C)`.
  - Structural ratio `structuralRatio` in `(0, ∞)`, logarithmic ratio `logStructuralRatio` with
    logit bijection `volumeFractionToLogRatioEquiv : Set.Ioo (0 : ℝ) 1 ≃ ℝ` and constituent-swap
    antisymmetry, and the trivial volume-fraction fibre bundle `VolumeFractionBundle` with smooth
    cross-sections `volumeFractionSection`.
  - Weighted groupoids `WeightedGroupoid G π` over fibre bundles, triple arrow characterization
    `weightedGroupoidTotalEquiv`, `F × F` arrow-lift fibre homeomorphisms
    `weightedGroupoidBundleFiberHomeomorph`, and Remark 4.1
    (`weightedGroupoidTrivialGrpdIso`, `weightedGroupoidTrivialEquivalence`,
    `weightedGroupoidEquivProdCodiscrete`) comparing `WeightedGroupoid` with `G × Codiscrete F`.
  - Right-action material remodelling `remodelLaw`, coupled binary-composite evolution
    `evolveBinaryComposite`, and a smooth three-dimensional non-harmonized remodelling process
    `nonHarmonizedEvolution` losing weighted uniformity over time.
- **`Papers/arxiv-2610.11157/TransplantCosts.lean`** (Sections 4.3, 5, and 5.1):
  - Weighted material double groupoid `WeightedMaterialDoubleGroupoid C` over `B × ℝ`, strict
    isomorphism with the commuting double groupoid of extended constituent subgroupoids
    (`weightedMaterialToExtendedSideDouble` / `extendedSideDoubleToWeightedMaterial`), slimness
    (`isSlim_weightedMaterialDoubleGroupoid`), `ℝ⁴` corner-lift fibre bijection
    (`weightedMaterialCornerLiftEquivFin4`), and canonical section functor
    `weightedMaterialSectionFunctor` induced by `logStructuralRatio C`.
  - Slim-frame embedding `doubleFrameToCoarse`, non-slim square non-injectivity
    `not_isSlim_iff_frameProj_not_injective`, and product extensions `AbelianKernelDouble`.
  - One-constituent additive transplant-cost groupoid `TransplantCostGroupoid Z`, single-step
    lifting law `elementaryTransplant_comp`, exact multiplicativity criterion
    `elementaryTransplant_comp_eq_iff`, and infinite multi-step partial-process fibres
    `infinite_transplantFiber_of_partialChain`.
  - Binary composite non-slim transplant double groupoid `CompositeTransplantDoubleGroupoid C`
    with `¬ DoubleGroupoid.IsSlim` (`not_isSlim_compositeTransplantDoubleGroupoid`), `ℝ⁸`
    side-sharing square bijection `compositeTransplantSqEquivFin8`, elementary corner-cost
    sections `elementaryCornerCostSection`, and joint three-dimensional verification
    `gradedOrthotropicComposite_transplant_nonvacuity`.
