module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konrad Aguilar, Karina Behera, Katrine von Bornemann Hjelmborg, Tron Omland, Gregory Wickham,
Nicole Wu, Adam M. Yassine, "The Bures metric and the quantum metric on the density space of a
C*-algebra: the non-unital case", arXiv:2604.02117 (v2), https://arxiv.org/abs/2604.02117.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2604_02117.QuantumMetricBase
public import Papers.arxiv_2604_02117.UnitizationTrace

/-!
# The Quantum Metric on the Density Space

This file formalizes the quantum extended metric `d_L^τ` on the density space `densitySpace τ` of
a C⋆-algebra equipped with a faithful trace `τ`, proves that every quantum Lipschitz triple induces
a finite, totally bounded, and bounded metric on `densitySpace τ`, and proves that the resulting
quantum metric topology is weaker than the C⋆-norm subspace topology (both in the non-unital
quantum Lipschitz triple setting and in the unital compact quantum metric space setting).

## Main declarations

* `quantumDensityEDist`, `quantumDensityDist`: the extended and real-valued quantum distances
  `d_L^τ(x, y)` on `A` defined via `restrictInrLip L` and `densityFunctional τ`, with `_def`,
  reflexivity, symmetry, triangle inequality, and the unitization identity
  `quantumDensityEDist_eq_unitize`.
* `quantumDensityEMetricSpace`: the `EMetricSpace (densitySpace τ)` structure induced by a
  Lipschitz triple `(A, L, M)` and a faithful trace `τ`.
* `quantumDensityEDist_lt_top`, `quantumDensityMetricSpace`,
  `totallyBounded_quantumDensityMetricSpace`, `isBounded_quantumDensityMetricSpace`: finiteness,
  `MetricSpace` structure, total boundedness, and boundedness of `(densitySpace τ, d_L^τ)` for a
  quantum Lipschitz triple.
* `quantumDensityDist_le_mul_norm_sub`, `cstarNormTopology_le_quantumDensityTopology`,
  `continuous_cstarNorm_to_quantumDensity`: explicit `K * ‖τ‖` Lipschitz comparison against the
  C⋆-norm and topology comparison showing the C⋆-norm subspace topology is finer than the `d_L^τ`
  topology.
* `unitalQuantumDensityEDist`, `unitalQuantumDensityDist`, `unitalQuantumDensityMetricSpace`,
  `quantumDensityDist_le_mul_norm_sub_unital`,
  `cstarNormTopology_le_quantumDensityTopology_unital`: the analogous unital construction and
  C⋆-norm comparison on `densitySpace τ` for a unital compact quantum metric space.

## Source correspondence

Cites `main2.tex` (`arXiv:2604.02117v2`):
* Definition `\label{d:quantum-density-metric}`: `quantumDensityEDist`, `quantumDensityDist`,
  `quantumDensityEDist_eq_unitize`, `quantumDensityEMetricSpace`.
* Theorem `\label{t:qlt-metric}`: `quantumDensityEDist_lt_top`, `quantumDensityMetricSpace`,
  `totallyBounded_quantumDensityMetricSpace`, `isBounded_quantumDensityMetricSpace`.
* Theorem `\label{t:c*-norm-stronger-qm}`: `quantumDensityDist_le_mul_norm_sub`,
  `cstarNormTopology_le_quantumDensityTopology`, `continuous_cstarNorm_to_quantumDensity`.
* Remark at line 1096 (unital comparison): `unitalQuantumDensityEDist`,
  `unitalQuantumDensityDist`, `unitalQuantumDensityMetricSpace`,
  `quantumDensityDist_le_mul_norm_sub_unital`,
  `cstarNormTopology_le_quantumDensityTopology_unital`,
  `continuous_cstarNorm_to_quantumDensity_unital`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter CStarAlgebra
open scoped ComplexOrder CStarAlgebra ENNReal NNReal Topology

namespace Papers.arxiv_2604_02117

section QuantumDensityDefs

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- The extended quantum distance `d_L^τ(x, y)` associated with an extended Lip-seminorm `L` on
the minimal unitization `A⁺¹` and a positive continuous linear functional `τ : A →P[ℂ] ℂ`, defined
as the Monge–Kantorovich extended distance of `restrictInrLip L` between `densityFunctional τ x`
and `densityFunctional τ y`. -/
noncomputable def quantumDensityEDist (L : ExtendedLipSeminorm A⁺¹) (τ : A →P[ℂ] ℂ)
    (x y : A) : ℝ≥0∞ :=
  (restrictInrLip L).mongeKantorovichEDist (densityFunctional τ x) (densityFunctional τ y)

/-- Definitional characterization of `quantumDensityEDist`. -/
theorem quantumDensityEDist_def (L : ExtendedLipSeminorm A⁺¹) (τ : A →P[ℂ] ℂ) (x y : A) :
    quantumDensityEDist L τ x y =
      (restrictInrLip L).mongeKantorovichEDist (densityFunctional τ x) (densityFunctional τ y) :=
  rfl

/-- Reflexivity of `quantumDensityEDist`. -/
@[simp, grind =]
theorem quantumDensityEDist_self (L : ExtendedLipSeminorm A⁺¹) (τ : A →P[ℂ] ℂ) (x : A) :
    quantumDensityEDist L τ x x = 0 :=
  (restrictInrLip L).mongeKantorovichEDist_self (densityFunctional τ x)

/-- Symmetry of `quantumDensityEDist`. -/
theorem quantumDensityEDist_comm (L : ExtendedLipSeminorm A⁺¹) (τ : A →P[ℂ] ℂ) (x y : A) :
    quantumDensityEDist L τ x y = quantumDensityEDist L τ y x :=
  (restrictInrLip L).mongeKantorovichEDist_comm (densityFunctional τ x) (densityFunctional τ y)

/-- Triangle inequality for `quantumDensityEDist`. -/
theorem quantumDensityEDist_triangle (L : ExtendedLipSeminorm A⁺¹) (τ : A →P[ℂ] ℂ)
    (x y z : A) :
    quantumDensityEDist L τ x z ≤
      quantumDensityEDist L τ x y + quantumDensityEDist L τ y z :=
  (restrictInrLip L).mongeKantorovichEDist_triangle (densityFunctional τ x)
    (densityFunctional τ y) (densityFunctional τ z)

/-- The real-valued quantum distance `d_L^τ(x, y) = (quantumDensityEDist L τ x y).toReal`. -/
noncomputable def quantumDensityDist (L : ExtendedLipSeminorm A⁺¹) (τ : A →P[ℂ] ℂ)
    (x y : A) : ℝ :=
  (quantumDensityEDist L τ x y).toReal

/-- Definitional characterization of `quantumDensityDist`. -/
theorem quantumDensityDist_def (L : ExtendedLipSeminorm A⁺¹) (τ : A →P[ℂ] ℂ) (x y : A) :
    quantumDensityDist L τ x y = (quantumDensityEDist L τ x y).toReal :=
  rfl

/-- Nonnegativity of `quantumDensityDist`. -/
theorem quantumDensityDist_nonneg (L : ExtendedLipSeminorm A⁺¹) (τ : A →P[ℂ] ℂ) (x y : A) :
    0 ≤ quantumDensityDist L τ x y :=
  ENNReal.toReal_nonneg

/-- Reflexivity of `quantumDensityDist`. -/
@[simp, grind =]
theorem quantumDensityDist_self (L : ExtendedLipSeminorm A⁺¹) (τ : A →P[ℂ] ℂ) (x : A) :
    quantumDensityDist L τ x x = 0 := by
  rw [quantumDensityDist_def, quantumDensityEDist_self, ENNReal.toReal_zero]

/-- Symmetry of `quantumDensityDist`. -/
theorem quantumDensityDist_comm (L : ExtendedLipSeminorm A⁺¹) (τ : A →P[ℂ] ℂ) (x y : A) :
    quantumDensityDist L τ x y = quantumDensityDist L τ y x := by
  rw [quantumDensityDist_def, quantumDensityDist_def, quantumDensityEDist_comm]

/-- When `L` vanishes on scalars in `A⁺¹`, `quantumDensityEDist L τ x y` agrees with the
Monge–Kantorovich extended distance of `L` between the unitized functionals
`unitizeState (densityFunctional τ x)` and `unitizeState (densityFunctional τ y)`. -/
theorem quantumDensityEDist_eq_unitize {L : ExtendedLipSeminorm A⁺¹} (hL : L.VanishesOnScalars)
    (τ : A →P[ℂ] ℂ) (x y : A) :
    quantumDensityEDist L τ x y =
      L.mongeKantorovichEDist (unitizeState (densityFunctional τ x))
        (unitizeState (densityFunctional τ y)) :=
  mongeKantorovichEDist_restrictInrLip_eq hL
    (unitizeState_apply (densityFunctional τ x))
    (unitizeState_apply (densityFunctional τ y))

/-- Unitization equality for `quantumDensityDist`. -/
theorem quantumDensityDist_eq_unitize {L : ExtendedLipSeminorm A⁺¹} (hL : L.VanishesOnScalars)
    (τ : A →P[ℂ] ℂ) (x y : A) :
    quantumDensityDist L τ x y =
      (L.mongeKantorovichEDist (unitizeState (densityFunctional τ x))
        (unitizeState (densityFunctional τ y))).toReal :=
  congrArg ENNReal.toReal (quantumDensityEDist_eq_unitize hL τ x y)

end QuantumDensityDefs

section QuantumDensityEMetric

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- On `densitySpace τ`, when `L` vanishes on scalars, `quantumDensityEDist L τ x y` equals the
Monge–Kantorovich distance of `L` between `densityFunctional (unitizePCLM τ) (x : A⁺¹)` and
`densityFunctional (unitizePCLM τ) (y : A⁺¹)`. -/
theorem quantumDensityEDist_eq_unitize_densityFunctional {L : ExtendedLipSeminorm A⁺¹}
    (hL : L.VanishesOnScalars) {τ : A →P[ℂ] ℂ} {x y : A}
    (hx : x ∈ densitySpace τ) (hy : y ∈ densitySpace τ) :
    quantumDensityEDist L τ x y =
      L.mongeKantorovichEDist (densityFunctional (unitizePCLM τ) (x : A⁺¹))
        (densityFunctional (unitizePCLM τ) (y : A⁺¹)) := by
  rw [quantumDensityEDist_eq_unitize hL τ x y, unitizeState_densityFunctional hx,
    unitizeState_densityFunctional hy]

/-- When `τ` is faithful and `(A⁺¹, L)` is a Lipschitz pair, `quantumDensityEDist L τ` separates
points of `A`. -/
theorem quantumDensityEDist_eq_zero_iff {L : ExtendedLipSeminorm A⁺¹} {τ : A →P[ℂ] ℂ}
    (hτ : IsFaithful τ) (hL : IsLipschitzPair L) (x y : A) :
    quantumDensityEDist L τ x y = 0 ↔ x = y := by
  constructor
  · intro h0
    rw [quantumDensityEDist_eq_unitize hL.vanishesOnScalars τ x y,
      L.mongeKantorovichEDist_eq_zero_iff hL.dense_lipschitzSubmodule] at h0
    exact densityFunctional_injective hτ (unitizeState_injective h0)
  · rintro rfl
    exact quantumDensityEDist_self L τ x

/-- The extended metric space structure on `densitySpace τ` induced by `quantumDensityEDist L τ`
for a faithful trace `τ` and a Lipschitz triple `(A, L, M)`. Defined as an `@[instance_reducible]`
definition rather than a global instance to avoid topology diamonds with the C⋆-norm subspace
topology. -/
@[instance_reducible]
noncomputable def quantumDensityEMetricSpace {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} {τ : A →P[ℂ] ℂ}
    (hτ : IsFaithfulTrace τ) (hL : IsLipschitzTriple L M) :
    EMetricSpace (densitySpace τ) where
  toPseudoEMetricSpace :=
    PseudoEMetricSpace.ofEDist (fun x y : densitySpace τ ↦ quantumDensityEDist L τ x.1 y.1)
      (fun x ↦ quantumDensityEDist_self L τ x.1)
      (fun x y ↦ quantumDensityEDist_comm L τ x.1 y.1)
      (fun x y z ↦ quantumDensityEDist_triangle L τ x.1 y.1 z.1)
  eq_of_edist_eq_zero := fun {x y} h ↦ Subtype.ext
    ((quantumDensityEDist_eq_zero_iff hτ.2 hL.isLipschitzPair x.1 y.1).mp h)

/-- Evaluation of `edist` in `quantumDensityEMetricSpace`. -/
theorem quantumDensityEMetricSpace_edist {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} {τ : A →P[ℂ] ℂ}
    (hτ : IsFaithfulTrace τ) (hL : IsLipschitzTriple L M) (x y : densitySpace τ) :
    @edist (densitySpace τ) (quantumDensityEMetricSpace hτ hL).toEDist x y =
      quantumDensityEDist L τ x.1 y.1 :=
  rfl

end QuantumDensityEMetric

section QuantumLipschitzTripleMetric

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- If `τ` is a trace and `(A, L, M)` is a quantum Lipschitz triple, then `quantumDensityEDist L τ`
is finite on `densitySpace τ × densitySpace τ`. -/
theorem quantumDensityEDist_lt_top {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} {τ : A →P[ℂ] ℂ}
    (hτ : IsTrace τ) (hqlt : IsQuantumLipschitzTriple L M)
    {x y : A} (hx : x ∈ densitySpace τ) (hy : y ∈ densitySpace τ) :
    quantumDensityEDist L τ x y < ⊤ := by
  rw [quantumDensityEDist_eq_unitize hqlt.isLipschitzTriple.isLipschitzPair.vanishesOnScalars τ x y]
  exact hqlt.isCompactQuantumMetric.1
    (unitizeState (densityFunctional τ x))
    (unitizeState_mem_stateSpace (densityFunctional_mem_stateSpace hτ hx))
    (unitizeState (densityFunctional τ y))
    (unitizeState_mem_stateSpace (densityFunctional_mem_stateSpace hτ hy))

/-- Non-top formulation of `quantumDensityEDist_lt_top`. -/
theorem quantumDensityEDist_ne_top {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} {τ : A →P[ℂ] ℂ}
    (hτ : IsTrace τ) (hqlt : IsQuantumLipschitzTriple L M)
    {x y : A} (hx : x ∈ densitySpace τ) (hy : y ∈ densitySpace τ) :
    quantumDensityEDist L τ x y ≠ ⊤ :=
  (quantumDensityEDist_lt_top hτ hqlt hx hy).ne

/-- Triangle inequality for `quantumDensityDist` on `densitySpace τ` under a quantum Lipschitz
triple. -/
theorem quantumDensityDist_triangle {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} {τ : A →P[ℂ] ℂ}
    (hτ : IsTrace τ) (hqlt : IsQuantumLipschitzTriple L M)
    {x y z : A} (hx : x ∈ densitySpace τ) (hy : y ∈ densitySpace τ) (hz : z ∈ densitySpace τ) :
    quantumDensityDist L τ x z ≤
      quantumDensityDist L τ x y + quantumDensityDist L τ y z := by
  rw [quantumDensityDist_def, quantumDensityDist_def, quantumDensityDist_def,
    ← ENNReal.toReal_add (quantumDensityEDist_ne_top hτ hqlt hx hy)
      (quantumDensityEDist_ne_top hτ hqlt hy hz)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨quantumDensityEDist_ne_top hτ hqlt hx hy,
      quantumDensityEDist_ne_top hτ hqlt hy hz⟩)
    (quantumDensityEDist_triangle L τ x y z)

/-- Separation axiom for `quantumDensityDist` on `densitySpace τ` under a faithful trace and a
quantum Lipschitz triple. -/
theorem quantumDensityDist_eq_zero_iff {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} {τ : A →P[ℂ] ℂ}
    (hτ : IsFaithfulTrace τ) (hqlt : IsQuantumLipschitzTriple L M)
    {x y : A} (hx : x ∈ densitySpace τ) (hy : y ∈ densitySpace τ) :
    quantumDensityDist L τ x y = 0 ↔ x = y := by
  rw [quantumDensityDist_def,
    ENNReal.toReal_eq_zero_iff,
    or_iff_left (quantumDensityEDist_ne_top hτ.1 hqlt hx hy)]
  exact quantumDensityEDist_eq_zero_iff hτ.2 hqlt.isLipschitzTriple.isLipschitzPair x y

/-- The `MetricSpace` structure on `densitySpace τ` induced by `quantumDensityDist L τ` for a
faithful trace `τ` and a quantum Lipschitz triple `(A, L, M)`, with `dist` and `edist`
definitionally equal to `quantumDensityDist L τ` and `quantumDensityEDist L τ`. Defined as an
`@[instance_reducible]` definition rather than a global instance to avoid topology diamonds with
the C⋆-norm subspace topology. -/
@[instance_reducible]
noncomputable def quantumDensityMetricSpace {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} {τ : A →P[ℂ] ℂ}
    (hτ : IsFaithfulTrace τ) (hqlt : IsQuantumLipschitzTriple L M) :
    MetricSpace (densitySpace τ) :=
  @EMetricSpace.toMetricSpaceOfDist (densitySpace τ)
    (quantumDensityEMetricSpace hτ hqlt.isLipschitzTriple)
    (fun x y ↦ quantumDensityDist L τ x.1 y.1)
    (fun x y ↦ quantumDensityDist_nonneg L τ x.1 y.1)
    (fun x y ↦ (ENNReal.ofReal_toReal (quantumDensityEDist_ne_top hτ.1 hqlt x.2 y.2)).symm)

/-- Evaluation of `dist` in `quantumDensityMetricSpace`. -/
theorem quantumDensityMetricSpace_dist {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} {τ : A →P[ℂ] ℂ}
    (hτ : IsFaithfulTrace τ) (hqlt : IsQuantumLipschitzTriple L M) (x y : densitySpace τ) :
    @dist (densitySpace τ) (quantumDensityMetricSpace hτ hqlt).toDist x y =
      quantumDensityDist L τ x.1 y.1 :=
  rfl

/-- Evaluation of `edist` in `quantumDensityMetricSpace`. -/
theorem quantumDensityMetricSpace_edist {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} {τ : A →P[ℂ] ℂ}
    (hτ : IsFaithfulTrace τ) (hqlt : IsQuantumLipschitzTriple L M) (x y : densitySpace τ) :
    @edist (densitySpace τ) (quantumDensityMetricSpace hτ hqlt).toPseudoMetricSpace.toEDist x y =
      quantumDensityEDist L τ x.1 y.1 :=
  rfl

/-- For a faithful trace `τ` and a quantum Lipschitz triple `(A, L, M)`, the metric space
`(densitySpace τ, quantumDensityMetricSpace hτ hqlt)` is totally bounded. -/
theorem totallyBounded_quantumDensityMetricSpace {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} {τ : A →P[ℂ] ℂ}
    (hτ : IsFaithfulTrace τ) (hqlt : IsQuantumLipschitzTriple L M) :
    @TotallyBounded (densitySpace τ)
      (quantumDensityMetricSpace hτ hqlt).toUniformSpace Set.univ := by
  let ι : densitySpace τ → TauCeti.stateSpace A⁺¹ := fun x ↦
    ⟨unitizeState (densityFunctional τ x.1),
      unitizeState_mem_stateSpace (densityFunctional_mem_stateSpace hτ.1 x.2)⟩
  have hι_iso :
      @Isometry (densitySpace τ) (TauCeti.stateSpace A⁺¹)
        (quantumDensityMetricSpace hτ hqlt).toPseudoMetricSpace.toPseudoEMetricSpace
        L.stateSpacePseudoEMetric ι := by
    intro x y
    change L.mongeKantorovichEDist (unitizeState (densityFunctional τ x.1))
        (unitizeState (densityFunctional τ y.1)) = quantumDensityEDist L τ x.1 y.1
    exact (quantumDensityEDist_eq_unitize
      hqlt.isLipschitzTriple.isLipschitzPair.vanishesOnScalars τ x.1 y.1).symm
  have hcomp_state :
      @IsCompact (TauCeti.stateSpace A⁺¹)
        L.stateSpacePseudoEMetric.toUniformSpace.toTopologicalSpace Set.univ := by
    have hcomp_weak :
        @IsCompact (TauCeti.stateSpace A⁺¹)
          (inferInstance : TopologicalSpace (TauCeti.stateSpace A⁺¹)) Set.univ := by
      have : CompactSpace (TauCeti.stateSpace A⁺¹) :=
        isCompact_iff_compactSpace.mp TauCeti.isCompact_stateSpace
      exact isCompact_univ
    change @IsCompact (TauCeti.stateSpace A⁺¹) L.stateSpaceMetricTopology Set.univ
    rwa [hqlt.isCompactQuantumMetric.2]
  have htb_state :
      @TotallyBounded (TauCeti.stateSpace A⁺¹)
        L.stateSpacePseudoEMetric.toUniformSpace Set.univ :=
    @IsCompact.totallyBounded (TauCeti.stateSpace A⁺¹)
      L.stateSpacePseudoEMetric.toUniformSpace Set.univ hcomp_state
  have htb_img :
      @TotallyBounded (TauCeti.stateSpace A⁺¹)
        L.stateSpacePseudoEMetric.toUniformSpace (ι '' Set.univ) :=
    @TotallyBounded.subset (TauCeti.stateSpace A⁺¹)
      L.stateSpacePseudoEMetric.toUniformSpace _ _ (Set.subset_univ _) htb_state
  exact (@totallyBounded_image_iff (densitySpace τ) (TauCeti.stateSpace A⁺¹)
    (quantumDensityMetricSpace hτ hqlt).toUniformSpace
    L.stateSpacePseudoEMetric.toUniformSpace ι Set.univ
    (@Isometry.isUniformInducing (densitySpace τ) (TauCeti.stateSpace A⁺¹)
      (quantumDensityMetricSpace hτ hqlt).toPseudoMetricSpace.toPseudoEMetricSpace
      L.stateSpacePseudoEMetric ι hι_iso)).mp htb_img

/-- For a faithful trace `τ` and a quantum Lipschitz triple `(A, L, M)`, the metric space
`(densitySpace τ, quantumDensityMetricSpace hτ hqlt)` is bounded. -/
theorem isBounded_quantumDensityMetricSpace {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} {τ : A →P[ℂ] ℂ}
    (hτ : IsFaithfulTrace τ) (hqlt : IsQuantumLipschitzTriple L M) :
    @Bornology.IsBounded (densitySpace τ)
      (quantumDensityMetricSpace hτ hqlt).toPseudoMetricSpace.toBornology Set.univ :=
  @TotallyBounded.isBounded (densitySpace τ)
    (quantumDensityMetricSpace hτ hqlt).toPseudoMetricSpace Set.univ
    (totallyBounded_quantumDensityMetricSpace hτ hqlt)

end QuantumLipschitzTripleMetric

section CStarNormStrongerThanQuantumMetric

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- For a trace `τ` and a quantum Lipschitz triple `(A, L, M)`, there exists `K > 0` such that
`quantumDensityDist L τ x y ≤ K * ‖(τ : A →L[ℂ] ℂ)‖ * ‖x - y‖` for all `x, y ∈ densitySpace τ`. -/
theorem quantumDensityDist_le_mul_norm_sub {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} {τ : A →P[ℂ] ℂ}
    (hτ : IsTrace τ) (hqlt : IsQuantumLipschitzTriple L M) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ densitySpace τ, ∀ y ∈ densitySpace τ,
      quantumDensityDist L τ x y ≤ K * ‖(τ : A →L[ℂ] ℂ)‖ * ‖x - y‖ := by
  obtain ⟨K, hK_pos, hK_bound⟩ :=
    hqlt.isUnitalCompactQuantumMetricSpace.exists_norm_bound_of_mem_stateSpace
      (unitizationCharacter_mem_stateSpace A)
  refine ⟨K, hK_pos, fun x hx y hy ↦ ?_⟩
  have hL_van : L.VanishesOnScalars := hqlt.isLipschitzTriple.isLipschitzPair.vanishesOnScalars
  have hφx : unitizeState (densityFunctional τ x) ∈ TauCeti.stateSpace A⁺¹ :=
    unitizeState_mem_stateSpace (densityFunctional_mem_stateSpace hτ hx)
  have hφy : unitizeState (densityFunctional τ y) ∈ TauCeti.stateSpace A⁺¹ :=
    unitizeState_mem_stateSpace (densityFunctional_mem_stateSpace hτ hy)
  have hed_le :
      quantumDensityEDist L τ x y ≤ ENNReal.ofReal (K * ‖(τ : A →L[ℂ] ℂ)‖ * ‖x - y‖) := by
    rw [quantumDensityEDist_eq_unitize hL_van τ x y,
      L.mongeKantorovichEDist_eq_sSup_selfAdjointUnitBall hφx hφy]
    refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    dsimp only
    have hb_eq : (a.snd : A⁺¹) = a - unitizationCharacter A a • (1 : A⁺¹) := by
      ext
      · simp
      · simp
    have ha_snd_sa : IsSelfAdjoint a.snd := by
      rw [IsSelfAdjoint, ← Unitization.snd_star, ha.1.star_eq]
    have hb_sa : IsSelfAdjoint (a.snd : A⁺¹) := by
      rw [IsSelfAdjoint, ← Unitization.inr_star, ha_snd_sa.star_eq]
    have hb_L : L (a.snd : A⁺¹) ≤ 1 := by
      rw [hb_eq, L.map_sub_smul_one hL_van]
      exact ha.2
    have hb_char : unitizationCharacter A (a.snd : A⁺¹) = 0 := by
      simp
    have ha_snd_norm : ‖a.snd‖ ≤ K := by
      rw [← Unitization.norm_inr (𝕜 := ℂ)]
      exact hK_bound (a.snd : A⁺¹) hb_sa hb_L hb_char
    have hdiff_eq :
        unitizeState (densityFunctional τ x) a - unitizeState (densityFunctional τ y) a =
          τ ((x - y) * a.snd) := by
      simp only [unitizeState_apply, densityFunctional_apply, sub_mul, map_sub]
      ring
    have hnorm_diff :
        ‖unitizeState (densityFunctional τ x) a - unitizeState (densityFunctional τ y) a‖ ≤
          K * ‖(τ : A →L[ℂ] ℂ)‖ * ‖x - y‖ := by
      rw [hdiff_eq]
      calc
        ‖τ ((x - y) * a.snd)‖
            = ‖(τ : A →L[ℂ] ℂ) ((x - y) * a.snd)‖ := rfl
        _ ≤ ‖(τ : A →L[ℂ] ℂ)‖ * ‖(x - y) * a.snd‖ := (τ : A →L[ℂ] ℂ).le_opNorm _
        _ ≤ ‖(τ : A →L[ℂ] ℂ)‖ * (‖x - y‖ * ‖a.snd‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ‖(τ : A →L[ℂ] ℂ)‖ * (‖x - y‖ * K) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ha_snd_norm (norm_nonneg _)) (norm_nonneg _)
        _ = K * ‖(τ : A →L[ℂ] ℂ)‖ * ‖x - y‖ := by ring
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal hnorm_diff
  rw [quantumDensityDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed_le).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hK_pos.le (norm_nonneg _)) (norm_nonneg _)))

/-- The identity map on `densitySpace τ` is continuous from the C⋆-norm subspace topology to the
topology induced by `quantumDensityMetricSpace`. -/
theorem continuous_cstarNorm_to_quantumDensity {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} {τ : A →P[ℂ] ℂ}
    (hτ : IsFaithfulTrace τ) (hqlt : IsQuantumLipschitzTriple L M) :
    @Continuous (densitySpace τ) (densitySpace τ) inferInstance
      (quantumDensityMetricSpace hτ hqlt).toUniformSpace.toTopologicalSpace id := by
  rw [@Metric.continuous_iff (densitySpace τ) (densitySpace τ) inferInstance
    (quantumDensityMetricSpace hτ hqlt).toPseudoMetricSpace id]
  obtain ⟨K, hK_pos, hbound⟩ := quantumDensityDist_le_mul_norm_sub hτ.1 hqlt
  intro x ε hε
  let C : ℝ := K * ‖(τ : A →L[ℂ] ℂ)‖ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC_pos, fun y hy ↦ ?_⟩
  have hdist_lt : ‖y.1 - x.1‖ < ε / C := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hy
  change quantumDensityDist L τ y.1 x.1 < ε
  calc
    quantumDensityDist L τ y.1 x.1
        ≤ K * ‖(τ : A →L[ℂ] ℂ)‖ * ‖y.1 - x.1‖ := hbound y.1 y.2 x.1 x.2
    _ ≤ C * ‖y.1 - x.1‖ := by
        gcongr
        linarith
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist_lt hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- On `densitySpace τ`, the C⋆-norm subspace topology is finer than (`≤` in Lean's
`TopologicalSpace` lattice) the topology induced by `quantumDensityMetricSpace`. -/
theorem cstarNormTopology_le_quantumDensityTopology {L : ExtendedLipSeminorm A⁺¹}
    {M : NonUnitalStarSubalgebra ℂ A} {τ : A →P[ℂ] ℂ}
    (hτ : IsFaithfulTrace τ) (hqlt : IsQuantumLipschitzTriple L M) :
    (inferInstance : TopologicalSpace (densitySpace τ)) ≤
      (quantumDensityMetricSpace hτ hqlt).toUniformSpace.toTopologicalSpace :=
  continuous_id_iff_le.mp (continuous_cstarNorm_to_quantumDensity hτ hqlt)

end CStarNormStrongerThanQuantumMetric

section UnitalQuantumDensityMetric

variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- In the unital setting, the extended quantum distance between `x` and `y` induced by an
extended Lip-seminorm `L` on `A` and a positive continuous linear functional `τ : A →P[ℂ] ℂ`. -/
noncomputable def unitalQuantumDensityEDist (L : ExtendedLipSeminorm A) (τ : A →P[ℂ] ℂ)
    (x y : A) : ℝ≥0∞ :=
  L.mongeKantorovichEDist (densityFunctional τ x) (densityFunctional τ y)

/-- Definitional characterization of `unitalQuantumDensityEDist`. -/
theorem unitalQuantumDensityEDist_def (L : ExtendedLipSeminorm A) (τ : A →P[ℂ] ℂ) (x y : A) :
    unitalQuantumDensityEDist L τ x y =
      L.mongeKantorovichEDist (densityFunctional τ x) (densityFunctional τ y) :=
  rfl

/-- In the unital setting, the real-valued quantum distance associated with
`unitalQuantumDensityEDist`. -/
noncomputable def unitalQuantumDensityDist (L : ExtendedLipSeminorm A) (τ : A →P[ℂ] ℂ)
    (x y : A) : ℝ :=
  (unitalQuantumDensityEDist L τ x y).toReal

/-- Definitional characterization of `unitalQuantumDensityDist`. -/
theorem unitalQuantumDensityDist_def (L : ExtendedLipSeminorm A) (τ : A →P[ℂ] ℂ) (x y : A) :
    unitalQuantumDensityDist L τ x y = (unitalQuantumDensityEDist L τ x y).toReal :=
  rfl

/-- Nonnegativity of `unitalQuantumDensityDist`. -/
theorem unitalQuantumDensityDist_nonneg (L : ExtendedLipSeminorm A) (τ : A →P[ℂ] ℂ) (x y : A) :
    0 ≤ unitalQuantumDensityDist L τ x y :=
  ENNReal.toReal_nonneg

section UnitalOrdered

variable [StarOrderedRing A]

/-- In the unital setting, the `MetricSpace` structure on `densitySpace τ` induced by a faithful
trace `τ` and a unital compact quantum metric space `(A, L)`. Defined as an
`@[instance_reducible]` definition rather than a global instance to avoid topology diamonds with
the C⋆-norm subspace topology. -/
@[instance_reducible]
noncomputable def unitalQuantumDensityMetricSpace {L : ExtendedLipSeminorm A} {τ : A →P[ℂ] ℂ}
    (hτ : IsFaithfulTrace τ) (hL : IsUnitalCompactQuantumMetricSpace L) :
    MetricSpace (densitySpace τ) :=
  let em : EMetricSpace (densitySpace τ) :=
    { toPseudoEMetricSpace :=
        PseudoEMetricSpace.ofEDist
          (fun x y : densitySpace τ ↦ unitalQuantumDensityEDist L τ x.1 y.1)
          (fun x ↦ L.mongeKantorovichEDist_self (densityFunctional τ x.1))
          (fun x y ↦
            L.mongeKantorovichEDist_comm (densityFunctional τ x.1) (densityFunctional τ y.1))
          (fun x y z ↦
            L.mongeKantorovichEDist_triangle (densityFunctional τ x.1) (densityFunctional τ y.1)
              (densityFunctional τ z.1))
      eq_of_edist_eq_zero := fun {x y} h ↦ Subtype.ext <| by
        have h' : L.mongeKantorovichEDist (densityFunctional τ x.1) (densityFunctional τ y.1) = 0 :=
          h
        rw [L.mongeKantorovichEDist_eq_zero_iff hL.isLipschitzPair.dense_lipschitzSubmodule] at h'
        exact densityFunctional_injective hτ.2 h' }
  @EMetricSpace.toMetricSpaceOfDist (densitySpace τ) em
    (fun x y ↦ unitalQuantumDensityDist L τ x.1 y.1)
    (fun x y ↦ unitalQuantumDensityDist_nonneg L τ x.1 y.1)
    (fun x y ↦ by
      have hlt : unitalQuantumDensityEDist L τ x.1 y.1 < ⊤ :=
        hL.isCompactQuantumMetric.1 (densityFunctional τ x.1)
          (densityFunctional_mem_stateSpace hτ.1 x.2) (densityFunctional τ y.1)
          (densityFunctional_mem_stateSpace hτ.1 y.2)
      exact (ENNReal.ofReal_toReal hlt.ne).symm)

/-- Evaluation of `dist` in `unitalQuantumDensityMetricSpace`. -/
theorem unitalQuantumDensityMetricSpace_dist {L : ExtendedLipSeminorm A} {τ : A →P[ℂ] ℂ}
    (hτ : IsFaithfulTrace τ) (hL : IsUnitalCompactQuantumMetricSpace L) (x y : densitySpace τ) :
    @dist (densitySpace τ) (unitalQuantumDensityMetricSpace hτ hL).toDist x y =
      unitalQuantumDensityDist L τ x.1 y.1 :=
  rfl

/-- Evaluation of `edist` in `unitalQuantumDensityMetricSpace`. -/
theorem unitalQuantumDensityMetricSpace_edist {L : ExtendedLipSeminorm A} {τ : A →P[ℂ] ℂ}
    (hτ : IsFaithfulTrace τ) (hL : IsUnitalCompactQuantumMetricSpace L) (x y : densitySpace τ) :
    @edist (densitySpace τ)
        (unitalQuantumDensityMetricSpace hτ hL).toPseudoMetricSpace.toEDist x y =
      unitalQuantumDensityEDist L τ x.1 y.1 :=
  rfl

private lemma quantumDensityDist_le_mul_norm_sub_unital_of_mem_stateSpace
    {L : ExtendedLipSeminorm A} {τ : A →P[ℂ] ℂ}
    (hτ : IsTrace τ) (hL : IsUnitalCompactQuantumMetricSpace L)
    {μ : WeakDual ℂ A} (hμ : μ ∈ TauCeti.stateSpace A) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ densitySpace τ, ∀ y ∈ densitySpace τ,
      unitalQuantumDensityDist L τ x y ≤ K * ‖(τ : A →L[ℂ] ℂ)‖ * ‖x - y‖ := by
  obtain ⟨K, hK_pos, hK_bound⟩ := hL.exists_norm_bound_of_mem_stateSpace hμ
  refine ⟨K, hK_pos, fun x hx y hy ↦ ?_⟩
  have hL_van : L.VanishesOnScalars := hL.isLipschitzPair.vanishesOnScalars
  have hφx : densityFunctional τ x ∈ TauCeti.stateSpace A :=
    densityFunctional_mem_stateSpace hτ hx
  have hφy : densityFunctional τ y ∈ TauCeti.stateSpace A :=
    densityFunctional_mem_stateSpace hτ hy
  have hed_le :
      unitalQuantumDensityEDist L τ x y ≤ ENNReal.ofReal (K * ‖(τ : A →L[ℂ] ℂ)‖ * ‖x - y‖) := by
    rw [unitalQuantumDensityEDist_def,
      L.mongeKantorovichEDist_eq_sSup_selfAdjointUnitBall hφx hφy]
    refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    dsimp only
    let b : A := a - μ a • (1 : A)
    have hb_mem :
        b ∈ {z : A | IsSelfAdjoint z ∧ L z ≤ 1 ∧ μ z = 0} := by
      rw [← centeredSelfAdjointUnitBall_eq_setOf hL_van hμ]
      exact ⟨a, ha, rfl⟩
    have hb_norm : ‖b‖ ≤ K := hK_bound b hb_mem.1 hb_mem.2.1 hb_mem.2.2
    have hdiff_eq :
        densityFunctional τ x a - densityFunctional τ y a = τ ((x - y) * b) := by
      have hfx : densityFunctional τ x b = densityFunctional τ x a - μ a := by
        simp only [b, map_sub, _root_.map_smul, smul_eq_mul,
          TauCeti.map_one_of_mem_stateSpace hφx, mul_one]
      have hfy : densityFunctional τ y b = densityFunctional τ y a - μ a := by
        simp only [b, map_sub, _root_.map_smul, smul_eq_mul,
          TauCeti.map_one_of_mem_stateSpace hφy, mul_one]
      have h1 :
          densityFunctional τ x a - densityFunctional τ y a =
            densityFunctional τ x b - densityFunctional τ y b := by
        rw [hfx, hfy]
        ring
      rw [h1, densityFunctional_apply, densityFunctional_apply, ← map_sub, ← sub_mul]
    have hnorm_diff :
        ‖densityFunctional τ x a - densityFunctional τ y a‖ ≤
          K * ‖(τ : A →L[ℂ] ℂ)‖ * ‖x - y‖ := by
      rw [hdiff_eq]
      calc
        ‖τ ((x - y) * b)‖
            = ‖(τ : A →L[ℂ] ℂ) ((x - y) * b)‖ := rfl
        _ ≤ ‖(τ : A →L[ℂ] ℂ)‖ * ‖(x - y) * b‖ := (τ : A →L[ℂ] ℂ).le_opNorm _
        _ ≤ ‖(τ : A →L[ℂ] ℂ)‖ * (‖x - y‖ * ‖b‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ‖(τ : A →L[ℂ] ℂ)‖ * (‖x - y‖ * K) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hb_norm (norm_nonneg _)) (norm_nonneg _)
        _ = K * ‖(τ : A →L[ℂ] ℂ)‖ * ‖x - y‖ := by ring
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal hnorm_diff
  rw [unitalQuantumDensityDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed_le).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hK_pos.le (norm_nonneg _)) (norm_nonneg _)))

/-- Unital version of `quantumDensityDist_le_mul_norm_sub`: for a unital C⋆-algebra
`A`, a trace `τ`, and a unital compact quantum metric space `(A, L)`, there exists `K > 0` such that
`unitalQuantumDensityDist L τ x y ≤ K * ‖(τ : A →L[ℂ] ℂ)‖ * ‖x - y‖` for all
`x, y ∈ densitySpace τ`. -/
theorem quantumDensityDist_le_mul_norm_sub_unital {L : ExtendedLipSeminorm A} {τ : A →P[ℂ] ℂ}
    (hτ : IsTrace τ) (hL : IsUnitalCompactQuantumMetricSpace L) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ densitySpace τ, ∀ y ∈ densitySpace τ,
      unitalQuantumDensityDist L τ x y ≤ K * ‖(τ : A →L[ℂ] ℂ)‖ * ‖x - y‖ := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · refine ⟨1, one_pos, fun x hx _ _ ↦ ?_⟩
    exfalso
    have hx0 : x = 0 := Subsingleton.elim x 0
    have h1 : τ x = 1 := hx.2
    rw [hx0, map_zero] at h1
    exact zero_ne_one h1
  · obtain ⟨μ, hμ⟩ := TauCeti.stateSpace_nonempty (A := A)
    exact quantumDensityDist_le_mul_norm_sub_unital_of_mem_stateSpace hτ hL hμ

/-- Unital version of `continuous_cstarNorm_to_quantumDensity`: the identity map on
`densitySpace τ` is continuous from the C⋆-norm subspace topology to the topology induced by
`unitalQuantumDensityMetricSpace`. -/
theorem continuous_cstarNorm_to_quantumDensity_unital {L : ExtendedLipSeminorm A} {τ : A →P[ℂ] ℂ}
    (hτ : IsFaithfulTrace τ) (hL : IsUnitalCompactQuantumMetricSpace L) :
    @Continuous (densitySpace τ) (densitySpace τ) inferInstance
      (unitalQuantumDensityMetricSpace hτ hL).toUniformSpace.toTopologicalSpace id := by
  rw [@Metric.continuous_iff (densitySpace τ) (densitySpace τ) inferInstance
    (unitalQuantumDensityMetricSpace hτ hL).toPseudoMetricSpace id]
  obtain ⟨K, hK_pos, hbound⟩ := quantumDensityDist_le_mul_norm_sub_unital hτ.1 hL
  intro x ε hε
  let C : ℝ := K * ‖(τ : A →L[ℂ] ℂ)‖ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC_pos, fun y hy ↦ ?_⟩
  have hdist_lt : ‖y.1 - x.1‖ < ε / C := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hy
  change unitalQuantumDensityDist L τ y.1 x.1 < ε
  calc
    unitalQuantumDensityDist L τ y.1 x.1
        ≤ K * ‖(τ : A →L[ℂ] ℂ)‖ * ‖y.1 - x.1‖ := hbound y.1 y.2 x.1 x.2
    _ ≤ C * ‖y.1 - x.1‖ := by
        gcongr
        linarith
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist_lt hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Unital version of `cstarNormTopology_le_quantumDensityTopology`: on
`densitySpace τ`, the C⋆-norm subspace topology is finer than (`≤` in Lean's `TopologicalSpace`
lattice) the topology induced by `unitalQuantumDensityMetricSpace`. -/
theorem cstarNormTopology_le_quantumDensityTopology_unital {L : ExtendedLipSeminorm A}
    {τ : A →P[ℂ] ℂ} (hτ : IsFaithfulTrace τ) (hL : IsUnitalCompactQuantumMetricSpace L) :
    (inferInstance : TopologicalSpace (densitySpace τ)) ≤
      (unitalQuantumDensityMetricSpace hτ hL).toUniformSpace.toTopologicalSpace :=
  continuous_id_iff_le.mp (continuous_cstarNorm_to_quantumDensity_unital hτ hL)

end UnitalOrdered

end UnitalQuantumDensityMetric

end Papers.arxiv_2604_02117
