/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. N. Berdinsky, "Algebraic Completeness
   of Feynman Premeasures: The Henstock-Kurzweil Path Integral and Operator Wick Calculus in
   Lean 4", arXiv:2610.37346 (v1), https://arxiv.org/abs/2610.37346v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37346.Prerequisites.MeasureTheory.Constructions.HilbertCylinder
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Cylindrical Premeasures, Subspace Gaussians, and Cylindrical Riemann Sums

This module develops finitely additive cylindrical premeasures on a real inner product space `H`,
standard Gaussian probability measures `gaussianOn V` on finite-dimensional subspaces,
orthogonal-projection consistency, the canonical Gaussian cylindrical premeasure, coordinate
Gaussian pushforwards `coordGaussian e`, and cylindrical Riemann sums, all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `MeasureTheory.gaussianOn`: standard Gaussian Borel probability measure on a finite-dimensional
  subspace `V ≤ H`, pushed forward to `H`.
* `MeasureTheory.CylindricalPremeasure`: assignment of a measure on `H` to each
  finite-dimensional direction subspace `V ≤ H`.
* `MeasureTheory.CylindricalPremeasure.IsConcentrated`: concentration of each subspace measure on
  its direction subspace `V`.
* `MeasureTheory.CylindricalPremeasure.IsProjectivelyConsistent`: compatibility of subspace
  measures under orthogonal projections between nested finite-dimensional subspaces `V ≤ W`.
* `MeasureTheory.CylindricalPremeasure.cylMeasure`,
  `MeasureTheory.CylindricalPremeasure.cylMeasureReal`: `ℝ≥0∞`-valued and `ℝ`-valued cylindrical
  premeasure of a `HilbertCylinder`.
* `MeasureTheory.gaussianCylindricalPremeasure`: the canonical Gaussian cylindrical premeasure on
  `H`.
* `MeasureTheory.coordGaussian`: coordinate Gaussian Borel probability measure on `Fin k → ℝ`
  associated with a finite family `e : Fin k → H`.
* `MeasureTheory.cylRiemannSum`: Riemann sum of `F : H → ℂ` over a marked finite family of
  cylinders with respect to a cylindrical premeasure.

## Main results

* `MeasureTheory.gaussianOn_compl`, `MeasureTheory.gaussianOn_preimage_starProjection`,
  `MeasureTheory.gaussianOn_preimage_starProjection_eq`: subspace concentration and
  orthogonal-projection consistency for `gaussianOn`.
* `MeasureTheory.CylindricalPremeasure.cylMeasure_eq_measureOf_of_le`,
  `MeasureTheory.CylindricalPremeasure.sum_cylMeasure_of_isCylPartition`,
  `MeasureTheory.CylindricalPremeasure.sum_cylMeasureReal_of_isCylPartition`: ambient subspace
  reduction and finite additivity over arbitrary finite cylindrical partitions.
* `MeasureTheory.gaussianCylindricalPremeasure_isConcentrated`,
  `MeasureTheory.gaussianCylindricalPremeasure_isProjectivelyConsistent`,
  `MeasureTheory.cylMeasure_gaussian_cylOfBox`, `MeasureTheory.cylMeasureReal_gaussian_cylOfBox`,
  `MeasureTheory.cylMeasure_gaussian_univ`: properties of the canonical Gaussian cylindrical
  premeasure and evaluation on box cylinders.

## References

* Laurent Schwartz, *Radon measures on arbitrary topological spaces and cylindrical measures*,
  Oxford University Press, 1973.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  DOI `10.1007/978-3-540-34514-5`, ISBN `978-3-540-34513-8`.

## Tags

cylindrical measure, premeasure, Gaussian measure, projective consistency, Hilbert space
-/

public section

noncomputable section

open BoxIntegral Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

section GaussianOnSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H]

/-- Standard Gaussian Borel probability measure on a finite-dimensional subspace `V ≤ H`,
pushed forward to `H` via subtype inclusion. -/
@[expose]
def gaussianOn (V : Submodule ℝ H) [FiniteDimensional ℝ V] : Measure H :=
  Measure.map (Subtype.val : V → H) (stdGaussian V)

omit [BorelSpace H] in
/-- Definitional unfolding of `MeasureTheory.gaussianOn`. -/
theorem gaussianOn_def (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    gaussianOn V = Measure.map (Subtype.val : V → H) (stdGaussian V) :=
  rfl

/-- `gaussianOn V` is a Borel probability measure on `H`. -/
instance instIsProbabilityMeasureGaussianOn (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    IsProbabilityMeasure (gaussianOn V) :=
  ⟨by
    rw [gaussianOn_def, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- `gaussianOn V` assigns zero measure to the complement of `V`. -/
theorem gaussianOn_compl (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    gaussianOn V (V : Set H)ᶜ = 0 := by
  rw [gaussianOn_def,
    Measure.map_apply measurable_subtype_coe V.isClosed_of_finiteDimensional.measurableSet.compl]
  have hpre : (Subtype.val : V → H) ⁻¹' (V : Set H)ᶜ = ∅ := by
    ext x
    simp
  rw [hpre, measure_empty]

private def submoduleComapEquiv {V W : Submodule ℝ H} (hVW : V ≤ W) :
    (V.comap W.subtype : Submodule ℝ W) ≃ₗᵢ[ℝ] V where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hVW y.2⟩, y.2⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

omit [MeasurableSpace H] [BorelSpace H] in
private theorem coe_submoduleComapEquiv_orthogonalProjectionOnto
    {V W : Submodule ℝ H} [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hVW : V ≤ W) (w : W) :
    ((submoduleComapEquiv hVW ((V.comap W.subtype).orthogonalProjectionOnto w) : V) : H) =
      V.starProjection (w : H) := by
  set K : Submodule ℝ W := V.comap W.subtype
  set u : H := ((submoduleComapEquiv hVW (K.orthogonalProjectionOnto w) : V) : H)
  have huV : u ∈ V := (submoduleComapEquiv hVW (K.orthogonalProjectionOnto w)).2
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero huV fun v hv ↦ ?_).symm
  let kv : K := ⟨⟨v, hVW hv⟩, hv⟩
  have horth : ⟪w - K.orthogonalProjectionOnto w, kv⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal K _).1 (Submodule.sub_starProjection_mem_orthogonal w) kv kv.2
  exact horth

/-- Projective consistency of `gaussianOn`: for finite-dimensional subspaces `V ≤ W` and any
measurable cylinder `V.starProjection ⁻¹' B`, the `gaussianOn W`-measure of
`π_V⁻¹(B) ∩ W` equals `gaussianOn V B`. -/
theorem gaussianOn_preimage_starProjection {V W : Submodule ℝ H} [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (hVW : V ≤ W) {B : Set H}
    (hB : MeasurableSet (V.starProjection ⁻¹' B)) :
    gaussianOn W (V.starProjection ⁻¹' B ∩ (W : Set H)) = gaussianOn V B := by
  -- Step 1: Replace `B` with the measurable intersection `B₀ = B ∩ V`.
  set B₀ : Set H := B ∩ (V : Set H)
  have hB₀_eq : B₀ = (V : Set H) ∩ (V.starProjection ⁻¹' B) := by
    ext x
    simp only [B₀, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_preimage]
    constructor
    · rintro ⟨hxB, hxV⟩
      exact ⟨hxV, by rwa [Submodule.starProjection_eq_self_iff.2 hxV]⟩
    · rintro ⟨hxV, hxP⟩
      exact ⟨by rwa [Submodule.starProjection_eq_self_iff.2 hxV] at hxP, hxV⟩
  have hB₀_meas : MeasurableSet B₀ := by
    rw [hB₀_eq]
    exact V.isClosed_of_finiteDimensional.measurableSet.inter hB
  have hpre_eq : V.starProjection ⁻¹' B = V.starProjection ⁻¹' B₀ := by
    ext x
    have hxV : V.starProjection x ∈ (V : Set H) := by
      rw [Submodule.starProjection_apply]
      exact (V.orthogonalProjectionOnto x).2
    simp [B₀, hxV]
  have hV_eq : gaussianOn V B = gaussianOn V B₀ := by
    have hEmb : MeasurableEmbedding (Subtype.val : V → H) :=
      MeasurableEmbedding.subtype_coe V.isClosed_of_finiteDimensional.measurableSet
    rw [gaussianOn_def, hEmb.map_apply, hEmb.map_apply]
    congr 1
    ext v
    simp [B₀]
  have hconull : gaussianOn W (V.starProjection ⁻¹' B ∩ (W : Set H)) =
      gaussianOn W (V.starProjection ⁻¹' B) :=
    measure_inter_conull (gaussianOn_compl W)
  -- Step 2: Factor `π_V|_W` through `K = V ∩ W ⊆ W` and push forward `stdGaussian W`.
  rw [hconull, hpre_eq, hV_eq, gaussianOn_def, gaussianOn_def]
  set K : Submodule ℝ W := V.comap W.subtype
  let eKV : K ≃ₗᵢ[ℝ] V := submoduleComapEquiv hVW
  have hmapK : (stdGaussian W).map K.orthogonalProjectionOnto = stdGaussian K :=
    K.map_orthogonalProjectionOnto_stdGaussian
  have hmapV : (stdGaussian K).map eKV = stdGaussian V :=
    stdGaussian_map (E := K) (F := V) eKV
  have hcomp : ((Subtype.val : V → H) ∘ (eKV : K → V)) ∘ K.orthogonalProjectionOnto =
      V.starProjection ∘ (Subtype.val : W → H) :=
    funext (coe_submoduleComapEquiv_orthogonalProjectionOnto hVW)
  have hm1 : Measurable (Subtype.val : W → H) := measurable_subtype_coe
  have hm2 : Measurable (Subtype.val : V → H) := measurable_subtype_coe
  have hm3 : Measurable (eKV : K → V) := eKV.continuous.measurable
  have hm4 : Measurable (K.orthogonalProjectionOnto : W → K) := by fun_prop
  rw [← hmapV, ← hmapK, Measure.map_map hm2 hm3, Measure.map_map (hm2.comp hm3) hm4,
    hcomp, ← Measure.map_map V.starProjection.continuous.measurable hm1,
    Measure.map_apply V.starProjection.continuous.measurable hB₀_meas]

/-- Unintersected form of projective consistency for `gaussianOn`. -/
theorem gaussianOn_preimage_starProjection_eq {V W : Submodule ℝ H} [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (hVW : V ≤ W) {B : Set H}
    (hB : MeasurableSet (V.starProjection ⁻¹' B)) :
    gaussianOn W (V.starProjection ⁻¹' B) = gaussianOn V B := by
  rw [← measure_inter_conull (gaussianOn_compl W), gaussianOn_preimage_starProjection hVW hB]

end GaussianOnSubspace

section PremeasureDef

/-- A cylindrical premeasure on a real inner product space `H`, assigning a measure on `H`
to each finite-dimensional direction subspace `V ≤ H`. -/
structure CylindricalPremeasure (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] where
  /-- Measure on `H` attached to each finite-dimensional direction subspace. -/
  measureOf : ∀ V : Submodule ℝ H, [FiniteDimensional ℝ V] → Measure H

namespace CylindricalPremeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

/-- Concentration property: `μ.measureOf V` assigns measure zero to `Vᶜ`. -/
@[expose]
def IsConcentrated (μ : CylindricalPremeasure H) : Prop :=
  ∀ (V : Submodule ℝ H) [FiniteDimensional ℝ V], μ.measureOf V (V : Set H)ᶜ = 0

/-- Predicate characterization of `CylindricalPremeasure.IsConcentrated`. -/
@[simp]
theorem isConcentrated_iff (μ : CylindricalPremeasure H) :
    μ.IsConcentrated ↔
      ∀ (V : Submodule ℝ H) [FiniteDimensional ℝ V], μ.measureOf V (V : Set H)ᶜ = 0 :=
  Iff.rfl

/-- Projective consistency: for `V ≤ W` and every measurable cylinder `V.starProjection ⁻¹' B`,
`μ.measureOf W (π_V⁻¹(B) ∩ W) = μ.measureOf V B`. -/
@[expose]
def IsProjectivelyConsistent (μ : CylindricalPremeasure H) : Prop :=
  ∀ (V W : Submodule ℝ H) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
    V ≤ W → ∀ {B : Set H}, MeasurableSet (V.starProjection ⁻¹' B) →
      μ.measureOf W (V.starProjection ⁻¹' B ∩ (W : Set H)) = μ.measureOf V B

/-- Predicate characterization of `CylindricalPremeasure.IsProjectivelyConsistent`. -/
@[simp]
theorem isProjectivelyConsistent_iff (μ : CylindricalPremeasure H) :
    μ.IsProjectivelyConsistent ↔
      ∀ (V W : Submodule ℝ H) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
        V ≤ W → ∀ {B : Set H}, MeasurableSet (V.starProjection ⁻¹' B) →
          μ.measureOf W (V.starProjection ⁻¹' B ∩ (W : Set H)) = μ.measureOf V B :=
  Iff.rfl

/-- Cylindrical premeasure evaluated on a cylinder `c`. -/
@[expose]
def cylMeasure (μ : CylindricalPremeasure H) (c : HilbertCylinder H) : ℝ≥0∞ :=
  μ.measureOf c.V c.B

/-- Definitional unfolding of `CylindricalPremeasure.cylMeasure`. -/
theorem cylMeasure_def (μ : CylindricalPremeasure H) (c : HilbertCylinder H) :
    μ.cylMeasure c = μ.measureOf c.V c.B :=
  rfl

/-- Real-valued cylindrical premeasure of a cylinder `c`. -/
@[expose]
def cylMeasureReal (μ : CylindricalPremeasure H) (c : HilbertCylinder H) : ℝ :=
  (μ.cylMeasure c).toReal

/-- Definitional unfolding of `CylindricalPremeasure.cylMeasureReal`. -/
theorem cylMeasureReal_def (μ : CylindricalPremeasure H) (c : HilbertCylinder H) :
    μ.cylMeasureReal c = (μ.cylMeasure c).toReal :=
  rfl

/-- Any measurable cylinder `c` with `c.V ≤ W` is measured by `μ.measureOf W` on `c.set`. -/
theorem cylMeasure_eq_measureOf_of_le {μ : CylindricalPremeasure H}
    (hconc : μ.IsConcentrated) (hcons : μ.IsProjectivelyConsistent)
    (c : HilbertCylinder H) (hc : MeasurableSet c.set)
    (W : Submodule ℝ H) [FiniteDimensional ℝ W] (hcW : c.V ≤ W) :
    μ.cylMeasure c = μ.measureOf W c.set := by
  have hset : c.V.starProjection ⁻¹' c.B = c.set := by
    rw [HilbertCylinder.set_def, HilbertCylinder.proj_def]
  have hB : MeasurableSet (c.V.starProjection ⁻¹' c.B) := by
    rwa [hset]
  rw [cylMeasure_def, ← hcons c.V W hcW hB, hset]
  exact measure_inter_conull (hconc W)

/-- Finite additivity of a concentrated, projectively consistent cylindrical premeasure over any
finite cylindrical partition `S` of a cylinder `C`. -/
theorem sum_cylMeasure_of_isCylPartition {μ : CylindricalPremeasure H}
    (hconc : μ.IsConcentrated) (hcons : μ.IsProjectivelyConsistent)
    {C : HilbertCylinder H} {S : Finset (H × HilbertCylinder H)}
    (hS : IsCylPartition C S) :
    ∑ p ∈ S, μ.cylMeasure p.2 = μ.cylMeasure C := by
  classical
  -- Step 1: Form a common finite-dimensional ambient subspace `W` containing `C.V` and all `p.2.V`.
  have : FiniteDimensional ℝ ↥(S.sup fun p : H × HilbertCylinder H ↦ p.2.V) :=
    Submodule.finiteDimensional_finset_sup S (fun p : H × HilbertCylinder H ↦ p.2.V)
  have : FiniteDimensional ℝ ↥(C.V ⊔ S.sup fun p : H × HilbertCylinder H ↦ p.2.V) :=
    Submodule.finiteDimensional_sup _ _
  set W : Submodule ℝ H := C.V ⊔ S.sup fun p : H × HilbertCylinder H ↦ p.2.V
  have hCW : C.V ≤ W := le_sup_left
  have hpW : ∀ p ∈ S, p.2.V ≤ W := fun p hp ↦
    le_sup_of_le_right (Finset.le_sup (f := fun q : H × HilbertCylinder H ↦ q.2.V) hp)
  have hCmeas : MeasurableSet C.set := by
    rw [← hS.iUnion_eq]
    exact Finset.measurableSet_biUnion S fun p hp ↦ hS.measurableSet p hp
  -- Step 2: Reduce `C` and every cell in `S` to `μ.measureOf W` and apply finite additivity.
  have hcell : ∀ p ∈ S, μ.cylMeasure p.2 = μ.measureOf W p.2.set := fun p hp ↦
    cylMeasure_eq_measureOf_of_le hconc hcons p.2 (hS.measurableSet p hp) W (hpW p hp)
  rw [Finset.sum_congr rfl hcell, cylMeasure_eq_measureOf_of_le hconc hcons C hCmeas W hCW,
    ← hS.iUnion_eq]
  exact (measure_biUnion_finset hS.pairwiseDisjoint hS.measurableSet).symm

/-- Real-valued finite additivity of a concentrated, projectively consistent cylindrical premeasure
when every cell has finite premeasure. -/
theorem sum_cylMeasureReal_of_isCylPartition {μ : CylindricalPremeasure H}
    (hconc : μ.IsConcentrated) (hcons : μ.IsProjectivelyConsistent)
    {C : HilbertCylinder H} {S : Finset (H × HilbertCylinder H)}
    (hS : IsCylPartition C S) (hfin : ∀ p ∈ S, μ.cylMeasure p.2 ≠ ⊤) :
    ∑ p ∈ S, μ.cylMeasureReal p.2 = μ.cylMeasureReal C := by
  simp only [cylMeasureReal_def]
  rw [← ENNReal.toReal_sum hfin, sum_cylMeasure_of_isCylPartition hconc hcons hS]

end CylindricalPremeasure

end PremeasureDef

section GaussianPremeasureAndRiemannSum

/-- The Gaussian cylindrical premeasure on `H`, assigning `gaussianOn V` to each
finite-dimensional subspace `V ≤ H`. -/
@[expose]
def gaussianCylindricalPremeasure (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] : CylindricalPremeasure H where
  measureOf V _ := gaussianOn V

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

/-- Definitional unfolding of `(gaussianCylindricalPremeasure H).measureOf`. -/
@[simp]
theorem gaussianCylindricalPremeasure_measureOf (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    (gaussianCylindricalPremeasure H).measureOf V = gaussianOn V :=
  rfl

/-- Riemann sum of a functional `F : H → ℂ` over a finite marked family `S` of cylinders with
respect to a cylindrical premeasure `μ`. -/
@[expose]
def cylRiemannSum (μ : CylindricalPremeasure H) (F : H → ℂ)
    (S : Finset (H × HilbertCylinder H)) : ℂ :=
  ∑ p ∈ S, F p.1 * (μ.cylMeasureReal p.2 : ℂ)

/-- Definitional unfolding of `MeasureTheory.cylRiemannSum`. -/
theorem cylRiemannSum_def (μ : CylindricalPremeasure H) (F : H → ℂ)
    (S : Finset (H × HilbertCylinder H)) :
    cylRiemannSum μ F S = ∑ p ∈ S, F p.1 * (μ.cylMeasureReal p.2 : ℂ) :=
  rfl

/-- The cylindrical Riemann sum over the empty family is zero. -/
@[simp]
theorem cylRiemannSum_empty (μ : CylindricalPremeasure H) (F : H → ℂ) :
    cylRiemannSum μ F ∅ = 0 :=
  Finset.sum_empty

/-- Additivity of cylindrical Riemann sums in the integrand. -/
theorem cylRiemannSum_add (μ : CylindricalPremeasure H) (F G : H → ℂ)
    (S : Finset (H × HilbertCylinder H)) :
    cylRiemannSum μ (fun x ↦ F x + G x) S = cylRiemannSum μ F S + cylRiemannSum μ G S := by
  simp only [cylRiemannSum_def, add_mul, Finset.sum_add_distrib]

/-- Complex scalar homogeneity of cylindrical Riemann sums. -/
theorem cylRiemannSum_const_mul (μ : CylindricalPremeasure H) (c : ℂ) (F : H → ℂ)
    (S : Finset (H × HilbertCylinder H)) :
    cylRiemannSum μ (fun x ↦ c * F x) S = c * cylRiemannSum μ F S := by
  simp only [cylRiemannSum_def, mul_assoc, Finset.mul_sum]

variable [BorelSpace H]

/-- Subspace concentration of `gaussianCylindricalPremeasure H`. -/
theorem gaussianCylindricalPremeasure_isConcentrated :
    (gaussianCylindricalPremeasure H).IsConcentrated :=
  fun V _ ↦ gaussianOn_compl V

/-- Projective consistency of `gaussianCylindricalPremeasure H`. -/
theorem gaussianCylindricalPremeasure_isProjectivelyConsistent :
    (gaussianCylindricalPremeasure H).IsProjectivelyConsistent :=
  fun _ _ _ _ hVW _ hB ↦ gaussianOn_preimage_starProjection hVW hB

/-- Finite-measure instance for `(gaussianCylindricalPremeasure H).measureOf V`. -/
instance instIsFiniteMeasureGaussianCylindricalPremeasure (V : Submodule ℝ H)
    [FiniteDimensional ℝ V] :
    IsFiniteMeasure ((gaussianCylindricalPremeasure H).measureOf V) := by
  rw [gaussianCylindricalPremeasure_measureOf]
  infer_instance

/-- Coordinate Gaussian measure on `Fin k → ℝ` induced by `coords e` from `spanOf e`. -/
@[expose]
def coordGaussian {k : ℕ} (e : Fin k → H) : Measure (Fin k → ℝ) :=
  Measure.map (HilbertCylinder.coords e) (gaussianOn (HilbertCylinder.spanOf e))

omit [BorelSpace H] in
/-- Definitional unfolding of `MeasureTheory.coordGaussian`. -/
theorem coordGaussian_def {k : ℕ} (e : Fin k → H) :
    coordGaussian e =
      Measure.map (HilbertCylinder.coords e) (gaussianOn (HilbertCylinder.spanOf e)) :=
  rfl

/-- `coordGaussian e` is a Borel probability measure on `Fin k → ℝ`. -/
instance instIsProbabilityMeasureCoordGaussian {k : ℕ} (e : Fin k → H) :
    IsProbabilityMeasure (coordGaussian e) :=
  ⟨by
    rw [coordGaussian_def,
      Measure.map_apply (HilbertCylinder.measurable_coords e) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- The Gaussian cylindrical premeasure of `cylOfBox e I` equals `coordGaussian e I`. -/
theorem cylMeasure_gaussian_cylOfBox {k : ℕ} (e : Fin k → H) (I : Box (Fin k)) :
    (gaussianCylindricalPremeasure H).cylMeasure (HilbertCylinder.cylOfBox e I) =
      coordGaussian e (I : Set (Fin k → ℝ)) := by
  rw [HilbertCylinder.cylOfBox_def, CylindricalPremeasure.cylMeasure_def,
    gaussianCylindricalPremeasure_measureOf, coordGaussian_def,
    Measure.map_apply (HilbertCylinder.measurable_coords e) I.measurableSet_coe]

/-- Real-valued Gaussian cylindrical premeasure of `cylOfBox e I`. -/
theorem cylMeasureReal_gaussian_cylOfBox {k : ℕ} (e : Fin k → H) (I : Box (Fin k)) :
    (gaussianCylindricalPremeasure H).cylMeasureReal (HilbertCylinder.cylOfBox e I) =
      (coordGaussian e).real (I : Set (Fin k → ℝ)) := by
  rw [CylindricalPremeasure.cylMeasureReal_def, cylMeasure_gaussian_cylOfBox, measureReal_def]

omit [BorelSpace H] in
/-- Total probability normalization of `gaussianCylindricalPremeasure H` on the full-space
cylinder over any finite-dimensional subspace `V ≤ H`. -/
theorem cylMeasure_gaussian_univ (V : Submodule ℝ H) [hV : FiniteDimensional ℝ V] :
    (gaussianCylindricalPremeasure H).cylMeasure ⟨V, hV, Set.univ⟩ = 1 := by
  rw [CylindricalPremeasure.cylMeasure_def, gaussianCylindricalPremeasure_measureOf, measure_univ]

end GaussianPremeasureAndRiemannSum

end MeasureTheory
