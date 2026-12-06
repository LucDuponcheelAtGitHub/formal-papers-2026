module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Marshall, "Finite Good Witnesses for
   Generalized Curve Projections at the Rectifiable Endpoint", arXiv:2608.10476,
   https://arxiv.org/abs/2608.10476v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Core Definitions for Generalized Curve Projections and Fold Non-Degeneracy

This module establishes the shared notation and differential-geometric definitions for
`Papers.arxiv-2608.10476` (*Finite Good Witnesses for Generalized Curve Projections at the
Rectifiable Endpoint*, `arXiv:2608.10476v1`), built on canonical carriers from `Mathlib`,
`TauCeti`, and `PaperLib`.

## Main declarations

- `Euc`, `IsRectifiable1Set`: `EuclideanSpace ℝ (Fin d)` and Borel `1`-rectifiable `1`-sets.
- `HasGoodWitnessFor`, `HasGoodWitnessProperty`, `IsGoodWitnessParam`,
  `IsGoodWitnessTupleOn`, `badParameters`, `goodParameters`: good-witness properties and
  parameter-space sets.
- `canonicalEncoding`, `subEncoding`, `criticalSetOn`, `criticalSet`, `jacobianDet`: canonical
  encoding maps, coordinate minors, critical loci, and Jacobian determinants.
- `tangentSubspace`, `IsCriticalHypersurfaceOn`, `IsCriticalHypersurface`,
  `IsTangentialImmersionOn`, `IsAdmissibleOn`, `IsAdmissible`, `admissibleTuplesOn`,
  `admissibleTuples`: intrinsic tangent subspaces, critical-hypersurface, tangential-immersion,
  and admissibility predicates.
- `IsFoldNondegenerateAt`, `IsFoldNondegenerateOn`: fold non-degeneracy conditions.

## Source correspondence

- `main.tex:81–99` (`def:goodwitnessproperty-intro`): `IsRectifiable1Set`,
  `countablyRectifiable_one_iff_exists_lipschitzWith`,
  `purelyUnrectifiable_one_iff_forall_lipschitzWith`, `HasGoodWitnessFor`,
  `HasGoodWitnessProperty`.
- `main.tex:124–179, 192` (`def:criticalhypersurfacetangentialimmersion-genexample`):
  `canonicalEncoding`, `criticalSetOn`, `criticalSet`, `tangentSubspace`,
  `IsCriticalHypersurfaceOn`, `IsCriticalHypersurface`, `IsTangentialImmersionOn`,
  `IsAdmissibleOn`, `IsAdmissible`, `isAdmissibleOn_of_criticalSetOn_empty`.
- `main.tex:198–238` (`def:foldnondegeneracy-genexample`): `jacobianDet`, `IsFoldNondegenerateAt`,
  `IsFoldNondegenerateOn`.
- `main.tex:828–844`: `subEncoding`.
- `main.tex:933–1004` (`def:goodwitnesstuples-genexample`): `admissibleTuplesOn`,
  `admissibleTuples`, `IsGoodWitnessParam`, `IsGoodWitnessTupleOn`, `badParameters`,
  `goodParameters`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10476

/-! ### Ambient Euclidean space and rectifiable 1-sets -/

/-- Canonical `d`-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)`. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A subset `E ⊆ Euc d` is a **rectifiable `1`-set** if it is Borel measurable, countably
`1`-rectifiable (`TauCeti.CountablyRectifiable 1 E`), and has positive, finite `1`-dimensional
Hausdorff measure `μH[1] E`. -/
def IsRectifiable1Set {d : ℕ} (E : Set (Euc d)) : Prop :=
  MeasurableSet E ∧ TauCeti.CountablyRectifiable 1 E ∧ 0 < μH[1] E ∧ μH[1] E < ⊤

/-- Definitional unfolding of `IsRectifiable1Set`. -/
theorem isRectifiable1Set_def {d : ℕ} (E : Set (Euc d)) :
    IsRectifiable1Set E =
      (MeasurableSet E ∧ TauCeti.CountablyRectifiable 1 E ∧ 0 < μH[1] E ∧ μH[1] E < ⊤) :=
  rfl

/-- Characterization of `IsRectifiable1Set`. -/
@[simp, grind =]
theorem isRectifiable1Set_iff {d : ℕ} {E : Set (Euc d)} :
    IsRectifiable1Set E ↔
      MeasurableSet E ∧ TauCeti.CountablyRectifiable 1 E ∧ 0 < μH[1] E ∧ μH[1] E < ⊤ :=
  Iff.rfl

private noncomputable def eucOneIsoReal : Euc 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toLinearEquiv.trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).toLinearEquiv
  norm_map' x := by
    have h := EuclideanSpace.norm_eq x
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs] at h
    have hsqrt : √(x 0 ^ 2) = |x 0| := Real.sqrt_sq_eq_abs (x 0)
    rw [hsqrt] at h
    simpa [LinearEquiv.trans_apply, Real.norm_eq_abs] using h.symm

/-- Equivalence between `TauCeti.CountablyRectifiable 1 E` and covering `E` up to `μH[1]`-null
measure by countably many images of globally Lipschitz maps `f_j : ℝ → Euc d`. -/
theorem countablyRectifiable_one_iff_exists_lipschitzWith {d : ℕ} {E : Set (Euc d)} :
    TauCeti.CountablyRectifiable 1 E ↔
      ∃ f : ℕ → ℝ → Euc d,
        (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
        μH[1] (E \ ⋃ j, Set.range (f j)) = 0 := by
  classical
  rw [TauCeti.countablyRectifiable_iff, MeasureTheory.Measure.euclideanHausdorffMeasure_one]
  constructor
  · rintro ⟨A, g, hg, hnull⟩
    choose K hK using hg
    let gext : ℕ → Euc 1 → Euc d := fun j x =>
      if h : x ∈ A j then g j ⟨x, h⟩ else 0
    have hgext_lip : ∀ j, LipschitzOnWith (K j) (gext j) (A j) := fun j x hx y hy => by
      simpa [gext, hx, hy] using hK j ⟨x, hx⟩ ⟨y, hy⟩
    choose F hF hFeq using fun j => (hgext_lip j).extend_finite_dimension
    refine ⟨fun j r => F j (eucOneIsoReal.symm r), fun j =>
      ⟨lipschitzExtensionConstant (Euc d) * K j, ?_⟩, ?_⟩
    · refine lipschitzWith_iff_dist_le_mul.2 fun x y => ?_
      have hdist := (hF j).dist_le_mul (eucOneIsoReal.symm x) (eucOneIsoReal.symm y)
      rwa [eucOneIsoReal.symm.isometry.dist_eq] at hdist
    · refine measure_mono_null (sdiff_subset_sdiff_right (iUnion_mono fun j => ?_)) hnull
      rintro _ ⟨x, rfl⟩
      refine ⟨eucOneIsoReal x.1, ?_⟩
      simp only [eucOneIsoReal.symm_apply_apply]
      rw [← hFeq j x.2]
      simp [gext, x.2]
  · rintro ⟨f, hf, hnull⟩
    refine ⟨fun _ => Set.univ, fun j p => f j (eucOneIsoReal p.1), fun j => ?_, ?_⟩
    · obtain ⟨K, hK⟩ := hf j
      refine ⟨K, lipschitzWith_iff_dist_le_mul.2 fun p q => ?_⟩
      exact (hK.dist_le_mul _ _).trans_eq (by rw [eucOneIsoReal.isometry.dist_eq]; rfl)
    · refine measure_mono_null (sdiff_subset_sdiff_right (iUnion_mono fun j => ?_)) hnull
      rintro _ ⟨r, rfl⟩
      exact ⟨⟨eucOneIsoReal.symm r, mem_univ _⟩, by simp⟩

/-- Equivalence between `MeasureTheory.PurelyUnrectifiable 1 E` and having `μH[1]`-null
intersection with the image of every Lipschitz map `f : ℝ → Euc d`. -/
theorem purelyUnrectifiable_one_iff_forall_lipschitzWith {d : ℕ} {E : Set (Euc d)} :
    MeasureTheory.PurelyUnrectifiable 1 E ↔
      ∀ (f : ℝ → Euc d) (K : ℝ≥0), LipschitzWith K f → μH[1] (E ∩ Set.range f) = 0 := by
  classical
  rw [MeasureTheory.purelyUnrectifiable_iff_forall_lipschitzWith,
    MeasureTheory.Measure.euclideanHausdorffMeasure_one]
  constructor
  · intro h f K hf
    let g : ↥(Set.univ : Set (Euc 1)) → Euc d := fun p => f (eucOneIsoReal p.1)
    have hg : LipschitzWith K g := lipschitzWith_iff_dist_le_mul.2 fun p q =>
      (hf.dist_le_mul _ _).trans_eq (by rw [eucOneIsoReal.isometry.dist_eq]; rfl)
    have hnull := h Set.univ g K hg
    refine measure_mono_null (inter_subset_inter_right _ ?_) hnull
    rintro _ ⟨r, rfl⟩
    exact ⟨⟨eucOneIsoReal.symm r, mem_univ _⟩, by simp [g]⟩
  · intro h A g K hg
    let gext : Euc 1 → Euc d := fun x => if hx : x ∈ A then g ⟨x, hx⟩ else 0
    have hgon : LipschitzOnWith K gext A := fun x hx y hy => by
      simpa [gext, hx, hy] using hg ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨F, hF, hFeq⟩ := hgon.extend_finite_dimension
    have hnull := h (fun r => F (eucOneIsoReal.symm r)) _
      (hF.comp eucOneIsoReal.symm.isometry.lipschitzWith)
    refine measure_mono_null (inter_subset_inter_right _ ?_) hnull
    rintro _ ⟨x, rfl⟩
    refine ⟨eucOneIsoReal x.1, ?_⟩
    simp only [eucOneIsoReal.symm_apply_apply]
    rw [← hFeq x.2]
    simp [gext, x.2]

/-! ### Good witness predicates -/

/-- A family `φ : Fin d → Euc d → ℝ` has a **good witness for `E`** if some coordinate
`φ j` maps `E` to a set of positive `1`-dimensional Hausdorff measure. -/
def HasGoodWitnessFor {d : ℕ} (φ : Fin d → Euc d → ℝ) (E : Set (Euc d)) : Prop :=
  ∃ j : Fin d, 0 < μH[1] (φ j '' E)

theorem hasGoodWitnessFor_def {d : ℕ} (φ : Fin d → Euc d → ℝ) (E : Set (Euc d)) :
    HasGoodWitnessFor φ E = ∃ j : Fin d, 0 < μH[1] (φ j '' E) :=
  rfl

@[simp, grind =]
theorem hasGoodWitnessFor_iff {d : ℕ} {φ : Fin d → Euc d → ℝ} {E : Set (Euc d)} :
    HasGoodWitnessFor φ E ↔ ∃ j : Fin d, 0 < μH[1] (φ j '' E) :=
  Iff.rfl

/-- A family `φ : Fin d → Euc d → ℝ` has the **good witness property** if every rectifiable
`1`-set `E ⊆ Euc d` has a good witness in `φ`. -/
def HasGoodWitnessProperty {d : ℕ} (φ : Fin d → Euc d → ℝ) : Prop :=
  ∀ E : Set (Euc d), IsRectifiable1Set E → HasGoodWitnessFor φ E

theorem hasGoodWitnessProperty_def {d : ℕ} (φ : Fin d → Euc d → ℝ) :
    HasGoodWitnessProperty φ = ∀ E : Set (Euc d), IsRectifiable1Set E → HasGoodWitnessFor φ E :=
  rfl

@[simp, grind =]
theorem hasGoodWitnessProperty_iff {d : ℕ} {φ : Fin d → Euc d → ℝ} :
    HasGoodWitnessProperty φ ↔ ∀ E : Set (Euc d), IsRectifiable1Set E → HasGoodWitnessFor φ E :=
  Iff.rfl

/-- An individual parameter `α` is a **good witness for `E`** relative to `φ` if
`0 < μH[1] (φ α '' E)`. -/
def IsGoodWitnessParam {P : Type*} {d : ℕ} (φ : P → Euc d → ℝ) (E : Set (Euc d))
    (α : P) : Prop :=
  0 < μH[1] (φ α '' E)

theorem isGoodWitnessParam_def {P : Type*} {d : ℕ} (φ : P → Euc d → ℝ) (E : Set (Euc d))
    (α : P) :
    IsGoodWitnessParam φ E α = (0 < μH[1] (φ α '' E)) :=
  rfl

@[simp, grind =]
theorem isGoodWitnessParam_iff {P : Type*} {d : ℕ} {φ : P → Euc d → ℝ}
    {E : Set (Euc d)} {α : P} :
    IsGoodWitnessParam φ E α ↔ 0 < μH[1] (φ α '' E) :=
  Iff.rfl

/-- A parameter tuple `α : Fin d → P` is a **good-witness tuple relative to `K`** if every
Borel `1`-rectifiable set `E ⊆ K` with `0 < μH[1] E` has a good witness among `α 0, ..., α (d-1)`.
-/
def IsGoodWitnessTupleOn {P : Type*} {d : ℕ} (φ : P → Euc d → ℝ) (K : Set (Euc d))
    (α : Fin d → P) : Prop :=
  ∀ E : Set (Euc d),
    E ⊆ K → MeasurableSet E → TauCeti.CountablyRectifiable 1 E → 0 < μH[1] E →
      ∃ j : Fin d, IsGoodWitnessParam φ E (α j)

theorem isGoodWitnessTupleOn_def {P : Type*} {d : ℕ} (φ : P → Euc d → ℝ)
    (K : Set (Euc d)) (α : Fin d → P) :
    IsGoodWitnessTupleOn φ K α =
      ∀ E : Set (Euc d),
        E ⊆ K → MeasurableSet E → TauCeti.CountablyRectifiable 1 E → 0 < μH[1] E →
          ∃ j : Fin d, IsGoodWitnessParam φ E (α j) :=
  rfl

@[simp, grind =]
theorem isGoodWitnessTupleOn_iff {P : Type*} {d : ℕ} {φ : P → Euc d → ℝ}
    {K : Set (Euc d)} {α : Fin d → P} :
    IsGoodWitnessTupleOn φ K α ↔
      ∀ E : Set (Euc d),
        E ⊆ K → MeasurableSet E → TauCeti.CountablyRectifiable 1 E → 0 < μH[1] E →
          ∃ j : Fin d, IsGoodWitnessParam φ E (α j) :=
  Iff.rfl

/-- The set `B_E` of **bad witness parameters** in `A` for which `φ α '' E` has zero
`1`-dimensional Hausdorff measure. -/
def badParameters {P : Type*} {d : ℕ} (φ : P → Euc d → ℝ) (A : Set P)
    (E : Set (Euc d)) : Set P :=
  {α ∈ A | μH[1] (φ α '' E) = 0}

theorem badParameters_def {P : Type*} {d : ℕ} (φ : P → Euc d → ℝ) (A : Set P)
    (E : Set (Euc d)) :
    badParameters φ A E = {α ∈ A | μH[1] (φ α '' E) = 0} :=
  rfl

@[simp, grind =]
theorem mem_badParameters_iff {P : Type*} {d : ℕ} {φ : P → Euc d → ℝ} {A : Set P}
    {E : Set (Euc d)} {α : P} :
    α ∈ badParameters φ A E ↔ α ∈ A ∧ μH[1] (φ α '' E) = 0 :=
  Iff.rfl

/-- The set `G_E` of **good witness parameters** in `A` for which `φ α '' E` has positive
`1`-dimensional Hausdorff measure. -/
def goodParameters {P : Type*} {d : ℕ} (φ : P → Euc d → ℝ) (A : Set P)
    (E : Set (Euc d)) : Set P :=
  {α ∈ A | 0 < μH[1] (φ α '' E)}

theorem goodParameters_def {P : Type*} {d : ℕ} (φ : P → Euc d → ℝ) (A : Set P)
    (E : Set (Euc d)) :
    goodParameters φ A E = {α ∈ A | 0 < μH[1] (φ α '' E)} :=
  rfl

@[simp, grind =]
theorem mem_goodParameters_iff {P : Type*} {d : ℕ} {φ : P → Euc d → ℝ} {A : Set P}
    {E : Set (Euc d)} {α : P} :
    α ∈ goodParameters φ A E ↔ α ∈ A ∧ 0 < μH[1] (φ α '' E) :=
  Iff.rfl

/-- `badParameters` and `goodParameters` are disjoint. -/
theorem disjoint_badParameters_goodParameters {P : Type*} {d : ℕ} (φ : P → Euc d → ℝ)
    (A : Set P) (E : Set (Euc d)) :
    Disjoint (badParameters φ A E) (goodParameters φ A E) :=
  Set.disjoint_left.2 fun _ h1 h2 => h2.2.ne' h1.2

/-- `badParameters` and `goodParameters` partition `A`. -/
theorem badParameters_union_goodParameters {P : Type*} {d : ℕ} (φ : P → Euc d → ℝ)
    (A : Set P) (E : Set (Euc d)) :
    badParameters φ A E ∪ goodParameters φ A E = A := by
  ext α
  simp only [mem_union, mem_badParameters_iff, mem_goodParameters_iff]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hA
    by_cases h0 : μH[1] (φ α '' E) = 0
    · exact Or.inl ⟨hA, h0⟩
    · exact Or.inr ⟨hA, pos_iff_ne_zero.mpr h0⟩

/-! ### Canonical encoding, sub-encodings, critical set, and Jacobian determinant -/

/-- The **canonical encoding map** `H_Φ(x) = (φ₁(x), ..., φ_d(x))` mapping `Euc d → Euc d`. -/
noncomputable def canonicalEncoding {d : ℕ} (φ : Fin d → Euc d → ℝ) (x : Euc d) : Euc d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => φ j x)

theorem canonicalEncoding_def {d : ℕ} (φ : Fin d → Euc d → ℝ) (x : Euc d) :
    canonicalEncoding φ x = (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => φ j x) :=
  rfl

@[simp, grind =]
theorem canonicalEncoding_apply {d : ℕ} (φ : Fin d → Euc d → ℝ) (x : Euc d) (j : Fin d) :
    canonicalEncoding φ x j = φ j x :=
  rfl

/-- Sub-encoding `H^I(x) = (φ (ι 0) x, ..., φ (ι (k - 1)) x)` selecting `k` coordinates. -/
noncomputable def subEncoding {d k : ℕ} (φ : Fin d → Euc d → ℝ) (ι : Fin k → Fin d)
    (x : Euc d) : Euc k :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm (fun r => φ (ι r) x)

theorem subEncoding_def {d k : ℕ} (φ : Fin d → Euc d → ℝ) (ι : Fin k → Fin d) (x : Euc d) :
    subEncoding φ ι x = (EuclideanSpace.equiv (Fin k) ℝ).symm (fun r => φ (ι r) x) :=
  rfl

@[simp, grind =]
theorem subEncoding_apply {d k : ℕ} (φ : Fin d → Euc d → ℝ) (ι : Fin k → Fin d)
    (x : Euc d) (r : Fin k) :
    subEncoding φ ι x r = φ (ι r) x :=
  rfl

/-- `ContDiffOn` transfer for `canonicalEncoding`. -/
theorem canonicalEncoding_contDiffOn {d : ℕ} {r : ℕ∞ω} {Ω : Set (Euc d)}
    {φ : Fin d → Euc d → ℝ} (hφ : ∀ j, ContDiffOn ℝ r (φ j) Ω) :
    ContDiffOn ℝ r (canonicalEncoding φ) Ω := by
  have hpi : ContDiffOn ℝ r (fun x j => φ j x) Ω := contDiffOn_pi.mpr hφ
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp_contDiffOn hpi

/-- `ContDiff` transfer for `canonicalEncoding`. -/
theorem canonicalEncoding_contDiff {d : ℕ} {r : ℕ∞ω} {φ : Fin d → Euc d → ℝ}
    (hφ : ∀ j, ContDiff ℝ r (φ j)) :
    ContDiff ℝ r (canonicalEncoding φ) := by
  rw [← contDiffOn_univ]
  exact canonicalEncoding_contDiffOn fun j => (hφ j).contDiffOn

/-- `ContDiffOn` transfer for `subEncoding`. -/
theorem subEncoding_contDiffOn {d k : ℕ} {r : ℕ∞ω} {Ω : Set (Euc d)}
    {φ : Fin d → Euc d → ℝ} (ι : Fin k → Fin d) (hφ : ∀ j, ContDiffOn ℝ r (φ j) Ω) :
    ContDiffOn ℝ r (subEncoding φ ι) Ω := by
  have hpi : ContDiffOn ℝ r (fun x s => φ (ι s) x) Ω := contDiffOn_pi.mpr fun s => hφ (ι s)
  exact (EuclideanSpace.equiv (Fin k) ℝ).symm.contDiff.comp_contDiffOn hpi

/-- `HasFDerivAt` for `canonicalEncoding` in terms of coordinate derivatives. -/
theorem hasFDerivAt_canonicalEncoding {d : ℕ} {φ : Fin d → Euc d → ℝ} {x : Euc d}
    {φ' : Fin d → Euc d →L[ℝ] ℝ} (hφ : ∀ j, HasFDerivAt (φ j) (φ' j) x) :
    HasFDerivAt (canonicalEncoding φ)
      ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi φ')) x :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt.comp x (hasFDerivAt_pi.mpr hφ)

/-- Coordinate evaluation of `fderiv ℝ (canonicalEncoding φ) x`. -/
theorem fderiv_canonicalEncoding_apply {d : ℕ} {φ : Fin d → Euc d → ℝ} {x v : Euc d}
    (hφ : ∀ j, DifferentiableAt ℝ (φ j) x) (j : Fin d) :
    fderiv ℝ (canonicalEncoding φ) x v j = fderiv ℝ (φ j) x v := by
  have h := hasFDerivAt_canonicalEncoding (fun i => (hφ i).hasFDerivAt)
  rw [h.fderiv]
  rfl

/-- Coordinate evaluation of `fderiv ℝ (subEncoding φ ι) x`. -/
theorem fderiv_subEncoding_apply {d k : ℕ} {φ : Fin d → Euc d → ℝ} (ι : Fin k → Fin d)
    {x v : Euc d} (hφ : ∀ j, DifferentiableAt ℝ (φ j) x) (r : Fin k) :
    fderiv ℝ (subEncoding φ ι) x v r = fderiv ℝ (φ (ι r)) x v := by
  have h : HasFDerivAt (subEncoding φ ι)
      ((EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun s => fderiv ℝ (φ (ι s)) x)) x :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm.hasFDerivAt.comp x
      (hasFDerivAt_pi.mpr fun s => (hφ (ι s)).hasFDerivAt)
  rw [h.fderiv]
  rfl

/-- Differentiability of `canonicalEncoding φ` at `x` from coordinate differentiability. -/
theorem differentiableAt_canonicalEncoding {d : ℕ} {φ : Fin d → Euc d → ℝ} {x : Euc d}
    (hφ : ∀ j, DifferentiableAt ℝ (φ j) x) :
    DifferentiableAt ℝ (canonicalEncoding φ) x :=
  (hasFDerivAt_canonicalEncoding fun j => (hφ j).hasFDerivAt).differentiableAt

/-- The **critical set** `Σ_Φ` restricted to `Ω ⊆ Euc d`, consisting of `x ∈ Ω` where
`rank (D_x H_Φ(x)) ≤ d - 1`. -/
noncomputable def criticalSetOn {d : ℕ} (Ω : Set (Euc d)) (φ : Fin d → Euc d → ℝ) :
    Set (Euc d) :=
  {x ∈ Ω |
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (canonicalEncoding φ) x).toLinearMap) ≤ d - 1}

theorem criticalSetOn_def {d : ℕ} (Ω : Set (Euc d)) (φ : Fin d → Euc d → ℝ) :
    criticalSetOn Ω φ =
      {x ∈ Ω |
        Module.finrank ℝ (LinearMap.range (fderiv ℝ (canonicalEncoding φ) x).toLinearMap) ≤
          d - 1} :=
  rfl

@[simp, grind =]
theorem mem_criticalSetOn_iff {d : ℕ} {Ω : Set (Euc d)} {φ : Fin d → Euc d → ℝ} {x : Euc d} :
    x ∈ criticalSetOn Ω φ ↔
      x ∈ Ω ∧
        Module.finrank ℝ (LinearMap.range (fderiv ℝ (canonicalEncoding φ) x).toLinearMap) ≤
          d - 1 :=
  Iff.rfl

/-- The global **critical set** `Σ_Φ` on `Euc d`. -/
noncomputable def criticalSet {d : ℕ} (φ : Fin d → Euc d → ℝ) : Set (Euc d) :=
  criticalSetOn Set.univ φ

theorem criticalSet_def {d : ℕ} (φ : Fin d → Euc d → ℝ) :
    criticalSet φ = criticalSetOn Set.univ φ :=
  rfl

@[simp, grind =]
theorem mem_criticalSet_iff {d : ℕ} {φ : Fin d → Euc d → ℝ} {x : Euc d} :
    x ∈ criticalSet φ ↔
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (canonicalEncoding φ) x).toLinearMap) ≤ d - 1 :=
  by simp [criticalSet]

theorem criticalSetOn_eq_inter_criticalSet {d : ℕ} (Ω : Set (Euc d)) (φ : Fin d → Euc d → ℝ) :
    criticalSetOn Ω φ = Ω ∩ criticalSet φ := by
  ext x
  simp

/-- The **Jacobian determinant** `J_Φ(x) := det (D_x H_Φ(x))`. -/
noncomputable def jacobianDet {d : ℕ} (φ : Fin d → Euc d → ℝ) (x : Euc d) : ℝ :=
  LinearMap.det (fderiv ℝ (canonicalEncoding φ) x).toLinearMap

theorem jacobianDet_def {d : ℕ} (φ : Fin d → Euc d → ℝ) (x : Euc d) :
    jacobianDet φ x = LinearMap.det (fderiv ℝ (canonicalEncoding φ) x).toLinearMap :=
  rfl

/-- Row-wise matrix formula for `jacobianDet φ x` in the standard orthonormal basis. -/
theorem jacobianDet_eq_det_fderiv {d : ℕ} {φ : Fin d → Euc d → ℝ} {x : Euc d}
    (hφ : ∀ j, DifferentiableAt ℝ (φ j) x) :
    jacobianDet φ x =
      Matrix.det
        (Matrix.of fun i j : Fin d => fderiv ℝ (φ i) x (EuclideanSpace.basisFun (Fin d) ℝ j)) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [jacobianDet_def, ← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.of_apply]
  change (EuclideanSpace.basisFun (Fin d) ℝ).repr
      (fderiv ℝ (canonicalEncoding φ) x (EuclideanSpace.basisFun (Fin d) ℝ j)) i =
    fderiv ℝ (φ i) x (EuclideanSpace.basisFun (Fin d) ℝ j)
  rw [EuclideanSpace.basisFun_repr, fderiv_canonicalEncoding_apply hφ i]

/-- Transpose (column-row) matrix formula for `jacobianDet φ x`. -/
theorem jacobianDet_eq_det_transpose {d : ℕ} {φ : Fin d → Euc d → ℝ} {x : Euc d}
    (hφ : ∀ j, DifferentiableAt ℝ (φ j) x) :
    jacobianDet φ x =
      Matrix.det
        (Matrix.of fun j i : Fin d => fderiv ℝ (φ i) x (EuclideanSpace.basisFun (Fin d) ℝ j)) := by
  rw [jacobianDet_eq_det_fderiv hφ, ← Matrix.det_transpose]
  rfl

/-- On any `Euc d` with `1 ≤ d`, `x ∈ criticalSetOn Ω φ` iff `x ∈ Ω` and `jacobianDet φ x = 0`.
-/
theorem mem_criticalSetOn_iff_jacobianDet_eq_zero {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Euc d)}
    {φ : Fin d → Euc d → ℝ} {x : Euc d} :
    x ∈ criticalSetOn Ω φ ↔ x ∈ Ω ∧ jacobianDet φ x = 0 := by
  rw [mem_criticalSetOn_iff, jacobianDet_def]
  refine and_congr_right fun _ => ?_
  set T : Euc d →ₗ[ℝ] Euc d := (fderiv ℝ (canonicalEncoding φ) x).toLinearMap
  have hdim : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  have hker_iff : LinearMap.ker T ≠ ⊥ ↔
      Module.finrank ℝ (LinearMap.range T) ≤ d - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    rw [hdim] at hrk
    rw [ne_eq, ← Submodule.finrank_eq_zero]
    omega
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot, hker_iff]

/-- Global characterization of `criticalSet` by vanishing of `jacobianDet` when `1 ≤ d`. -/
theorem mem_criticalSet_iff_jacobianDet_eq_zero {d : ℕ} (hd : 1 ≤ d) {φ : Fin d → Euc d → ℝ}
    {x : Euc d} :
    x ∈ criticalSet φ ↔ jacobianDet φ x = 0 := by
  simpa [criticalSet] using mem_criticalSetOn_iff_jacobianDet_eq_zero hd (Ω := Set.univ) (φ := φ)

/-- Regularity (`ContDiffOn ℝ 1`) of `jacobianDet` on any open domain `Ω` where `φ` is `C^2`. -/
theorem jacobianDet_contDiffOn {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {φ : Fin d → Euc d → ℝ} (hφ : ∀ j, ContDiffOn ℝ 2 (φ j) Ω) :
    ContDiffOn ℝ 1 (jacobianDet φ) Ω := by
  have hH : ContDiffOn ℝ 2 (canonicalEncoding φ) Ω := canonicalEncoding_contDiffOn hφ
  have hfderiv : ContDiffOn ℝ 1 (fderiv ℝ (canonicalEncoding φ)) Ω :=
    hH.fderiv_of_isOpen hΩ (m := 1) (n := 2) (by norm_num)
  exact ContinuousLinearMap.contDiff_det.comp_contDiffOn hfderiv

/-- Closedness of `criticalSet φ` when `φ` is everywhere `C^1` and `1 ≤ d`. -/
theorem isClosed_criticalSet {d : ℕ} (hd : 1 ≤ d) {φ : Fin d → Euc d → ℝ}
    (hφ : ∀ j, ContDiff ℝ 1 (φ j)) :
    IsClosed (criticalSet φ) := by
  have hH : ContDiff ℝ 1 (canonicalEncoding φ) := canonicalEncoding_contDiff hφ
  have hdet_cont : Continuous (jacobianDet φ) :=
    (ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := Euc d) (r := 1)).continuous.comp
      (hH.continuous_fderiv one_ne_zero)
  have hset : criticalSet φ = (jacobianDet φ) ⁻¹' {0} := by
    ext x
    exact mem_criticalSet_iff_jacobianDet_eq_zero hd
  rw [hset]
  exact isClosed_singleton.preimage hdet_cont

/-- Closedness of `criticalSetOn Ω φ` relative to an open set `Ω` when `φ` is `C^1` on `Ω`. -/
theorem isClosed_criticalSetOn_subtype {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {φ : Fin d → Euc d → ℝ} (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) Ω) :
    IsClosed {x : Ω | (x : Euc d) ∈ criticalSetOn Ω φ} := by
  have hH : ContDiffOn ℝ 1 (canonicalEncoding φ) Ω := canonicalEncoding_contDiffOn hφ
  have hH' : ContinuousOn (fderiv ℝ (canonicalEncoding φ)) Ω :=
    hH.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hdet_cont : ContinuousOn (jacobianDet φ) Ω :=
    (ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := Euc d) (r := 1)).continuous.comp_continuousOn
      hH'
  have hsub : Continuous (fun x : Ω => jacobianDet φ x) :=
    continuousOn_iff_continuous_domRestrict.mp hdet_cont
  have hset : {x : Ω | (x : Euc d) ∈ criticalSetOn Ω φ} =
      (fun x : Ω => jacobianDet φ x) ⁻¹' {0} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    rw [mem_criticalSetOn_iff_jacobianDet_eq_zero hd]
    simp [x.2]
  rw [hset]
  exact isClosed_singleton.preimage hsub

/-! ### Intrinsic tangent subspace, critical-hypersurface, tangential-immersion, admissibility -/

/-- Intrinsic tangent subspace `T_x M ⊆ Euc d` of a subset `M ⊆ Euc d` at `x`, obtained from
`Manifold.submanifoldTangentSubspace 𝓘(ℝ, Euc d) M x` via `NormedSpace.fromTangentSpace x`. -/
noncomputable def tangentSubspace {d : ℕ} (M : Set (Euc d)) (x : Euc d) : Submodule ℝ (Euc d) :=
  Submodule.map (NormedSpace.fromTangentSpace x).toLinearMap
    (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Euc d) M x)

theorem tangentSubspace_def {d : ℕ} (M : Set (Euc d)) (x : Euc d) :
    tangentSubspace M x =
      Submodule.map (NormedSpace.fromTangentSpace x).toLinearMap
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Euc d) M x) :=
  rfl

/-- Dimension of `tangentSubspace M x` for a `k`-dimensional `C^r` embedded submanifold (`1 ≤ r`).
-/
theorem finrank_tangentSubspace {d k : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r) {M : Set (Euc d)}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) r k M) {x : Euc d} (hx : x ∈ M) :
    Module.finrank ℝ (tangentSubspace M x) = k := by
  rw [tangentSubspace_def,
    LinearEquiv.finrank_map_eq (NormedSpace.fromTangentSpace x).toLinearEquiv,
    hM.finrank_submanifoldTangentSubspace hr hx]

/-- A subset `M ⊆ Ω` satisfies the **critical-hypersurface condition** on `Ω` for `φ` if
`M` is a `(d - 1)`-dimensional `C^1` embedded submanifold of `Euc d` contained in `Ω` and
containing `criticalSetOn Ω φ`. -/
def IsCriticalHypersurfaceOn {d : ℕ} (Ω : Set (Euc d)) (φ : Fin d → Euc d → ℝ)
    (M : Set (Euc d)) : Prop :=
  M ⊆ Ω ∧ Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 (d - 1) M ∧ criticalSetOn Ω φ ⊆ M

theorem isCriticalHypersurfaceOn_def {d : ℕ} (Ω : Set (Euc d)) (φ : Fin d → Euc d → ℝ)
    (M : Set (Euc d)) :
    IsCriticalHypersurfaceOn Ω φ M =
      (M ⊆ Ω ∧ Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 (d - 1) M ∧
        criticalSetOn Ω φ ⊆ M) :=
  rfl

@[simp, grind =]
theorem isCriticalHypersurfaceOn_iff {d : ℕ} {Ω : Set (Euc d)} {φ : Fin d → Euc d → ℝ}
    {M : Set (Euc d)} :
    IsCriticalHypersurfaceOn Ω φ M ↔
      M ⊆ Ω ∧ Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 (d - 1) M ∧
        criticalSetOn Ω φ ⊆ M :=
  Iff.rfl

/-- Global critical-hypersurface condition (`Ω = Set.univ`). -/
def IsCriticalHypersurface {d : ℕ} (φ : Fin d → Euc d → ℝ) (M : Set (Euc d)) : Prop :=
  IsCriticalHypersurfaceOn Set.univ φ M

theorem isCriticalHypersurface_def {d : ℕ} (φ : Fin d → Euc d → ℝ) (M : Set (Euc d)) :
    IsCriticalHypersurface φ M = IsCriticalHypersurfaceOn Set.univ φ M :=
  rfl

@[simp, grind =]
theorem isCriticalHypersurface_iff {d : ℕ} {φ : Fin d → Euc d → ℝ} {M : Set (Euc d)} :
    IsCriticalHypersurface φ M ↔
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) 1 (d - 1) M ∧ criticalSet φ ⊆ M := by
  simp [IsCriticalHypersurface, criticalSet]

/-- The **tangential-immersion condition** relative to `M`: at every `x ∈ M`, the restriction
of `D_x H_φ(x)` to `tangentSubspace M x` has rank `d - 1`. -/
def IsTangentialImmersionOn {d : ℕ} (φ : Fin d → Euc d → ℝ) (M : Set (Euc d)) : Prop :=
  ∀ x ∈ M,
    Module.finrank ℝ
      (LinearMap.range
        ((fderiv ℝ (canonicalEncoding φ) x).toLinearMap.domRestrict (tangentSubspace M x))) = d - 1

theorem isTangentialImmersionOn_def {d : ℕ} (φ : Fin d → Euc d → ℝ) (M : Set (Euc d)) :
    IsTangentialImmersionOn φ M =
      ∀ x ∈ M,
        Module.finrank ℝ
          (LinearMap.range
            ((fderiv ℝ (canonicalEncoding φ) x).toLinearMap.domRestrict (tangentSubspace M x))) =
          d - 1 :=
  rfl

@[simp, grind =]
theorem isTangentialImmersionOn_iff {d : ℕ} {φ : Fin d → Euc d → ℝ} {M : Set (Euc d)} :
    IsTangentialImmersionOn φ M ↔
      ∀ x ∈ M,
        Module.finrank ℝ
          (LinearMap.range
            ((fderiv ℝ (canonicalEncoding φ) x).toLinearMap.domRestrict (tangentSubspace M x))) =
          d - 1 :=
  Iff.rfl

/-- A family `φ : Fin d → Euc d → ℝ` is **admissible on `Ω`** if there exists a hypersurface `M`
satisfying both `IsCriticalHypersurfaceOn Ω φ M` and `IsTangentialImmersionOn φ M`. -/
def IsAdmissibleOn {d : ℕ} (Ω : Set (Euc d)) (φ : Fin d → Euc d → ℝ) : Prop :=
  ∃ M : Set (Euc d), IsCriticalHypersurfaceOn Ω φ M ∧ IsTangentialImmersionOn φ M

theorem isAdmissibleOn_def {d : ℕ} (Ω : Set (Euc d)) (φ : Fin d → Euc d → ℝ) :
    IsAdmissibleOn Ω φ =
      ∃ M : Set (Euc d), IsCriticalHypersurfaceOn Ω φ M ∧ IsTangentialImmersionOn φ M :=
  rfl

@[simp, grind =]
theorem isAdmissibleOn_iff {d : ℕ} {Ω : Set (Euc d)} {φ : Fin d → Euc d → ℝ} :
    IsAdmissibleOn Ω φ ↔
      ∃ M : Set (Euc d), IsCriticalHypersurfaceOn Ω φ M ∧ IsTangentialImmersionOn φ M :=
  Iff.rfl

/-- A family `φ : Fin d → Euc d → ℝ` is **admissible** on `Euc d` if `IsAdmissibleOn Set.univ φ`.
-/
def IsAdmissible {d : ℕ} (φ : Fin d → Euc d → ℝ) : Prop :=
  IsAdmissibleOn Set.univ φ

theorem isAdmissible_def {d : ℕ} (φ : Fin d → Euc d → ℝ) :
    IsAdmissible φ = IsAdmissibleOn Set.univ φ :=
  rfl

@[simp, grind =]
theorem isAdmissible_iff {d : ℕ} {φ : Fin d → Euc d → ℝ} :
    IsAdmissible φ ↔
      ∃ M : Set (Euc d), IsCriticalHypersurface φ M ∧ IsTangentialImmersionOn φ M :=
  Iff.rfl

/-- Standard empty-hypersurface convention (`main.tex:192`): when `criticalSetOn Ω φ = ∅` and
`1 ≤ d`, `M = ∅` witnesses `IsAdmissibleOn Ω φ`. -/
theorem isAdmissibleOn_of_criticalSetOn_empty {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Euc d)}
    {φ : Fin d → Euc d → ℝ} (hcrit : criticalSetOn Ω φ = ∅) :
    IsAdmissibleOn Ω φ := by
  refine ⟨∅, ⟨empty_subset Ω, ?_, hcrit ▸ Subset.rfl⟩, fun _ h => h.elim⟩
  have hle : d - 1 ≤ Module.finrank ℝ (Euc d) := by
    rw [finrank_euclideanSpace_fin]
    omega
  exact Manifold.isEmbeddedSubmanifold_empty 𝓘(ℝ, Euc d) 1 hle

/-- The set `\mathfrak{G}` of **admissible parameter tuples** on an open domain `Ω`. -/
def admissibleTuplesOn {P : Type*} {d : ℕ} (Ω : Set (Euc d)) (φ : P → Euc d → ℝ)
    (A : Set P) : Set (Fin d → P) :=
  {α : Fin d → P | (∀ j, α j ∈ A) ∧ IsAdmissibleOn Ω (fun j => φ (α j))}

theorem admissibleTuplesOn_def {P : Type*} {d : ℕ} (Ω : Set (Euc d)) (φ : P → Euc d → ℝ)
    (A : Set P) :
    admissibleTuplesOn Ω φ A =
      {α : Fin d → P | (∀ j, α j ∈ A) ∧ IsAdmissibleOn Ω (fun j => φ (α j))} :=
  rfl

@[simp, grind =]
theorem mem_admissibleTuplesOn_iff {P : Type*} {d : ℕ} {Ω : Set (Euc d)} {φ : P → Euc d → ℝ}
    {A : Set P} {α : Fin d → P} :
    α ∈ admissibleTuplesOn Ω φ A ↔ (∀ j, α j ∈ A) ∧ IsAdmissibleOn Ω (fun j => φ (α j)) :=
  Iff.rfl

/-- The global set `\mathfrak{G}` of **admissible parameter tuples** on `Euc d`. -/
def admissibleTuples {P : Type*} {d : ℕ} (φ : P → Euc d → ℝ) (A : Set P) : Set (Fin d → P) :=
  admissibleTuplesOn Set.univ φ A

theorem admissibleTuples_def {P : Type*} {d : ℕ} (φ : P → Euc d → ℝ) (A : Set P) :
    admissibleTuples φ A = admissibleTuplesOn Set.univ φ A :=
  rfl

@[simp, grind =]
theorem mem_admissibleTuples_iff {P : Type*} {d : ℕ} {φ : P → Euc d → ℝ} {A : Set P}
    {α : Fin d → P} :
    α ∈ admissibleTuples φ A ↔ (∀ j, α j ∈ A) ∧ IsAdmissible (fun j => φ (α j)) :=
  Iff.rfl

/-! ### Fold non-degeneracy -/

/-- Pointwise **fold non-degeneracy** of `φ` at `x`: `D_x H_φ(x)` has corank `1` (rank `d - 1`)
and `D_x J_φ(x)[v] ≠ 0` for every nonzero `v ∈ ker D_x H_φ(x)`. -/
def IsFoldNondegenerateAt {d : ℕ} (φ : Fin d → Euc d → ℝ) (x : Euc d) : Prop :=
  Module.finrank ℝ (LinearMap.range (fderiv ℝ (canonicalEncoding φ) x).toLinearMap) = d - 1 ∧
    ∀ v ∈ LinearMap.ker (fderiv ℝ (canonicalEncoding φ) x).toLinearMap,
      v ≠ 0 → fderiv ℝ (jacobianDet φ) x v ≠ 0

theorem isFoldNondegenerateAt_def {d : ℕ} (φ : Fin d → Euc d → ℝ) (x : Euc d) :
    IsFoldNondegenerateAt φ x =
      (Module.finrank ℝ (LinearMap.range (fderiv ℝ (canonicalEncoding φ) x).toLinearMap) = d - 1 ∧
        ∀ v ∈ LinearMap.ker (fderiv ℝ (canonicalEncoding φ) x).toLinearMap,
          v ≠ 0 → fderiv ℝ (jacobianDet φ) x v ≠ 0) :=
  rfl

@[simp, grind =]
theorem isFoldNondegenerateAt_iff {d : ℕ} {φ : Fin d → Euc d → ℝ} {x : Euc d} :
    IsFoldNondegenerateAt φ x ↔
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (canonicalEncoding φ) x).toLinearMap) = d - 1 ∧
        ∀ v ∈ LinearMap.ker (fderiv ℝ (canonicalEncoding φ) x).toLinearMap,
          v ≠ 0 → fderiv ℝ (jacobianDet φ) x v ≠ 0 :=
  Iff.rfl

/-- **Fold non-degeneracy on `U`**: every critical point `x ∈ U ∩ criticalSet φ` satisfies
`IsFoldNondegenerateAt φ x`. -/
def IsFoldNondegenerateOn {d : ℕ} (U : Set (Euc d)) (φ : Fin d → Euc d → ℝ) : Prop :=
  ∀ x ∈ U ∩ criticalSet φ, IsFoldNondegenerateAt φ x

theorem isFoldNondegenerateOn_def {d : ℕ} (U : Set (Euc d)) (φ : Fin d → Euc d → ℝ) :
    IsFoldNondegenerateOn U φ = ∀ x ∈ U ∩ criticalSet φ, IsFoldNondegenerateAt φ x :=
  rfl

@[simp, grind =]
theorem isFoldNondegenerateOn_iff {d : ℕ} {U : Set (Euc d)} {φ : Fin d → Euc d → ℝ} :
    IsFoldNondegenerateOn U φ ↔ ∀ x ∈ U ∩ criticalSet φ, IsFoldNondegenerateAt φ x :=
  Iff.rfl

/-- Monotonicity of `IsFoldNondegenerateOn` under subset inclusion. -/
theorem IsFoldNondegenerateOn.mono {d : ℕ} {U V : Set (Euc d)} {φ : Fin d → Euc d → ℝ}
    (hV : IsFoldNondegenerateOn V φ) (hUV : U ⊆ V) :
    IsFoldNondegenerateOn U φ := fun x hx =>
  hV x ⟨hUV hx.1, hx.2⟩

end Papers.arxiv_2608_10476
