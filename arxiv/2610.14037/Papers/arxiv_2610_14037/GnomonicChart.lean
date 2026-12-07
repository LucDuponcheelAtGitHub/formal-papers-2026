module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Sharp Antipode-Neighbor
   Bounds in Every Dimension", arXiv:2610.14037v1, https://arxiv.org/abs/2610.14037v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.LinearIsometry
public import PaperLib.MeasureTheory.Integral.SphereSlice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import PaperLib.Geometry.Sphere.Girard
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gnomonic Chart, Signed Coordinate Sectors, and Spherical Surface Jacobian

This module develops the gnomonic coordinate chart and signed coordinate-sector decomposition of
the unit sphere `S^{d-1} ⊂ EuclideanSpace ℝ (Fin d)` used in Section 4 (`\label{prop:cap-bound}`)
of Samuel Korsky's "Sharp Antipode-Neighbor Bounds in Every Dimension" (`arXiv:2610.14037`).

## Main declarations

- `Papers.«arxiv-2610.14037».openUnitCube`, `Papers.«arxiv-2610.14037».closedUnitCube`:
  the open and closed unit cubes `(-1, 1)^m` and `[-1, 1]^m` in `EuclideanSpace ℝ (Fin m)`, with
  openness, compactness, convexity, measurability, and norm bounds `1 + ‖p‖^2 ≤ m + 1`.
- `Papers.«arxiv-2610.14037».gnomonicCoord`: gnomonic coordinate map
  `p ↦ (p, 1) / √(1 + ‖p‖^2)` into `Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`, with
  `gnomonicCoord_def`, `coe_gnomonicCoord_apply`, `coe_gnomonicCoord_castSucc`,
  `coe_gnomonicCoord_last`, continuity, measurability, `injOn_gnomonicCoord`, and
  `measurableEmbedding_gnomonicCoord`.
- `Papers.«arxiv-2610.14037».posLastSector`, `Papers.«arxiv-2610.14037».signedCoordSector`,
  `Papers.«arxiv-2610.14037».tieSet`: open coordinate sectors where one signed coordinate strictly
  dominates all others in absolute value, and the tie set where two coordinates tie in magnitude;
  includes `image_gnomonicCoord_openUnitCube`, `toSphere_volume_tieSet_eq_zero`, and
  `univ_subset_tieSet_union_iUnion_signedCoordSector`.
- `Papers.«arxiv-2610.14037».signedCoordPermEquiv`: concrete signed coordinate-permutation linear
  isometry mapping `signedCoordSector (m + 1) k b` onto `posLastSector m`, preserving the scaled
  integer lattice `δℤ^{m+1}` and `volume.toSphere`.
- `Papers.«arxiv-2610.14037».toSphere_gnomonicCoord_image`,
  `Papers.«arxiv-2610.14037».setLIntegral_posLastSector_eq`,
  `Papers.«arxiv-2610.14037».setIntegral_posLastSector_le_closedUnitCube`,
  `Papers.«arxiv-2610.14037».signedCoordSector_integral_le`,
  `Papers.«arxiv-2610.14037».integral_toSphere_eq_sum_signedCoordSector`,
  `Papers.«arxiv-2610.14037».integral_toSphere_le_sum_closedUnitCube`: exact spherical-to-Lebesgue
  Jacobian `dσ(u) = (1 + ‖p‖^2)^{-(m + 1) / 2} dp` on `posLastSector m` and upper-bound transfer
  from the `2(m+1)` signed coordinate sectors to `closedUnitCube m`.

## Source correspondence

- `Antipodes_3.tex`, Section 4 (`\label{sec:caps}`,
  `\label{eq:gnomonic-chart}`, and proof of `\label{prop:cap-bound}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2610_14037

/-! ### Section 1: Open and closed unit cubes -/

section UnitCubes

/-- The open unit cube `(-1, 1)^m` in `EuclideanSpace ℝ (Fin m)`. -/
def openUnitCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {p | ∀ i : Fin m, p i ∈ Set.Ioo (-1 : ℝ) 1}

/-- The closed unit cube `[-1, 1]^m` in `EuclideanSpace ℝ (Fin m)`. -/
def closedUnitCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {p | ∀ i : Fin m, p i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `openUnitCube`. -/
theorem openUnitCube_def (m : ℕ) :
    openUnitCube m = {p : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, p i ∈ Set.Ioo (-1 : ℝ) 1} :=
  rfl

/-- Definitional unfolding of `closedUnitCube`. -/
theorem closedUnitCube_def (m : ℕ) :
    closedUnitCube m = {p : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, p i ∈ Set.Icc (-1 : ℝ) 1} :=
  rfl

/-- Membership in `openUnitCube m`. -/
@[simp, grind =]
theorem mem_openUnitCube {m : ℕ} {p : EuclideanSpace ℝ (Fin m)} :
    p ∈ openUnitCube m ↔ ∀ i : Fin m, p i ∈ Set.Ioo (-1 : ℝ) 1 :=
  Iff.rfl

/-- Membership in `closedUnitCube m`. -/
@[simp, grind =]
theorem mem_closedUnitCube {m : ℕ} {p : EuclideanSpace ℝ (Fin m)} :
    p ∈ closedUnitCube m ↔ ∀ i : Fin m, p i ∈ Set.Icc (-1 : ℝ) 1 :=
  Iff.rfl

/-- Characterization of `openUnitCube m` by strict coordinatewise absolute-value bounds. -/
theorem mem_openUnitCube_iff_abs {m : ℕ} {p : EuclideanSpace ℝ (Fin m)} :
    p ∈ openUnitCube m ↔ ∀ i : Fin m, |p i| < 1 := by
  simp only [mem_openUnitCube, Set.mem_Ioo, abs_lt]

/-- Characterization of `closedUnitCube m` by coordinatewise absolute-value bounds. -/
theorem mem_closedUnitCube_iff_abs {m : ℕ} {p : EuclideanSpace ℝ (Fin m)} :
    p ∈ closedUnitCube m ↔ ∀ i : Fin m, |p i| ≤ 1 := by
  simp only [mem_closedUnitCube, Set.mem_Icc, abs_le]

/-- `openUnitCube m` is open in `EuclideanSpace ℝ (Fin m)`. -/
theorem isOpen_openUnitCube (m : ℕ) : IsOpen (openUnitCube m) := by
  have heq : openUnitCube m = ⋂ i : Fin m, (fun p : EuclideanSpace ℝ (Fin m) ↦ p i) ⁻¹'
      Set.Ioo (-1 : ℝ) 1 := by
    ext p
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)

/-- `closedUnitCube m` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_closedUnitCube (m : ℕ) : IsClosed (closedUnitCube m) := by
  have heq : closedUnitCube m = ⋂ i : Fin m, (fun p : EuclideanSpace ℝ (Fin m) ↦ p i) ⁻¹'
      Set.Icc (-1 : ℝ) 1 := by
    ext p
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)

/-- `closedUnitCube m` is compact in `EuclideanSpace ℝ (Fin m)`. -/
theorem isCompact_closedUnitCube (m : ℕ) : IsCompact (closedUnitCube m) := by
  have hS : IsCompact (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : closedUnitCube m =
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ''
        Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1) := by
    ext p
    constructor
    · intro hp
      refine ⟨p.ofLp, fun i _ ↦ hp i, ?_⟩
      rfl
    · rintro ⟨f, hf, rfl⟩ i
      exact hf i (Set.mem_univ i)
  rw [heq]
  exact hS.image (PiLp.continuous_toLp 2 fun _ ↦ ℝ)

/-- `closedUnitCube m` is convex. -/
theorem convex_closedUnitCube (m : ℕ) : Convex ℝ (closedUnitCube m) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (-1 : ℝ) 1 (hx i) (hy i) ha hb hab

/-- `openUnitCube m` is Borel measurable. -/
theorem measurableSet_openUnitCube (m : ℕ) : MeasurableSet (openUnitCube m) :=
  (isOpen_openUnitCube m).measurableSet

/-- `closedUnitCube m` is Borel measurable. -/
theorem measurableSet_closedUnitCube (m : ℕ) : MeasurableSet (closedUnitCube m) :=
  (isClosed_closedUnitCube m).measurableSet

/-- The open unit cube is contained in the closed unit cube. -/
theorem openUnitCube_subset_closedUnitCube (m : ℕ) : openUnitCube m ⊆ closedUnitCube m :=
  fun _ hp i ↦ Set.Ioo_subset_Icc_self (hp i)

/-- On the closed unit cube `[-1, 1]^m`, `1 + ‖p‖^2 ≤ m + 1`. -/
theorem one_add_norm_sq_le_of_mem_closedUnitCube {m : ℕ} {p : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ closedUnitCube m) :
    1 + ‖p‖ ^ 2 ≤ (m : ℝ) + 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ i : Fin m, p i ^ 2 ≤ ∑ _ : Fin m, (1 : ℝ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq_abs]
    have hle : |p i| ≤ 1 := mem_closedUnitCube_iff_abs.mp hp i
    nlinarith [abs_nonneg (p i)]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hsum
  linarith

/-- On the open unit cube `(-1, 1)^m` with `1 ≤ m`, `1 + ‖p‖^2 < m + 1`. -/
theorem one_add_norm_sq_lt_of_mem_openUnitCube {m : ℕ} (hm : 1 ≤ m)
    {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ openUnitCube m) :
    1 + ‖p‖ ^ 2 < (m : ℝ) + 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hsum : ∑ i : Fin m, p i ^ 2 < ∑ _ : Fin m, (1 : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ ?_
    rw [← sq_abs]
    have hlt : |p i| < 1 := mem_openUnitCube_iff_abs.mp hp i
    nlinarith [abs_nonneg (p i)]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hsum
  linarith

end UnitCubes

/-! ### Section 2: Gnomonic coordinate map and its inverse -/

section GnomonicCoord

/-- Gnomonic projection from `EuclideanSpace ℝ (Fin m)` to the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`, sending `p` to
`(p, 1) / √(1 + ‖p‖^2)`. -/
def gnomonicCoord (m : ℕ) (p : EuclideanSpace ℝ (Fin m)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨(1 / Real.sqrt (1 + ‖p‖ ^ 2)) •
      ((MeasureTheory.euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (p, (1 : ℝ)))), by
    have hpos : 0 < 1 + ‖p‖ ^ 2 := by positivity
    have hnorm :
        ‖(MeasureTheory.euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (p, (1 : ℝ)))‖ =
          Real.sqrt (1 + ‖p‖ ^ 2) := by
      rw [LinearIsometryEquiv.norm_map, ← Real.sqrt_sq (norm_nonneg _),
        WithLp.prod_norm_sq_eq_of_L2]
      simp [add_comm]
    rw [mem_sphere_zero_iff_norm, norm_smul, hnorm, Real.norm_of_nonneg (by positivity),
      one_div_mul_cancel (Real.sqrt_pos.mpr hpos).ne']⟩

/-- Definitional unfolding of `gnomonicCoord`. -/
theorem gnomonicCoord_def (m : ℕ) (p : EuclideanSpace ℝ (Fin m)) :
    gnomonicCoord m p =
      ⟨(1 / Real.sqrt (1 + ‖p‖ ^ 2)) •
          ((MeasureTheory.euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (p, (1 : ℝ)))),
        (gnomonicCoord m p).2⟩ :=
  rfl

/-- Coercion formula for `gnomonicCoord m p` in `EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem coe_gnomonicCoord_apply (m : ℕ) (p : EuclideanSpace ℝ (Fin m)) :
    (gnomonicCoord m p : EuclideanSpace ℝ (Fin (m + 1))) =
      (1 / Real.sqrt (1 + ‖p‖ ^ 2)) •
        ((MeasureTheory.euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (p, (1 : ℝ)))) :=
  rfl

/-- First `m` coordinates of `gnomonicCoord m p` equal `p i / √(1 + ‖p‖^2)`. -/
@[simp, grind =]
theorem coe_gnomonicCoord_castSucc (m : ℕ) (p : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (gnomonicCoord m p : EuclideanSpace ℝ (Fin (m + 1))) i.castSucc =
      p i / Real.sqrt (1 + ‖p‖ ^ 2) := by
  rw [coe_gnomonicCoord_apply, PiLp.smul_apply, smul_eq_mul,
    MeasureTheory.euclideanSpaceSuccEquiv_symm_apply_castSucc]
  change (1 / Real.sqrt (1 + ‖p‖ ^ 2)) * p i = _
  rw [one_div, inv_mul_eq_div]

/-- Last coordinate of `gnomonicCoord m p` equals `(√(1 + ‖p‖^2))⁻¹`. -/
@[simp, grind =]
theorem coe_gnomonicCoord_last (m : ℕ) (p : EuclideanSpace ℝ (Fin m)) :
    (gnomonicCoord m p : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) =
      (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ := by
  rw [coe_gnomonicCoord_apply, PiLp.smul_apply, smul_eq_mul,
    MeasureTheory.euclideanSpaceSuccEquiv_symm_apply_last]
  change (1 / Real.sqrt (1 + ‖p‖ ^ 2)) * (1 : ℝ) = _
  rw [mul_one, one_div]

/-- Last coordinate of `gnomonicCoord m p` is strictly positive. -/
theorem coe_gnomonicCoord_last_pos (m : ℕ) (p : EuclideanSpace ℝ (Fin m)) :
    0 < (gnomonicCoord m p : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) := by
  rw [coe_gnomonicCoord_last]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- Continuity of `gnomonicCoord m`. -/
@[fun_prop]
theorem continuous_gnomonicCoord (m : ℕ) : Continuous (gnomonicCoord m) := by
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin m) ↦ 1 / Real.sqrt (1 + ‖p‖ ^ 2) :=
    continuous_const.div
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2)))
      fun p ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin m) ↦
      (MeasureTheory.euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (p, (1 : ℝ))) :=
    (MeasureTheory.euclideanSpaceSuccEquiv m).symm.continuous.comp
      ((WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin m)) ℝ).comp
        (continuous_id.prodMk continuous_const))
  exact Continuous.subtype_mk (h1.smul h2) _

/-- Measurability of `gnomonicCoord m`. -/
@[fun_prop]
theorem measurable_gnomonicCoord (m : ℕ) : Measurable (gnomonicCoord m) :=
  (continuous_gnomonicCoord m).measurable

private def gnomonicInv (m : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    EuclideanSpace ℝ (Fin m) :=
  ((u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m))⁻¹ •
    MeasureTheory.euclideanDropLast m (u : EuclideanSpace ℝ (Fin (m + 1)))

private lemma measurable_gnomonicInv (m : ℕ) : Measurable (gnomonicInv m) := by
  have h1 : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      ((u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m))⁻¹ :=
    ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).comp
      continuous_subtype_val).measurable.inv
  have h2 : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      MeasureTheory.euclideanDropLast m (u : EuclideanSpace ℝ (Fin (m + 1))) :=
    (MeasureTheory.measurable_euclideanDropLast m).comp measurable_subtype_coe
  exact h1.smul h2

private lemma gnomonicInv_gnomonicCoord (m : ℕ) (p : EuclideanSpace ℝ (Fin m)) :
    gnomonicInv m (gnomonicCoord m p) = p := by
  ext i
  have hpos : Real.sqrt (1 + ‖p‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [gnomonicInv, PiLp.smul_apply, smul_eq_mul, MeasureTheory.euclideanDropLast_apply,
    coe_gnomonicCoord_last, inv_inv, coe_gnomonicCoord_castSucc]
  field_simp [hpos]

private lemma gnomonicCoord_gnomonicInv_of_pos {m : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hu : 0 < (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m)) :
    gnomonicCoord m (gnomonicInv m u) = u := by
  set t := (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m)
  set p := gnomonicInv m u
  have hnorm_u : ∑ i : Fin m, (u : EuclideanSpace ℝ (Fin (m + 1))) i.castSucc ^ 2 + t ^ 2 = 1 := by
    have h1 : ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp u.2, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc] at h1
  have h1p : 1 + ‖p‖ ^ 2 = t⁻¹ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin m, p i ^ 2 =
        t⁻¹ ^ 2 * ∑ i : Fin m, (u : EuclideanSpace ℝ (Fin (m + 1))) i.castSucc ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [p, gnomonicInv, PiLp.smul_apply, smul_eq_mul,
        MeasureTheory.euclideanDropLast_apply]
      ring
    rw [hsum]
    have ht0 : t ≠ 0 := hu.ne'
    calc
      1 + t⁻¹ ^ 2 * ∑ i : Fin m, (u : EuclideanSpace ℝ (Fin (m + 1))) i.castSucc ^ 2
        = t⁻¹ ^ 2 * (t ^ 2 + ∑ i : Fin m, (u : EuclideanSpace ℝ (Fin (m + 1))) i.castSucc ^ 2) := by
          field_simp [ht0]
      _ = t⁻¹ ^ 2 := by rw [add_comm (t ^ 2), hnorm_u, mul_one]
  have hsqrt : Real.sqrt (1 + ‖p‖ ^ 2) = t⁻¹ := by
    rw [h1p, Real.sqrt_sq (inv_nonneg.mpr hu.le)]
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [coe_gnomonicCoord_last, hsqrt, inv_inv, t]
  · rw [coe_gnomonicCoord_castSucc, hsqrt]
    simp only [p, gnomonicInv, PiLp.smul_apply, smul_eq_mul, MeasureTheory.euclideanDropLast_apply]
    dsimp only [t]
    rw [mul_div_cancel_left₀ _ (inv_ne_zero hu.ne')]

/-- Global injectivity of `gnomonicCoord m`. -/
theorem injective_gnomonicCoord (m : ℕ) : Function.Injective (gnomonicCoord m) := by
  intro p q h
  have h' := congrArg (gnomonicInv m) h
  simpa [gnomonicInv_gnomonicCoord] using h'

/-- Injectivity of `gnomonicCoord m` on `openUnitCube m`. -/
theorem injOn_gnomonicCoord (m : ℕ) : Set.InjOn (gnomonicCoord m) (openUnitCube m) :=
  (injective_gnomonicCoord m).injOn

/-- The image of `gnomonicCoord m` is the open upper hemisphere `{u | 0 < u (Fin.last m)}`. -/
theorem range_gnomonicCoord (m : ℕ) :
    Set.range (gnomonicCoord m) =
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
        0 < (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m)} := by
  ext u
  constructor
  · rintro ⟨p, rfl⟩
    exact coe_gnomonicCoord_last_pos m p
  · intro hu
    exact ⟨gnomonicInv m u, gnomonicCoord_gnomonicInv_of_pos hu⟩

/-- `gnomonicCoord m` is a measurable embedding of `EuclideanSpace ℝ (Fin m)` into
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`. -/
theorem measurableEmbedding_gnomonicCoord (m : ℕ) : MeasurableEmbedding (gnomonicCoord m) where
  injective := injective_gnomonicCoord m
  measurable := measurable_gnomonicCoord m
  measurableSet_image' s hs := by
    have himg : gnomonicCoord m '' s =
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
          0 < (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m)} ∩ gnomonicInv m ⁻¹' s := by
      ext u
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨coe_gnomonicCoord_last_pos m p, by simpa [gnomonicInv_gnomonicCoord] using hp⟩
      · rintro ⟨hu, hmem⟩
        exact ⟨gnomonicInv m u, hmem, gnomonicCoord_gnomonicInv_of_pos hu⟩
    rw [himg]
    refine IsOpen.measurableSet ?_ |>.inter (hs.preimage (measurable_gnomonicInv m))
    exact isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Fin.last m)).comp continuous_subtype_val)

end GnomonicCoord

/-! ### Section 3: Signed coordinate sectors, tie set, and signed permutations -/

section SectorsAndTieSet

/-- The open coordinate sector of `S^m ⊂ EuclideanSpace ℝ (Fin (m + 1))` on which the last
coordinate is strictly positive and strictly dominates every other coordinate in absolute value. -/
def posLastSector (m : ℕ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
  {u | ∀ i : Fin m, |(u : EuclideanSpace ℝ (Fin (m + 1))) i.castSucc| <
    (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m)}

/-- Definitional unfolding of `posLastSector`. -/
theorem posLastSector_def (m : ℕ) :
    posLastSector m =
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
        ∀ i : Fin m, |(u : EuclideanSpace ℝ (Fin (m + 1))) i.castSucc| <
          (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m)} :=
  rfl

/-- Membership in `posLastSector m`. -/
@[simp, grind =]
theorem mem_posLastSector {m : ℕ} {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1} :
    u ∈ posLastSector m ↔
      ∀ i : Fin m, |(u : EuclideanSpace ℝ (Fin (m + 1))) i.castSucc| <
        (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) :=
  Iff.rfl

/-- `posLastSector m` is open in `Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`. -/
theorem isOpen_posLastSector (m : ℕ) : IsOpen (posLastSector m) := by
  have heq : posLastSector m = ⋂ i : Fin m,
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
        |(u : EuclideanSpace ℝ (Fin (m + 1))) i.castSucc| <
          (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m)} := by
    ext u
    simp
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_lt ?_ ?_
  · exact continuous_abs.comp
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i.castSucc).comp continuous_subtype_val)
  · exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Fin.last m)).comp continuous_subtype_val

/-- `posLastSector m` is Borel measurable. -/
theorem measurableSet_posLastSector (m : ℕ) : MeasurableSet (posLastSector m) :=
  (isOpen_posLastSector m).measurableSet

/-- For `1 ≤ m`, every `u ∈ posLastSector m` has strictly positive last coordinate. -/
theorem posLastSector_last_pos {m : ℕ} (hm : 1 ≤ m)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1} (hu : u ∈ posLastSector m) :
    0 < (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) :=
  lt_of_le_of_lt (abs_nonneg _) (hu ⟨0, hm⟩)

/-- `gnomonicCoord m p` lies in `posLastSector m` iff `p` lies in `openUnitCube m`. -/
@[grind =]
theorem gnomonicCoord_mem_posLastSector_iff (m : ℕ) (p : EuclideanSpace ℝ (Fin m)) :
    gnomonicCoord m p ∈ posLastSector m ↔ p ∈ openUnitCube m := by
  simp only [mem_posLastSector, coe_gnomonicCoord_castSucc, coe_gnomonicCoord_last,
    mem_openUnitCube_iff_abs]
  have hsqrt : 0 < Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine forall_congr' fun i ↦ ?_
  rw [abs_div, abs_of_pos hsqrt, div_lt_iff₀ hsqrt, inv_mul_cancel₀ hsqrt.ne']

/-- For `1 ≤ m`, `gnomonicCoord m` maps `openUnitCube m` onto `posLastSector m`. -/
theorem image_gnomonicCoord_openUnitCube {m : ℕ} (hm : 1 ≤ m) :
    gnomonicCoord m '' openUnitCube m = posLastSector m := by
  ext u
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (gnomonicCoord_mem_posLastSector_iff m p).mpr hp
  · intro hu
    have hpos : 0 < (u : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) :=
      posLastSector_last_pos hm hu
    refine ⟨gnomonicInv m u, ?_, gnomonicCoord_gnomonicInv_of_pos hpos⟩
    rw [← gnomonicCoord_mem_posLastSector_iff, gnomonicCoord_gnomonicInv_of_pos hpos]
    exact hu

/-- The open signed coordinate sector of `S^{d-1}` on which `(if b then 1 else -1) * u k` strictly
exceeds `|u j|` for every `j ≠ k`. -/
def signedCoordSector (d : ℕ) (k : Fin d) (b : Bool) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {u | ∀ j : Fin d, j ≠ k →
    |(u : EuclideanSpace ℝ (Fin d)) j| <
      (if b then (1 : ℝ) else -1) * (u : EuclideanSpace ℝ (Fin d)) k}

/-- Definitional unfolding of `signedCoordSector`. -/
theorem signedCoordSector_def (d : ℕ) (k : Fin d) (b : Bool) :
    signedCoordSector d k b =
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ∀ j : Fin d, j ≠ k →
          |(u : EuclideanSpace ℝ (Fin d)) j| <
            (if b then (1 : ℝ) else -1) * (u : EuclideanSpace ℝ (Fin d)) k} :=
  rfl

/-- Membership in `signedCoordSector d k b`. -/
@[simp, grind =]
theorem mem_signedCoordSector {d : ℕ} {k : Fin d} {b : Bool}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    u ∈ signedCoordSector d k b ↔
      ∀ j : Fin d, j ≠ k →
        |(u : EuclideanSpace ℝ (Fin d)) j| <
          (if b then (1 : ℝ) else -1) * (u : EuclideanSpace ℝ (Fin d)) k :=
  Iff.rfl

/-- Each `signedCoordSector d k b` is open in `S^{d-1}`. -/
theorem isOpen_signedCoordSector (d : ℕ) (k : Fin d) (b : Bool) :
    IsOpen (signedCoordSector d k b) := by
  have heq : signedCoordSector d k b = ⋂ j : {j : Fin d // j ≠ k},
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        |(u : EuclideanSpace ℝ (Fin d)) j.1| <
          (if b then (1 : ℝ) else -1) * (u : EuclideanSpace ℝ (Fin d)) k} := by
    ext u
    simp
  rw [heq]
  refine isOpen_iInter_of_finite fun j ↦ isOpen_lt ?_ ?_
  · exact continuous_abs.comp
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j.1).comp continuous_subtype_val)
  · exact continuous_const.mul
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) k).comp continuous_subtype_val)

/-- Each `signedCoordSector d k b` is Borel measurable. -/
theorem measurableSet_signedCoordSector (d : ℕ) (k : Fin d) (b : Bool) :
    MeasurableSet (signedCoordSector d k b) :=
  (isOpen_signedCoordSector d k b).measurableSet

/-- For `2 ≤ d`, distinct `(k, b)` give disjoint signed coordinate sectors. -/
theorem disjoint_signedCoordSector {d : ℕ} (hd : 2 ≤ d) {p q : Fin d × Bool} (hpq : p ≠ q) :
    Disjoint (signedCoordSector d p.1 p.2) (signedCoordSector d q.1 q.2) := by
  rw [Set.disjoint_left]
  intro u hu1 hu2
  by_cases hk : p.1 = q.1
  · have hb : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext hk h)
    obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ p.1 := by
      have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      by_cases h0 : p.1 = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; exact hne.symm⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    have h1 := hu1 j hj
    have h2 := hu2 j (hk ▸ hj)
    have hnn : 0 ≤ |(u : EuclideanSpace ℝ (Fin d)) j| := abs_nonneg _
    cases hp2 : p.2 <;> cases hq2 : q.2
    · exact False.elim (hb (hp2.trans hq2.symm))
    · simp only [hp2, hq2, ↓reduceIte, Bool.false_eq_true, neg_mul, one_mul] at h1 h2
      rw [hk] at h1
      linarith
    · simp only [hp2, hq2, ↓reduceIte, Bool.false_eq_true, neg_mul, one_mul] at h1 h2
      rw [hk] at h1
      linarith
    · exact False.elim (hb (hp2.trans hq2.symm))
  · have h1 := hu1 q.1 (Ne.symm hk)
    have h2 := hu2 p.1 hk
    have ha1 : (if p.2 then (1 : ℝ) else -1) * (u : EuclideanSpace ℝ (Fin d)) p.1 ≤
        |(u : EuclideanSpace ℝ (Fin d)) p.1| := by
      cases p.2 <;> simp [le_abs_self, neg_le_abs]
    have ha2 : (if q.2 then (1 : ℝ) else -1) * (u : EuclideanSpace ℝ (Fin d)) q.1 ≤
        |(u : EuclideanSpace ℝ (Fin d)) q.1| := by
      cases q.2 <;> simp [le_abs_self, neg_le_abs]
    linarith

/-- For `2 ≤ d`, the `2d` signed coordinate sectors are pairwise disjoint. -/
theorem pairwise_disjoint_signedCoordSector {d : ℕ} (hd : 2 ≤ d) :
    Pairwise (Function.onFun Disjoint fun p : Fin d × Bool ↦ signedCoordSector d p.1 p.2) :=
  fun _ _ hpq ↦ disjoint_signedCoordSector hd hpq

/-- The tie set on `S^{d-1}` where two distinct coordinates have equal absolute value. -/
def tieSet (d : ℕ) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {u | ∃ i j : Fin d, i ≠ j ∧
    |(u : EuclideanSpace ℝ (Fin d)) i| = |(u : EuclideanSpace ℝ (Fin d)) j|}

/-- Definitional unfolding of `tieSet`. -/
theorem tieSet_def (d : ℕ) :
    tieSet d =
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ∃ i j : Fin d, i ≠ j ∧
          |(u : EuclideanSpace ℝ (Fin d)) i| = |(u : EuclideanSpace ℝ (Fin d)) j|} :=
  rfl

/-- Membership in `tieSet d`. -/
@[simp, grind =]
theorem mem_tieSet {d : ℕ} {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    u ∈ tieSet d ↔
      ∃ i j : Fin d, i ≠ j ∧
        |(u : EuclideanSpace ℝ (Fin d)) i| = |(u : EuclideanSpace ℝ (Fin d)) j| :=
  Iff.rfl

/-- `tieSet d` is closed in `S^{d-1}`. -/
theorem isClosed_tieSet (d : ℕ) : IsClosed (tieSet d) := by
  have heq : tieSet d = ⋃ p : {p : Fin d × Fin d // p.1 ≠ p.2},
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        |(u : EuclideanSpace ℝ (Fin d)) p.1.1| = |(u : EuclideanSpace ℝ (Fin d)) p.1.2|} := by
    ext u
    simp
  rw [heq]
  refine isClosed_iUnion_of_finite fun p ↦ isClosed_eq ?_ ?_
  · exact continuous_abs.comp
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) p.1.1).comp continuous_subtype_val)
  · exact continuous_abs.comp
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) p.1.2).comp continuous_subtype_val)

/-- `tieSet d` is Borel measurable. -/
theorem measurableSet_tieSet (d : ℕ) : MeasurableSet (tieSet d) :=
  (isClosed_tieSet d).measurableSet

/-- The tie set has `volume.toSphere`-measure zero on `S^{d-1}`. -/
theorem toSphere_volume_tieSet_eq_zero (d : ℕ) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere (tieSet d) = 0 := by
  have hsub : tieSet d ⊆
      ⋃ p : {p : Fin d × Fin d // p.1 ≠ p.2},
        ({u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          ⟪(u : EuclideanSpace ℝ (Fin d)),
            EuclideanSpace.single p.1.1 (1 : ℝ) - EuclideanSpace.single p.1.2 1⟫ = 0} ∪
         {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          ⟪(u : EuclideanSpace ℝ (Fin d)),
            EuclideanSpace.single p.1.1 (1 : ℝ) + EuclideanSpace.single p.1.2 1⟫ = 0}) := by
    intro u ⟨i, j, hij, heq⟩
    refine Set.mem_iUnion.mpr ⟨⟨(i, j), hij⟩, ?_⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, inner_sub_right, inner_add_right,
      EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
    rcases abs_eq_abs.mp heq with h | h
    · left; linarith
    · right; linarith
  refine measure_mono_null hsub (measure_iUnion_null fun ⟨⟨i, j⟩, hij⟩ ↦ ?_)
  refine measure_union_null ?_ ?_
  · refine InnerProductGeometry.toSphere_volume_greatCircle_eq_zero fun h0 ↦ ?_
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h0
    simp [PiLp.sub_apply, EuclideanSpace.single, hij.symm] at hval
  · refine InnerProductGeometry.toSphere_volume_greatCircle_eq_zero fun h0 ↦ ?_
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h0
    simp [PiLp.add_apply, EuclideanSpace.single, hij.symm] at hval

/-- Away from `tieSet d`, the `2d` signed coordinate sectors cover `S^{d-1}`. -/
theorem univ_subset_tieSet_union_iUnion_signedCoordSector (d : ℕ) :
    Set.univ ⊆ tieSet d ∪ ⋃ p : Fin d × Bool, signedCoordSector d p.1 p.2 := by
  intro u _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exfalso
    have h1 := mem_sphere_zero_iff_norm.mp u.2
    have h0 : (u : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
    simp [h0] at h1
  · by_cases htie : u ∈ tieSet d
    · exact Or.inl htie
    · right
      have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin d ↦ |(u : EuclideanSpace ℝ (Fin d)) i|) hne
      have hlt : ∀ j : Fin d, j ≠ k →
          |(u : EuclideanSpace ℝ (Fin d)) j| < |(u : EuclideanSpace ℝ (Fin d)) k| := by
        intro j hj
        refine lt_of_le_of_ne (hkmax j (Finset.mem_univ j)) fun heq ↦ ?_
        exact htie ⟨j, k, hj, heq⟩
      by_cases hk0 : 0 ≤ (u : EuclideanSpace ℝ (Fin d)) k
      · refine Set.mem_iUnion.mpr ⟨(k, true), fun j hj ↦ ?_⟩
        simpa [abs_of_nonneg hk0] using hlt j hj
      · refine Set.mem_iUnion.mpr ⟨(k, false), fun j hj ↦ ?_⟩
        have hlt0 : (u : EuclideanSpace ℝ (Fin d)) k < 0 := lt_of_not_ge hk0
        simpa [abs_of_neg hlt0] using hlt j hj

/-- Signed coordinate permutation on `EuclideanSpace ℝ (Fin (m + 1))`: swaps `k` with `Fin.last m`
and multiplies the resulting last coordinate by `if b then 1 else -1` (equivalently multiplies
coordinate `k` by `if b then 1 else -1` before swapping). -/
def signedCoordPermEquiv (m : ℕ) (k : Fin (m + 1)) (b : Bool) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun x := WithLp.toLp 2 fun i ↦
    (if i = Fin.last m then (if b then (1 : ℝ) else -1) else 1) *
      x (Equiv.swap k (Fin.last m) i)
  invFun y := WithLp.toLp 2 fun i ↦
    (if i = k then (if b then (1 : ℝ) else -1) else 1) *
      y (Equiv.swap k (Fin.last m) i)
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv x := by
    ext i
    have hiff : Equiv.swap k (Fin.last m) i = Fin.last m ↔ i = k := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    simp only [Equiv.swap_apply_self, hiff]
    split_ifs <;> cases b <;> ring
  right_inv y := by
    ext i
    have hiff : Equiv.swap k (Fin.last m) i = k ↔ i = Fin.last m := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    simp only [Equiv.swap_apply_self, hiff]
    split_ifs <;> cases b <;> ring
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hsq : ∀ i : Fin (m + 1),
        ((if i = Fin.last m then (if b then (1 : ℝ) else -1) else 1) *
          x (Equiv.swap k (Fin.last m) i)) ^ 2 = x (Equiv.swap k (Fin.last m) i) ^ 2 := by
      intro i
      split_ifs <;> cases b <;> ring
    change ∑ i : Fin (m + 1),
        ((if i = Fin.last m then (if b then (1 : ℝ) else -1) else 1) *
          x (Equiv.swap k (Fin.last m) i)) ^ 2 =
      ∑ j : Fin (m + 1), x j ^ 2
    simp only [hsq]
    exact Equiv.sum_comp (Equiv.swap k (Fin.last m)) (fun j ↦ x j ^ 2)

/-- Definitional unfolding of `signedCoordPermEquiv`. -/
theorem signedCoordPermEquiv_def (m : ℕ) (k : Fin (m + 1)) (b : Bool)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    signedCoordPermEquiv m k b x = WithLp.toLp 2 fun i ↦
      (if i = Fin.last m then (if b then (1 : ℝ) else -1) else 1) *
        x (Equiv.swap k (Fin.last m) i) :=
  rfl

/-- Coordinate evaluation of `signedCoordPermEquiv`. -/
@[simp, grind =]
theorem signedCoordPermEquiv_apply (m : ℕ) (k : Fin (m + 1)) (b : Bool)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    signedCoordPermEquiv m k b x i =
      (if i = Fin.last m then (if b then (1 : ℝ) else -1) else 1) *
        x (Equiv.swap k (Fin.last m) i) :=
  rfl

/-- Coordinate evaluation of `(signedCoordPermEquiv m k b).symm`. -/
@[simp, grind =]
theorem signedCoordPermEquiv_symm_apply (m : ℕ) (k : Fin (m + 1)) (b : Bool)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    (signedCoordPermEquiv m k b).symm y i =
      (if i = k then (if b then (1 : ℝ) else -1) else 1) *
        y (Equiv.swap k (Fin.last m) i) :=
  rfl

/-- Last coordinate of `signedCoordPermEquiv m k b x`. -/
theorem signedCoordPermEquiv_last (m : ℕ) (k : Fin (m + 1)) (b : Bool)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    signedCoordPermEquiv m k b x (Fin.last m) = (if b then (1 : ℝ) else -1) * x k := by
  simp

/-- Non-last coordinates of `signedCoordPermEquiv m k b x`. -/
theorem signedCoordPermEquiv_castSucc (m : ℕ) (k : Fin (m + 1)) (b : Bool)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin m) :
    signedCoordPermEquiv m k b x j.castSucc = x (Equiv.swap k (Fin.last m) j.castSucc) := by
  simp [Fin.castSucc_ne_last]

/-- `(signedCoordPermEquiv m k b).sphereEquiv 1` maps `u` into `posLastSector m` iff `u` lies in
`signedCoordSector (m + 1) k b`. -/
theorem sphereEquiv_signedCoordPermEquiv_mem_posLastSector_iff (m : ℕ) (k : Fin (m + 1))
    (b : Bool) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (signedCoordPermEquiv m k b).sphereEquiv 1 u ∈ posLastSector m ↔
      u ∈ signedCoordSector (m + 1) k b := by
  simp only [mem_posLastSector, mem_signedCoordSector, LinearIsometryEquiv.coe_sphereEquiv_apply,
    signedCoordPermEquiv_castSucc, signedCoordPermEquiv_last]
  constructor
  · intro h j hj
    have hne : Equiv.swap k (Fin.last m) j ≠ Fin.last m := by
      intro heq
      apply hj
      have h' := congrArg (Equiv.swap k (Fin.last m)) heq
      simpa using h'
    obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hne
    have hsw : Equiv.swap k (Fin.last m) i.castSucc = j := by
      rw [hi, Equiv.swap_apply_self]
    simpa [hsw] using h i
  · intro h i
    refine h (Equiv.swap k (Fin.last m) i.castSucc) ?_
    intro heq
    have h' := congrArg (Equiv.swap k (Fin.last m)) heq
    simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at h'
    exact Fin.castSucc_ne_last i h'

/-- Preimage of `posLastSector m` under `(signedCoordPermEquiv m k b).sphereEquiv 1`. -/
theorem preimage_sphereEquiv_signedCoordPermEquiv_posLastSector (m : ℕ) (k : Fin (m + 1))
    (b : Bool) :
    (signedCoordPermEquiv m k b).sphereEquiv 1 ⁻¹' posLastSector m =
      signedCoordSector (m + 1) k b := by
  ext u
  exact sphereEquiv_signedCoordPermEquiv_mem_posLastSector_iff m k b u

/-- Image of `signedCoordSector (m + 1) k b` under `(signedCoordPermEquiv m k b).sphereEquiv 1` is
`posLastSector m`. -/
theorem image_sphereEquiv_signedCoordPermEquiv_signedCoordSector (m : ℕ) (k : Fin (m + 1))
    (b : Bool) :
    (signedCoordPermEquiv m k b).sphereEquiv 1 '' signedCoordSector (m + 1) k b =
      posLastSector m := by
  rw [← preimage_sphereEquiv_signedCoordPermEquiv_posLastSector, Equiv.image_preimage]

/-- Preimage of `signedCoordSector (m + 1) k b` under the inverse sphere map. -/
theorem preimage_sphereEquiv_signedCoordPermEquiv_symm_signedCoordSector (m : ℕ) (k : Fin (m + 1))
    (b : Bool) :
    (signedCoordPermEquiv m k b).symm.sphereEquiv 1 ⁻¹' signedCoordSector (m + 1) k b =
      posLastSector m := by
  ext v
  rw [Set.mem_preimage, ← sphereEquiv_signedCoordPermEquiv_mem_posLastSector_iff,
    ← LinearIsometryEquiv.sphereEquiv_symm, Equiv.apply_symm_apply]

/-- `signedCoordPermEquiv m k b` preserves the scaled integer lattice `δℤ^{m+1}`. -/
theorem signedCoordPermEquiv_mem_lattice_iff (m : ℕ) (k : Fin (m + 1)) (b : Bool) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (∀ i : Fin (m + 1), ∃ z : ℤ, x i = (z : ℝ) * δ) ↔
      (∀ i : Fin (m + 1), ∃ z : ℤ, signedCoordPermEquiv m k b x i = (z : ℝ) * δ) := by
  constructor
  · intro hx i
    obtain ⟨z, hz⟩ := hx (Equiv.swap k (Fin.last m) i)
    rw [signedCoordPermEquiv_apply, hz]
    by_cases hi : i = Fin.last m <;> cases b
    · exact ⟨-z, by simp [hi]⟩
    · exact ⟨z, by simp [hi]⟩
    · exact ⟨z, by simp [hi]⟩
    · exact ⟨z, by simp [hi]⟩
  · intro hy i
    obtain ⟨z, hz⟩ := hy (Equiv.swap k (Fin.last m) i)
    have hiff : Equiv.swap k (Fin.last m) i = Fin.last m ↔ i = k := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    simp only [signedCoordPermEquiv_apply, Equiv.swap_apply_self, hiff] at hz
    by_cases hik : i = k <;> cases b
    · simp only [hik, ↓reduceIte, Bool.false_eq_true, neg_mul, one_mul] at hz
      exact ⟨-z, by rw [hik]; push_cast; linarith⟩
    · simp only [hik, ↓reduceIte, one_mul] at hz
      exact ⟨z, by rw [hik]; exact hz⟩
    · simp only [hik, ↓reduceIte, one_mul] at hz
      exact ⟨z, hz⟩
    · simp only [hik, ↓reduceIte, one_mul] at hz
      exact ⟨z, hz⟩

/-- `(signedCoordPermEquiv m k b).symm` preserves the scaled integer lattice `δℤ^{m+1}`. -/
theorem signedCoordPermEquiv_symm_mem_lattice_iff (m : ℕ) (k : Fin (m + 1)) (b : Bool) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    (∀ i : Fin (m + 1), ∃ z : ℤ, y i = (z : ℝ) * δ) ↔
      (∀ i : Fin (m + 1), ∃ z : ℤ, (signedCoordPermEquiv m k b).symm y i = (z : ℝ) * δ) := by
  simpa using (signedCoordPermEquiv_mem_lattice_iff m k b δ
    ((signedCoordPermEquiv m k b).symm y)).symm

/-- `(signedCoordPermEquiv m k b).sphereEquiv 1` preserves `volume.toSphere`. -/
theorem measurePreserving_sphereEquiv_signedCoordPermEquiv (m : ℕ) (k : Fin (m + 1)) (b : Bool) :
    MeasurePreserving ((signedCoordPermEquiv m k b).sphereEquiv 1)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere :=
  InnerProductGeometry.measurePreserving_sphereEquiv_toSphere_volume (signedCoordPermEquiv m k b)

/-- Every `signedCoordSector (m + 1) k b` has the same spherical measure as `posLastSector m`. -/
theorem toSphere_signedCoordSector_eq_posLastSector (m : ℕ) (k : Fin (m + 1)) (b : Bool) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
        (signedCoordSector (m + 1) k b) =
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
        (posLastSector m) := by
  rw [← image_sphereEquiv_signedCoordPermEquiv_signedCoordSector m k b,
    InnerProductGeometry.toSphere_volume_image_sphereEquiv]

end SectorsAndTieSet

/-! ### Section 4: Gnomonic Jacobian and spherical-to-cube integral bounds -/

section GnomonicJacobian

private def splitProdMeasEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ EuclideanSpace ℝ (Fin m) × ℝ :=
  (MeasureTheory.euclideanSpaceSuccEquiv m).toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).symm

private lemma measurePreserving_splitProdMeasEquiv (m : ℕ) :
    MeasurePreserving (splitProdMeasEquiv m) volume volume := by
  have h1 : MeasurePreserving (MeasureTheory.euclideanSpaceSuccEquiv m).toMeasurableEquiv
      volume volume :=
    MeasureTheory.measurePreserving_euclideanSpaceSuccEquiv m
  have h2 : MeasurePreserving
      (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).symm volume volume :=
    WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin m)) ℝ
  exact h2.comp h1

private lemma gnomonic_rpow_eq (m : ℕ) (p : EuclideanSpace ℝ (Fin m)) :
    (1 / Real.sqrt (1 + ‖p‖ ^ 2)) ^ (m + 1) =
      (1 + ‖p‖ ^ 2) ^ (-((m : ℝ) + 1) / 2) := by
  have ha : 0 < 1 + ‖p‖ ^ 2 := by positivity
  rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le, ← Real.rpow_natCast _ (m + 1),
    ← Real.rpow_mul ha.le]
  congr 1
  push_cast
  ring

private lemma continuous_gnomonicJacobian (m : ℕ) :
    Continuous fun p : EuclideanSpace ℝ (Fin m) ↦ (1 + ‖p‖ ^ 2) ^ (-((m : ℝ) + 1) / 2) := by
  have hbase : Continuous fun p : EuclideanSpace ℝ (Fin m) ↦ 1 + ‖p‖ ^ 2 :=
    continuous_const.add (continuous_norm.pow 2)
  exact hbase.rpow_const fun _ ↦ Or.inl (by positivity)

private lemma measurable_gnomonicJacobianENNReal (m : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal ((1 + ‖p‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)) :=
  (continuous_gnomonicJacobian m).measurable.ennreal_ofReal

/-- **Gnomonic Jacobian on measurable sets**: for every measurable `E ⊆ EuclideanSpace ℝ (Fin m)`,
the `volume.toSphere` measure of `gnomonicCoord m '' E` equals
`∫⁻ p in E, ENNReal.ofReal ((1 + ‖p‖^2)^(-(m + 1)/2))`. -/
theorem toSphere_gnomonicCoord_image {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hE : MeasurableSet E) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
        (gnomonicCoord m '' E) =
      ∫⁻ p in E, ENNReal.ofReal ((1 + ‖p‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)) := by
  have hA : MeasurableSet (gnomonicCoord m '' E) :=
    (measurableEmbedding_gnomonicCoord m).measurableSet_image' hE
  rw [MeasureTheory.Measure.toSphere_apply' volume hA, finrank_euclideanSpace_fin]
  let Ψ := splitProdMeasEquiv m
  let S : Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
    {z | 0 < z.2 ∧ z.2⁻¹ • z.1 ∈ E ∧ z.2 < 1 / Real.sqrt (1 + ‖z.2⁻¹ • z.1‖ ^ 2)}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {z : EuclideanSpace ℝ (Fin m) × ℝ | 0 < z.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h2 : MeasurableSet {z : EuclideanSpace ℝ (Fin m) × ℝ | z.2⁻¹ • z.1 ∈ E} :=
      hE.preimage (measurable_snd.inv.smul measurable_fst)
    have h3 : MeasurableSet
        {z : EuclideanSpace ℝ (Fin m) × ℝ | z.2 < 1 / Real.sqrt (1 + ‖z.2⁻¹ • z.1‖ ^ 2)} :=
      measurableSet_lt measurable_snd (measurable_const.div (Real.continuous_sqrt.measurable.comp
        (measurable_const.add ((measurable_snd.inv.smul measurable_fst).norm.pow_const 2))))
    exact h1.inter (h2.inter h3)
  have hpre : Ψ ⁻¹' S =
      Set.Ioo (0 : ℝ) 1 • (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
        EuclideanSpace ℝ (Fin (m + 1))) '' (gnomonicCoord m '' E)) := by
    rw [Set.image_image]
    ext x
    simp only [Set.mem_preimage, Set.mem_smul, Set.mem_image]
    constructor
    · rintro ⟨ht, hpE, hlt⟩
      let p : EuclideanSpace ℝ (Fin m) := (Ψ x).2⁻¹ • (Ψ x).1
      let r : ℝ := (Ψ x).2 * Real.sqrt (1 + ‖p‖ ^ 2)
      have hr0 : 0 < r := mul_pos ht (Real.sqrt_pos.mpr (by positivity))
      have hr1 : r < 1 := by
        dsimp only [r, p]
        rwa [lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))] at hlt
      refine ⟨r, ⟨hr0, hr1⟩, (gnomonicCoord m p : EuclideanSpace ℝ (Fin (m + 1))),
        ⟨p, hpE, rfl⟩, ?_⟩
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have hlast : (Ψ x).2 = x (Fin.last m) := rfl
        simp only [PiLp.smul_apply, smul_eq_mul, coe_gnomonicCoord_last, r]
        rw [mul_inv_cancel_right₀ (Real.sqrt_pos.mpr (by positivity)).ne', hlast]
      · have hfst : (Ψ x).1 i = x i.castSucc := rfl
        simp only [PiLp.smul_apply, smul_eq_mul, coe_gnomonicCoord_castSucc, r]
        simp only [p, PiLp.smul_apply, smul_eq_mul, hfst]
        field_simp [(Real.sqrt_pos.mpr (by positivity)).ne', ht.ne']
    · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨p, hpE, rfl⟩, rfl⟩
      have hsqrt : 0 < Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hlast : (Ψ (r • (gnomonicCoord m p : EuclideanSpace ℝ (Fin (m + 1))))).2 =
          r / Real.sqrt (1 + ‖p‖ ^ 2) := by
        change (r • (gnomonicCoord m p : EuclideanSpace ℝ (Fin (m + 1)))) (Fin.last m) = _
        simp [coe_gnomonicCoord_last, div_eq_mul_inv]
      have htpos : 0 < (Ψ (r • (gnomonicCoord m p : EuclideanSpace ℝ (Fin (m + 1))))).2 := by
        rw [hlast]; exact div_pos hr0 hsqrt
      have hsmul : (Ψ (r • (gnomonicCoord m p : EuclideanSpace ℝ (Fin (m + 1))))).2⁻¹ •
          (Ψ (r • (gnomonicCoord m p : EuclideanSpace ℝ (Fin (m + 1))))).1 = p := by
        ext i
        have hfst : (Ψ (r • (gnomonicCoord m p : EuclideanSpace ℝ (Fin (m + 1))))).1 i =
            r * (p i / Real.sqrt (1 + ‖p‖ ^ 2)) := by
          change (r • (gnomonicCoord m p : EuclideanSpace ℝ (Fin (m + 1)))) i.castSucc = _
          simp [coe_gnomonicCoord_castSucc]
        rw [PiLp.smul_apply, smul_eq_mul, hfst, hlast]
        field_simp [hr0.ne', hsqrt.ne']
      refine ⟨htpos, ?_, ?_⟩
      · rwa [hsmul]
      · rw [hsmul, hlast, div_lt_div_iff_of_pos_right hsqrt]
        exact hr1
  have hvol : volume (Set.Ioo (0 : ℝ) 1 •
      (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
        EuclideanSpace ℝ (Fin (m + 1))) '' (gnomonicCoord m '' E))) = volume S := by
    rw [← hpre]
    exact (measurePreserving_splitProdMeasEquiv m).measure_preimage hS.nullMeasurableSet
  rw [hvol, Measure.volume_eq_prod, Measure.prod_apply_symm hS]
  let U : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
    {z | z.1 < 1 / Real.sqrt (1 + ‖z.2‖ ^ 2)}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_fst (continuous_const.div
      (Real.continuous_sqrt.comp
        (continuous_const.add ((continuous_norm.comp continuous_snd).pow 2)))
      fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hslice : ∀ t : ℝ,
      volume ((fun y : EuclideanSpace ℝ (Fin m) ↦ (y, t)) ⁻¹' S) =
        (Set.Ioi (0 : ℝ)).indicator (fun t ↦ ∫⁻ p in E,
          U.indicator (fun z ↦ ENNReal.ofReal (z.1 ^ m)) (t, p)) t := by
    intro t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht]
      have hset : (fun y : EuclideanSpace ℝ (Fin m) ↦ (y, t)) ⁻¹' S =
          t • (E ∩ {p : EuclideanSpace ℝ (Fin m) | t < 1 / Real.sqrt (1 + ‖p‖ ^ 2)}) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_smul_set, S]
        constructor
        · rintro ⟨_, hpE, hlt⟩
          refine ⟨t⁻¹ • y, ⟨hpE, ?_⟩, smul_inv_smul₀ ht.ne' y⟩
          simpa [one_div] using hlt
        · rintro ⟨p, ⟨hpE, hlt⟩, rfl⟩
          simp only [ht, inv_smul_smul₀ ht.ne' p, true_and]
          exact ⟨hpE, hlt⟩
      rw [hset, Measure.addHaar_smul_of_nonneg volume ht.le, finrank_euclideanSpace_fin,
        Set.inter_comm, ← Measure.restrict_apply' hE]
      have hmeas_lt : MeasurableSet
          {p : EuclideanSpace ℝ (Fin m) | t < 1 / Real.sqrt (1 + ‖p‖ ^ 2)} :=
        (hU_open.preimage (continuous_const.prodMk continuous_id)).measurableSet
      rw [← lintegral_indicator_one hmeas_lt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun hE fun p _ ↦ ?_
      by_cases htp : t < 1 / Real.sqrt (1 + ‖p‖ ^ 2)
      · have hmem : (t, p) ∈ U := htp
        have hmem' : p ∈ {p : EuclideanSpace ℝ (Fin m) | t < 1 / Real.sqrt (1 + ‖p‖ ^ 2)} := htp
        rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      · have hnot : (t, p) ∉ U := htp
        have hnot' : p ∉ {p : EuclideanSpace ℝ (Fin m) | t < 1 / Real.sqrt (1 + ‖p‖ ^ 2)} := htp
        rw [Set.indicator_of_notMem hnot', Set.indicator_of_notMem hnot, mul_zero]
    · rw [Set.indicator_of_notMem ht]
      have hEmpty : (fun y : EuclideanSpace ℝ (Fin m) ↦ (y, t)) ⁻¹' S = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, S]
        intro h
        exact ht h.1
      rw [hEmpty, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioi]
  have hswap :
      (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ p in E, U.indicator (fun z ↦ ENNReal.ofReal (z.1 ^ m)) (t, p)) =
        ∫⁻ p in E, ∫⁻ t in Set.Ioi (0 : ℝ),
          U.indicator (fun z ↦ ENNReal.ofReal (z.1 ^ m)) (t, p) := by
    refine lintegral_lintegral_swap ?_
    exact (Measurable.indicator ((measurable_fst.pow_const m).ennreal_ofReal)
      hU_open.measurableSet).aemeasurable
  rw [hswap]
  have hinner : ∀ p : EuclideanSpace ℝ (Fin m),
      (∫⁻ t in Set.Ioi (0 : ℝ), U.indicator (fun z ↦ ENNReal.ofReal (z.1 ^ m)) (t, p)) =
        ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((1 + ‖p‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)) := by
    intro p
    set b : ℝ := 1 / Real.sqrt (1 + ‖p‖ ^ 2)
    have hb : 0 < b := div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
    have hcongr :
        (∫⁻ t in Set.Ioi (0 : ℝ), U.indicator (fun z ↦ ENNReal.ofReal (z.1 ^ m)) (t, p)) =
          ∫⁻ t in Set.Ioo (0 : ℝ) b, ENNReal.ofReal (t ^ m) := by
      have hind :
          (fun t : ℝ ↦ U.indicator (fun z ↦ ENNReal.ofReal (z.1 ^ m)) (t, p)) =
            (Set.Iio b).indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ m)) := by
        ext t
        by_cases ht : t < b
        · have h1 : (t, p) ∈ U := ht
          have h2 : t ∈ Set.Iio b := ht
          simp [h1, h2]
        · have h1 : (t, p) ∉ U := ht
          have h2 : t ∉ Set.Iio b := ht
          simp [h1, h2]
      rw [hind, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Set.Iio_inter_Ioi]
    rw [hcongr, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow m).1,
      ← intervalIntegral.integral_of_le hb.le]
    · simp only [integral_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, sub_zero]
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos (by positivity)]
      have hm1_eq : ENNReal.ofReal ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ≥0∞) := by
        rw [← Nat.cast_one, ← Nat.cast_add, ENNReal.ofReal_natCast]
      rw [hm1_eq, gnomonic_rpow_eq m p]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact pow_nonneg ht.1.le m
  simp_rw [hinner]
  rw [lintegral_const_mul _ (measurable_gnomonicJacobianENNReal m)]
  have hm1 : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [← mul_assoc, ENNReal.mul_inv_cancel hm1 (ENNReal.natCast_ne_top _), one_mul]

/-- Restriction of `volume.toSphere` to `posLastSector m` (`1 ≤ m`) is the pushforward along
`gnomonicCoord m` of Lebesgue measure on `openUnitCube m` with density `(1 + ‖p‖^2)^{-(m+1)/2}`. -/
theorem toSphere_restrict_posLastSector_eq_map {m : ℕ} (hm : 1 ≤ m) :
    (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere.restrict
        (posLastSector m) =
      Measure.map (gnomonicCoord m)
        ((MeasureTheory.volume.restrict (openUnitCube m)).withDensity
          (fun p ↦ ENNReal.ofReal ((1 + ‖p‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)))) := by
  ext S hS
  rw [Measure.restrict_apply hS, Measure.map_apply (measurable_gnomonicCoord m) hS,
    withDensity_apply _ ((measurable_gnomonicCoord m) hS),
    Measure.restrict_restrict ((measurable_gnomonicCoord m) hS)]
  have hinter : S ∩ posLastSector m =
      gnomonicCoord m '' (gnomonicCoord m ⁻¹' S ∩ openUnitCube m) := by
    rw [← image_gnomonicCoord_openUnitCube hm, Set.image_preimage_inter]
  rw [hinter, toSphere_gnomonicCoord_image
    (((measurable_gnomonicCoord m) hS).inter (measurableSet_openUnitCube m))]

/-- **Exact `ℝ≥0∞` integral formula over `posLastSector m`** (`1 ≤ m`):
`∫⁻ u in posLastSector m, g u ∂volume.toSphere =`
`∫⁻ p in openUnitCube m, g (gnomonicCoord m p) * (1 + ‖p‖^2)^{-(m+1)/2}`. -/
theorem setLIntegral_posLastSector_eq {m : ℕ} (hm : 1 ≤ m)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u in posLastSector m, g u
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere =
      ∫⁻ p in openUnitCube m,
        g (gnomonicCoord m p) * ENNReal.ofReal ((1 + ‖p‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)) := by
  have hcomp : Measurable (fun p ↦ g (gnomonicCoord m p)) := hg.comp (measurable_gnomonicCoord m)
  rw [toSphere_restrict_posLastSector_eq_map hm, lintegral_map hg (measurable_gnomonicCoord m),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gnomonicJacobianENNReal m) hcomp]
  refine setLIntegral_congr_fun (measurableSet_openUnitCube m) fun p _ ↦ ?_
  simp only [Pi.mul_apply, mul_comm]

/-- **Exact Bochner integral formula over `posLastSector m`** (`1 ≤ m`). -/
theorem setIntegral_posLastSector_eq {m : ℕ} (hm : 1 ≤ m)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere)
    (hg_int : IntegrableOn
      (fun p ↦ ((1 + ‖p‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)) * g (gnomonicCoord m p))
      (openUnitCube m)) :
    IntegrableOn g (posLastSector m)
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ∧
      ∫ u in posLastSector m, g u
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere =
        ∫ p in openUnitCube m,
          ((1 + ‖p‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)) * g (gnomonicCoord m p) := by
  let w : EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦ (1 + ‖p‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)
  have hw_meas : Measurable (fun p ↦ ENNReal.ofReal (w p)) := measurable_gnomonicJacobianENNReal m
  let ν : Measure (EuclideanSpace ℝ (Fin m)) :=
    (MeasureTheory.volume.restrict (openUnitCube m)).withDensity (fun p ↦ ENNReal.ofReal (w p))
  have hν_int : Integrable (fun p ↦ g (gnomonicCoord m p)) ν := by
    rw [integrable_withDensity_iff_integrable_smul' hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hg_int.congr_fun (fun p _ ↦ ?_) (measurableSet_openUnitCube m)
    have hw_nn : 0 ≤ w p := Real.rpow_nonneg (by positivity) _
    rw [ENNReal.toReal_ofReal hw_nn, smul_eq_mul]
  have hmeas_r : AEStronglyMeasurable g (Measure.map (gnomonicCoord m) ν) := by
    rw [← toSphere_restrict_posLastSector_eq_map hm]
    exact hg_meas.restrict
  have hint_pos : IntegrableOn g (posLastSector m)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
    change Integrable g ((MeasureTheory.volume : Measure _).toSphere.restrict (posLastSector m))
    rw [toSphere_restrict_posLastSector_eq_map hm]
    exact (integrable_map_measure hmeas_r (measurable_gnomonicCoord m).aemeasurable).mpr hν_int
  refine ⟨hint_pos, ?_⟩
  rw [toSphere_restrict_posLastSector_eq_map hm,
    integral_map (measurable_gnomonicCoord m).aemeasurable hmeas_r,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (measurableSet_openUnitCube m) fun p _ ↦ ?_
  have hw_nn : 0 ≤ w p := Real.rpow_nonneg (by positivity) _
  rw [ENNReal.toReal_ofReal hw_nn, smul_eq_mul]

/-- **Upper bound over `posLastSector m` by `closedUnitCube m`** (`1 ≤ m`): since the gnomonic
Jacobian `(1 + ‖p‖^2)^{-(m+1)/2}` lies in `(0, 1]`, any nonnegative `volume.toSphere`-measurable
function `g` satisfies
`∫ u in posLastSector m, g u ∂volume.toSphere ≤ ∫ p in closedUnitCube m, g (gnomonicCoord m p)`. -/
theorem setIntegral_posLastSector_le_closedUnitCube {m : ℕ} (hm : 1 ≤ m)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere)
    (hg_nonneg : ∀ u, 0 ≤ g u)
    (hg_int : IntegrableOn (fun p ↦ g (gnomonicCoord m p)) (closedUnitCube m)) :
    ∫ u in posLastSector m, g u
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ≤
      ∫ p in closedUnitCube m, g (gnomonicCoord m p) := by
  let w : EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦ (1 + ‖p‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)
  have hw_cont : Continuous w := continuous_gnomonicJacobian m
  have hw_nonneg : ∀ p, 0 ≤ w p := fun p ↦ Real.rpow_nonneg (by positivity) _
  have hw_le_one : ∀ p, w p ≤ 1 := fun p ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖p‖])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
  have hg_open : IntegrableOn (fun p ↦ g (gnomonicCoord m p)) (openUnitCube m) :=
    hg_int.mono_set (openUnitCube_subset_closedUnitCube m)
  have hwg_int : IntegrableOn (fun p ↦ w p * g (gnomonicCoord m p)) (openUnitCube m) :=
    hg_open.bdd_mul hw_cont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (hw_nonneg p)]; exact hw_le_one p)
  rw [(setIntegral_posLastSector_eq hm hg_meas hwg_int).2]
  have hle_open :
      ∫ p in openUnitCube m, w p * g (gnomonicCoord m p) ≤
        ∫ p in openUnitCube m, g (gnomonicCoord m p) := by
    refine integral_mono hwg_int hg_open fun p ↦ ?_
    exact mul_le_of_le_one_left (hg_nonneg _) (hw_le_one p)
  exact hle_open.trans
    (setIntegral_mono_set hg_int (ae_of_all _ fun p ↦ hg_nonneg _)
      (Filter.Eventually.of_forall fun _ hp ↦ openUnitCube_subset_closedUnitCube m hp))

private lemma sphereEquiv_measurableEmbedding {m : ℕ}
    (e : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    MeasurableEmbedding (e.sphereEquiv 1) := by
  have heq : (e.sphereEquiv 1 :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) = e.sphereHomeomorph 1 :=
    funext fun u ↦ Subtype.ext (by simp)
  exact heq ▸ (e.sphereHomeomorph 1).measurableEmbedding

/-- Integrability on `posLastSector m` (`1 ≤ m`) follows from integrability on `closedUnitCube m`
in gnomonic coordinates. -/
theorem integrableOn_posLastSector_of_closedUnitCube {m : ℕ} (hm : 1 ≤ m)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere)
    (hg_int : IntegrableOn (fun p ↦ g (gnomonicCoord m p)) (closedUnitCube m)) :
    IntegrableOn g (posLastSector m)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  let w : EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦ (1 + ‖p‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)
  have hw_nonneg : ∀ p, 0 ≤ w p := fun p ↦ Real.rpow_nonneg (by positivity) _
  have hw_le_one : ∀ p, w p ≤ 1 := fun p ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖p‖])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
  have hg_open : IntegrableOn (fun p ↦ g (gnomonicCoord m p)) (openUnitCube m) :=
    hg_int.mono_set (openUnitCube_subset_closedUnitCube m)
  have hwg_int : IntegrableOn (fun p ↦ w p * g (gnomonicCoord m p)) (openUnitCube m) :=
    hg_open.bdd_mul (continuous_gnomonicJacobian m).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (hw_nonneg p)]; exact hw_le_one p)
  exact (setIntegral_posLastSector_eq hm hg_meas hwg_int).1

/-- Integrability on `signedCoordSector (m + 1) k b` (`1 ≤ m`) follows from integrability on
`closedUnitCube m` after transferring by `(signedCoordPermEquiv m k b).symm`. -/
theorem integrableOn_signedCoordSector_of_closedUnitCube {m : ℕ} (hm : 1 ≤ m)
    (k : Fin (m + 1)) (b : Bool)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere)
    (hg_int : IntegrableOn
      (fun p ↦ g ((signedCoordPermEquiv m k b).symm.sphereEquiv 1 (gnomonicCoord m p)))
      (closedUnitCube m)) :
    IntegrableOn g (signedCoordSector (m + 1) k b)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  let eSymm := (signedCoordPermEquiv m k b).symm
  have hmp : MeasurePreserving (eSymm.sphereEquiv 1)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere :=
    InnerProductGeometry.measurePreserving_sphereEquiv_toSphere_volume eSymm
  have hemb := sphereEquiv_measurableEmbedding eSymm
  have hpre : eSymm.sphereEquiv 1 ⁻¹' signedCoordSector (m + 1) k b = posLastSector m :=
    preimage_sphereEquiv_signedCoordPermEquiv_symm_signedCoordSector m k b
  rw [← hmp.integrableOn_comp_preimage hemb, hpre]
  exact integrableOn_posLastSector_of_closedUnitCube hm
    (hg_meas.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving) hg_int

/-- **Sector-wise integral bound** (`1 ≤ m`): transfers any signed coordinate sector
`signedCoordSector (m + 1) k b` to `closedUnitCube m` via `signedCoordPermEquiv m k b`. -/
theorem signedCoordSector_integral_le {m : ℕ} (hm : 1 ≤ m) (k : Fin (m + 1)) (b : Bool)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere)
    (hg_nonneg : ∀ u, 0 ≤ g u)
    (hg_int : IntegrableOn
      (fun p ↦ g ((signedCoordPermEquiv m k b).symm.sphereEquiv 1 (gnomonicCoord m p)))
      (closedUnitCube m)) :
    ∫ u in signedCoordSector (m + 1) k b, g u
        ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ≤
      ∫ p in closedUnitCube m,
        g ((signedCoordPermEquiv m k b).symm.sphereEquiv 1 (gnomonicCoord m p)) := by
  let eSymm := (signedCoordPermEquiv m k b).symm
  have hmp : MeasurePreserving (eSymm.sphereEquiv 1)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere :=
    InnerProductGeometry.measurePreserving_sphereEquiv_toSphere_volume eSymm
  have hemb := sphereEquiv_measurableEmbedding eSymm
  have hpre : eSymm.sphereEquiv 1 ⁻¹' signedCoordSector (m + 1) k b = posLastSector m :=
    preimage_sphereEquiv_signedCoordPermEquiv_symm_signedCoordSector m k b
  have hch :
      ∫ u in signedCoordSector (m + 1) k b, g u
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere =
        ∫ v in posLastSector m, g (eSymm.sphereEquiv 1 v)
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
    rw [← hpre]
    exact (hmp.setIntegral_preimage_emb hemb g (signedCoordSector (m + 1) k b)).symm
  rw [hch]
  exact setIntegral_posLastSector_le_closedUnitCube hm
    (hg_meas.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
    (fun v ↦ hg_nonneg (eSymm.sphereEquiv 1 v))
    hg_int

/-- **Sector decomposition of spherical integrals** (`1 ≤ m`): any `volume.toSphere`-integrable
function `g` on `S^m` decomposes as the sum of its integrals over the `2(m+1)` disjoint open
signed coordinate sectors. -/
theorem integral_toSphere_eq_sum_signedCoordSector {m : ℕ} (hm : 1 ≤ m)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg : Integrable g
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) :
    ∫ u, g u ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere =
      ∑ p : Fin (m + 1) × Bool,
        ∫ u in signedCoordSector (m + 1) p.1 p.2, g u
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  let μ := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  let U := ⋃ p : Fin (m + 1) × Bool, signedCoordSector (m + 1) p.1 p.2
  have hU_ae : ∀ᵐ u ∂μ, u ∈ U := by
    rw [ae_iff]
    refine measure_mono_null (fun u hu ↦ ?_) (toSphere_volume_tieSet_eq_zero (m + 1))
    exact (univ_subset_tieSet_union_iUnion_signedCoordSector (m + 1) (Set.mem_univ u)).resolve_right
      hu
  rw [integral_eq_setIntegral hU_ae g]
  refine integral_iUnion_fintype
    (fun p ↦ measurableSet_signedCoordSector (m + 1) p.1 p.2)
    (pairwise_disjoint_signedCoordSector (by omega : 2 ≤ m + 1))
    (fun p ↦ hg.integrableOn)

/-- **Global spherical-to-cube integral bound** (`1 ≤ m`): if `g ≥ 0` on `S^m` is
`volume.toSphere`-measurable and integrable on `closedUnitCube m` in each of the `2(m+1)` signed
gnomonic charts, then `g` is `volume.toSphere`-integrable and its spherical integral is bounded
by the sum of the `2(m+1)` cube integrals. -/
theorem integral_toSphere_le_sum_closedUnitCube {m : ℕ} (hm : 1 ≤ m)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere)
    (hg_nonneg : ∀ u, 0 ≤ g u)
    (hg_int : ∀ k : Fin (m + 1), ∀ b : Bool, IntegrableOn
      (fun p ↦ g ((signedCoordPermEquiv m k b).symm.sphereEquiv 1 (gnomonicCoord m p)))
      (closedUnitCube m)) :
    Integrable g (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ∧
      ∫ u, g u ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ≤
        ∑ k : Fin (m + 1), ∑ b : Bool,
          ∫ p in closedUnitCube m,
            g ((signedCoordPermEquiv m k b).symm.sphereEquiv 1 (gnomonicCoord m p)) := by
  let μ := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  have htie : IntegrableOn g (tieSet (m + 1)) μ := by
    change Integrable g (μ.restrict (tieSet (m + 1)))
    rw [Measure.restrict_eq_zero.mpr (toSphere_volume_tieSet_eq_zero (m + 1))]
    exact integrable_zero_measure
  have hsectors : IntegrableOn g
      (⋃ p : Fin (m + 1) × Bool, signedCoordSector (m + 1) p.1 p.2) μ := by
    rw [integrableOn_finite_iUnion]
    intro ⟨k, b⟩
    exact integrableOn_signedCoordSector_of_closedUnitCube hm k b hg_meas (hg_int k b)
  have hg_full : Integrable g μ := by
    rw [← integrableOn_univ]
    exact (htie.union hsectors).mono_set
      (univ_subset_tieSet_union_iUnion_signedCoordSector (m + 1))
  refine ⟨hg_full, ?_⟩
  rw [integral_toSphere_eq_sum_signedCoordSector hm hg_full, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  exact signedCoordSector_integral_le hm k b hg_meas hg_nonneg (hg_int k b)

end GnomonicJacobian

end Papers.arxiv_2610_14037

end
