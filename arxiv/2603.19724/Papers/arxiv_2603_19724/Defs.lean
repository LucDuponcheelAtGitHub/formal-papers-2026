module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyuan Deng, Jie Gao, Kevin Lu, Feng
   Luo, Cheng Xin, "Locality Sensitive Hashing in Hyperbolic Space", arXiv:2603.19724v1,
   https://arxiv.org/abs/2603.19724v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.NearNeighbor.MeasureLSH
public import CslibFrontier.Probability.LocalitySensitiveHash.Measure
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Core Definitions for Locality Sensitive Hashing in Hyperbolic Space

Core hyperbolic geometric models, metric space structures, model isometries, and LSH/ANNS
framework definitions for `arXiv:2603.19724` ("Locality Sensitive Hashing in Hyperbolic Space" by
Chengyuan Deng, Jie Gao, Kevin Lu, Feng Luo, and Cheng Xin).

## Main definitions

* `Papers.«arxiv-2603.19724».PoincareDisk2`: the Poincaré disk model of the hyperbolic plane `ℍ²`
  with curvature `-1` distance `arcosh (1 + 2 ‖u - v‖² / ((1 - ‖u‖²)(1 - ‖v‖²)))` (Section 2).
* `Papers.«arxiv-2603.19724».Hyperboloid2` and `Papers.«arxiv-2603.19724».poincareToHyperboloid`:
  the Minkowski hyperboloid model of `ℍ²` and its stereographic bijection with `PoincareDisk2`
  (Section 2).
* `Papers.«arxiv-2603.19724».HyperbolicHalfSpace`: the Poincaré upper half-space model `ℍ^{m+1}`
  with explicit `MetricSpace` structure and `arcosh` distance formula (Section 3).
* `Papers.«arxiv-2603.19724».halfSpaceDistF`: the distance profile function `F_{z₁, z₂}(r)`
  (Eq. `eq:F`).
* `Papers.«arxiv-2603.19724».halfSpaceOneIsoPoincareDisk2`: exact `IsometryEquiv` between
  `HyperbolicHalfSpace 1` and `PoincareDisk2` via `UpperHalfPlane` and the Cayley transform.
* `Papers.«arxiv-2603.19724».IsMetricLSH`, `Papers.«arxiv-2603.19724».lshRho`,
  `Papers.«arxiv-2603.19724».IsApproxNearestNeighbor`, `Papers.«arxiv-2603.19724».HasStretchBounds`:
  LSH, `(c, r)`-ANNS, and metric stretch/distortion definitions (Section 1.1 & Section 3).

## Main results

* `Papers.«arxiv-2603.19724».anns_of_lsh`: Proposition 1.1 (Indyk–Motwani `(c, r)`-ANNS
  correctness, failure probability `≤ e⁻¹ + 1/3`, and `O(n^{1+ρ})` space / `O(n^ρ log n)` hash
  work parameters via `Cslib.DataStructure.NearNeighbor`).
-/

public section

namespace Papers.arxiv_2603_19724

open MeasureTheory Real Metric
open scoped ComplexConjugate

/-! ### Section 2: Poincaré Disk Model and Hyperboloid Model of `ℍ²` -/

/-- The Poincaré disk model of the hyperbolic plane `ℍ²` with the curvature `-1` hyperbolic
metric `ds = 2 |dz| / (1 - |z|²)`. -/
@[ext]
structure PoincareDisk2 where
  /-- The underlying point in the open complex unit disk `𝔻 = {z ∈ ℂ : |z| < 1}`. -/
  toUnitDisc : Complex.UnitDisc

namespace PoincareDisk2

/-- The origin `0` of the Poincaré disk. -/
noncomputable def origin : PoincareDisk2 := ⟨0⟩

/-- Underlying complex coordinate of a point in `PoincareDisk2`. -/
def toComplex (u : PoincareDisk2) : ℂ := (u.toUnitDisc : ℂ)

@[simp]
lemma toComplex_mk (z : Complex.UnitDisc) : (PoincareDisk2.mk z).toComplex = (z : ℂ) := by
  rw [toComplex]

lemma norm_toComplex_lt_one (u : PoincareDisk2) : ‖u.toComplex‖ < 1 :=
  u.toUnitDisc.norm_lt_one

lemma toComplex_injective : Function.Injective toComplex := fun _ _ h =>
  PoincareDisk2.ext (Complex.UnitDisc.coe_injective h)

@[simp]
lemma toComplex_origin : origin.toComplex = 0 := by
  rw [origin, toComplex]; rfl

/-- The curvature `-1` hyperbolic `MetricSpace` on `PoincareDisk2`, twice `TauCeti.hyperbolicDist`.
-/
noncomputable instance instMetricSpace : MetricSpace PoincareDisk2 where
  dist u v := 2 * TauCeti.hyperbolicDist u.toComplex v.toComplex
  dist_self u := by simp [TauCeti.hyperbolicDist_self]
  dist_comm u v := by rw [TauCeti.hyperbolicDist_comm]
  dist_triangle u v w := by
    have h := TauCeti.hyperbolicDist_triangle
      (mem_ball_zero_iff.mpr u.norm_toComplex_lt_one)
      (mem_ball_zero_iff.mpr w.norm_toComplex_lt_one)
      (mem_ball_zero_iff.mpr v.norm_toComplex_lt_one)
    linarith
  eq_of_dist_eq_zero {u v} h := by
    have h0 : TauCeti.hyperbolicDist u.toComplex v.toComplex = 0 := by linarith
    exact toComplex_injective <| (TauCeti.hyperbolicDist_eq_zero_iff_of_mem_ball
      (mem_ball_zero_iff.mpr u.norm_toComplex_lt_one)
      (mem_ball_zero_iff.mpr v.norm_toComplex_lt_one)).mp h0

lemma dist_eq_two_mul_hyperbolicDist (u v : PoincareDisk2) :
    dist u v = 2 * TauCeti.hyperbolicDist u.toComplex v.toComplex := rfl

/-- Hyperbolic cosine of the Poincaré disk distance (curvature `-1`). -/
theorem cosh_dist (u v : PoincareDisk2) :
    Real.cosh (dist u v) =
      1 + 2 * ‖u.toComplex - v.toComplex‖ ^ 2 /
        ((1 - ‖u.toComplex‖ ^ 2) * (1 - ‖v.toComplex‖ ^ 2)) :=
  TauCeti.cosh_two_mul_hyperbolicDist u.norm_toComplex_lt_one v.norm_toComplex_lt_one

/-- Closed-form `arcosh` distance formula in the Poincaré disk model (`main.tex:436`). -/
theorem dist_eq_arcosh (u v : PoincareDisk2) :
    dist u v =
      Real.arcosh (1 + 2 * ‖u.toComplex - v.toComplex‖ ^ 2 /
        ((1 - ‖u.toComplex‖ ^ 2) * (1 - ‖v.toComplex‖ ^ 2))) := by
  rw [← cosh_dist, Real.arcosh_cosh dist_nonneg]

/-- Hyperbolic distance from the origin in the Poincaré disk is `2 * artanh ‖u‖`. -/
theorem dist_origin (u : PoincareDisk2) :
    dist u origin = 2 * Real.artanh ‖u.toComplex‖ := by
  rw [dist_eq_two_mul_hyperbolicDist, toComplex_origin, TauCeti.hyperbolicDist_zero_right]

end PoincareDisk2

/-- The Minkowski bilinear form `⟨u, v⟩ = -u₁ v₁ + u₂ v₂ + u₃ v₃` on `ℝ^{1,2}` (`main.tex:472`). -/
def minkowskiInner (u v : ℝ × ℝ × ℝ) : ℝ :=
  -u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

theorem minkowskiInner_eq (u v : ℝ × ℝ × ℝ) :
    minkowskiInner u v = -u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2 := by
  rw [minkowskiInner]

@[fun_prop]
theorem continuous_minkowskiInner :
    Continuous (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => minkowskiInner p.1 p.2) := by
  unfold minkowskiInner
  fun_prop

theorem minkowskiInner_comm (u v : ℝ × ℝ × ℝ) :
    minkowskiInner u v = minkowskiInner v u := by
  simp only [minkowskiInner]; ring

/-- The upper sheet of the two-sheeted hyperboloid model of `ℍ²` inside `ℝ^{1,2}`:
`{z ∈ ℝ³ | -z₁² + z₂² + z₃² = -1, z₁ > 0}`. -/
@[ext]
structure Hyperboloid2 where
  /-- Time-like coordinate `z₁ > 0`. -/
  x₀ : ℝ
  /-- First space-like coordinate `z₂`. -/
  x₁ : ℝ
  /-- Second space-like coordinate `z₃`. -/
  x₂ : ℝ
  /-- Future-sheet positivity condition `z₁ > 0`. -/
  x₀_pos : 0 < x₀
  /-- Hyperboloid equation `-z₁² + z₂² + z₃² = -1`. -/
  on_sheet : -x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 = -1

namespace Hyperboloid2

/-- Ambient `ℝ³` coordinates of a point on `Hyperboloid2`. -/
def toVec (p : Hyperboloid2) : ℝ × ℝ × ℝ := (p.x₀, p.x₁, p.x₂)

theorem toVec_eq (p : Hyperboloid2) : p.toVec = (p.x₀, p.x₁, p.x₂) := by
  rw [toVec]

@[simp]
lemma toVec_fst (p : Hyperboloid2) : p.toVec.1 = p.x₀ := by rw [toVec]

@[simp]
lemma toVec_snd_fst (p : Hyperboloid2) : p.toVec.2.1 = p.x₁ := by rw [toVec]

@[simp]
lemma toVec_snd_snd (p : Hyperboloid2) : p.toVec.2.2 = p.x₂ := by rw [toVec]

theorem minkowskiInner_toVec_self (p : Hyperboloid2) :
    minkowskiInner p.toVec p.toVec = -1 := by
  rw [minkowskiInner, toVec]
  linarith [p.on_sheet]

/-- Every point of `Hyperboloid2` has `x₀ ≥ 1`. -/
theorem one_le_x₀ (p : Hyperboloid2) : 1 ≤ p.x₀ := by
  nlinarith [p.x₀_pos, p.on_sheet, sq_nonneg p.x₁, sq_nonneg p.x₂]

/-- The basepoint `(1, 0, 0)` of the hyperboloid model. -/
def origin : Hyperboloid2 where
  x₀ := 1
  x₁ := 0
  x₂ := 0
  x₀_pos := one_pos
  on_sheet := by norm_num

@[simp]
lemma toVec_origin : origin.toVec = (1, 0, 0) := by
  rw [origin, toVec]

end Hyperboloid2

/-- Stereographic projection map from the Poincaré disk `PoincareDisk2` to the hyperboloid
`Hyperboloid2`: `x ↦ ((1 + |x|²) / (1 - |x|²), 2 Re(x) / (1 - |x|²), 2 Im(x) / (1 - |x|²))`. -/
noncomputable def poincareToHyperboloidFun (u : PoincareDisk2) : Hyperboloid2 :=
  let z : ℂ := u.toComplex
  let d : ℝ := 1 - ‖z‖ ^ 2
  have hd : 0 < d := by
    have hlt := u.norm_toComplex_lt_one
    have hnn := norm_nonneg z
    dsimp only [d]
    nlinarith
  { x₀ := (1 + ‖z‖ ^ 2) / d
    x₁ := 2 * z.re / d
    x₂ := 2 * z.im / d
    x₀_pos := div_pos (by positivity) hd
    on_sheet := by
      have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hdne : d ≠ 0 := hd.ne'
      dsimp only [d] at hdne ⊢
      field_simp
      nlinarith [hsq] }

/-- Inverse stereographic projection from `Hyperboloid2` to `PoincareDisk2`:
`(x₀, x₁, x₂) ↦ (x₁ + i x₂) / (1 + x₀)`. -/
noncomputable def hyperboloidToPoincareFun (p : Hyperboloid2) : PoincareDisk2 :=
  ⟨Complex.UnitDisc.mk (⟨p.x₁ / (1 + p.x₀), p.x₂ / (1 + p.x₀)⟩ : ℂ) (by
    have h1 : 0 < 1 + p.x₀ := by linarith [p.x₀_pos]
    have hsq : ‖(⟨p.x₁ / (1 + p.x₀), p.x₂ / (1 + p.x₀)⟩ : ℂ)‖ ^ 2 < 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hne : 1 + p.x₀ ≠ 0 := h1.ne'
      have hcalc : (p.x₁ / (1 + p.x₀)) * (p.x₁ / (1 + p.x₀)) +
          (p.x₂ / (1 + p.x₀)) * (p.x₂ / (1 + p.x₀)) = (p.x₀ - 1) / (1 + p.x₀) := by
        field_simp
        linarith [p.on_sheet]
      rw [hcalc, div_lt_one h1]
      linarith
    nlinarith [norm_nonneg (⟨p.x₁ / (1 + p.x₀), p.x₂ / (1 + p.x₀)⟩ : ℂ)])⟩

/-- Stereographic bijection between the Poincaré disk and the hyperboloid model of `ℍ²`. -/
noncomputable def poincareToHyperboloid : PoincareDisk2 ≃ Hyperboloid2 where
  toFun := poincareToHyperboloidFun
  invFun := hyperboloidToPoincareFun
  left_inv u := by
    apply PoincareDisk2.toComplex_injective
    have hd : 0 < 1 - ‖u.toComplex‖ ^ 2 := by
      nlinarith [u.norm_toComplex_lt_one, norm_nonneg u.toComplex]
    have hdne : 1 - ‖u.toComplex‖ ^ 2 ≠ 0 := hd.ne'
    have hsum : 1 + (1 + ‖u.toComplex‖ ^ 2) / (1 - ‖u.toComplex‖ ^ 2) =
        2 / (1 - ‖u.toComplex‖ ^ 2) := by
      field_simp; ring
    apply Complex.ext
    · change 2 * u.toComplex.re / (1 - ‖u.toComplex‖ ^ 2) /
          (1 + (1 + ‖u.toComplex‖ ^ 2) / (1 - ‖u.toComplex‖ ^ 2)) = u.toComplex.re
      rw [hsum]; field_simp
    · change 2 * u.toComplex.im / (1 - ‖u.toComplex‖ ^ 2) /
          (1 + (1 + ‖u.toComplex‖ ^ 2) / (1 - ‖u.toComplex‖ ^ 2)) = u.toComplex.im
      rw [hsum]; field_simp
  right_inv p := by
    have h1 : 0 < 1 + p.x₀ := by linarith [p.x₀_pos]
    have h1ne : 1 + p.x₀ ≠ 0 := h1.ne'
    have hnormsq : ‖(hyperboloidToPoincareFun p).toComplex‖ ^ 2 = (p.x₀ - 1) / (1 + p.x₀) := by
      change ‖(⟨p.x₁ / (1 + p.x₀), p.x₂ / (1 + p.x₀)⟩ : ℂ)‖ ^ 2 = (p.x₀ - 1) / (1 + p.x₀)
      rw [Complex.sq_norm, Complex.normSq_apply]
      field_simp
      linarith [p.on_sheet]
    have hd : 1 - ‖(hyperboloidToPoincareFun p).toComplex‖ ^ 2 = 2 / (1 + p.x₀) := by
      rw [hnormsq]; field_simp; ring
    ext
    · change (1 + ‖(hyperboloidToPoincareFun p).toComplex‖ ^ 2) /
          (1 - ‖(hyperboloidToPoincareFun p).toComplex‖ ^ 2) = p.x₀
      rw [hd, hnormsq]; field_simp; ring
    · change 2 * (p.x₁ / (1 + p.x₀)) /
          (1 - ‖(hyperboloidToPoincareFun p).toComplex‖ ^ 2) = p.x₁
      rw [hd]; field_simp
    · change 2 * (p.x₂ / (1 + p.x₀)) /
          (1 - ‖(hyperboloidToPoincareFun p).toComplex‖ ^ 2) = p.x₂
      rw [hd]; field_simp

@[simp]
theorem poincareToHyperboloid_origin :
    poincareToHyperboloid PoincareDisk2.origin = Hyperboloid2.origin := by
  ext <;> simp [poincareToHyperboloid, poincareToHyperboloidFun, Hyperboloid2.origin]

theorem poincareToHyperboloid_x₀ (u : PoincareDisk2) :
    (poincareToHyperboloid u).x₀ = (1 + ‖u.toComplex‖ ^ 2) / (1 - ‖u.toComplex‖ ^ 2) := by
  rfl

theorem poincareToHyperboloid_x₁ (u : PoincareDisk2) :
    (poincareToHyperboloid u).x₁ = 2 * u.toComplex.re / (1 - ‖u.toComplex‖ ^ 2) := by
  rfl

theorem poincareToHyperboloid_x₂ (u : PoincareDisk2) :
    (poincareToHyperboloid u).x₂ = 2 * u.toComplex.im / (1 - ‖u.toComplex‖ ^ 2) := by
  rfl

/-- The negated Minkowski inner product of two hyperboloid points equals `cosh (dist u v)`. -/
theorem neg_minkowskiInner_poincareToHyperboloid (u v : PoincareDisk2) :
    -minkowskiInner (poincareToHyperboloid u).toVec (poincareToHyperboloid v).toVec =
      Real.cosh (dist u v) := by
  rw [PoincareDisk2.cosh_dist]
  set z := u.toComplex
  set w := v.toComplex
  have hdu : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [u.norm_toComplex_lt_one, norm_nonneg z]
  have hdv : 1 - ‖w‖ ^ 2 ≠ 0 := by nlinarith [v.norm_toComplex_lt_one, norm_nonneg w]
  have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hw : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hzw : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  change -(-( (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2)) * ((1 + ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2)) +
      (2 * z.re / (1 - ‖z‖ ^ 2)) * (2 * w.re / (1 - ‖w‖ ^ 2)) +
      (2 * z.im / (1 - ‖z‖ ^ 2)) * (2 * w.im / (1 - ‖w‖ ^ 2))) =
    1 + 2 * ‖z - w‖ ^ 2 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2))
  field_simp
  nlinarith [hz, hw, hzw]

/-- The time-like coordinate of `poincareToHyperboloid u` is `cosh (dist u origin)`. -/
theorem poincareToHyperboloid_x₀_eq_cosh_dist (u : PoincareDisk2) :
    (poincareToHyperboloid u).x₀ = Real.cosh (dist u PoincareDisk2.origin) := by
  have h := neg_minkowskiInner_poincareToHyperboloid u PoincareDisk2.origin
  rw [poincareToHyperboloid_origin] at h
  simpa [minkowskiInner, Hyperboloid2.toVec, Hyperboloid2.origin] using h

/-! ### Section 3: Poincaré Upper Half-Space Model `ℍ^{m+1}` -/

/-- The distance profile function `F_{z₁, z₂}(r) = arcosh(1 + (r² + (z₁ - z₂)²) / (2 z₁ z₂))`
from Section 3 (`main.tex:594`, Eq. `eq:F`). -/
noncomputable def halfSpaceDistF (z₁ z₂ r : ℝ) : ℝ :=
  Real.arcosh (1 + (r ^ 2 + (z₁ - z₂) ^ 2) / (2 * z₁ * z₂))

theorem halfSpaceDistF_eq_arcosh (z₁ z₂ r : ℝ) :
    halfSpaceDistF z₁ z₂ r = Real.arcosh (1 + (r ^ 2 + (z₁ - z₂) ^ 2) / (2 * z₁ * z₂)) := by
  rw [halfSpaceDistF]

@[fun_prop]
theorem continuous_halfSpaceDistF_right {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    Continuous (halfSpaceDistF z₁ z₂) := by
  unfold halfSpaceDistF
  refine Real.continuousOn_arcosh.comp_continuous (by fun_prop) fun r => ?_
  have : 0 ≤ (r ^ 2 + (z₁ - z₂) ^ 2) / (2 * z₁ * z₂) := by positivity
  exact Set.mem_Ici.mpr (by linarith)

theorem halfSpaceDistF_neg (z₁ z₂ r : ℝ) :
    halfSpaceDistF z₁ z₂ (-r) = halfSpaceDistF z₁ z₂ r := by
  simp only [halfSpaceDistF, neg_sq]

theorem halfSpaceDistF_abs (z₁ z₂ r : ℝ) :
    halfSpaceDistF z₁ z₂ |r| = halfSpaceDistF z₁ z₂ r := by
  simp only [halfSpaceDistF, sq_abs]

theorem halfSpaceDistF_comm (z₁ z₂ r : ℝ) :
    halfSpaceDistF z₁ z₂ r = halfSpaceDistF z₂ z₁ r := by
  simp only [halfSpaceDistF]
  congr 2
  rw [sub_sq_comm, mul_right_comm]

theorem halfSpaceDistF_nonneg {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (r : ℝ) :
    0 ≤ halfSpaceDistF z₁ z₂ r := by
  apply Real.arcosh_nonneg
  have hnum : 0 ≤ (r ^ 2 + (z₁ - z₂) ^ 2) / (2 * z₁ * z₂) := by positivity
  linarith

theorem cosh_halfSpaceDistF {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (r : ℝ) :
    Real.cosh (halfSpaceDistF z₁ z₂ r) = 1 + (r ^ 2 + (z₁ - z₂) ^ 2) / (2 * z₁ * z₂) := by
  apply Real.cosh_arcosh
  have hnum : 0 ≤ (r ^ 2 + (z₁ - z₂) ^ 2) / (2 * z₁ * z₂) := by positivity
  linarith

/-- The Poincaré upper half-space model `ℍ^{m+1} = {(z, x) ∈ ℝ_{>0} × ℝ^m}` (`main.tex:575`).
Taking `m = d - 1` (for `d ≥ 1`) represents `d`-dimensional hyperbolic space `ℍ^d`. -/
@[ext]
structure HyperbolicHalfSpace (m : ℕ) where
  /-- Positive height coordinate `z ∈ ℝ_{>0}`. -/
  height : ℝ
  /-- Horizontal Euclidean coordinate `x ∈ ℝ^m`. -/
  horiz : EuclideanSpace ℝ (Fin m)
  /-- Positivity of the height coordinate `z > 0`. -/
  height_pos : 0 < height

namespace HyperbolicHalfSpace

/-- Canonical basepoint `(1, 0)` of `HyperbolicHalfSpace m`. -/
def basepoint (m : ℕ) : HyperbolicHalfSpace m := ⟨1, 0, one_pos⟩

@[simp]
lemma height_basepoint (m : ℕ) : (basepoint m).height = 1 := by rw [basepoint]

@[simp]
lemma horiz_basepoint (m : ℕ) : (basepoint m).horiz = 0 := by rw [basepoint]

/-- Ambient Euclidean point `(x, z) ∈ WithLp 2 (ℝ^m × ℝ)` used to derive the triangle inequality
via Ptolemy's inequality. -/
private def toAmbient {m : ℕ} (p : HyperbolicHalfSpace m) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) :=
  WithLp.toLp 2 (p.horiz, p.height)

/-- Reflected ambient point `(x, -z)` across the boundary hyperplane `z = 0`. -/
private def toAmbientConj {m : ℕ} (p : HyperbolicHalfSpace m) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) :=
  WithLp.toLp 2 (p.horiz, -p.height)

private lemma dist_toAmbient_sq {m : ℕ} (p q : HyperbolicHalfSpace m) :
    dist p.toAmbient q.toAmbient ^ 2 =
      ‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2 := by
  rw [dist_eq_norm]
  change ‖WithLp.toLp 2 (p.horiz - q.horiz, p.height - q.height)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rfl

private lemma dist_toAmbient_conj_sq {m : ℕ} (p q : HyperbolicHalfSpace m) :
    dist p.toAmbient q.toAmbientConj ^ 2 =
      ‖p.horiz - q.horiz‖ ^ 2 + (p.height + q.height) ^ 2 := by
  rw [dist_eq_norm]
  change ‖WithLp.toLp 2 (p.horiz - q.horiz, p.height - (-q.height))‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, sub_neg_eq_add]
  rfl

private lemma dist_toAmbient_conj_eq {m : ℕ} (p q : HyperbolicHalfSpace m) :
    dist p.toAmbient q.toAmbientConj = dist q.toAmbient p.toAmbientConj := by
  have h1 : 0 ≤ dist p.toAmbient q.toAmbientConj := dist_nonneg
  have h2 : 0 ≤ dist q.toAmbient p.toAmbientConj := dist_nonneg
  rw [← sq_eq_sq₀ h1 h2, dist_toAmbient_conj_sq, dist_toAmbient_conj_sq, norm_sub_rev]
  ring

private lemma dist_self_toAmbientConj {m : ℕ} (p : HyperbolicHalfSpace m) :
    dist p.toAmbient p.toAmbientConj = 2 * p.height := by
  have h1 : 0 ≤ dist p.toAmbient p.toAmbientConj := dist_nonneg
  have h2 : 0 ≤ 2 * p.height := by linarith [p.height_pos]
  rw [← sq_eq_sq₀ h1 h2, dist_toAmbient_conj_sq, sub_self, norm_zero]
  ring

private lemma dist_toAmbient_conj_pos {m : ℕ} (p q : HyperbolicHalfSpace m) :
    0 < dist p.toAmbient q.toAmbientConj := by
  have hsq : 0 < dist p.toAmbient q.toAmbientConj ^ 2 := by
    rw [dist_toAmbient_conj_sq]
    have hp := p.height_pos
    have hq := q.height_pos
    positivity
  nlinarith [dist_nonneg (x := p.toAmbient) (y := q.toAmbientConj)]

/-- Explicit `2 * arsinh` hyperbolic distance expression on `HyperbolicHalfSpace m`. -/
noncomputable def halfSpaceRawDist {m : ℕ} (p q : HyperbolicHalfSpace m) : ℝ :=
  2 * Real.arsinh (√(‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) /
    (2 * √(p.height * q.height)))

private lemma halfSpaceRawDist_eq_ambient {m : ℕ} (p q : HyperbolicHalfSpace m) :
    halfSpaceRawDist p q =
      2 * Real.arsinh (dist p.toAmbient q.toAmbient / (2 * √(p.height * q.height))) := by
  rw [halfSpaceRawDist, ← dist_toAmbient_sq, Real.sqrt_sq dist_nonneg]

private lemma sinh_half_rawDist {m : ℕ} (p q : HyperbolicHalfSpace m) :
    Real.sinh (halfSpaceRawDist p q / 2) =
      dist p.toAmbient q.toAmbient / (2 * √(p.height * q.height)) := by
  rw [halfSpaceRawDist_eq_ambient, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]

private lemma cosh_half_rawDist {m : ℕ} (p q : HyperbolicHalfSpace m) :
    Real.cosh (halfSpaceRawDist p q / 2) =
      dist p.toAmbient q.toAmbientConj / (2 * √(p.height * q.height)) := by
  have hp := p.height_pos
  have hq := q.height_pos
  rw [← sq_eq_sq₀ (Real.cosh_pos _).le (by positivity), Real.cosh_sq', sinh_half_rawDist,
    div_pow, div_pow, one_add_div (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    dist_toAmbient_sq, dist_toAmbient_conj_sq]
  congr 1
  ring

private lemma rawDist_triangle {m : ℕ} (a b c : HyperbolicHalfSpace m) :
    halfSpaceRawDist a c ≤ halfSpaceRawDist a b + halfSpaceRawDist b c := by
  have ha := a.height_pos
  have hb := b.height_pos
  have hc := c.height_pos
  have hbc_pos : 0 < dist b.toAmbient b.toAmbientConj := dist_toAmbient_conj_pos b b
  rw [← div_le_div_iff_of_pos_right (zero_lt_two' ℝ), ← Real.sinh_le_sinh, sinh_half_rawDist,
    add_div, Real.sinh_add, sinh_half_rawDist, cosh_half_rawDist, sinh_half_rawDist,
    cosh_half_rawDist]
  have hptol := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist
    a.toAmbient b.toAmbient c.toAmbient b.toAmbientConj
  rw [dist_comm c.toAmbient b.toAmbientConj, dist_comm a.toAmbient b.toAmbientConj] at hptol
  have hcomb :
      dist a.toAmbient b.toAmbient / (2 * √(a.height * b.height)) *
        (dist b.toAmbient c.toAmbientConj / (2 * √(b.height * c.height))) +
      dist a.toAmbient b.toAmbientConj / (2 * √(a.height * b.height)) *
        (dist b.toAmbient c.toAmbient / (2 * √(b.height * c.height))) =
      (dist a.toAmbient b.toAmbient * dist b.toAmbientConj c.toAmbient +
        dist b.toAmbient c.toAmbient * dist b.toAmbientConj a.toAmbient) /
        (2 * √(a.height * c.height) * dist b.toAmbient b.toAmbientConj) := by
    rw [dist_self_toAmbientConj b, dist_toAmbient_conj_eq b c,
      dist_comm c.toAmbient b.toAmbientConj, dist_comm a.toAmbient b.toAmbientConj]
    have hsqrt : √(a.height * b.height) * √(b.height * c.height) =
        b.height * √(a.height * c.height) := by
      rw [Real.sqrt_mul ha.le, Real.sqrt_mul hb.le, Real.sqrt_mul ha.le]
      have hbb : √b.height * √b.height = b.height := Real.mul_self_sqrt hb.le
      calc √a.height * √b.height * (√b.height * √c.height)
          = (√b.height * √b.height) * (√a.height * √c.height) := by ring
        _ = b.height * (√a.height * √c.height) := by rw [hbb]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
    have hden_eq : 2 * √(a.height * b.height) * (2 * √(b.height * c.height)) =
        2 * √(a.height * c.height) * (2 * b.height) := by
      calc 2 * √(a.height * b.height) * (2 * √(b.height * c.height))
          = 4 * (√(a.height * b.height) * √(b.height * c.height)) := by ring
        _ = 4 * (b.height * √(a.height * c.height)) := by rw [hsqrt]
        _ = 2 * √(a.height * c.height) * (2 * b.height) := by ring
    rw [hden_eq]
    congr 1
    ring
  rw [hcomb, le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hle : dist a.toAmbient c.toAmbient * dist b.toAmbient b.toAmbientConj ≤
      dist a.toAmbient b.toAmbient * dist b.toAmbientConj c.toAmbient +
        dist b.toAmbient c.toAmbient * dist b.toAmbientConj a.toAmbient := hptol
  nlinarith [Real.sqrt_pos.mpr (mul_pos ha hc)]

/-- The Poincaré hyperbolic `MetricSpace` on `HyperbolicHalfSpace m`. -/
noncomputable instance instMetricSpace {m : ℕ} : MetricSpace (HyperbolicHalfSpace m) where
  dist := halfSpaceRawDist
  dist_self p := by simp [halfSpaceRawDist]
  dist_comm p q := by simp only [halfSpaceRawDist, norm_sub_rev, sub_sq_comm, mul_comm]
  dist_triangle a b c := by exact rawDist_triangle a b c
  eq_of_dist_eq_zero {p q} h := by
    have hp := p.height_pos
    have hq := q.height_pos
    have h0 : dist p.toAmbient q.toAmbient / (2 * √(p.height * q.height)) = 0 := by
      have hrw : halfSpaceRawDist p q = 0 := h
      rw [halfSpaceRawDist_eq_ambient] at hrw
      have : Real.arsinh (dist p.toAmbient q.toAmbient / (2 * √(p.height * q.height))) = 0 := by
        linarith
      exact Real.arsinh_eq_zero_iff.mp this
    have hd0 : dist p.toAmbient q.toAmbient = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (by positivity)
    have hsq : ‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2 = 0 := by
      rw [← dist_toAmbient_sq, hd0]; norm_num
    have h1 : p.height = q.height := by nlinarith [sq_nonneg ‖p.horiz - q.horiz‖]
    have h2 : ‖p.horiz - q.horiz‖ = 0 := by nlinarith [sq_nonneg (p.height - q.height)]
    exact HyperbolicHalfSpace.ext h1 (sub_eq_zero.mp (norm_eq_zero.mp h2))

/-- Hyperbolic cosine of the upper half-space distance (`main.tex:576`). -/
theorem cosh_dist {m : ℕ} (p q : HyperbolicHalfSpace m) :
    Real.cosh (dist p q) =
      1 + (‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) / (2 * p.height * q.height) := by
  have hp := p.height_pos
  have hq := q.height_pos
  change Real.cosh (halfSpaceRawDist p q) = _
  rw [halfSpaceRawDist_eq_ambient, Real.cosh_two_mul, Real.cosh_sq', Real.sinh_arsinh, div_pow,
    mul_pow, Real.sq_sqrt (by positivity), dist_toAmbient_sq]
  field_simp
  ring

/-- Exact `arcosh` formula for the hyperbolic distance in the upper half-space model
(`main.tex:576`). -/
theorem dist_eq_arcosh {m : ℕ} (p q : HyperbolicHalfSpace m) :
    dist p q =
      Real.arcosh
        (1 + (‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) /
          (2 * p.height * q.height)) := by
  rw [← cosh_dist, Real.arcosh_cosh dist_nonneg]

/-- Hyperbolic distance in `HyperbolicHalfSpace m` written through `halfSpaceDistF` (`eq:F`). -/
theorem dist_eq_F {m : ℕ} (p q : HyperbolicHalfSpace m) :
    dist p q = halfSpaceDistF p.height q.height ‖p.horiz - q.horiz‖ :=
  dist_eq_arcosh p q

/-- Hyperbolic distance is preserved by similarity maps `(z, x) ↦ (c z, c x + b)` for `c > 0`. -/
noncomputable def similarity {m : ℕ} (c : ℝ) (hc : 0 < c) (b : EuclideanSpace ℝ (Fin m)) :
    HyperbolicHalfSpace m ≃ᵢ HyperbolicHalfSpace m where
  toFun p := ⟨c * p.height, c • p.horiz + b, mul_pos hc p.height_pos⟩
  invFun p := ⟨c⁻¹ * p.height, c⁻¹ • (p.horiz - b), mul_pos (inv_pos.mpr hc) p.height_pos⟩
  left_inv p := by
    ext
    · simp [inv_mul_cancel_left₀ hc.ne']
    · simp [add_sub_cancel_right, inv_smul_smul₀ hc.ne']
  right_inv p := by
    ext
    · simp [mul_inv_cancel_left₀ hc.ne']
    · simp [smul_inv_smul₀ hc.ne']
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    have hp := p.height_pos
    have hq := q.height_pos
    rw [dist_eq_arcosh, dist_eq_arcosh]
    congr 1
    have hsub : (c • p.horiz + b) - (c • q.horiz + b) = c • (p.horiz - q.horiz) := by
      rw [add_sub_add_right_eq_sub, ← smul_sub]
    dsimp only
    rw [hsub, norm_smul, Real.norm_of_nonneg hc.le]
    field_simp

/-- Transitivity of the similarity isometry group: every point maps to `basepoint m`. -/
theorem exists_isometry_to_basepoint {m : ℕ} (p : HyperbolicHalfSpace m) :
    ∃ g : HyperbolicHalfSpace m ≃ᵢ HyperbolicHalfSpace m, g p = basepoint m := by
  refine ⟨similarity p.height⁻¹ (inv_pos.mpr p.height_pos) (-(p.height⁻¹ • p.horiz)), ?_⟩
  apply HyperbolicHalfSpace.ext
  · change p.height⁻¹ * p.height = 1
    exact inv_mul_cancel₀ p.height_pos.ne'
  · change p.height⁻¹ • p.horiz + -(p.height⁻¹ • p.horiz) = 0
    simp

/-- Coordinate-wise Euclidean bounds on any closed hyperbolic ball centered at `basepoint m`. -/
theorem mem_closedBall_basepoint_bounds {m : ℕ} {R : ℝ} (hR : 0 ≤ R) {p : HyperbolicHalfSpace m}
    (hp : p ∈ closedBall (basepoint m) R) :
    Real.exp (-R) ≤ p.height ∧ p.height ≤ Real.exp R ∧ ‖p.horiz‖ ≤ Real.sinh R := by
  have hd : dist p (basepoint m) ≤ R := mem_closedBall.mp hp
  have hcosh : Real.cosh (dist p (basepoint m)) ≤ Real.cosh R :=
    Real.cosh_strictMonoOn.monotoneOn dist_nonneg hR hd
  rw [cosh_dist] at hcosh
  simp only [basepoint, sub_zero, mul_one] at hcosh
  have hp0 := p.height_pos
  have h1 : ‖p.horiz‖ ^ 2 + (p.height - 1) ^ 2 ≤ 2 * p.height * (Real.cosh R - 1) := by
    have h2p : 0 < 2 * p.height := by positivity
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ h2p] at hcosh
    linarith
  have hquad : p.height ^ 2 - 2 * Real.cosh R * p.height + 1 ≤ 0 := by
    nlinarith [sq_nonneg ‖p.horiz‖]
  have hfac : (p.height - Real.exp (-R)) * (p.height - Real.exp R) ≤ 0 := by
    have hexp : Real.exp (-R) + Real.exp R = 2 * Real.cosh R := by
      rw [Real.cosh_eq]; ring
    have hprod : Real.exp (-R) * Real.exp R = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  have hle_exp : p.height ≤ Real.exp R := by
    by_contra hgt
    push Not at hgt
    have hlo : Real.exp (-R) < p.height :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hgt
    nlinarith
  have hge_exp : Real.exp (-R) ≤ p.height := by
    by_contra hlt
    push Not at hlt
    have hhi : p.height < Real.exp R :=
      lt_of_lt_of_le hlt (Real.exp_le_exp.mpr (by linarith))
    nlinarith
  have hhoriz : ‖p.horiz‖ ≤ Real.sinh R := by
    have hsq : ‖p.horiz‖ ^ 2 ≤ Real.sinh R ^ 2 := by
      have hsh : Real.sinh R ^ 2 = Real.cosh R ^ 2 - 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq R]
      rw [hsh]
      nlinarith [sq_nonneg (p.height - Real.cosh R)]
    have hsh_nn : 0 ≤ Real.sinh R := Real.sinh_nonneg_iff.mpr hR
    nlinarith [norm_nonneg p.horiz]
  exact ⟨hge_exp, hle_exp, hhoriz⟩

end HyperbolicHalfSpace

/-! ### Exact Isometries Between 2D Models (`HyperbolicHalfSpace 1 ≃ᵢ ℍ ≃ᵢ PoincareDisk2`) -/

/-- Exact isometry between `HyperbolicHalfSpace 1` and Mathlib's `UpperHalfPlane` (`ℍ`). -/
noncomputable def halfSpaceOneIsoUpperHalfPlane : HyperbolicHalfSpace 1 ≃ᵢ UpperHalfPlane where
  toFun p := ⟨⟨p.horiz 0, p.height⟩, p.height_pos⟩
  invFun z := ⟨z.im, WithLp.toLp 2 (fun _ => z.re), z.im_pos⟩
  left_inv p := by
    apply HyperbolicHalfSpace.ext
    · rfl
    · ext i
      fin_cases i
      rfl
  right_inv z := by
    apply UpperHalfPlane.ext_re_im <;> rfl
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    rw [← Real.cosh_injOn.eq_iff dist_nonneg dist_nonneg, UpperHalfPlane.cosh_dist,
      HyperbolicHalfSpace.cosh_dist]
    have hnorm : ‖p.horiz - q.horiz‖ ^ 2 = (p.horiz 0 - q.horiz 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp
    have hcdist : dist (⟨p.horiz 0, p.height⟩ : ℂ) ⟨q.horiz 0, q.height⟩ ^ 2 =
        (p.horiz 0 - q.horiz 0) ^ 2 + (p.height - q.height) ^ 2 := by
      rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    change 1 + dist (⟨p.horiz 0, p.height⟩ : ℂ) ⟨q.horiz 0, q.height⟩ ^ 2 /
        (2 * p.height * q.height) =
      1 + (‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) / (2 * p.height * q.height)
    rw [hnorm, hcdist]

/-- Cayley transform `z ↦ (z - i) / (z + i)` from `UpperHalfPlane` to `PoincareDisk2`. -/
noncomputable def cayleyToPoincare (z : UpperHalfPlane) : PoincareDisk2 :=
  ⟨Complex.UnitDisc.mk (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)) (by
    have hz := z.im_pos
    have hden : 0 < ‖(z : ℂ) + Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im,
        UpperHalfPlane.coe_im]
      nlinarith [sq_nonneg (z : ℂ).re]
    have hsq : ‖((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)‖ ^ 2 < 1 := by
      rw [norm_div, div_pow, div_lt_one hden, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im, Complex.I_im,
        Complex.add_re, add_zero, Complex.add_im, UpperHalfPlane.coe_im]
      nlinarith
    nlinarith [norm_nonneg (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I))])⟩

/-- Inverse Cayley transform `w ↦ i * (1 + w) / (1 - w)` from `PoincareDisk2` to `UpperHalfPlane`.
-/
noncomputable def cayleyFromPoincare (u : PoincareDisk2) : UpperHalfPlane :=
  let w := u.toComplex
  ⟨Complex.I * (1 + w) / (1 - w), by
    have hlt := u.norm_toComplex_lt_one
    have hden : 0 < Complex.normSq (1 - w) := by
      rw [Complex.normSq_pos, sub_ne_zero]
      intro heq
      have h1 : ‖w‖ < 1 := hlt
      rw [← heq, norm_one] at h1
      exact lt_irrefl 1 h1
    have him : (Complex.I * (1 + w) / (1 - w)).im = (1 - ‖w‖ ^ 2) / Complex.normSq (1 - w) := by
      rw [Complex.div_im, Complex.mul_re, Complex.mul_im]
      simp only [Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, zero_mul, one_mul, zero_sub, zero_add,
        Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [him]
    exact div_pos (by nlinarith [norm_nonneg w]) hden⟩

/-- Exact isometry between `UpperHalfPlane` and `PoincareDisk2` via the Cayley transform. -/
noncomputable def upperHalfPlaneIsoPoincareDisk2 : UpperHalfPlane ≃ᵢ PoincareDisk2 where
  toFun := cayleyToPoincare
  invFun := cayleyFromPoincare
  left_inv z := by
    have hne : (z : ℂ) + Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.I_im, Complex.zero_im] at this
      linarith [z.im_pos]
    apply UpperHalfPlane.ext
    change Complex.I * (1 + ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)) /
        (1 - ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)) = (z : ℂ)
    have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp
    field_simp
    ring_nf
  right_inv u := by
    have hne : (1 : ℂ) - u.toComplex ≠ 0 := by
      intro h
      have heq : (1 : ℂ) = u.toComplex := sub_eq_zero.mp h
      have hlt := u.norm_toComplex_lt_one
      rw [← heq, norm_one] at hlt
      exact lt_irrefl 1 hlt
    apply PoincareDisk2.toComplex_injective
    change (Complex.I * (1 + u.toComplex) / (1 - u.toComplex) - Complex.I) /
        (Complex.I * (1 + u.toComplex) / (1 - u.toComplex) + Complex.I) = u.toComplex
    have h2i : (2 : ℂ) * Complex.I ≠ 0 := by simp
    field_simp
    ring
  isometry_toFun := Isometry.of_dist_eq fun z w => by
    rw [← Real.cosh_injOn.eq_iff dist_nonneg dist_nonneg, UpperHalfPlane.cosh_dist,
      PoincareDisk2.cosh_dist]
    have hz := z.im_pos
    have hw := w.im_pos
    have hzn : (z : ℂ) + Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.I_im, Complex.zero_im] at this
      linarith
    have hwn : (w : ℂ) + Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.I_im, Complex.zero_im] at this
      linarith
    have hdef (u : UpperHalfPlane) (hun : (u : ℂ) + Complex.I ≠ 0) :
        1 - ‖(cayleyToPoincare u).toComplex‖ ^ 2 = 4 * u.im / ‖(u : ℂ) + Complex.I‖ ^ 2 := by
      change 1 - ‖((u : ℂ) - Complex.I) / ((u : ℂ) + Complex.I)‖ ^ 2 = _
      have hpos : ‖(u : ℂ) + Complex.I‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hun)
      rw [norm_div, div_pow]
      field_simp
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im,
        Complex.sub_re, sub_zero, Complex.sub_im, UpperHalfPlane.coe_im]
      ring
    have hdiff : (cayleyToPoincare z).toComplex - (cayleyToPoincare w).toComplex =
        2 * Complex.I * ((z : ℂ) - (w : ℂ)) / (((z : ℂ) + Complex.I) * ((w : ℂ) + Complex.I)) := by
      change ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) -
          ((w : ℂ) - Complex.I) / ((w : ℂ) + Complex.I) = _
      field_simp
      ring
    have hdiff_norm : ‖(cayleyToPoincare z).toComplex - (cayleyToPoincare w).toComplex‖ ^ 2 =
        4 * dist (z : ℂ) (w : ℂ) ^ 2 /
          (‖(z : ℂ) + Complex.I‖ ^ 2 * ‖(w : ℂ) + Complex.I‖ ^ 2) := by
      rw [hdiff, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_ofNat, ← Complex.dist_eq, div_pow, mul_pow, mul_pow]
      norm_num
    rw [hdef z hzn, hdef w hwn, hdiff_norm]
    have hzn2 : ‖(z : ℂ) + Complex.I‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hzn)
    have hwn2 : ‖(w : ℂ) + Complex.I‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hwn)
    field_simp
    ring

/-- Exact isometry between the 2D upper half-space `HyperbolicHalfSpace 1` and the Poincaré disk
`PoincareDisk2`, sending `HyperbolicHalfSpace.basepoint 1` to `PoincareDisk2.origin`. -/
noncomputable def halfSpaceOneIsoPoincareDisk2 : HyperbolicHalfSpace 1 ≃ᵢ PoincareDisk2 :=
  halfSpaceOneIsoUpperHalfPlane.trans upperHalfPlaneIsoPoincareDisk2

@[simp]
theorem halfSpaceOneIsoPoincareDisk2_basepoint :
    halfSpaceOneIsoPoincareDisk2 (HyperbolicHalfSpace.basepoint 1) = PoincareDisk2.origin := by
  apply PoincareDisk2.toComplex_injective
  change (Complex.I - Complex.I) / (Complex.I + Complex.I) = 0
  simp

/-- Explicit hyperboloid coordinates of a point `w ∈ HyperbolicHalfSpace 1` mapped through
`halfSpaceOneIsoPoincareDisk2` and `poincareToHyperboloid`. -/
theorem poincareToHyperboloid_halfSpaceOne (w : HyperbolicHalfSpace 1) :
    let H := poincareToHyperboloid (halfSpaceOneIsoPoincareDisk2 w)
    let x := w.horiz 0
    let y := w.height
    H.x₀ = (x ^ 2 + y ^ 2 + 1) / (2 * y) ∧
    H.x₁ = (x ^ 2 + y ^ 2 - 1) / (2 * y) ∧
    H.x₂ = -x / y := by
  set x := w.horiz 0
  set y := w.height
  have hy : 0 < y := w.height_pos
  have hden_pos : 0 < x ^ 2 + (y + 1) ^ 2 := by positivity
  set zc : ℂ := ⟨x, y⟩
  set wc : ℂ := (zc - Complex.I) / (zc + Complex.I)
  have hnsq : Complex.normSq (zc + Complex.I) = x ^ 2 + (y + 1) ^ 2 := by
    simp [Complex.normSq_apply, zc]; ring
  have hwnorm : ‖wc‖ ^ 2 = (x ^ 2 + (y - 1) ^ 2) / (x ^ 2 + (y + 1) ^ 2) := by
    dsimp only [wc]
    rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, hnsq]
    simp [Complex.normSq_apply, zc]; ring
  have hwre : wc.re = (x ^ 2 + y ^ 2 - 1) / (x ^ 2 + (y + 1) ^ 2) := by
    dsimp only [wc]
    rw [Complex.div_re, hnsq]
    simp [zc]; ring
  have hwim : wc.im = -(2 * x) / (x ^ 2 + (y + 1) ^ 2) := by
    dsimp only [wc]
    rw [Complex.div_im, hnsq]
    simp [zc]; ring
  have h1mw : 1 - ‖wc‖ ^ 2 = 4 * y / (x ^ 2 + (y + 1) ^ 2) := by
    rw [hwnorm]; field_simp [hden_pos.ne']; ring
  have h1pw : 1 + ‖wc‖ ^ 2 = 2 * (x ^ 2 + y ^ 2 + 1) / (x ^ 2 + (y + 1) ^ 2) := by
    rw [hwnorm]; field_simp [hden_pos.ne']; ring
  refine ⟨?_, ?_, ?_⟩
  · change (1 + ‖wc‖ ^ 2) / (1 - ‖wc‖ ^ 2) = (x ^ 2 + y ^ 2 + 1) / (2 * y)
    rw [h1pw, h1mw]; field_simp [hden_pos.ne', hy.ne']; ring
  · change 2 * wc.re / (1 - ‖wc‖ ^ 2) = (x ^ 2 + y ^ 2 - 1) / (2 * y)
    rw [hwre, h1mw]; field_simp [hden_pos.ne', hy.ne']; ring
  · change 2 * wc.im / (1 - ‖wc‖ ^ 2) = -x / y
    rw [hwim, h1mw]; field_simp [hden_pos.ne', hy.ne']; ring

/-! ### Section 1.1 & Section 3: LSH, `(c, r)`-ANNS, and Distortion Definitions -/

/-- The LSH performance parameter `ρ(p₁, p₂) = log (1 / p₁) / log (1 / p₂)` (`main.tex:344`),
reusing `Cslib.DataStructure.NearNeighbor.rho`. -/
public noncomputable abbrev lshRho (p₁ p₂ : ℝ) : ℝ :=
  Cslib.DataStructure.NearNeighbor.rho p₁ p₂

/-- An `(r, c * r, p₁, p₂)`-sensitive Locality Sensitive Hashing family on a metric space `(X, d)`
with probability seed measure `seed` and countable bucket codomain `Y` (Definition 1,
`main.tex:327-334`, with the corrected order `0 < p₂ < p₁ < 1` matching Theorems 1, 3, and 4). -/
structure IsMetricLSH {ι X Y : Type*} [MeasurableSpace ι] [MetricSpace X]
    (seed : Measure ι) (hash : ι → X → Y) (r c p₁ p₂ : ℝ) : Prop where
  /-- The seed law is a probability measure. -/
  isProb : IsProbabilityMeasure seed
  /-- The bucket set `Y` is countable. -/
  countable_codomain : Countable Y
  /-- Every pairwise collision event is measurable. -/
  measurable_collision : ∀ x y : X, MeasurableSet {i | hash i x = hash i y}
  /-- Distance threshold `r > 0`. -/
  r_pos : 0 < r
  /-- Approximation factor `c > 1`. -/
  one_lt_c : 1 < c
  /-- Positivity of the far collision upper bound `0 < p₂`. -/
  p₂_pos : 0 < p₂
  /-- Strict gap `p₂ < p₁`. -/
  p₂_lt_p₁ : p₂ < p₁
  /-- Nontriviality `p₁ < 1`. -/
  p₁_lt_one : p₁ < 1
  /-- Locality sensitivity for near pairs `dist x y ≤ r` and far pairs `c * r ≤ dist x y`. -/
  sensitive : Cslib.Probability.IsLocalitySensitive
    (Cslib.Probability.measureCollisionProb seed hash)
    (fun x y => dist x y ≤ r) (fun x y => c * r ≤ dist x y) p₁ p₂

/-- A valid `(c, r)`-approximate nearest neighbor answer in `P` for query `q` (Definition 2,
`main.tex:337-339`): `y' ∈ P` and `dist q y' ≤ c * r`. -/
def IsApproxNearestNeighbor {X : Type*} [MetricSpace X] (P : Set X) (c r : ℝ) (q y' : X) : Prop :=
  y' ∈ P ∧ dist q y' ≤ c * r

/-- **Proposition 1.1 (`main.tex:341-345`, Indyk–Motwani 1998 / Gionis–Indyk–Motwani 1999)**:
Given an `(r, c * r, p₁, p₂)`-sensitive LSH family on a metric space `X`, the static Indyk–Motwani
data structure (`Cslib.DataStructure.NearNeighbor.query`) uses `L = numTables n p₁ p₂` tables of
`k = numHashes n p₂` concatenated hashes with `L < n ^ ρ / p₁ + 1`, `k < log n / log (1 / p₂) + 1`,
at most `L * n` total table entries (`O(n^{1+ρ})` space), at most `3 * L` distance evaluations per
query, always returns a valid `(c, r)`-approximate nearest neighbor when it succeeds, and fails
with probability at most `e⁻¹ + 1 / 3` whenever some `x₀ ∈ P` satisfies `dist x₀ q ≤ r`. -/
theorem anns_of_lsh {ι X Y : Type*} [MeasurableSpace ι] [MetricSpace X] [DecidableEq Y]
    {seed : Measure ι} {hash : ι → X → Y} {r c p₁ p₂ : ℝ}
    (h : IsMetricLSH seed hash r c p₁ p₂) (P : List X) (q : X) :
    let k := Cslib.DataStructure.NearNeighbor.numHashes P.length p₂
    let L := Cslib.DataStructure.NearNeighbor.numTables P.length p₁ p₂
    let far : X → X → Prop := fun x y => c * r < dist x y
    (∀ [DecidableRel far] (s : Fin L → Fin k → ι) (y' : X),
      Cslib.DataStructure.NearNeighbor.query (Cslib.Probability.andHash hash k) far s (3 * L) P q =
        some y' → IsApproxNearestNeighbor {x | x ∈ P} c r q y') ∧
    (∀ [DecidableRel far] (x₀ : X), x₀ ∈ P → dist x₀ q ≤ r →
      (Measure.pi fun _ : Fin L => Measure.pi fun _ : Fin k => seed).real
          {s | Cslib.DataStructure.NearNeighbor.query (Cslib.Probability.andHash hash k) far s
            (3 * L) P q = none} ≤ Real.exp (-1) + 1 / 3) ∧
    ((k : ℝ) < Real.log P.length / Real.log (1 / p₂) + 1) ∧
    ((L : ℝ) < (P.length : ℝ) ^ lshRho p₁ p₂ / p₁ + 1) ∧
    (∀ s : Fin L → Fin k → ι,
      (Cslib.DataStructure.NearNeighbor.candidates (Cslib.Probability.andHash hash k) s P q).length
        ≤ L * P.length) := by
  have := h.isProb
  have hp₁ : 0 < p₁ := h.p₂_pos.trans h.p₂_lt_p₁
  have hp₂₁ : p₂ < 1 := h.p₂_lt_p₁.trans h.p₁_lt_one
  have hsens_strict : Cslib.Probability.IsLocalitySensitive
      (Cslib.Probability.measureCollisionProb seed hash)
      (fun x y => dist x y ≤ r) (fun x y => c * r < dist x y) p₁ p₂ :=
    ⟨h.sensitive.le_of_near, fun x y hfar => h.sensitive.le_of_far x y hfar.le⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ s y' hq
    obtain ⟨hyP, hnf⟩ := Cslib.DataStructure.NearNeighbor.query_eq_some hq
    exact ⟨hyP, by rw [dist_comm]; exact not_lt.mp hnf⟩
  · intro _ x₀ hx₀ hnear
    exact Cslib.DataStructure.NearNeighbor.measureReal_query_numTables_eq_none_le
      hsens_strict h.p₂_pos h.p₂_lt_p₁ h.p₁_lt_one.le hx₀
      (fun x _ => h.measurable_collision x q) hnear
  · exact Cslib.DataStructure.NearNeighbor.numHashes_lt P.length h.p₂_pos hp₂₁
  · exact Cslib.DataStructure.NearNeighbor.numTables_lt P.length hp₁
  · intro s
    exact Cslib.DataStructure.NearNeighbor.length_candidates_le _ s P q

/-- Metric stretch bounds `(γ₁, γ₂)` for a map between metric spaces (Definition 3,
`main.tex:580-583`). -/
structure HasStretchBounds {U V : Type*} [MetricSpace U] [MetricSpace V]
    (f : U → V) (γ₁ γ₂ : ℝ) : Prop where
  /-- Positivity of lower stretch bound `γ₁ > 0`. -/
  γ₁_pos : 0 < γ₁
  /-- Positivity of upper stretch bound `γ₂ > 0`. -/
  γ₂_pos : 0 < γ₂
  /-- Lower stretch inequality `γ₁ * dist u₁ u₂ ≤ dist (f u₁) (f u₂)`. -/
  lower : ∀ u₁ u₂ : U, γ₁ * dist u₁ u₂ ≤ dist (f u₁) (f u₂)
  /-- Upper stretch inequality `dist (f u₁) (f u₂) ≤ γ₂ * dist u₁ u₂`. -/
  upper : ∀ u₁ u₂ : U, dist (f u₁) (f u₂) ≤ γ₂ * dist u₁ u₂

/-- The distortion `γ₂ / γ₁` associated with stretch bounds `(γ₁, γ₂)` (Definition 3,
`main.tex:582`). -/
noncomputable def distortion (γ₁ γ₂ : ℝ) : ℝ := γ₂ / γ₁

attribute [nolint defsWithUnderscore]
  PoincareDisk2.toUnitDisc PoincareDisk2.origin PoincareDisk2.toComplex
  PoincareDisk2.instMetricSpace minkowskiInner Hyperboloid2.x₀ Hyperboloid2.x₁
  Hyperboloid2.x₂ Hyperboloid2.toVec Hyperboloid2.origin poincareToHyperboloidFun
  hyperboloidToPoincareFun poincareToHyperboloid halfSpaceDistF
  HyperbolicHalfSpace.height HyperbolicHalfSpace.horiz HyperbolicHalfSpace.basepoint
  HyperbolicHalfSpace.halfSpaceRawDist HyperbolicHalfSpace.instMetricSpace
  HyperbolicHalfSpace.similarity halfSpaceOneIsoUpperHalfPlane cayleyToPoincare
  cayleyFromPoincare upperHalfPlaneIsoPoincareDisk2 halfSpaceOneIsoPoincareDisk2
  lshRho IsApproxNearestNeighbor distortion

end Papers.arxiv_2603_19724
