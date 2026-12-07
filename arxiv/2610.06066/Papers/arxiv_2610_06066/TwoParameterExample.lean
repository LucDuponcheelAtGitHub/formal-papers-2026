module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor B. Furtat, "Convex Density Design for
   Regional Phase-Volume Contraction of Nonlinear Systems", arXiv:2610.06066,
   https://arxiv.org/abs/2610.06066. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06066.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Flow.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2610_06066.DiscreteAndMoments
import Papers.arxiv_2610_06066.TransportContraction
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Analytically Solvable Two-Parameter Example

Formalization of Section 8 of Furtat, *Convex Density Design for Regional
Phase-Volume Contraction of Nonlinear Systems* (`arXiv:2610.06066v1`), verified under standard Lean
axioms on the punctured Euclidean plane `M = ℝ² \ {0}` equipped with the restricted Euclidean
Riemannian metric.

## Main declarations

* `Papers.arxiv_2610_06066.puncturedPlaneOpen` and
  `Papers.arxiv_2610_06066.PuncturedPlane`: the punctured Euclidean plane `ℝ² \ {0}` as an
  open Riemannian submanifold.
* `Papers.arxiv_2610_06066.radius`, `Papers.arxiv_2610_06066.cosTheta`,
  `Papers.arxiv_2610_06066.sinTheta`, and `Papers.arxiv_2610_06066.ofPolar`: polar
  coordinates on `PuncturedPlane`.
* `Papers.arxiv_2610_06066.exampleAnnulus`, `Papers.arxiv_2610_06066.exampleTube`,
  `Papers.arxiv_2610_06066.exampleCircle`, `Papers.arxiv_2610_06066.exampleThetaSet`, and
  `Papers.arxiv_2610_06066.exampleOptTheta`: the compact annulus `K`, open tubular
  neighborhood `U`, invariant unit circle `N`, parameter box `Θ`, and unique optimizer `θ*`.
* `Papers.arxiv_2610_06066.exampleVecField` and `Papers.arxiv_2610_06066.exampleBasis`:
  the planar limit-cycle vector field `f` and two-dimensional log-affine basis `ψ = (ψ₁, ψ₂)`.
* `Papers.arxiv_2610_06066.forwardComplete_exampleVecField`,
  `Papers.arxiv_2610_06066.exampleAnnulus_posInvariant`, and
  `Papers.arxiv_2610_06066.exampleTube_posInvariant`: forward completeness and positive
  invariance of `K` and `U`.
* `Papers.arxiv_2610_06066.baseDiv_exampleVecField`,
  `Papers.arxiv_2610_06066.sSup_baseDiv_exampleAnnulus`,
  `Papers.arxiv_2610_06066.densityDiv_example`, and
  `Papers.arxiv_2610_06066.contractionMargin_example`: closed-form divergence and contraction
  margin formulas.
* `Papers.arxiv_2610_06066.unique_optimizer_example`,
  `Papers.arxiv_2610_06066.densityDiv_example_opt`,
  `Papers.arxiv_2610_06066.weightedVolume_example_opt`,
  `Papers.arxiv_2610_06066.conditioning_example_opt`,
  `Papers.arxiv_2610_06066.single_basis_failure_example`, and
  `Papers.arxiv_2610_06066.active_point_certificate_example`: constrained optimality,
  weighted-volume contraction bound `μ_{θ*}(Φ_t(D)) ≤ e^{-t} μ_{θ*}(D)`, conditioning
  `7 (135 / 65)³`, single-basis failure, and explicit active-point certificate.
* `Papers.arxiv_2610_06066.sqDistToSet_exampleCircle`,
  `Papers.arxiv_2610_06066.lieDeriv_sqDist_example`,
  `Papers.arxiv_2610_06066.moment_ineq_example`,
  `Papers.arxiv_2610_06066.distanceMoment_example_opt`, and
  `Papers.arxiv_2610_06066.pointwise_distance_example`: distance-weighted moment decay
  `M_{N,θ*}(Φ_t(D)) ≤ e^{-2.3 t} M_{N,θ*}(D)` and pointwise exponential convergence to `N`.

## Source correspondence

* `SCL_density_design_SCL_ready_v2_arxiv.tex` (`arXiv:2610.06066v1`):
  - Section 8 (lines 622–742): Eqs. (33)–(35) and Theorem 2 / Theorem 4 instantiations.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold TauCeti Topology

namespace Papers.arxiv_2610_06066

/-- Canonical Euclidean Riemannian bundle structure on the tangent bundle of `ℝ²`. -/
local instance instRiemannianBundleEuclidean2 :
    RiemannianBundle
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  ⟨(riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).toRiemannianMetric⟩

local instance instIsContinuousRiemannianBundleEuclidean2 :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ω)

section PolarAndSets

/-- The punctured Euclidean plane `M = ℝ² \ {0}` as an open subset of `ℝ²`. -/
def puncturedPlaneOpen : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x ≠ 0}, isOpen_ne⟩

/-- The punctured Euclidean plane `M = ℝ² \ {0}` carrying the restricted Euclidean metric. -/
abbrev PuncturedPlane := puncturedPlaneOpen

@[simp]
theorem mem_puncturedPlaneOpen {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ puncturedPlaneOpen ↔ x ≠ 0 :=
  Iff.rfl

/-- Radial coordinate `r(x) = ‖x‖ > 0` on `PuncturedPlane`. -/
def radius (x : PuncturedPlane) : ℝ :=
  ‖x.1‖

theorem radius_def (x : PuncturedPlane) : radius x = ‖x.1‖ := by rfl

theorem radius_pos (x : PuncturedPlane) : 0 < radius x :=
  norm_pos_iff.mpr x.2

theorem radius_ne_zero (x : PuncturedPlane) : radius x ≠ 0 :=
  (radius_pos x).ne'

theorem radius_sq (x : PuncturedPlane) : radius x ^ 2 = x.1.ofLp 0 ^ 2 + x.1.ofLp 1 ^ 2 := by
  simp only [radius, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Angular cosine `cos ϑ = x₀ / r` on `PuncturedPlane`. -/
def cosTheta (x : PuncturedPlane) : ℝ :=
  x.1.ofLp 0 / radius x

theorem cosTheta_def (x : PuncturedPlane) : cosTheta x = x.1.ofLp 0 / radius x := by rfl

/-- Angular sine `sin ϑ = x₁ / r` on `PuncturedPlane`. -/
def sinTheta (x : PuncturedPlane) : ℝ :=
  x.1.ofLp 1 / radius x

theorem sinTheta_def (x : PuncturedPlane) : sinTheta x = x.1.ofLp 1 / radius x := by rfl

theorem cosTheta_sq_add_sinTheta_sq (x : PuncturedPlane) :
    cosTheta x ^ 2 + sinTheta x ^ 2 = 1 := by
  have hr : radius x ≠ 0 := radius_ne_zero x
  simp only [cosTheta, sinTheta, div_pow]
  rw [← add_div, ← radius_sq x, div_self (pow_ne_zero 2 hr)]

theorem abs_cosTheta_le_one (x : PuncturedPlane) : |cosTheta x| ≤ 1 := by
  have h1 : cosTheta x ^ 2 ≤ 1 := by
    linarith [cosTheta_sq_add_sinTheta_sq x, sq_nonneg (sinTheta x)]
  nlinarith [sq_abs (cosTheta x), abs_nonneg (cosTheta x)]

theorem neg_one_le_cosTheta (x : PuncturedPlane) : -1 ≤ cosTheta x :=
  (abs_le.mp (abs_cosTheta_le_one x)).1

theorem cosTheta_le_one (x : PuncturedPlane) : cosTheta x ≤ 1 :=
  (abs_le.mp (abs_cosTheta_le_one x)).2

theorem abs_sinTheta_le_one (x : PuncturedPlane) : |sinTheta x| ≤ 1 := by
  have h1 : sinTheta x ^ 2 ≤ 1 := by
    linarith [cosTheta_sq_add_sinTheta_sq x, sq_nonneg (cosTheta x)]
  nlinarith [sq_abs (sinTheta x), abs_nonneg (sinTheta x)]

theorem neg_one_le_sinTheta (x : PuncturedPlane) : -1 ≤ sinTheta x :=
  (abs_le.mp (abs_sinTheta_le_one x)).1

theorem sinTheta_le_one (x : PuncturedPlane) : sinTheta x ≤ 1 :=
  (abs_le.mp (abs_sinTheta_le_one x)).2

theorem one_le_four_add_three_mul_sinTheta (x : PuncturedPlane) : 1 ≤ 4 + 3 * sinTheta x := by
  linarith [neg_one_le_sinTheta x]

theorem four_add_three_mul_sinTheta_le_seven (x : PuncturedPlane) : 4 + 3 * sinTheta x ≤ 7 := by
  linarith [sinTheta_le_one x]

theorem four_add_three_mul_sinTheta_pos (x : PuncturedPlane) : 0 < 4 + 3 * sinTheta x := by
  linarith [one_le_four_add_three_mul_sinTheta x]

/-- Construct a point of `PuncturedPlane` from polar coordinates `(r, ϑ)` with `r > 0`. -/
def ofPolar (r θ : ℝ) (hr : 0 < r) : PuncturedPlane :=
  ⟨WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ], by
    intro h
    have h0 : r * Real.cos θ = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    have h1 : r * Real.sin θ = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
    have hcos : Real.cos θ = 0 := (mul_eq_zero.mp h0).resolve_left hr.ne'
    have hsin : Real.sin θ = 0 := (mul_eq_zero.mp h1).resolve_left hr.ne'
    have htrig := Real.sin_sq_add_cos_sq θ
    rw [hsin, hcos] at htrig
    norm_num at htrig⟩

theorem ofPolar_val (r θ : ℝ) (hr : 0 < r) :
    (ofPolar r θ hr).1 = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by rfl

@[simp]
theorem radius_ofPolar (r θ : ℝ) (hr : 0 < r) : radius (ofPolar r θ hr) = r := by
  simp only [radius, ofPolar, EuclideanSpace.norm_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = r ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq hr.le]

@[simp]
theorem cosTheta_ofPolar (r θ : ℝ) (hr : 0 < r) : cosTheta (ofPolar r θ hr) = Real.cos θ := by
  rw [cosTheta, radius_ofPolar]
  simp only [ofPolar, Matrix.cons_val_zero]
  exact mul_div_cancel_left₀ _ hr.ne'

@[simp]
theorem sinTheta_ofPolar (r θ : ℝ) (hr : 0 < r) : sinTheta (ofPolar r θ hr) = Real.sin θ := by
  rw [sinTheta, radius_ofPolar]
  simp only [ofPolar, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact mul_div_cancel_left₀ _ hr.ne'

/-- The compact annulus `K = {(r, ϑ) : 0.65 ≤ r ≤ 1.35}`. -/
def exampleAnnulus : Set PuncturedPlane :=
  {x : PuncturedPlane | 65 / 100 ≤ radius x ∧ radius x ≤ 135 / 100}

theorem mem_exampleAnnulus {x : PuncturedPlane} :
    x ∈ exampleAnnulus ↔ 65 / 100 ≤ radius x ∧ radius x ≤ 135 / 100 := by rfl

/-- The open tubular neighborhood `U = int K = {(r, ϑ) : 0.65 < r < 1.35}`. -/
def exampleTube : Set PuncturedPlane :=
  {x : PuncturedPlane | 65 / 100 < radius x ∧ radius x < 135 / 100}

theorem mem_exampleTube {x : PuncturedPlane} :
    x ∈ exampleTube ↔ 65 / 100 < radius x ∧ radius x < 135 / 100 := by rfl

/-- The invariant unit circle `N = {r = 1}`. -/
def exampleCircle : Set PuncturedPlane :=
  {x : PuncturedPlane | radius x = 1}

theorem mem_exampleCircle {x : PuncturedPlane} :
    x ∈ exampleCircle ↔ radius x = 1 := by rfl

/-- The compact parameter box `Θ = [0, 2] × [-4, 0]`. -/
def exampleThetaSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ : EuclideanSpace ℝ (Fin 2) | θ.ofLp 0 ∈ Set.Icc 0 2 ∧ θ.ofLp 1 ∈ Set.Icc (-4) 0}

theorem mem_exampleThetaSet {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ exampleThetaSet ↔ θ.ofLp 0 ∈ Set.Icc 0 2 ∧ θ.ofLp 1 ∈ Set.Icc (-4) 0 := by rfl

/-- The unique optimal parameter `θ* = (1, -3)ᵀ`. -/
def exampleOptTheta : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℝ), -3]

theorem exampleOptTheta_def :
    exampleOptTheta = WithLp.toLp 2 ![(1 : ℝ), -3] := by rfl

end PolarAndSets

section VectorFieldAndFlow

/-- Ambient Cartesian formula on `ℝ²` for the planar limit-cycle vector field `ṙ = r(1 - r)`,
`ϑ̇ = 4 + 3 sin ϑ`. -/
def exampleVecFieldAmbient (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let r := ‖y‖
  WithLp.toLp 2
    ![(1 - r) * y.ofLp 0 - (4 + 3 * (y.ofLp 1 / r)) * y.ofLp 1,
      (1 - r) * y.ofLp 1 + (4 + 3 * (y.ofLp 1 / r)) * y.ofLp 0]

/-- The planar limit-cycle vector field `ṙ = r(1 - r)`, `ϑ̇ = 4 + 3 sin ϑ` on `PuncturedPlane`. -/
def exampleVecField (x : PuncturedPlane) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv x).symm (exampleVecFieldAmbient x.1)

private theorem exampleVecFieldAmbient_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    (exampleVecFieldAmbient y).ofLp 0 =
      (1 - ‖y‖) * y.ofLp 0 - (4 + 3 * (y.ofLp 1 / ‖y‖)) * y.ofLp 1 := rfl

private theorem exampleVecFieldAmbient_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    (exampleVecFieldAmbient y).ofLp 1 =
      (1 - ‖y‖) * y.ofLp 1 + (4 + 3 * (y.ofLp 1 / ‖y‖)) * y.ofLp 0 := rfl

private def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).toContinuousLinearMap

private theorem coordCLM_apply (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i y = y.ofLp i := rfl

private theorem hasFDerivAt_coord (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i) (coordCLM i) y :=
  (coordCLM i).hasFDerivAt

private theorem hasFDerivAt_norm_sq (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
      ((2 * y.ofLp 0) • coordCLM 0 + (2 * y.ofLp 1) • coordCLM 1) y := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) =
      fun z ↦ z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 := by
    funext z
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [heq]
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0 ^ 2)
      ((2 * y.ofLp 0) • coordCLM 0) y := by
    simpa [pow_one] using (hasFDerivAt_coord 0 y).pow 2
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1 ^ 2)
      ((2 * y.ofLp 1) • coordCLM 1) y := by
    simpa [pow_one] using (hasFDerivAt_coord 1 y).pow 2
  exact h0.add h1

private theorem hasFDerivAt_norm_ambient {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖)
      ((y.ofLp 0 / ‖y‖) • coordCLM 0 + (y.ofLp 1 / ‖y‖) • coordCLM 1) y := by
  have hpos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) =
      fun z ↦ Real.sqrt (‖z‖ ^ 2) := funext fun z ↦ (Real.sqrt_sq (norm_nonneg z)).symm
  rw [heq]
  have h := (hasFDerivAt_norm_sq y).sqrt hpos.ne'
  rw [Real.sqrt_sq (norm_nonneg y)] at h
  refine h.congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr hy]

private theorem contDiffAt_norm_ambient {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    ContDiffAt ℝ ω (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) y := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) =
      fun z ↦ Real.sqrt (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2) := by
    funext z
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [heq]
  have hpos : y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 ≠ 0 := by
    have hsq : y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 = ‖y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      exact (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm
    rw [hsq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  exact (((coordCLM 0).contDiff.contDiffAt.pow 2).add
    ((coordCLM 1).contDiff.contDiffAt.pow 2)).sqrt hpos

private theorem contDiffAt_exampleVecFieldAmbient {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    ContDiffAt ℝ ω exampleVecFieldAmbient y := by
  have hr : ContDiffAt ℝ ω (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) y :=
    contDiffAt_norm_ambient hy
  have h0 : ContDiffAt ℝ ω (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) y :=
    (coordCLM 0).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ω (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) y :=
    (coordCLM 1).contDiff.contDiffAt
  have hnorm_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hsin : ContDiffAt ℝ ω (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1 / ‖z‖) y :=
    h1.div hr hnorm_ne
  have hc0 : ContDiffAt ℝ ω (fun z ↦ (exampleVecFieldAmbient z).ofLp 0) y :=
    ((contDiffAt_const.sub hr).mul h0).sub
      ((contDiffAt_const.add (contDiffAt_const.mul hsin)).mul h1)
  have hc1 : ContDiffAt ℝ ω (fun z ↦ (exampleVecFieldAmbient z).ofLp 1) y :=
    ((contDiffAt_const.sub hr).mul h1).add
      ((contDiffAt_const.add (contDiffAt_const.mul hsin)).mul h0)
  have heq : exampleVecFieldAmbient = fun z ↦
      (exampleVecFieldAmbient z).ofLp 0 • EuclideanSpace.single 0 1 +
        (exampleVecFieldAmbient z).ofLp 1 • EuclideanSpace.single 1 1 := by
    funext z
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  rw [heq]
  exact (hc0.smul contDiffAt_const).add (hc1.smul contDiffAt_const)

private def exampleVecFieldSectionE :
    ∀ y : EuclideanSpace ℝ (Fin 2),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y :=
  exampleVecFieldAmbient

private theorem exampleVecField_eq_mpullback :
    exampleVecField =
      VectorField.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Subtype.val : PuncturedPlane → EuclideanSpace ℝ (Fin 2))
        exampleVecFieldSectionE := by
  funext x
  rw [VectorField.mpullback_apply]
  have hinv : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Subtype.val : PuncturedPlane → EuclideanSpace ℝ (Fin 2)) x).IsInvertible :=
    ⟨TauCeti.Manifold.tangentSpaceOpenEquiv x,
      (TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (U := puncturedPlaneOpen) x).symm⟩
  symm
  rw [hinv.inverse_apply_eq,
    TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (U := puncturedPlaneOpen),
    exampleVecField]
  exact ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    x).apply_symm_apply (exampleVecFieldAmbient x.1)).symm

/-- The vector field `exampleVecField` is real-analytic (`C^ω`, hence `C^∞` and `C^1`) on
`PuncturedPlane`. -/
theorem contMDiff_exampleVecField :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ω
      (fun x : PuncturedPlane ↦
        (⟨x, exampleVecField x⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) PuncturedPlane)) := by
  intro x
  rw [exampleVecField_eq_mpullback]
  have hamb : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ω
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (⟨y, exampleVecFieldSectionE y⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) x.1 :=
    (contMDiffAt_vectorSpace_iff_contDiffAt (n := ω)).mpr
      (contDiffAt_exampleVecFieldAmbient x.2)
  exact hamb.mpullback_vectorField_preimage
    ((contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (U := puncturedPlaneOpen)).contMDiffAt)
    ⟨TauCeti.Manifold.tangentSpaceOpenEquiv x,
      (TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (U := puncturedPlaneOpen) x).symm⟩
    le_rfl

private theorem contMDiff1_exampleVecField :
    CMDiff 1 (fun x : PuncturedPlane ↦
      (⟨x, exampleVecField x⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) PuncturedPlane)) :=
  contMDiff_exampleVecField.of_le le_top

/-- Radial squared-norm ODE `d/dt (r(Φ_t(x))²) = 2 r(Φ_t(x))² (1 - r(Φ_t(x)))` along every
maximal trajectory. -/
theorem radial_sq_deriv_flowOf (x : PuncturedPlane) {t : ℝ}
    (ht : (t, x) ∈ TauCeti.flowDomain exampleVecField) :
    HasDerivAt (fun s ↦ radius (TauCeti.flowOf exampleVecField s x) ^ 2)
      (2 * radius (TauCeti.flowOf exampleVecField t x) ^ 2 *
        (1 - radius (TauCeti.flowOf exampleVecField t x))) t := by
  let γ : ℝ → PuncturedPlane := fun s ↦ TauCeti.flowOf exampleVecField s x
  have hγ : HasDerivAt (fun s ↦ (γ s).1) (exampleVecFieldAmbient (γ t).1) t := by
    have hd := TauCeti.hasDerivAt_comp_flowOf contMDiff1_exampleVecField ht
      (g := Subtype.val)
      ((contMDiff_subtype_val (γ t)).mdifferentiableAt one_ne_zero)
    have hval : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Subtype.val (γ t)
        (exampleVecField (γ t)) = exampleVecFieldAmbient (γ t).1 := by
      change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        Subtype.val (γ t) (exampleVecField (γ t)) = exampleVecFieldAmbient (γ t).1
      rw [TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (U := puncturedPlaneOpen),
        exampleVecField]
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    rw [hval] at hd
    exact hd
  have hsq : HasDerivAt (fun s ↦ ‖(γ s).1‖ ^ 2)
      (((2 * (γ t).1.ofLp 0) • coordCLM 0 + (2 * (γ t).1.ofLp 1) • coordCLM 1)
        (exampleVecFieldAmbient (γ t).1)) t := by
    simpa only [Function.comp_def] using (hasFDerivAt_norm_sq (γ t).1).comp_hasDerivAt t hγ
  refine hsq.congr_deriv ?_
  dsimp only [γ]
  set y := TauCeti.flowOf exampleVecField t x
  simp only [add_apply, smul_apply, coordCLM_apply, smul_eq_mul,
    exampleVecFieldAmbient_apply_zero, exampleVecFieldAmbient_apply_one, radius]
  have hr2 : ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      (y : EuclideanSpace ℝ (Fin 2)).ofLp 0 ^ 2 + (y : EuclideanSpace ℝ (Fin 2)).ofLp 1 ^ 2 :=
    radius_sq y
  have hr3 : ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 3 =
      ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2 * ‖(y : EuclideanSpace ℝ (Fin 2))‖ := by ring
  nlinarith [norm_nonneg (y : EuclideanSpace ℝ (Fin 2))]

/-- Radial ODE `d/dt (r(Φ_t(x))) = r(Φ_t(x)) (1 - r(Φ_t(x)))` along every maximal trajectory. -/
theorem radius_deriv_flowOf (x : PuncturedPlane) {t : ℝ}
    (ht : (t, x) ∈ TauCeti.flowDomain exampleVecField) :
    HasDerivAt (fun s ↦ radius (TauCeti.flowOf exampleVecField s x))
      (radius (TauCeti.flowOf exampleVecField t x) *
        (1 - radius (TauCeti.flowOf exampleVecField t x))) t := by
  let y := TauCeti.flowOf exampleVecField t x
  have hrpos : 0 < radius y := radius_pos y
  have heq : (fun s ↦ radius (TauCeti.flowOf exampleVecField s x)) =
      fun s ↦ Real.sqrt (radius (TauCeti.flowOf exampleVecField s x) ^ 2) :=
    funext fun s ↦ (Real.sqrt_sq (radius_pos _).le).symm
  rw [heq]
  have h := (radial_sq_deriv_flowOf x ht).sqrt (pow_ne_zero 2 hrpos.ne')
  rw [Real.sqrt_sq hrpos.le] at h
  refine h.congr_deriv ?_
  change 2 * radius y ^ 2 * (1 - radius y) / (2 * radius y) = radius y * (1 - radius y)
  field_simp [hrpos.ne']

private theorem radius_flowOf_bounds (x : PuncturedPlane) {t : ℝ}
    (ht : (t, x) ∈ TauCeti.flowDomain exampleVecField) (ht0 : 0 ≤ t) :
    min (radius x) 1 ≤ radius (TauCeti.flowOf exampleVecField t x) ∧
      radius (TauCeti.flowOf exampleVecField t x) ≤ max (radius x) 1 := by
  let I_x : Set ℝ := {s | (s, x) ∈ TauCeti.flowDomain exampleVecField}
  have hI_ord : I_x.OrdConnected := by
    simpa [I_x, TauCeti.mem_flowDomain] using
      ordConnected_maximalIntegralCurveInterval (v := exampleVecField) (x := x)
  have h0 : (0 : ℝ) ∈ I_x := TauCeti.mem_flowDomain_zero contMDiff1_exampleVecField x
  have hsub : Icc (0 : ℝ) t ⊆ I_x := hI_ord.out h0 ht
  let r : ℝ → ℝ := fun s ↦ radius (TauCeti.flowOf exampleVecField s x)
  have hr_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt r (r s * (1 - r s)) s :=
    fun s hs ↦ radius_deriv_flowOf x (hsub hs)
  have hr_cont : ContinuousOn r (Icc (0 : ℝ) t) :=
    fun s hs ↦ (hr_deriv s hs).continuousAt.continuousWithinAt
  have hr0 : r 0 = radius x := by
    dsimp [r]
    rw [TauCeti.flowOf_zero]
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    set m := min (radius x) 1
    have hm_le_x : m ≤ r 0 := hr0 ▸ min_le_left _ _
    have hm_le_one : m ≤ 1 := min_le_right _ _
    let S := {s ∈ Icc (0 : ℝ) t | m ≤ r s}
    have hS_ne : S.Nonempty := ⟨0, ⟨left_mem_Icc.mpr ht0, hm_le_x⟩⟩
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
    have hS_closed : IsClosed S := hr_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set s₀ := sSup S
    have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hs₀_lt : s₀ < t :=
      lt_of_le_of_ne hs₀_mem.1.2 (fun h ↦ not_lt.mpr (h ▸ hs₀_mem.2) hlt)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope r (fun s ↦ r s * (1 - r s)) hs₀_lt
      (hr_cont.mono (Icc_subset_Icc_left hs₀_mem.1.1))
      (fun s hs ↦ hr_deriv s ⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le⟩)
    have hrc_lt : r c < m := by
      by_contra hge
      push Not at hge
      have hcS : c ∈ S := ⟨⟨hs₀_mem.1.1.trans hc_mem.1.le, hc_mem.2.le⟩, hge⟩
      exact not_lt.mpr (le_csSup hS_bdd hcS) hc_mem.1
    have hrc_pos : 0 < r c := radius_pos _
    have hrc_lt_one : r c < 1 := hrc_lt.trans_le hm_le_one
    have hderiv_pos : 0 < r c * (1 - r c) := mul_pos hrc_pos (sub_pos.mpr hrc_lt_one)
    have hslope_neg : (r t - r s₀) / (t - s₀) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr (hlt.trans_le hs₀_mem.2)) (sub_pos.mpr hs₀_lt)
    linarith
  · by_contra hgt
    push Not at hgt
    set M := max (radius x) 1
    have hx_le_M : r 0 ≤ M := hr0 ▸ le_max_left _ _
    have one_le_M : 1 ≤ M := le_max_right _ _
    let S := {s ∈ Icc (0 : ℝ) t | r s ≤ M}
    have hS_ne : S.Nonempty := ⟨0, ⟨left_mem_Icc.mpr ht0, hx_le_M⟩⟩
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
    have hS_closed : IsClosed S := hr_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set s₀ := sSup S
    have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hs₀_lt : s₀ < t :=
      lt_of_le_of_ne hs₀_mem.1.2 (fun h ↦ not_lt.mpr (h ▸ hs₀_mem.2) hgt)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope r (fun s ↦ r s * (1 - r s)) hs₀_lt
      (hr_cont.mono (Icc_subset_Icc_left hs₀_mem.1.1))
      (fun s hs ↦ hr_deriv s ⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le⟩)
    have hrc_gt : M < r c := by
      by_contra hle
      push Not at hle
      have hcS : c ∈ S := ⟨⟨hs₀_mem.1.1.trans hc_mem.1.le, hc_mem.2.le⟩, hle⟩
      exact not_lt.mpr (le_csSup hS_bdd hcS) hc_mem.1
    have hrc_pos : 0 < r c := radius_pos _
    have hone_lt_rc : 1 < r c := one_le_M.trans_lt hrc_gt
    have hderiv_neg : r c * (1 - r c) < 0 := mul_neg_of_pos_of_neg hrc_pos (sub_neg.mpr hone_lt_rc)
    have hslope_pos : 0 < (r t - r s₀) / (t - s₀) :=
      div_pos (sub_pos.mpr (hs₀_mem.2.trans_lt hgt)) (sub_pos.mpr hs₀_lt)
    linarith

/-- Forward completeness of `exampleVecField` on `PuncturedPlane`: every trajectory exists for all
`t ≥ 0`. -/
theorem forwardComplete_exampleVecField (x : PuncturedPlane) {t : ℝ} (ht : 0 ≤ t) :
    (t, x) ∈ TauCeti.flowDomain exampleVecField := by
  let r₁ := min (radius x) 1
  let r₂ := max (radius x) 1
  have hr₁_pos : 0 < r₁ := lt_min (radius_pos x) zero_lt_one
  let K : Set PuncturedPlane := {y : PuncturedPlane | r₁ ≤ radius y ∧ radius y ≤ r₂}
  have hK_img : Subtype.val '' K =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ ∩
        {z : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖z‖} := by
    ext z
    simp only [mem_image, K, mem_ofPred_eq, dist_zero_right,
      Metric.mem_closedBall, mem_inter_iff, radius]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨hy2, hy1⟩
    · rintro ⟨hz2, hz1⟩
      have hzne : z ≠ 0 := norm_pos_iff.mp (hr₁_pos.trans_le hz1)
      exact ⟨⟨z, hzne⟩, ⟨hz1, hz2⟩, rfl⟩
  have hK_compact : IsCompact K := by
    rw [Subtype.isCompact_iff, hK_img]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hmaps : MapsTo (maximalIntegralCurve exampleVecField x)
      (maximalIntegralCurveInterval exampleVecField x ∩ Ici 0) K := by
    intro s hs
    have hs_dom : (s, x) ∈ TauCeti.flowDomain exampleVecField := TauCeti.mem_flowDomain.mpr hs.1
    simpa only [K, mem_ofPred_eq, TauCeti.flowOf_apply] using
      radius_flowOf_bounds x hs_dom hs.2
  rw [TauCeti.mem_flowDomain]
  exact Ici_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo
    contMDiff1_exampleVecField hK_compact hmaps ht

/-- Positive invariance of the compact annulus `exampleAnnulus` under `exampleVecField`. -/
theorem exampleAnnulus_posInvariant {x : PuncturedPlane} (hx : x ∈ exampleAnnulus)
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.flowOf exampleVecField t x ∈ exampleAnnulus := by
  have hdom : (t, x) ∈ TauCeti.flowDomain exampleVecField := forwardComplete_exampleVecField x ht
  obtain ⟨hlow, hhigh⟩ := radius_flowOf_bounds x hdom ht
  refine ⟨?_, ?_⟩
  · exact (le_min hx.1 (by norm_num)).trans hlow
  · exact hhigh.trans (max_le hx.2 (by norm_num))

/-- Positive invariance of the open tubular neighborhood `exampleTube` under `exampleVecField`. -/
theorem exampleTube_posInvariant {x : PuncturedPlane} (hx : x ∈ exampleTube)
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.flowOf exampleVecField t x ∈ exampleTube := by
  have hdom : (t, x) ∈ TauCeti.flowDomain exampleVecField := forwardComplete_exampleVecField x ht
  obtain ⟨hlow, hhigh⟩ := radius_flowOf_bounds x hdom ht
  refine ⟨?_, ?_⟩
  · exact (lt_min hx.1 (by norm_num)).trans_le hlow
  · exact hhigh.trans_lt (max_lt hx.2 (by norm_num))

end VectorFieldAndFlow

section DivergenceAndBasis

private theorem hasFDerivAt_exampleVecFieldAmbient_zero {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ≠ 0) :
    HasFDerivAt (fun z ↦ (exampleVecFieldAmbient z).ofLp 0)
      ((1 - ‖y‖ - y.ofLp 0 ^ 2 / ‖y‖ + 3 * y.ofLp 0 * y.ofLp 1 ^ 2 / ‖y‖ ^ 3) • coordCLM 0 +
        (-y.ofLp 0 * y.ofLp 1 / ‖y‖ - 4 - 6 * y.ofLp 1 / ‖y‖ +
          3 * y.ofLp 1 ^ 3 / ‖y‖ ^ 3) • coordCLM 1) y := by
  have hr := hasFDerivAt_norm_ambient hy
  have h0 := hasFDerivAt_coord 0 y
  have h1 := hasFDerivAt_coord 1 y
  have hnorm_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hinv := (hasDerivAt_inv hnorm_ne).comp_hasFDerivAt y hr
  have hsin := h1.mul hinv
  have hc0 := ((hasFDerivAt_const (1 : ℝ) y).sub hr).mul h0 |>.sub
    (((hasFDerivAt_const (4 : ℝ) y).add (hsin.const_mul 3)).mul h1)
  refine hc0.congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    Function.comp_apply, coordCLM_apply, smul_eq_mul, zero_apply]
  field_simp [hnorm_ne]
  ring

private theorem hasFDerivAt_exampleVecFieldAmbient_one {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ≠ 0) :
    HasFDerivAt (fun z ↦ (exampleVecFieldAmbient z).ofLp 1)
      ((-y.ofLp 0 * y.ofLp 1 / ‖y‖ + 4 + 3 * y.ofLp 1 / ‖y‖ -
          3 * y.ofLp 0 ^ 2 * y.ofLp 1 / ‖y‖ ^ 3) • coordCLM 0 +
        (1 - ‖y‖ - y.ofLp 1 ^ 2 / ‖y‖ + 3 * y.ofLp 0 / ‖y‖ -
          3 * y.ofLp 0 * y.ofLp 1 ^ 2 / ‖y‖ ^ 3) • coordCLM 1) y := by
  have hr := hasFDerivAt_norm_ambient hy
  have h0 := hasFDerivAt_coord 0 y
  have h1 := hasFDerivAt_coord 1 y
  have hnorm_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hinv := (hasDerivAt_inv hnorm_ne).comp_hasFDerivAt y hr
  have hsin := h1.mul hinv
  have hc1 := ((hasFDerivAt_const (1 : ℝ) y).sub hr).mul h1 |>.add
    (((hasFDerivAt_const (4 : ℝ) y).add (hsin.const_mul 3)).mul h0)
  refine hc1.congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    Function.comp_apply, coordCLM_apply, smul_eq_mul, zero_apply]
  field_simp [hnorm_ne]
  ring

private theorem trace_clm_fin_two (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) L.toLinearMap =
      (L (EuclideanSpace.single 0 1)).ofLp 0 + (L (EuclideanSpace.single 1 1)).ofLp 1 := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ),
    Fin.sum_univ_two]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- Closed-form Euclidean divergence of `exampleVecField`:
`div f(x) = 2 - 3 r(x) + 3 cos ϑ(x)`. -/
theorem baseDiv_exampleVecField (x : PuncturedPlane) :
    baseDiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) exampleVecField x =
      2 - 3 * radius x + 3 * cosTheta x := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hiso : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E)
      (Subtype.val : PuncturedPlane → E) :=
    { contMDiff := contMDiff_subtype_val
      isInvertible_mfderiv := fun z ↦
        ⟨TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) z,
          (TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, E))
            (U := puncturedPlaneOpen) z).symm⟩
      inner_mfderiv := fun z v w ↦ by
        rw [TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, E))
          (U := puncturedPlaneOpen) z, TauCeti.Manifold.inner_tangentSpace_open]
        rfl }
  have hamb_diff : DifferentiableAt ℝ exampleVecFieldAmbient x.1 :=
    (contDiffAt_exampleVecFieldAmbient x.2).differentiableAt (by simp)
  have hamb_mdiff : MDiffAt (T% exampleVecFieldSectionE) x.1 :=
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (V := exampleVecFieldSectionE)).mpr
      hamb_diff
  have hconj :
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) PuncturedPlane
        exampleVecField x).toLinearMap =
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).symm.toLinearEquiv.conj
          (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E
            exampleVecFieldSectionE x.1).toLinearMap := by
    ext v
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).injective
    have hm := hiso.mfderiv_leviCivitaConnection_mpullback hamb_mdiff v
    rw [← exampleVecField_eq_mpullback,
      TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, E)) (U := puncturedPlaneOpen)] at hm
    change (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x)
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) PuncturedPlane exampleVecField x v) =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x)
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).symm
          ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E exampleVecFieldSectionE x.1)
            ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x) v)))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hm
  have hdiv_eq : baseDiv (I := 𝓘(ℝ, E)) exampleVecField x =
      LinearMap.trace ℝ E (fderiv ℝ exampleVecFieldAmbient x.1).toLinearMap := by
    rw [baseDiv_def, TauCeti.Manifold.divergence_def, hconj, LinearMap.trace_conj',
      ← TauCeti.Manifold.divergence_def]
    exact TauCeti.Manifold.divergence_eq_trace_fderiv_model_space hamb_diff
  rw [hdiv_eq, trace_clm_fin_two]
  have hd0 : fderiv ℝ (fun z ↦ (exampleVecFieldAmbient z).ofLp 0) x.1 =
      (coordCLM 0).comp (fderiv ℝ exampleVecFieldAmbient x.1) :=
    ((hasFDerivAt_coord 0 (exampleVecFieldAmbient x.1)).comp x.1 hamb_diff.hasFDerivAt).fderiv
  have hd1 : fderiv ℝ (fun z ↦ (exampleVecFieldAmbient z).ofLp 1) x.1 =
      (coordCLM 1).comp (fderiv ℝ exampleVecFieldAmbient x.1) :=
    ((hasFDerivAt_coord 1 (exampleVecFieldAmbient x.1)).comp x.1 hamb_diff.hasFDerivAt).fderiv
  have hv0 : (fderiv ℝ exampleVecFieldAmbient x.1 (EuclideanSpace.single 0 1)).ofLp 0 =
      1 - radius x - x.1.ofLp 0 ^ 2 / radius x +
        3 * x.1.ofLp 0 * x.1.ofLp 1 ^ 2 / radius x ^ 3 := by
    have h := DFunLike.congr_fun
      (hd0.symm.trans (hasFDerivAt_exampleVecFieldAmbient_zero x.2).fderiv)
      (EuclideanSpace.single 0 1)
    simpa [coordCLM_apply, EuclideanSpace.single, radius] using h
  have hv1 : (fderiv ℝ exampleVecFieldAmbient x.1 (EuclideanSpace.single 1 1)).ofLp 1 =
      1 - radius x - x.1.ofLp 1 ^ 2 / radius x + 3 * x.1.ofLp 0 / radius x -
        3 * x.1.ofLp 0 * x.1.ofLp 1 ^ 2 / radius x ^ 3 := by
    have h := DFunLike.congr_fun
      (hd1.symm.trans (hasFDerivAt_exampleVecFieldAmbient_one x.2).fderiv)
      (EuclideanSpace.single 1 1)
    simpa [coordCLM_apply, EuclideanSpace.single, radius] using h
  rw [hv0, hv1]
  have hr : radius x ≠ 0 := radius_ne_zero x
  have hsq : x.1.ofLp 0 ^ 2 + x.1.ofLp 1 ^ 2 = radius x ^ 2 := (radius_sq x).symm
  simp only [cosTheta]
  calc
    1 - radius x - x.1.ofLp 0 ^ 2 / radius x +
        3 * x.1.ofLp 0 * x.1.ofLp 1 ^ 2 / radius x ^ 3 +
      (1 - radius x - x.1.ofLp 1 ^ 2 / radius x + 3 * x.1.ofLp 0 / radius x -
        3 * x.1.ofLp 0 * x.1.ofLp 1 ^ 2 / radius x ^ 3)
      = 2 - 2 * radius x - (x.1.ofLp 0 ^ 2 + x.1.ofLp 1 ^ 2) / radius x +
          3 * (x.1.ofLp 0 / radius x) := by ring
    _ = 2 - 2 * radius x - radius x ^ 2 / radius x + 3 * (x.1.ofLp 0 / radius x) := by rw [hsq]
    _ = 2 - 3 * radius x + 3 * (x.1.ofLp 0 / radius x) := by
          field_simp [hr]
          ring

/-- Maximum of the baseline Euclidean divergence on `exampleAnnulus`: `sup_K div f = 3.05 > 0`. -/
theorem sSup_baseDiv_exampleAnnulus :
    sSup (baseDiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) exampleVecField '' exampleAnnulus) =
      305 / 100 := by
  let x₀ := ofPolar (65 / 100) 0 (by norm_num)
  have hx₀ : x₀ ∈ exampleAnnulus := by
    simp only [exampleAnnulus, mem_ofPred_eq, x₀, radius_ofPolar]
    constructor <;> norm_num
  have hval₀ : baseDiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) exampleVecField x₀ = 305 / 100 := by
    rw [baseDiv_exampleVecField]
    simp only [x₀, radius_ofPolar, cosTheta_ofPolar, Real.cos_zero]
    norm_num
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, mem_image_of_mem _ hx₀⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [baseDiv_exampleVecField]
    linarith [hx.1, cosTheta_le_one x]
  · rw [← hval₀]
    refine le_csSup ?_ (mem_image_of_mem _ hx₀)
    refine ⟨305 / 100, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [baseDiv_exampleVecField]
    linarith [hx.1, cosTheta_le_one x]

theorem sSup_baseDiv_exampleAnnulus_pos :
    0 < sSup (baseDiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) exampleVecField '' exampleAnnulus) := by
  rw [sSup_baseDiv_exampleAnnulus]
  norm_num

/-- Two-dimensional log-affine basis:
`ψ₁(x) = -ln(4 + 3 sin ϑ)` and `ψ₂(x) = ln r`. -/
def exampleBasis (x : PuncturedPlane) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.log (4 + 3 * sinTheta x), Real.log (radius x)]

theorem exampleBasis_def (x : PuncturedPlane) :
    exampleBasis x = WithLp.toLp 2 ![-Real.log (4 + 3 * sinTheta x), Real.log (radius x)] := by rfl

private theorem hasFDerivAt_exampleBasisAmbient (x : PuncturedPlane) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![-Real.log (4 + 3 * (z.ofLp 1 / ‖z‖)), Real.log ‖z‖])
      ((-((4 + 3 * (x.1.ofLp 1 / ‖x.1‖))⁻¹ • (3 : ℝ) •
          (x.1.ofLp 1 • -(radius x ^ 2)⁻¹ • (((x.1.ofLp 0 / ‖x.1‖) • coordCLM 0 +
            (x.1.ofLp 1 / ‖x.1‖) • coordCLM 1)) +
            ‖x.1‖⁻¹ • coordCLM 1))).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (‖x.1‖⁻¹ • (((x.1.ofLp 0 / ‖x.1‖) • coordCLM 0 +
          (x.1.ofLp 1 / ‖x.1‖) • coordCLM 1))).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      x.1 := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hr_ne : radius x ≠ 0 := radius_ne_zero x
  have h43_pos : 0 < 4 + 3 * sinTheta x := four_add_three_mul_sinTheta_pos x
  have hr_fderiv := hasFDerivAt_norm_ambient x.2
  have h1_fderiv := hasFDerivAt_coord 1 x.1
  have hinv_fderiv := (hasDerivAt_inv hr_ne).comp_hasFDerivAt x.1 hr_fderiv
  have hsin_fderiv := h1_fderiv.mul hinv_fderiv
  have harg_fderiv := (hsin_fderiv.const_mul 3).const_add 4
  have hψ₁_fderiv := (harg_fderiv.log h43_pos.ne').neg
  have hψ₂_fderiv := hr_fderiv.log hr_ne
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₀ : e₀ = WithLp.toLp 2 ![1, 0] := by ext i; fin_cases i <;> rfl
  have he₁ : e₁ = WithLp.toLp 2 ![0, 1] := by ext i; fin_cases i <;> rfl
  have hG_fderiv_raw := (hψ₁_fderiv.smul_const e₀).add (hψ₂_fderiv.smul_const e₁)
  refine hG_fderiv_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [he₀, he₁]
  ext i
  dsimp only
  simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Function.comp_apply, div_eq_mul_inv]
  fin_cases i
  · dsimp only
    change -Real.log (4 + 3 * (z.ofLp 1 * ‖z‖⁻¹)) =
      (-Real.log (4 + 3 * (z.ofLp 1 * ‖z‖⁻¹))) * 1 + Real.log ‖z‖ * 0
    ring
  · dsimp only
    change Real.log ‖z‖ =
      (-Real.log (4 + 3 * (z.ofLp 1 * ‖z‖⁻¹))) * 0 + Real.log ‖z‖ * 1
    ring

/-- Lie derivative vector `b(x) = L_f ψ(x) = (-3 cos ϑ, 1 - r)ᵀ` along `exampleVecField`. -/
theorem baseLie_exampleBasis (x : PuncturedPlane) :
    baseLie (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) exampleVecField exampleBasis x =
      WithLp.toLp 2 ![-3 * cosTheta x, 1 - radius x] := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hr_ne : radius x ≠ 0 := radius_ne_zero x
  have h43_pos : 0 < 4 + 3 * sinTheta x := four_add_three_mul_sinTheta_pos x
  have he₀ : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> rfl
  have he₁ : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> rfl
  have hcomp : exampleBasis =
      (fun z : E ↦ WithLp.toLp 2 ![-Real.log (4 + 3 * (z.ofLp 1 / ‖z‖)), Real.log ‖z‖]) ∘
        (Subtype.val : PuncturedPlane → E) := by
    ext y; rfl
  have hG_fderiv := hasFDerivAt_exampleBasisAmbient x
  have hm : HasMFDerivAt 𝓘(ℝ, E) (𝓡 2) exampleBasis x
      (((-((4 + 3 * (x.1.ofLp 1 / ‖x.1‖))⁻¹ •
              (3 : ℝ) • (x.1.ofLp 1 • (-(radius x ^ 2)⁻¹ •
                ((x.1.ofLp 0 / ‖x.1‖) • coordCLM 0 + (x.1.ofLp 1 / ‖x.1‖) • coordCLM 1)) +
                ‖x.1‖⁻¹ • coordCLM 1))).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (‖x.1‖⁻¹ • ((x.1.ofLp 0 / ‖x.1‖) • coordCLM 0 +
          (x.1.ofLp 1 / ‖x.1‖) • coordCLM 1)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) ∘SL
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : PuncturedPlane → E) x) := by
    rw [hcomp]
    exact hG_fderiv.hasMFDerivAt.comp x
      ((contMDiff_subtype_val (U := puncturedPlaneOpen)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  rw [baseLie_def, mvfderiv, hm.mfderiv,
    TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, E)) (U := puncturedPlaneOpen) x,
    exampleVecField, ContinuousLinearMap.comp_apply]
  erw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).apply_symm_apply]
  rw [he₀, he₁]
  suffices h :
      ((-((4 + 3 * (x.1.ofLp 1 / ‖x.1‖))⁻¹ •
            (3 : ℝ) • (x.1.ofLp 1 • (-(radius x ^ 2)⁻¹ •
              ((x.1.ofLp 0 / ‖x.1‖) • coordCLM 0 + (x.1.ofLp 1 / ‖x.1‖) • coordCLM 1)) +
              ‖x.1‖⁻¹ • coordCLM 1))).smulRight !₂[(1 : ℝ), 0] +
        (‖x.1‖⁻¹ • ((x.1.ofLp 0 / ‖x.1‖) • coordCLM 0 +
          (x.1.ofLp 1 / ‖x.1‖) • coordCLM 1)).smulRight !₂[(0 : ℝ), 1])
      (exampleVecFieldAmbient x.1) = WithLp.toLp 2 ![-3 * cosTheta x, 1 - radius x] from h
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    neg_apply, smul_eq_mul, div_eq_mul_inv, coordCLM_apply, exampleVecFieldAmbient_apply_zero,
    exampleVecFieldAmbient_apply_one, radius, cosTheta]
  have hsq : x.1.ofLp 0 ^ 2 + x.1.ofLp 1 ^ 2 = ‖x.1‖ ^ 2 := (radius_sq x).symm
  set r : ℝ := ‖x.1‖
  set u : ℝ := x.1.ofLp 0
  set v : ℝ := x.1.ofLp 1
  set c : ℝ := 4 + 3 * (v * r⁻¹)
  have hr_ne' : r ≠ 0 := hr_ne
  have h43' : c ≠ 0 := by
    simpa [c, v, r, sinTheta, radius, div_eq_mul_inv] using h43_pos.ne'
  have hu2 : u ^ 2 = r ^ 2 - v ^ 2 := by linarith [hsq]
  ext i
  rcases i with ⟨_ | _ | n, hn⟩
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (![1, 0] : Fin 2 → ℝ) ⟨0, hn⟩ = 1 from rfl,
      show (![0, 1] : Fin 2 → ℝ) ⟨0, hn⟩ = 0 from rfl,
      show (![-3 * (u * r⁻¹), 1 - r] : Fin 2 → ℝ) ⟨0, hn⟩ = -3 * (u * r⁻¹) from rfl]
    field_simp [hr_ne', h43']
    ring_nf
    rw [hu2]
    ring
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (![1, 0] : Fin 2 → ℝ) ⟨0 + 1, hn⟩ = 0 from rfl,
      show (![0, 1] : Fin 2 → ℝ) ⟨0 + 1, hn⟩ = 1 from rfl,
      show (![-3 * (u * r⁻¹), 1 - r] : Fin 2 → ℝ) ⟨0 + 1, hn⟩ = 1 - r from rfl]
    field_simp [hr_ne']
    ring_nf
    rw [hu2]
    ring
  · omega

/-- Closed-form density divergence:
`D_θ f(x) = 2 - 3 r + 3(1 - θ₁) cos ϑ + θ₂(1 - r)`. -/
theorem densityDiv_example (θ : EuclideanSpace ℝ (Fin 2)) (x : PuncturedPlane) :
    densityDiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) exampleVecField exampleBasis θ x =
      2 - 3 * radius x + 3 * (1 - θ.ofLp 0) * cosTheta x + θ.ofLp 1 * (1 - radius x) := by
  rw [densityDiv_def, baseDiv_exampleVecField, baseLie_exampleBasis]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

end DivergenceAndBasis

section MarginOptimizerAndConditioning

/-- Closed-form contraction margin on `exampleAnnulus`:
`q_K(θ) = 1 - 3 |θ₁ - 1| - 0.35 |θ₂ + 3|`. -/
theorem contractionMargin_example (θ : EuclideanSpace ℝ (Fin 2)) :
    contractionMargin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      exampleVecField exampleBasis exampleAnnulus θ =
      1 - 3 * |θ.ofLp 0 - 1| - (35 / 100) * |θ.ofLp 1 + 3| := by
  let r_att : ℝ := if θ.ofLp 1 + 3 ≤ 0 then 135 / 100 else 65 / 100
  let ϑ_att : ℝ := if θ.ofLp 0 ≤ 1 then 0 else Real.pi
  have hr_att_pos : 0 < r_att := by
    dsimp [r_att]
    split_ifs <;> norm_num
  let x_att := ofPolar r_att ϑ_att hr_att_pos
  have hx_att : x_att ∈ exampleAnnulus := by
    simp only [exampleAnnulus, mem_ofPred_eq, x_att, radius_ofPolar, r_att]
    split_ifs <;> constructor <;> norm_num
  have hval_att :
      -densityDiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) exampleVecField exampleBasis θ x_att =
        1 - 3 * |θ.ofLp 0 - 1| - (35 / 100) * |θ.ofLp 1 + 3| := by
    rw [densityDiv_example]
    simp only [x_att, radius_ofPolar, cosTheta_ofPolar, r_att, ϑ_att]
    split_ifs with h1 h0 h0'
    · simp only [Real.cos_zero, abs_of_nonpos h1, abs_of_nonpos (sub_nonpos.mpr h0)]
      ring
    · simp only [Real.cos_pi, abs_of_nonpos h1, abs_of_pos (sub_pos.mpr (not_le.mp h0))]
      ring
    · simp only [Real.cos_zero, abs_of_pos (not_le.mp h1), abs_of_nonpos (sub_nonpos.mpr h0')]
      ring
    · simp only [Real.cos_pi, abs_of_pos (not_le.mp h1),
        abs_of_pos (sub_pos.mpr (not_le.mp h0'))]
      ring
  have hpoint : ∀ x ∈ exampleAnnulus,
      1 - 3 * |θ.ofLp 0 - 1| - (35 / 100) * |θ.ofLp 1 + 3| ≤
        -densityDiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) exampleVecField exampleBasis θ x := by
    intro x hx
    rw [densityDiv_example]
    have hang : -3 * |θ.ofLp 0 - 1| ≤ 3 * (θ.ofLp 0 - 1) * cosTheta x := by
      rcases le_total (θ.ofLp 0) 1 with h0 | h0
      · rw [abs_of_nonpos (sub_nonpos.mpr h0)]
        nlinarith [cosTheta_le_one x]
      · rw [abs_of_nonneg (sub_nonneg.mpr h0)]
        nlinarith [neg_one_le_cosTheta x]
    have hrad : 1 - (35 / 100) * |θ.ofLp 1 + 3| ≤
        3 * radius x - 2 + θ.ofLp 1 * (radius x - 1) := by
      rcases le_total (θ.ofLp 1 + 3) 0 with h1 | h1
      · rw [abs_of_nonpos h1]
        nlinarith [hx.2]
      · rw [abs_of_nonneg h1]
        nlinarith [hx.1]
    linarith
  refine le_antisymm ?_ ?_
  · rw [contractionMargin_def, ← hval_att]
    refine csInf_le ?_ (mem_image_of_mem _ hx_att)
    refine ⟨1 - 3 * |θ.ofLp 0 - 1| - (35 / 100) * |θ.ofLp 1 + 3|, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hpoint x hx
  · rw [contractionMargin_def]
    refine le_csInf ⟨_, mem_image_of_mem _ hx_att⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hpoint x hx

/-- The optimal parameter `θ* = (1, -3)ᵀ` achieves `q_K(θ*) = 1`. -/
theorem contractionMargin_exampleOptTheta :
    contractionMargin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      exampleVecField exampleBasis exampleAnnulus exampleOptTheta = 1 := by
  rw [contractionMargin_example]
  simp only [exampleOptTheta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Unique constrained optimality of `θ* = (1, -3)ᵀ` on
`Θ = [0, 2] × [-4, 0]`. -/
theorem unique_optimizer_example :
    exampleOptTheta ∈ exampleThetaSet ∧
      contractionMargin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        exampleVecField exampleBasis exampleAnnulus exampleOptTheta = 1 ∧
      ∀ θ ∈ exampleThetaSet, θ ≠ exampleOptTheta →
        contractionMargin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          exampleVecField exampleBasis exampleAnnulus θ < 1 := by
  refine ⟨?_, contractionMargin_exampleOptTheta, ?_⟩
  · simp only [exampleThetaSet, exampleOptTheta, mem_ofPred_eq, mem_Icc, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · intro θ _ hne
    rw [contractionMargin_example]
    have hne' : θ.ofLp 0 ≠ 1 ∨ θ.ofLp 1 ≠ -3 := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      fin_cases i
      · exact hall.1
      · exact hall.2
    rcases hne' with h0 | h1
    · have ha0 : 0 < |θ.ofLp 0 - 1| := abs_pos.mpr (sub_ne_zero.mpr h0)
      have ha1 : 0 ≤ |θ.ofLp 1 + 3| := abs_nonneg _
      linarith
    · have ha0 : 0 ≤ |θ.ofLp 0 - 1| := abs_nonneg _
      have ha1 : 0 < |θ.ofLp 1 + 3| := abs_pos.mpr (by intro h; exact h1 (by linarith))
      linarith

/-- Constant density divergence: `D_{θ*} f ≡ -1` on
`exampleAnnulus`. -/
theorem densityDiv_example_opt :
    ∀ x ∈ exampleAnnulus,
      densityDiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        exampleVecField exampleBasis exampleOptTheta x = -1 := by
  intro x _
  rw [densityDiv_example]
  simp only [exampleOptTheta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma isCompact_exampleAnnulus : IsCompact exampleAnnulus := by
  let E := EuclideanSpace ℝ (Fin 2)
  have himg : Subtype.val '' exampleAnnulus =
      Metric.closedBall (0 : E) (135 / 100) ∩ {z : E | 65 / 100 ≤ ‖z‖} := by
    ext z
    simp only [mem_image, exampleAnnulus, mem_ofPred_eq, dist_zero_right,
      Metric.mem_closedBall, mem_inter_iff, radius]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨hy2, hy1⟩
    · rintro ⟨hz2, hz1⟩
      have hzne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz1)
      exact ⟨⟨z, hzne⟩, ⟨hz1, hz2⟩, rfl⟩
  rw [Subtype.isCompact_iff, himg]
  exact (isCompact_closedBall (0 : E) (135 / 100)).inter_right
    (isClosed_le continuous_const continuous_norm)

private lemma isOpen_exampleTube : IsOpen exampleTube := by
  have hrad : Continuous radius := continuous_norm.comp continuous_subtype_val
  have heq : exampleTube = radius ⁻¹' Set.Ioo (65 / 100) (135 / 100) := rfl
  rw [heq]
  exact isOpen_Ioo.preimage hrad

private lemma contMDiff1_exampleBasis :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 exampleBasis := by
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦
    WithLp.toLp 2 ![-Real.log (4 + 3 * (z.ofLp 1 / ‖z‖)), Real.log ‖z‖]
  have hcomp : exampleBasis = G ∘ (Subtype.val : PuncturedPlane → EuclideanSpace ℝ (Fin 2)) := rfl
  rw [hcomp]
  intro x
  have hr : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) x.1 :=
    (contDiffAt_norm_ambient x.2).of_le le_top
  have h1 : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) x.1 :=
    (coordCLM 1).contDiff.contDiffAt
  have hnorm_ne : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
  have hsin : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1 / ‖z‖) x.1 :=
    h1.div hr hnorm_ne
  have h43_ne : 4 + 3 * (x.1.ofLp 1 / ‖x.1‖) ≠ 0 := by
    simpa [sinTheta, radius] using (four_add_three_mul_sinTheta_pos x).ne'
  have hψ1 : ContDiffAt ℝ 1
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ -Real.log (4 + 3 * (z.ofLp 1 / ‖z‖))) x.1 :=
    ((contDiffAt_const.add (contDiffAt_const.mul hsin)).log h43_ne).neg
  have hψ2 : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖z‖) x.1 :=
    hr.log hnorm_ne
  have hG_eq : G = fun z : EuclideanSpace ℝ (Fin 2) ↦
      (-Real.log (4 + 3 * (z.ofLp 1 / ‖z‖))) • EuclideanSpace.single 0 1 +
        (Real.log ‖z‖) • EuclideanSpace.single 1 1 := by
    funext z
    ext i
    fin_cases i <;> simp [G, EuclideanSpace.single]
  have hG_contDiff : ContDiffAt ℝ 1 G x.1 := by
    rw [hG_eq]
    exact (hψ1.smul contDiffAt_const).add (hψ2.smul contDiffAt_const)
  exact hG_contDiff.contMDiffAt.comp x
    ((contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (U := puncturedPlaneOpen)).contMDiffAt)

/-- Exponential weighted phase-volume contraction on `exampleAnnulus` at `θ*`:
`μ_{θ*}(Φ_t(D)) ≤ e^{-t} μ_{θ*}(D)` for every measurable `D ⊆ exampleAnnulus` and `t ≥ 0`
(instantiated from Theorem 2, `weightedVolume_flowOf_le_exp_mul`). -/
theorem weightedVolume_example_opt {D : Set PuncturedPlane} (hD : MeasurableSet D)
    (hDK : D ⊆ exampleAnnulus) {t : ℝ} (ht : 0 ≤ t) :
    weightedVolume (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        exampleBasis exampleOptTheta (TauCeti.flowOf exampleVecField t '' D) ≤
      Real.exp (-t) *
        weightedVolume (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          exampleBasis exampleOptTheta D := by
  simpa using weightedVolume_flowOf_le_exp_mul
    contMDiff1_exampleVecField
    (fun _ x hs ↦ forwardComplete_exampleVecField x hs)
    contMDiff1_exampleBasis
    exampleOptTheta
    isCompact_exampleAnnulus
    (fun _ _ hs hx ↦ exampleAnnulus_posInvariant hx hs)
    1
    (fun x hx ↦ (densityDiv_example_opt x hx).le)
    hD hDK ht

/-- Closed-form optimal density `ρ_{θ*}(x) = ((4 + 3 sin ϑ) r³)⁻¹`. -/
theorem density_exampleOptTheta (x : PuncturedPlane) :
    density exampleBasis exampleOptTheta x = 1 / ((4 + 3 * sinTheta x) * radius x ^ 3) := by
  have h43 := four_add_three_mul_sinTheta_pos x
  have hr := radius_pos x
  rw [density_def]
  simp only [exampleOptTheta, exampleBasis, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have harg : -Real.log (4 + 3 * sinTheta x) * 1 + Real.log (radius x) * -3 =
      -Real.log (4 + 3 * sinTheta x) + Real.log (radius x) * (-3 : ℝ) := by ring
  rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log h43,
    Real.exp_mul, Real.exp_log hr, Real.rpow_neg hr.le]
  norm_cast
  field_simp [h43.ne', hr.ne']

/-- Exact conditioning number of `ρ_{θ*}` on `exampleAnnulus`:
`(max_K ρ_{θ*}) / (min_K ρ_{θ*}) = 7 (135 / 65)³`. -/
theorem conditioning_example_opt :
    sSup (density exampleBasis exampleOptTheta '' exampleAnnulus) /
      sInf (density exampleBasis exampleOptTheta '' exampleAnnulus) =
      7 * (135 / 65) ^ 3 := by
  let x_max := ofPolar (65 / 100) (-Real.pi / 2) (by norm_num)
  let x_min := ofPolar (135 / 100) (Real.pi / 2) (by norm_num)
  have hx_max : x_max ∈ exampleAnnulus := by
    simp only [exampleAnnulus, mem_ofPred_eq, x_max, radius_ofPolar]
    constructor <;> norm_num
  have hx_min : x_min ∈ exampleAnnulus := by
    simp only [exampleAnnulus, mem_ofPred_eq, x_min, radius_ofPolar]
    constructor <;> norm_num
  have hval_max : density exampleBasis exampleOptTheta x_max = 1 / (65 / 100 : ℝ) ^ 3 := by
    rw [density_exampleOptTheta]
    simp only [x_max, radius_ofPolar, sinTheta_ofPolar]
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  have hval_min : density exampleBasis exampleOptTheta x_min =
      1 / (7 * (135 / 100 : ℝ) ^ 3) := by
    rw [density_exampleOptTheta]
    simp only [x_min, radius_ofPolar, sinTheta_ofPolar, Real.sin_pi_div_two]
    norm_num
  have hsup : sSup (density exampleBasis exampleOptTheta '' exampleAnnulus) =
      1 / (65 / 100 : ℝ) ^ 3 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, mem_image_of_mem _ hx_max⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have h43 := four_add_three_mul_sinTheta_pos x
      have hr := radius_pos x
      rw [density_exampleOptTheta]
      have hden : (65 / 100 : ℝ) ^ 3 ≤ (4 + 3 * sinTheta x) * radius x ^ 3 := by
        calc (65 / 100 : ℝ) ^ 3 = 1 * (65 / 100 : ℝ) ^ 3 := (one_mul _).symm
          _ ≤ (4 + 3 * sinTheta x) * radius x ^ 3 :=
              mul_le_mul (one_le_four_add_three_mul_sinTheta x)
                (pow_le_pow_left₀ (by norm_num) hx.1 3) (by positivity) (by positivity)
      exact one_div_le_one_div_of_le (by positivity) hden
    · rw [← hval_max]
      refine le_csSup ?_ (mem_image_of_mem _ hx_max)
      refine ⟨1 / (65 / 100 : ℝ) ^ 3, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h43 := four_add_three_mul_sinTheta_pos x
      have hr := radius_pos x
      rw [density_exampleOptTheta]
      have hden : (65 / 100 : ℝ) ^ 3 ≤ (4 + 3 * sinTheta x) * radius x ^ 3 := by
        calc (65 / 100 : ℝ) ^ 3 = 1 * (65 / 100 : ℝ) ^ 3 := (one_mul _).symm
          _ ≤ (4 + 3 * sinTheta x) * radius x ^ 3 :=
              mul_le_mul (one_le_four_add_three_mul_sinTheta x)
                (pow_le_pow_left₀ (by norm_num) hx.1 3) (by positivity) (by positivity)
      exact one_div_le_one_div_of_le (by positivity) hden
  have hinf : sInf (density exampleBasis exampleOptTheta '' exampleAnnulus) =
      1 / (7 * (135 / 100 : ℝ) ^ 3) := by
    refine le_antisymm ?_ ?_
    · rw [← hval_min]
      refine csInf_le ?_ (mem_image_of_mem _ hx_min)
      refine ⟨0, ?_⟩
      rintro _ ⟨x, _, rfl⟩
      exact (density_pos _ _ _).le
    · refine le_csInf ⟨_, mem_image_of_mem _ hx_min⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have h43 := four_add_three_mul_sinTheta_pos x
      have hr := radius_pos x
      rw [density_exampleOptTheta]
      have hden : (4 + 3 * sinTheta x) * radius x ^ 3 ≤ 7 * (135 / 100 : ℝ) ^ 3 :=
        mul_le_mul (four_add_three_mul_sinTheta_le_seven x)
          (pow_le_pow_left₀ hr.le hx.2 3) (by positivity) (by positivity)
      exact one_div_le_one_div_of_le (by positivity) hden
  rw [hsup, hinf]
  norm_num

/-- Single-basis failure: setting `θ₂ = 0` yields
`q_K(θ₁, 0) = -0.05 - 3 |θ₁ - 1| < 0` for all `θ₁ ∈ [0, 2]`. -/
theorem single_basis_failure_example {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) 2) :
    contractionMargin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        exampleVecField exampleBasis exampleAnnulus (WithLp.toLp 2 ![θ₁, 0]) =
      -(5 / 100) - 3 * |θ₁ - 1| ∧
    contractionMargin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        exampleVecField exampleBasis exampleAnnulus (WithLp.toLp 2 ![θ₁, 0]) < 0 := by
  have heq : contractionMargin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      exampleVecField exampleBasis exampleAnnulus (WithLp.toLp 2 ![θ₁, 0]) =
      -(5 / 100) - 3 * |θ₁ - 1| := by
    rw [contractionMargin_example]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have habs : |(0 : ℝ) + 3| = 3 := by norm_num
    rw [habs]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have _ := hθ₁
  linarith [abs_nonneg (θ₁ - 1)]

/-- Explicit two-point active-set certificate (`x₁ = (0.65, 0)`, `x₂ = (-1.35, 0)`) at `θ*`:
`x₁, x₂ ∈ X(θ*)` and `(1 / 2) b(x₁) + (1 / 2) b(x₂) = 0`. -/
theorem active_point_certificate_example :
    let x₁ : PuncturedPlane := ⟨WithLp.toLp 2 ![(65 / 100 : ℝ), 0], by
      intro h
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      norm_num at this⟩
    let x₂ : PuncturedPlane := ⟨WithLp.toLp 2 ![-(135 / 100 : ℝ), 0], by
      intro h
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      norm_num at this⟩
    x₁ ∈ activeSet (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        exampleVecField exampleBasis exampleAnnulus exampleOptTheta ∧
      x₂ ∈ activeSet (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        exampleVecField exampleBasis exampleAnnulus exampleOptTheta ∧
      (1 / 2 : ℝ) • baseLie (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          exampleVecField exampleBasis x₁ +
        (1 / 2 : ℝ) • baseLie (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          exampleVecField exampleBasis x₂ = 0 := by
  intro x₁ x₂
  have hx₁_eq : x₁ = ofPolar (65 / 100) 0 (by norm_num) := by
    ext i
    fin_cases i <;> simp [x₁, ofPolar]
  have hx₂_eq : x₂ = ofPolar (135 / 100) Real.pi (by norm_num) := by
    ext i
    fin_cases i <;> simp [x₂, ofPolar]
  have hx₁_ann : x₁ ∈ exampleAnnulus := by
    rw [hx₁_eq]
    simp only [exampleAnnulus, mem_ofPred_eq, radius_ofPolar]
    constructor <;> norm_num
  have hx₂_ann : x₂ ∈ exampleAnnulus := by
    rw [hx₂_eq]
    simp only [exampleAnnulus, mem_ofPred_eq, radius_ofPolar]
    constructor <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hx₁_ann, ?_⟩
    rw [contractionMargin_exampleOptTheta]
    have hd := densityDiv_example_opt x₁ hx₁_ann
    rw [densityDiv_def] at hd
    linarith
  · refine ⟨hx₂_ann, ?_⟩
    rw [contractionMargin_exampleOptTheta]
    have hd := densityDiv_example_opt x₂ hx₂_ann
    rw [densityDiv_def] at hd
    linarith
  · rw [baseLie_exampleBasis, baseLie_exampleBasis, hx₁_eq, hx₂_eq]
    simp only [radius_ofPolar, cosTheta_ofPolar, Real.cos_zero, Real.cos_pi]
    ext i
    fin_cases i <;> simp; norm_num

end MarginOptimizerAndConditioning

section InvariantCircleAndMoments

/-- Pointwise distance `dist(x, N) = |r(x) - 1|` to the invariant unit circle `N = {r = 1}`. -/
theorem infDist_exampleCircle (x : PuncturedPlane) :
    Metric.infDist x exampleCircle = |radius x - 1| := by
  have hrpos : 0 < radius x := radius_pos x
  have hrne : radius x ≠ 0 := radius_ne_zero x
  let y₀ : PuncturedPlane := ⟨(radius x)⁻¹ • x.1, smul_ne_zero (inv_ne_zero hrne) x.2⟩
  have hy₀_rad : radius y₀ = 1 := by
    simp only [radius, y₀, norm_smul, Real.norm_eq_abs]
    rw [← radius, abs_of_pos (inv_pos.mpr hrpos)]
    exact inv_mul_cancel₀ hrne
  have hy₀_mem : y₀ ∈ exampleCircle := hy₀_rad
  have hdist_y₀ : dist x y₀ = |radius x - 1| := by
    change ‖x.1 - (radius x)⁻¹ • x.1‖ = |radius x - 1|
    have hvec : x.1 - (radius x)⁻¹ • x.1 = (1 - (radius x)⁻¹) • x.1 := by
      rw [sub_smul, one_smul]
    rw [hvec, norm_smul, Real.norm_eq_abs, ← radius]
    calc |1 - (radius x)⁻¹| * radius x
        = |(1 - (radius x)⁻¹) * radius x| := by
            rw [abs_mul, abs_of_pos hrpos]
      _ = |radius x - 1| := by
            congr 1
            field_simp [hrne]
  refine le_antisymm ?_ ?_
  · rw [← hdist_y₀]
    exact Metric.infDist_le_dist_of_mem hy₀_mem
  · refine (Metric.le_infDist ⟨y₀, hy₀_mem⟩).mpr ?_
    intro y hy
    have hy_rad : radius y = 1 := hy
    rw [← hy_rad]
    change |‖x.1‖ - ‖y.1‖| ≤ ‖x.1 - y.1‖
    exact abs_norm_sub_norm_le x.1 y.1

/-- Closed-form squared distance `δ_N(x) = (r(x) - 1)²` on `PuncturedPlane`. -/
theorem sqDistToSet_exampleCircle (x : PuncturedPlane) :
    sqDistToSet exampleCircle x = (radius x - 1) ^ 2 := by
  rw [sqDistToSet_def, infDist_exampleCircle, sq_abs]

/-- Lie derivative `L_f δ_N(x) = -2 r(x) δ_N(x)` along `exampleVecField`. -/
theorem lieDeriv_sqDist_example (x : PuncturedPlane) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (sqDistToSet exampleCircle) x (exampleVecField x) =
      -2 * radius x * sqDistToSet exampleCircle x := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hr_ne : radius x ≠ 0 := radius_ne_zero x
  have heq : sqDistToSet exampleCircle =
      (fun z : E ↦ (‖z‖ - 1) ^ 2) ∘ (Subtype.val : PuncturedPlane → E) := by
    funext y
    exact sqDistToSet_exampleCircle y
  have hf : HasFDerivAt (fun z : E ↦ (‖z‖ - 1) ^ 2)
      ((2 * (‖x.1‖ - 1)) • ((x.1.ofLp 0 / ‖x.1‖) • coordCLM 0 +
        (x.1.ofLp 1 / ‖x.1‖) • coordCLM 1)) x.1 := by
    simpa [pow_one] using ((hasFDerivAt_norm_ambient x.2).sub_const 1).pow 2
  have hsub_mdiff : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : PuncturedPlane → E) x
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : PuncturedPlane → E) x) :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ, E))
      (U := puncturedPlaneOpen)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hm := hf.hasMFDerivAt.comp x hsub_mdiff
  rw [← heq] at hm
  rw [mvfderiv, hm.mfderiv,
    TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, E)) (U := puncturedPlaneOpen) x,
    exampleVecField]
  refine (congrArg
    ((2 * (‖x.1‖ - 1)) •
      (((x.1.ofLp 0 / ‖x.1‖) • coordCLM 0 + (x.1.ofLp 1 / ‖x.1‖) • coordCLM 1)))
    ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).apply_symm_apply
      (exampleVecFieldAmbient x.1))).trans ?_
  simp only [smul_apply, add_apply, coordCLM_apply, smul_eq_mul,
    exampleVecFieldAmbient_apply_zero, exampleVecFieldAmbient_apply_one,
    sqDistToSet_exampleCircle, radius]
  have hsq : x.1.ofLp 0 ^ 2 + x.1.ofLp 1 ^ 2 = ‖x.1‖ ^ 2 := (radius_sq x).symm
  calc
    2 * (‖x.1‖ - 1) *
        (x.1.ofLp 0 / ‖x.1‖ * ((1 - ‖x.1‖) * x.1.ofLp 0 -
            (4 + 3 * (x.1.ofLp 1 / ‖x.1‖)) * x.1.ofLp 1) +
          x.1.ofLp 1 / ‖x.1‖ * ((1 - ‖x.1‖) * x.1.ofLp 1 +
            (4 + 3 * (x.1.ofLp 1 / ‖x.1‖)) * x.1.ofLp 0))
      = 2 * (‖x.1‖ - 1) * (1 - ‖x.1‖) * (x.1.ofLp 0 ^ 2 + x.1.ofLp 1 ^ 2) / ‖x.1‖ := by
          field_simp [hr_ne]
          ring
    _ = 2 * (‖x.1‖ - 1) * (1 - ‖x.1‖) * ‖x.1‖ ^ 2 / ‖x.1‖ := by rw [hsq]
    _ = -2 * ‖x.1‖ * (‖x.1‖ - 1) ^ 2 := by
          field_simp [hr_ne]
          ring

/-- Moment dissipation inequality on `exampleTube` at `θ*`:
`L_f δ_N(x) + δ_N(x) D_{θ*} f(x) ≤ -2.3 δ_N(x)`. -/
theorem moment_ineq_example {x : PuncturedPlane} (hx : x ∈ exampleTube) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (sqDistToSet exampleCircle) x (exampleVecField x) +
      sqDistToSet exampleCircle x *
        densityDiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          exampleVecField exampleBasis exampleOptTheta x ≤
      -(23 / 10) * sqDistToSet exampleCircle x := by
  have hx_ann : x ∈ exampleAnnulus := ⟨hx.1.le, hx.2.le⟩
  rw [lieDeriv_sqDist_example x, densityDiv_example_opt x hx_ann]
  have hnonneg : 0 ≤ sqDistToSet exampleCircle x := sqDistToSet_nonneg exampleCircle x
  nlinarith [hx.1]

private lemma contMDiff_sqDistToSet_exampleCircle :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 1 (sqDistToSet exampleCircle) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have heq : sqDistToSet exampleCircle =
      (fun z : E ↦ (‖z‖ - 1) ^ 2) ∘ (Subtype.val : PuncturedPlane → E) := by
    funext y
    exact sqDistToSet_exampleCircle y
  rw [heq]
  intro x
  have hcd : ContDiffAt ℝ 1 (fun z : E ↦ (‖z‖ - 1) ^ 2) x.1 :=
    (((contDiffAt_norm_ambient x.2).of_le le_top).sub contDiffAt_const).pow 2
  exact hcd.contMDiffAt.comp x
    ((contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := puncturedPlaneOpen)).contMDiffAt)

/-- Exponential decay of distance-weighted moments on `exampleTube` at `θ*`:
`M_{N,θ*}(Φ_t(D)) ≤ e^{-2.3 t} M_{N,θ*}(D)` for every measurable `D ⊆ exampleTube` with
`IsCompact (closure D)` and `closure D ⊆ exampleTube` (instantiated from Theorem 4,
`distanceMoment_flowOf_le_exp_mul`). -/
theorem distanceMoment_example_opt {D : Set PuncturedPlane} (hD : MeasurableSet D)
    (hD_comp : IsCompact (closure D)) (hDU : closure D ⊆ exampleTube)
    {t : ℝ} (ht : 0 ≤ t) :
    distanceMoment (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        exampleBasis exampleCircle exampleOptTheta (TauCeti.flowOf exampleVecField t '' D) ≤
      Real.exp (-(23 / 10) * t) *
        distanceMoment (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          exampleBasis exampleCircle exampleOptTheta D :=
  distanceMoment_flowOf_le_exp_mul
    contMDiff1_exampleVecField
    (fun _ x hs ↦ forwardComplete_exampleVecField x hs)
    contMDiff1_exampleBasis
    exampleOptTheta
    isOpen_exampleTube
    (fun _ _ hs hx ↦ exampleTube_posInvariant hx hs)
    contMDiff_sqDistToSet_exampleCircle.contMDiffOn
    (23 / 10)
    (fun _ hx ↦ moment_ineq_example hx)
    hD hD_comp hDU ht

/-- Pointwise exponential convergence (Theorem 4, Eq. (30) with `η = 0.65`) to the invariant
circle `N` on `exampleTube`: `dist(Φ_t(x), N) ≤ e^{-0.65 t} dist(x, N)`. -/
theorem pointwise_distance_example {x : PuncturedPlane} (hx : x ∈ exampleTube)
    {t : ℝ} (ht : 0 ≤ t) :
    Metric.infDist (TauCeti.flowOf exampleVecField t x) exampleCircle ≤
      Real.exp (-(65 / 100) * t) * Metric.infDist x exampleCircle := by
  let δ : ℝ → ℝ := fun s ↦ sqDistToSet exampleCircle (TauCeti.flowOf exampleVecField s x)
  have hδ_eq : ∀ s, δ s = (radius (TauCeti.flowOf exampleVecField s x) - 1) ^ 2 :=
    fun s ↦ sqDistToSet_exampleCircle _
  have hδ_fun : δ = (fun s ↦ radius (TauCeti.flowOf exampleVecField s x) - 1) ^ 2 :=
    funext hδ_eq
  have hδ_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt δ (-2 * radius (TauCeti.flowOf exampleVecField s x) * δ s) s := by
    intro s hs
    have hdom := forwardComplete_exampleVecField x hs
    have hr := (radius_deriv_flowOf x hdom).sub_const 1
    have hpow := hr.pow 2
    rw [hδ_fun]
    refine hpow.congr_deriv ?_
    dsimp only [Pi.pow_apply]
    ring
  let g : ℝ → ℝ := fun s ↦ Real.exp ((13 / 10) * s) * δ s
  have hg_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt g (Real.exp ((13 / 10) * s) *
        (13 / 10 - 2 * radius (TauCeti.flowOf exampleVecField s x)) * δ s) s := by
    intro s hs
    have hexp : HasDerivAt (fun u ↦ Real.exp ((13 / 10) * u))
        (Real.exp ((13 / 10) * s) * (13 / 10)) s := by
      simpa using ((hasDerivAt_id' s).const_mul (13 / 10 : ℝ)).exp
    have hmul := hexp.mul (hδ_deriv s hs)
    refine hmul.congr_deriv ?_
    ring
  have hg_anti : AntitoneOn g (Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hg_deriv s (interior_subset hs)).deriv]
    have hs_tube : TauCeti.flowOf exampleVecField s x ∈ exampleTube :=
      exampleTube_posInvariant hx (interior_subset hs)
    have hδ_nonneg : 0 ≤ δ s := sqDistToSet_nonneg exampleCircle _
    have hcoef : 13 / 10 - 2 * radius (TauCeti.flowOf exampleVecField s x) ≤ 0 := by
      linarith [hs_tube.1]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcoef) hδ_nonneg
  have hg_le : g t ≤ g 0 := hg_anti Set.self_mem_Ici ht ht
  have hδt_le : δ t ≤ Real.exp (-(13 / 10) * t) * δ 0 := by
    simp only [g, mul_zero, Real.exp_zero, one_mul] at hg_le
    calc δ t = Real.exp (-(13 / 10) * t) * (Real.exp ((13 / 10) * t) * δ t) := by
          rw [← mul_assoc, ← Real.exp_add]
          have harg : -(13 / 10 : ℝ) * t + 13 / 10 * t = 0 := by ring
          rw [harg, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(13 / 10) * t) * δ 0 :=
          mul_le_mul_of_nonneg_left hg_le (Real.exp_pos _).le
  have hsqrt_t : Real.sqrt (δ t) =
      Metric.infDist (TauCeti.flowOf exampleVecField t x) exampleCircle := by
    change Real.sqrt (Metric.infDist (TauCeti.flowOf exampleVecField t x) exampleCircle ^ 2) = _
    exact Real.sqrt_sq Metric.infDist_nonneg
  have hsqrt_0 : Real.sqrt (δ 0) = Metric.infDist x exampleCircle := by
    simp only [δ, TauCeti.flowOf_zero, sqDistToSet_def]
    exact Real.sqrt_sq Metric.infDist_nonneg
  have hsqrt_exp : Real.sqrt (Real.exp (-(13 / 10) * t)) = Real.exp (-(65 / 100) * t) := by
    rw [← Real.exp_half]
    congr 1
    ring
  calc Metric.infDist (TauCeti.flowOf exampleVecField t x) exampleCircle
      = Real.sqrt (δ t) := hsqrt_t.symm
    _ ≤ Real.sqrt (Real.exp (-(13 / 10) * t) * δ 0) := Real.sqrt_le_sqrt hδt_le
    _ = Real.sqrt (Real.exp (-(13 / 10) * t)) * Real.sqrt (δ 0) :=
          Real.sqrt_mul (Real.exp_pos _).le _
    _ = Real.exp (-(65 / 100) * t) * Metric.infDist x exampleCircle := by
          rw [hsqrt_exp, hsqrt_0]

end InvariantCircleAndMoments

end Papers.arxiv_2610_06066
