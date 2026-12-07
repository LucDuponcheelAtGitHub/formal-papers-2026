

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Robert W. Heath Jr., Aritra
   Mitra, "High-Probability Convergence of SGD via Batched Updates", arXiv:2609.12765,
   https://arxiv.org/abs/2609.12765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12765.BatchedSgd
public import Papers.arxiv_2609_12765.Errata
public import Papers.arxiv_2609_12765.Federated
public import Papers.arxiv_2609_12765.SgdNoise

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete Non-Vacuity Witnesses for `Batched SGD` and `Batched FL`

Non-degenerate concrete two-dimensional objectives, heterogeneous federated local losses, and
non-trivial unit-variance Rademacher stochastic gradient oracles on `EuclideanSpace ℝ (Fin 2)`
establishing joint hypothesis satisfiability and concrete bound instantiations for every main
theorem on online SGD, `Batched SGD`, and `Batched FL` from Feng Zhu, Robert W. Heath Jr., and
Aritra Mitra, *High-Probability Convergence of SGD via Batched Updates* (`arXiv:2609.12765v1`,
`main_v4.tex`).

## Main declarations

* **Unit noise direction vectors**: `Optimization.unitDirA`, `Optimization.unitDirA_def`,
  `Optimization.unitDirA_apply`, `Optimization.norm_unitDirA`, `Optimization.unitDirB`,
  `Optimization.unitDirB_def`, `Optimization.unitDirB_apply`, `Optimization.norm_unitDirB`.
* **Anisotropic strongly convex quadratic**: `Optimization.anisoQuadObj`,
  `Optimization.anisoQuadObj_def`, `Optimization.anisoQuadObj_apply`,
  `Optimization.anisoQuadGrad`, `Optimization.anisoQuadGrad_def`,
  `Optimization.anisoQuadGrad_apply`, `Optimization.hasFDerivAt_anisoQuadObj`,
  `Optimization.strongConvexOn_anisoQuadObj`, `Optimization.hasLipschitzGrad_anisoQuadObj`,
  `Optimization.isMinOn_anisoQuadObj`.
* **Smooth non-convex objective**: `Optimization.sineQuadObj`, `Optimization.sineQuadObj_def`,
  `Optimization.sineQuadObj_apply`, `Optimization.sineQuadGrad`,
  `Optimization.sineQuadGrad_def`, `Optimization.sineQuadGrad_apply`,
  `Optimization.hasFDerivAt_sineQuadObj`, `Optimization.hasLipschitzGrad_sineQuadObj`,
  `Optimization.isMinOn_sineQuadObj`, `Optimization.not_convexOn_sineQuadObj`.
* **Heterogeneous federated local objectives**: `Optimization.hetScLocalObj`,
  `Optimization.hetScLocalObj_def`, `Optimization.hetScLocalObj_apply`,
  `Optimization.hetScLocalGrad`, `Optimization.hetScLocalGrad_def`,
  `Optimization.hetScLocalGrad_apply`, `Optimization.hasFDerivAt_hetScLocalObj`,
  `Optimization.flGlobalObj_hetScLocalObj`, `Optimization.flGlobalGrad_hetScLocalGrad`,
  `Optimization.not_convexOn_hetScLocalObj_zero`,
  `Optimization.not_convexOn_hetScLocalObj_one`, `Optimization.hetScLocalObj_zero_ne_one`,
  `Optimization.hetNcLocalObj`, `Optimization.hetNcLocalObj_def`,
  `Optimization.hetNcLocalObj_apply`, `Optimization.hetNcLocalGrad`,
  `Optimization.hetNcLocalGrad_def`, `Optimization.hetNcLocalGrad_apply`,
  `Optimization.hasFDerivAt_hetNcLocalObj`, `Optimization.flGlobalObj_hetNcLocalObj`,
  `Optimization.flGlobalGrad_hetNcLocalGrad`, `Optimization.hetNcLocalObj_zero_ne_one`.
* **Rademacher gradient oracles and stochastic streams**: `Optimization.rademacherAddOracle`,
  `Optimization.rademacherAddOracle_def`, `Optimization.rademacherAddOracle_apply`,
  `Optimization.flRademacherStreamMeasure`, `Optimization.flRademacherStreamMeasure_def`,
  `Optimization.instIsProbabilityMeasureFlRademacherStreamMeasure`,
  `Optimization.flRademacherCoord`, `Optimization.flRademacherCoord_def`,
  `Optimization.flRademacherCoord_apply`, `Optimization.measurable_rademacherCoord`,
  `Optimization.map_rademacherCoord`, `Optimization.iIndepFun_rademacherCoord`,
  `Optimization.identDistrib_rademacherCoord`, `Optimization.measurable_flRademacherCoord`,
  `Optimization.map_flRademacherCoord`, `Optimization.iIndepFun_flRademacherStream`,
  `Optimization.iIndepFun_flRademacherCoord`, `Optimization.identDistrib_flRademacherCoord`,
  `Optimization.measurable_uncurry_rademacherAddOracle`,
  `Optimization.integral_rademacherAddOracle_of_map_eq`,
  `Optimization.hasNormSubgaussian_rademacherAddOracle_of_map_eq`,
  `Optimization.integral_norm_sq_rademacherAddOracle_noise_eq_one`.
* **Joint satisfiability and instantiation witnesses**:
  `Optimization.exists_stronglyConvex_batchedSgd_witness`,
  `Optimization.exists_nonconvex_batchedSgd_witness`,
  `Optimization.exists_stronglyConvex_batchedFl_witness`,
  `Optimization.exists_nonconvex_batchedFl_witness`.

## Source correspondence

From `main_v4.tex` (`arXiv:2609.12765v1`):

* Lemma 2 (`main_v4.tex:352–357`; `Optimization.sgd_noise_sq_norm_high_prob`),
  Lemma 5 (`main_v4.tex:481–488`; `Optimization.batchedSgd_noise_sq_norm_high_prob`),
  Lemma 3 (`main_v4.tex:436–442`; `Optimization.batchedSgd_stronglyConvex_horizon_bound`),
  Theorem 1 (`main_v4.tex:452–460`; `Optimization.batchedSgd_stronglyConvex_convergence`):
  `Optimization.exists_stronglyConvex_batchedSgd_witness`.
* Theorem 2 (`main_v4.tex:552–568`; `Optimization.batchedSgd_nonconvex_convergence`):
  `Optimization.exists_nonconvex_batchedSgd_witness`.
* Eq. (41) (`main_v4.tex:687`; `Optimization.batchedFl_noise_sq_norm_high_prob`),
  Theorem 3 (`main_v4.tex:655–660`; `Optimization.batchedFl_stronglyConvex_convergence`):
  `Optimization.exists_stronglyConvex_batchedFl_witness`.
* Theorem 4 (`main_v4.tex:713–718`; `Optimization.batchedFl_nonconvex_convergence`):
  `Optimization.exists_nonconvex_batchedFl_witness`.

-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2609_12765.Optimization

/-! ### Unit noise direction vectors -/

section NoiseDirections

/-- Unit noise direction vector `(3 / 5, 4 / 5)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def unitDirA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]

/-- Defining formula for `Optimization.unitDirA`. -/
theorem unitDirA_def : unitDirA = WithLp.toLp 2 ![3 / 5, 4 / 5] := rfl

/-- Coordinate evaluation of `Optimization.unitDirA`. -/
@[simp, grind =]
theorem unitDirA_apply (i : Fin 2) : unitDirA i = (![3 / 5, 4 / 5] : Fin 2 → ℝ) i := rfl

/-- The direction vector `unitDirA` has unit Euclidean norm. -/
theorem norm_unitDirA : ‖unitDirA‖ = 1 := by
  have hsq : ‖unitDirA‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
    norm_num
  nlinarith [norm_nonneg unitDirA]

/-- Unit noise direction vector `(-4 / 5, 3 / 5)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def unitDirB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4 / 5, 3 / 5]

/-- Defining formula for `Optimization.unitDirB`. -/
theorem unitDirB_def : unitDirB = WithLp.toLp 2 ![-4 / 5, 3 / 5] := rfl

/-- Coordinate evaluation of `Optimization.unitDirB`. -/
@[simp, grind =]
theorem unitDirB_apply (i : Fin 2) : unitDirB i = (![-4 / 5, 3 / 5] : Fin 2 → ℝ) i := rfl

/-- The direction vector `unitDirB` has unit Euclidean norm. -/
theorem norm_unitDirB : ‖unitDirB‖ = 1 := by
  have hsq : ‖unitDirB‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
    norm_num
  nlinarith [norm_nonneg unitDirB]

end NoiseDirections

/-! ### Anisotropic strongly convex smooth quadratic and smooth non-convex objective -/

section ConcreteObjectives

private lemma hasFDerivAt_half_norm_sq_euclidean (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (innerSL ℝ x) x := by
  have hd := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) =
      fun y ↦ ‖y‖ ^ 2 / 2 := by
    ext y
    ring
  rwa [hfun]

private lemma hasFDerivAt_coord_sq_div_two (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y j) ^ 2 / 2)
      ((x j) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (x j) (x j) := by
    have hd := (hasDerivAt_pow 2 (x j)).div_const 2
    have hcoeff : ((2 : ℕ) : ℝ) * x j ^ (2 - 1) / 2 = x j := by
      simp
    rwa [hcoeff] at hd
  exact hsq.comp_hasFDerivAt x hproj

private lemma hasFDerivAt_one_sub_cos_coord (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - Real.cos (y j))
      ((Real.sin (x j)) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hcos := hproj.cos
  have hsub := (hasFDerivAt_const (1 : ℝ) x).fun_sub hcos
  simpa only [zero_sub, neg_smul, neg_neg] using hsub

private lemma hasFDerivAt_anisoQuadObj_aux (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 +
        ((L - 1) / 2) * (y 1) ^ 2)
      (innerSL ℝ x + ((L - 1) * x 1) •
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  have h1 := hasFDerivAt_half_norm_sq_euclidean x
  have h2 := (hasFDerivAt_coord_sq_div_two 1 x).const_mul (L - 1)
  have h2fun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (L - 1) * ((y 1) ^ 2 / 2)) =
      fun y ↦ ((L - 1) / 2) * (y 1) ^ 2 := by
    ext y
    ring
  rw [h2fun, smul_smul] at h2
  exact h1.add h2

/-- Anisotropic strongly convex quadratic objective
`x ↦ (1 / 2) * ‖x‖ ^ 2 + ((L - 1) / 2) * (x 1) ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def anisoQuadObj (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 + ((L - 1) / 2) * (x 1) ^ 2

/-- Defining formula for `Optimization.anisoQuadObj`. -/
theorem anisoQuadObj_def (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    anisoQuadObj L x = (1 / 2 : ℝ) * ‖x‖ ^ 2 + ((L - 1) / 2) * (x 1) ^ 2 := rfl

/-- Evaluation of `Optimization.anisoQuadObj`. -/
@[simp, grind =]
theorem anisoQuadObj_apply (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    anisoQuadObj L x = (1 / 2 : ℝ) * ‖x‖ ^ 2 + ((L - 1) / 2) * (x 1) ^ 2 := rfl

/-- Exact gradient `WithLp.toLp 2 ![x 0, L * x 1]` of `Optimization.anisoQuadObj`. -/
@[expose] def anisoQuadGrad (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, L * x 1]

/-- Defining formula for `Optimization.anisoQuadGrad`. -/
theorem anisoQuadGrad_def (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    anisoQuadGrad L x = WithLp.toLp 2 ![x 0, L * x 1] := rfl

/-- Coordinate evaluation of `Optimization.anisoQuadGrad`. -/
@[simp, grind =]
theorem anisoQuadGrad_apply (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    anisoQuadGrad L x i = (![x 0, L * x 1] : Fin 2 → ℝ) i := rfl

/-- Fréchet differentiability of `Optimization.anisoQuadObj` with gradient
`Optimization.anisoQuadGrad`. -/
theorem hasFDerivAt_anisoQuadObj (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (anisoQuadObj L) (innerSL ℝ (anisoQuadGrad L x)) x := by
  have hd := hasFDerivAt_anisoQuadObj_aux L x
  refine hd.congr_fderiv ?_
  ext v
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.coe_proj,
    anisoQuadGrad_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  ring

/-- For `1 ≤ L`, `Optimization.anisoQuadObj L` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_anisoQuadObj {L : ℝ} (hL : 1 ≤ L) :
    StrongConvexOn Set.univ 1 (anisoQuadObj L) := by
  rw [strongConvexOn_iff_convex]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ anisoQuadObj L x - 1 / 2 * ‖x‖ ^ 2) =
      fun x ↦ ((L - 1) / 2) * (x 1) ^ 2 := by
    ext x
    simp [anisoQuadObj_apply]
  rw [hfun]
  have hsq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := (even_two).convexOn_pow
  have hcomp : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 2) :=
    hsq.comp_linearMap (EuclideanSpace.projₗ 1)
  have hcoeff : 0 ≤ (L - 1) / 2 := by linarith
  simpa only [smul_eq_mul] using hcomp.smul hcoeff

/-- For `1 ≤ L`, `Optimization.anisoQuadObj L` has `L`-Lipschitz gradient
`Optimization.anisoQuadGrad L`. -/
theorem hasLipschitzGrad_anisoQuadObj {L : ℝ} (hL : 1 ≤ L) :
    TauCeti.HasLipschitzGrad L (anisoQuadObj L) (anisoQuadGrad L) := by
  refine ⟨by linarith, hasFDerivAt_anisoQuadObj L, fun x y ↦ ?_⟩
  have hL0 : 0 ≤ L := by linarith
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hsq : ‖anisoQuadGrad L x - anisoQuadGrad L y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, anisoQuadGrad_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have h0 : (x 0 - y 0) ^ 2 ≤ L ^ 2 * (x 0 - y 0) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hL2
    have h1 : (L * x 1 - L * y 1) ^ 2 = L ^ 2 * (x 1 - y 1) ^ 2 := by ring
    linarith
  nlinarith [norm_nonneg (anisoQuadGrad L x - anisoQuadGrad L y),
    mul_nonneg hL0 (norm_nonneg (x - y))]

/-- For `1 ≤ L`, the origin `0` is a global minimizer of `Optimization.anisoQuadObj L`. -/
theorem isMinOn_anisoQuadObj {L : ℝ} (hL : 1 ≤ L) :
    IsMinOn (anisoQuadObj L) Set.univ 0 := by
  intro x _
  have h0 : anisoQuadObj L 0 = 0 := by simp [anisoQuadObj_apply]
  rw [Set.mem_ofPred_eq, h0, anisoQuadObj_apply]
  have hcoeff : 0 ≤ (L - 1) / 2 := by linarith
  positivity

/-- Smooth non-convex objective `x ↦ (1 - Real.cos (x 0)) + (x 1) ^ 2 / 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def sineQuadObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - Real.cos (x 0)) + (x 1) ^ 2 / 2

/-- Defining formula for `Optimization.sineQuadObj`. -/
theorem sineQuadObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    sineQuadObj x = (1 - Real.cos (x 0)) + (x 1) ^ 2 / 2 := rfl

/-- Evaluation of `Optimization.sineQuadObj`. -/
@[simp, grind =]
theorem sineQuadObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sineQuadObj x = (1 - Real.cos (x 0)) + (x 1) ^ 2 / 2 := rfl

/-- Exact gradient `WithLp.toLp 2 ![Real.sin (x 0), x 1]` of `Optimization.sineQuadObj`. -/
@[expose] def sineQuadGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin (x 0), x 1]

/-- Defining formula for `Optimization.sineQuadGrad`. -/
theorem sineQuadGrad_def (x : EuclideanSpace ℝ (Fin 2)) :
    sineQuadGrad x = WithLp.toLp 2 ![Real.sin (x 0), x 1] := rfl

/-- Coordinate evaluation of `Optimization.sineQuadGrad`. -/
@[simp, grind =]
theorem sineQuadGrad_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    sineQuadGrad x i = (![Real.sin (x 0), x 1] : Fin 2 → ℝ) i := rfl

/-- Fréchet differentiability of `Optimization.sineQuadObj` with gradient
`Optimization.sineQuadGrad`. -/
theorem hasFDerivAt_sineQuadObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt sineQuadObj (innerSL ℝ (sineQuadGrad x)) x := by
  have h1 := hasFDerivAt_one_sub_cos_coord 0 x
  have h2 := hasFDerivAt_coord_sq_div_two 1 x
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.coe_proj,
    sineQuadGrad_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  ring

/-- `Optimization.sineQuadObj` is `1`-smooth with gradient `Optimization.sineQuadGrad`. -/
theorem hasLipschitzGrad_sineQuadObj :
    TauCeti.HasLipschitzGrad 1 sineQuadObj sineQuadGrad := by
  refine ⟨zero_le_one, hasFDerivAt_sineQuadObj, fun x y ↦ ?_⟩
  have hsq : ‖sineQuadGrad x - sineQuadGrad y‖ ^ 2 ≤ (1 * ‖x - y‖) ^ 2 := by
    rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, sineQuadGrad_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hsin : (Real.sin (x 0) - Real.sin (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
      have habs : |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| :=
        Real.abs_sin_sub_sin_le (x 0) (y 0)
      have hmul := mul_self_le_mul_self (abs_nonneg _) habs
      simpa only [sq, abs_mul_abs_self] using hmul
    linarith
  nlinarith [norm_nonneg (sineQuadGrad x - sineQuadGrad y), norm_nonneg (x - y)]

/-- The origin `0` is a global minimizer of `Optimization.sineQuadObj`. -/
theorem isMinOn_sineQuadObj : IsMinOn sineQuadObj Set.univ 0 := by
  intro x _
  have h0 : sineQuadObj 0 = 0 := by simp [sineQuadObj_apply]
  rw [Set.mem_ofPred_eq, h0, sineQuadObj_apply]
  have hcos : 0 ≤ 1 - Real.cos (x 0) := sub_nonneg.mpr (Real.cos_le_one (x 0))
  positivity

/-- `Optimization.sineQuadObj` is genuinely non-convex on `Set.univ`, witnessed by the midpoint
`(π, 0)` between `0` and `(2 * π, 0)`. -/
theorem not_convexOn_sineQuadObj : ¬ ConvexOn ℝ Set.univ sineQuadObj := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * Real.pi, 0]
  have hmid := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hcomb : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = WithLp.toLp 2 ![Real.pi, 0] := by
    ext i
    fin_cases i <;> simp [x, y]
  rw [hcomb] at hmid
  have hx : sineQuadObj x = 0 := by simp [x, sineQuadObj_apply]
  have hy : sineQuadObj y = 0 := by
    simp [y, sineQuadObj_apply, Real.cos_two_pi]
  have hm : sineQuadObj (WithLp.toLp 2 ![Real.pi, 0]) = 2 := by
    simp [sineQuadObj_apply, Real.cos_pi]
    norm_num
  rw [hx, hy, hm] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

end ConcreteObjectives

/-! ### Heterogeneous federated local objectives -/

section FederatedObjectives

/-- Heterogeneous local objective for `M = 2` agents with strongly convex global average
`anisoQuadObj L`: adds `± 2 * (1 - Real.cos (x 0))` across agents `0` and `1`. -/
@[expose] def hetScLocalObj (L : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  anisoQuadObj L x +
    if i = 0 then (2 : ℝ) * (1 - Real.cos (x 0)) else -(2 : ℝ) * (1 - Real.cos (x 0))

/-- Defining formula for `Optimization.hetScLocalObj`. -/
theorem hetScLocalObj_def (L : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    hetScLocalObj L i x =
      anisoQuadObj L x +
        if i = 0 then (2 : ℝ) * (1 - Real.cos (x 0)) else -(2 : ℝ) * (1 - Real.cos (x 0)) := rfl

/-- Evaluation of `Optimization.hetScLocalObj`. -/
@[simp, grind =]
theorem hetScLocalObj_apply (L : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    hetScLocalObj L i x =
      anisoQuadObj L x +
        if i = 0 then (2 : ℝ) * (1 - Real.cos (x 0)) else -(2 : ℝ) * (1 - Real.cos (x 0)) := rfl

/-- Exact gradient of `Optimization.hetScLocalObj`. -/
@[expose] def hetScLocalGrad (L : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + (if i = 0 then 2 * Real.sin (x 0) else -2 * Real.sin (x 0)), L * x 1]

/-- Defining formula for `Optimization.hetScLocalGrad`. -/
theorem hetScLocalGrad_def (L : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    hetScLocalGrad L i x =
      WithLp.toLp 2 ![x 0 + (if i = 0 then 2 * Real.sin (x 0) else -2 * Real.sin (x 0)), L * x 1] :=
  rfl

/-- Coordinate evaluation of `Optimization.hetScLocalGrad`. -/
@[simp, grind =]
theorem hetScLocalGrad_apply (L : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    hetScLocalGrad L i x j =
      (![x 0 + (if i = 0 then 2 * Real.sin (x 0) else -2 * Real.sin (x 0)), L * x 1] :
        Fin 2 → ℝ) j := rfl

/-- Fréchet differentiability of `Optimization.hetScLocalObj` with gradient
`Optimization.hetScLocalGrad`. -/
theorem hasFDerivAt_hetScLocalObj (L : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (hetScLocalObj L i) (innerSL ℝ (hetScLocalGrad L i x)) x := by
  have ha := hasFDerivAt_anisoQuadObj L x
  have hc := hasFDerivAt_one_sub_cos_coord 0 x
  by_cases hi : i = 0
  · have hc' := hc.const_mul (2 : ℝ)
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        anisoQuadObj L y + (2 : ℝ) * (1 - Real.cos (y 0))) = hetScLocalObj L i := by
      ext y
      simp [hetScLocalObj_apply, hi]
    rw [← hfun]
    refine (ha.add hc').congr_fderiv ?_
    ext v
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.coe_proj, anisoQuadGrad_apply,
      hetScLocalGrad_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, hi, ↓reduceIte]
    ring
  · have hc' := hc.const_mul (-2 : ℝ)
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        anisoQuadObj L y + (-2 : ℝ) * (1 - Real.cos (y 0))) = hetScLocalObj L i := by
      ext y
      simp [hetScLocalObj_apply, hi]
    rw [← hfun]
    refine (ha.add hc').congr_fderiv ?_
    ext v
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.coe_proj, anisoQuadGrad_apply,
      hetScLocalGrad_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, hi, ↓reduceIte]
    ring

/-- The federated average `flGlobalObj 2 (hetScLocalObj L)` recovers `anisoQuadObj L`. -/
theorem flGlobalObj_hetScLocalObj (L : ℝ) :
    flGlobalObj 2 (hetScLocalObj L) = anisoQuadObj L := by
  ext x
  rw [flGlobalObj_def, Fin.sum_univ_two]
  simp only [Nat.cast_ofNat, hetScLocalObj_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

/-- The federated average gradient `flGlobalGrad 2 (hetScLocalGrad L)` recovers
`anisoQuadGrad L`. -/
theorem flGlobalGrad_hetScLocalGrad (L : ℝ) :
    flGlobalGrad 2 (hetScLocalGrad L) = anisoQuadGrad L := by
  ext x j
  rw [flGlobalGrad_def, Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply]
  fin_cases j <;>
    simp [hetScLocalGrad_apply, anisoQuadGrad_apply, smul_eq_mul] <;>
    ring

private lemma cos_three_pi_div_two : Real.cos (3 * Real.pi / 2) = 0 := by
  have h : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

/-- Agent `0`'s local objective `hetScLocalObj L 0` is non-convex on `Set.univ` for every `L`,
witnessed at midpoint `(π, 0)` of `(π / 2, 0)` and `(3 * π / 2, 0)`. -/
theorem not_convexOn_hetScLocalObj_zero (L : ℝ) :
    ¬ ConvexOn ℝ Set.univ (hetScLocalObj L 0) := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 * Real.pi / 2, 0]
  have hmid := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hcomb : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = WithLp.toLp 2 ![Real.pi, 0] := by
    ext i
    fin_cases i <;> simp [x, y]
    ring
  rw [hcomb] at hmid
  have hnx : ‖x‖ ^ 2 = (Real.pi / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x]
  have hny : ‖y‖ ^ 2 = (3 * Real.pi / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [y]
  have hnm : ‖WithLp.toLp 2 (![Real.pi, 0] : Fin 2 → ℝ)‖ ^ 2 = Real.pi ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  have hx : hetScLocalObj L 0 x = Real.pi ^ 2 / 8 + 2 := by
    simp only [hetScLocalObj_apply, anisoQuadObj_apply, ↓reduceIte, hnx]
    simp [x, Real.cos_pi_div_two]
    ring
  have hy : hetScLocalObj L 0 y = 9 * Real.pi ^ 2 / 8 + 2 := by
    simp only [hetScLocalObj_apply, anisoQuadObj_apply, ↓reduceIte, hny]
    simp [y, cos_three_pi_div_two]
    ring
  have hm : hetScLocalObj L 0 (WithLp.toLp 2 ![Real.pi, 0]) = Real.pi ^ 2 / 2 + 4 := by
    simp only [hetScLocalObj_apply, anisoQuadObj_apply, ↓reduceIte, hnm]
    simp [Real.cos_pi]
    ring
  rw [hx, hy, hm] at hmid
  simp only [smul_eq_mul] at hmid
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  linarith

/-- Agent `1`'s local objective `hetScLocalObj L 1` is non-convex on `Set.univ` for every `L`,
witnessed at midpoint `0` of `(-π / 2, 0)` and `(π / 2, 0)`. -/
theorem not_convexOn_hetScLocalObj_one (L : ℝ) :
    ¬ ConvexOn ℝ Set.univ (hetScLocalObj L 1) := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.pi / 2, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, 0]
  have hmid := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hcomb : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = 0 := by
    ext i
    fin_cases i <;> simp [x, y]
    ring
  rw [hcomb] at hmid
  have hnx : ‖x‖ ^ 2 = (Real.pi / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x]
  have hny : ‖y‖ ^ 2 = (Real.pi / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [y]
  have hx : hetScLocalObj L 1 x = Real.pi ^ 2 / 8 - 2 := by
    simp only [hetScLocalObj_apply, anisoQuadObj_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hnx]
    have hcos : Real.cos (-Real.pi / 2) = 0 := by
      rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    simp [x, hcos]
    ring
  have hy : hetScLocalObj L 1 y = Real.pi ^ 2 / 8 - 2 := by
    simp only [hetScLocalObj_apply, anisoQuadObj_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hny]
    simp [y, Real.cos_pi_div_two]
    ring
  have hm : hetScLocalObj L 1 0 = 0 := by
    simp [hetScLocalObj_apply, anisoQuadObj_apply]
  rw [hx, hy, hm] at hmid
  simp only [smul_eq_mul] at hmid
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  linarith

/-- The two local objectives `hetScLocalObj L 0` and `hetScLocalObj L 1` are distinct. -/
theorem hetScLocalObj_zero_ne_one (L : ℝ) : hetScLocalObj L 0 ≠ hetScLocalObj L 1 := by
  intro h
  have hval := congrFun h (WithLp.toLp 2 ![Real.pi, 0])
  simp [hetScLocalObj_apply, Real.cos_pi] at hval
  linarith

/-- Heterogeneous local objective for `M = 2` agents with smooth non-convex global average
`sineQuadObj`. -/
@[expose] def hetNcLocalObj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sineQuadObj x +
    if i = 0 then (1 - Real.cos (x 1)) / 2 else -(1 - Real.cos (x 1)) / 2

/-- Defining formula for `Optimization.hetNcLocalObj`. -/
theorem hetNcLocalObj_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    hetNcLocalObj i x =
      sineQuadObj x +
        if i = 0 then (1 - Real.cos (x 1)) / 2 else -(1 - Real.cos (x 1)) / 2 := rfl

/-- Evaluation of `Optimization.hetNcLocalObj`. -/
@[simp, grind =]
theorem hetNcLocalObj_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    hetNcLocalObj i x =
      sineQuadObj x +
        if i = 0 then (1 - Real.cos (x 1)) / 2 else -(1 - Real.cos (x 1)) / 2 := rfl

/-- Exact gradient of `Optimization.hetNcLocalObj`. -/
@[expose] def hetNcLocalGrad (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin (x 0),
    x 1 + (if i = 0 then Real.sin (x 1) / 2 else -Real.sin (x 1) / 2)]

/-- Defining formula for `Optimization.hetNcLocalGrad`. -/
theorem hetNcLocalGrad_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    hetNcLocalGrad i x =
      WithLp.toLp 2 ![Real.sin (x 0),
        x 1 + (if i = 0 then Real.sin (x 1) / 2 else -Real.sin (x 1) / 2)] := rfl

/-- Coordinate evaluation of `Optimization.hetNcLocalGrad`. -/
@[simp, grind =]
theorem hetNcLocalGrad_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    hetNcLocalGrad i x j =
      (![Real.sin (x 0),
        x 1 + (if i = 0 then Real.sin (x 1) / 2 else -Real.sin (x 1) / 2)] :
        Fin 2 → ℝ) j := rfl

/-- Fréchet differentiability of `Optimization.hetNcLocalObj` with gradient
`Optimization.hetNcLocalGrad`. -/
theorem hasFDerivAt_hetNcLocalObj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (hetNcLocalObj i) (innerSL ℝ (hetNcLocalGrad i x)) x := by
  have hs := hasFDerivAt_sineQuadObj x
  have hc := hasFDerivAt_one_sub_cos_coord 1 x
  by_cases hi : i = 0
  · have hc' := hc.const_mul (1 / 2 : ℝ)
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        sineQuadObj y + (1 / 2 : ℝ) * (1 - Real.cos (y 1))) = hetNcLocalObj i := by
      ext y
      simp only [hetNcLocalObj_apply, hi, ↓reduceIte]
      ring
    rw [← hfun]
    refine (hs.add hc').congr_fderiv ?_
    ext v
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.coe_proj, sineQuadGrad_apply,
      hetNcLocalGrad_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, hi, ↓reduceIte]
    ring
  · have hc' := hc.const_mul (-1 / 2 : ℝ)
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        sineQuadObj y + (-1 / 2 : ℝ) * (1 - Real.cos (y 1))) = hetNcLocalObj i := by
      ext y
      simp only [hetNcLocalObj_apply, hi, ↓reduceIte]
      ring
    rw [← hfun]
    refine (hs.add hc').congr_fderiv ?_
    ext v
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.coe_proj, sineQuadGrad_apply,
      hetNcLocalGrad_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, hi, ↓reduceIte]
    ring

/-- The federated average `flGlobalObj 2 hetNcLocalObj` recovers `sineQuadObj`. -/
theorem flGlobalObj_hetNcLocalObj : flGlobalObj 2 hetNcLocalObj = sineQuadObj := by
  ext x
  rw [flGlobalObj_def, Fin.sum_univ_two]
  simp only [Nat.cast_ofNat, hetNcLocalObj_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

/-- The federated average gradient `flGlobalGrad 2 hetNcLocalGrad` recovers `sineQuadGrad`. -/
theorem flGlobalGrad_hetNcLocalGrad : flGlobalGrad 2 hetNcLocalGrad = sineQuadGrad := by
  ext x j
  rw [flGlobalGrad_def, Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply]
  fin_cases j <;>
    simp [hetNcLocalGrad_apply, sineQuadGrad_apply, smul_eq_mul] <;>
    ring

/-- The two local objectives `hetNcLocalObj 0` and `hetNcLocalObj 1` are distinct. -/
theorem hetNcLocalObj_zero_ne_one : hetNcLocalObj 0 ≠ hetNcLocalObj 1 := by
  intro h
  have hval := congrFun h (WithLp.toLp 2 ![0, Real.pi])
  simp [hetNcLocalObj_apply, Real.cos_pi] at hval
  linarith

end FederatedObjectives

/-! ### Rademacher gradient oracles and stochastic streams -/

section RademacherOracles

/-- Additive Rademacher stochastic gradient oracle `x ξ ↦ grad x + ξ • dir`. -/
@[expose] def rademacherAddOracle {E : Type*} [Add E] [SMul ℝ E] (grad : E → E) (dir : E)
    (x : E) (ξ : ℝ) : E :=
  grad x + ξ • dir

/-- Defining formula for `Optimization.rademacherAddOracle`. -/
theorem rademacherAddOracle_def {E : Type*} [Add E] [SMul ℝ E] (grad : E → E) (dir : E)
    (x : E) (ξ : ℝ) :
    rademacherAddOracle grad dir x ξ = grad x + ξ • dir := rfl

/-- Evaluation of `Optimization.rademacherAddOracle`. -/
@[simp, grind =]
theorem rademacherAddOracle_apply {E : Type*} [Add E] [SMul ℝ E] (grad : E → E) (dir : E)
    (x : E) (ξ : ℝ) :
    rademacherAddOracle grad dir x ξ = grad x + ξ • dir := rfl

/-- Product of `M = 2` independent countable i.i.d. Rademacher streams on `Fin 2 → ℕ → ℝ`. -/
@[expose] def flRademacherStreamMeasure : Measure (Fin 2 → ℕ → ℝ) :=
  Measure.pi (fun _ : Fin 2 ↦ rademacherStreamMeasure)

/-- Defining formula for `Optimization.flRademacherStreamMeasure`. -/
theorem flRademacherStreamMeasure_def :
    flRademacherStreamMeasure = Measure.pi (fun _ : Fin 2 ↦ rademacherStreamMeasure) := rfl

/-- `Optimization.flRademacherStreamMeasure` is a probability measure. -/
instance instIsProbabilityMeasureFlRademacherStreamMeasure :
    IsProbabilityMeasure flRademacherStreamMeasure := by
  rw [flRademacherStreamMeasure_def]
  infer_instance

/-- Coordinate projection `(i, t) ↦ (ω ↦ ω i t)` on `Fin 2 → ℕ → ℝ`. -/
@[expose] def flRademacherCoord (i : Fin 2) (t : ℕ) (ω : Fin 2 → ℕ → ℝ) : ℝ := ω i t

/-- Defining formula for `Optimization.flRademacherCoord`. -/
theorem flRademacherCoord_def (i : Fin 2) (t : ℕ) :
    flRademacherCoord i t = fun ω ↦ ω i t := rfl

/-- Evaluation of `Optimization.flRademacherCoord` at `(i, t, ω)`. -/
@[simp, grind =]
theorem flRademacherCoord_apply (i : Fin 2) (t : ℕ) (ω : Fin 2 → ℕ → ℝ) :
    flRademacherCoord i t ω = ω i t := rfl

/-- Every coordinate projection `rademacherCoord t` on `ℕ → ℝ` is measurable. -/
theorem measurable_rademacherCoord (t : ℕ) : Measurable (rademacherCoord t) := by
  rw [rademacherCoord_def]
  exact measurable_pi_apply t

/-- Under `rademacherStreamMeasure`, each coordinate `rademacherCoord t` has law
`TauCeti.Probability.rademacherMeasure`. -/
theorem map_rademacherCoord (t : ℕ) :
    rademacherStreamMeasure.map (rademacherCoord t) = TauCeti.Probability.rademacherMeasure := by
  rw [rademacherStreamMeasure_def, rademacherCoord_def, Measure.infinitePi_map_eval]

/-- The single-agent Rademacher stream `rademacherCoord` is mutually independent. -/
theorem iIndepFun_rademacherCoord :
    iIndepFun rademacherCoord rademacherStreamMeasure := by
  rw [rademacherStreamMeasure_def]
  have hfun : rademacherCoord = fun t (ω : ℕ → ℝ) ↦ (id : ℝ → ℝ) (ω t) := by
    ext t ω
    simp
  rw [hfun]
  exact iIndepFun_infinitePi (fun _ ↦ measurable_id)

/-- All coordinates `rademacherCoord t` are identically distributed under
`rademacherStreamMeasure`. -/
theorem identDistrib_rademacherCoord (t : ℕ) :
    IdentDistrib (rademacherCoord t) (rademacherCoord 0)
      rademacherStreamMeasure rademacherStreamMeasure :=
  ⟨(measurable_rademacherCoord t).aemeasurable, (measurable_rademacherCoord 0).aemeasurable,
    by rw [map_rademacherCoord t, map_rademacherCoord 0]⟩

/-- Every coordinate projection `flRademacherCoord i t` on `Fin 2 → ℕ → ℝ` is measurable. -/
theorem measurable_flRademacherCoord (i : Fin 2) (t : ℕ) :
    Measurable (flRademacherCoord i t) := by
  rw [flRademacherCoord_def]
  exact (measurable_pi_apply t).comp (measurable_pi_apply i)

/-- Under `flRademacherStreamMeasure`, each coordinate `flRademacherCoord i t` has law
`TauCeti.Probability.rademacherMeasure`. -/
theorem map_flRademacherCoord (i : Fin 2) (t : ℕ) :
    flRademacherStreamMeasure.map (flRademacherCoord i t) =
      TauCeti.Probability.rademacherMeasure := by
  have heq : flRademacherCoord i t = rademacherCoord t ∘ Function.eval i := by
    ext ω
    rfl
  rw [heq, ← Measure.map_map (measurable_rademacherCoord t) (measurable_pi_apply i)]
  have hmp : MeasurePreserving (Function.eval i) flRademacherStreamMeasure
      rademacherStreamMeasure := by
    rw [flRademacherStreamMeasure_def]
    exact measurePreserving_eval (fun _ : Fin 2 ↦ rademacherStreamMeasure) i
  rw [hmp.map_eq, map_rademacherCoord t]

/-- Across agents `i : Fin 2`, the full stochastic processes `ω ↦ ω i` are mutually independent
under `flRademacherStreamMeasure`. -/
theorem iIndepFun_flRademacherStream :
    iIndepFun (fun i ω (t : ℕ) ↦ flRademacherCoord i t ω) flRademacherStreamMeasure := by
  rw [flRademacherStreamMeasure_def]
  have hfun : (fun i (ω : Fin 2 → ℕ → ℝ) (t : ℕ) ↦ flRademacherCoord i t ω) =
      fun i (ω : Fin 2 → ℕ → ℝ) ↦ (id : (ℕ → ℝ) → ℕ → ℝ) (ω i) := by
    ext i ω t
    simp
  rw [hfun]
  exact iIndepFun_pi (fun _ ↦ aemeasurable_id)

/-- Within each agent `i : Fin 2`, the coordinate sequence `flRademacherCoord i` is mutually
independent under `flRademacherStreamMeasure`. -/
theorem iIndepFun_flRademacherCoord (i : Fin 2) :
    iIndepFun (flRademacherCoord i) flRademacherStreamMeasure := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (measurable_flRademacherCoord i)]
  have heval : (fun ω (t : ℕ) ↦ flRademacherCoord i t ω) = Function.eval i := by
    ext ω t
    rfl
  have hmp : MeasurePreserving (Function.eval i) flRademacherStreamMeasure
      rademacherStreamMeasure := by
    rw [flRademacherStreamMeasure_def]
    exact measurePreserving_eval (fun _ : Fin 2 ↦ rademacherStreamMeasure) i
  rw [heval, hmp.map_eq, rademacherStreamMeasure_def]
  have hmap : (fun t ↦ Measure.map (flRademacherCoord i t) flRademacherStreamMeasure) =
      fun _ ↦ TauCeti.Probability.rademacherMeasure := funext (map_flRademacherCoord i)
  rw [hmap]

/-- For each agent `i : Fin 2` and time `t : ℕ`, `flRademacherCoord i t` has the same
distribution as `flRademacherCoord i 0` under `flRademacherStreamMeasure`. -/
theorem identDistrib_flRademacherCoord (i : Fin 2) (t : ℕ) :
    IdentDistrib (flRademacherCoord i t) (flRademacherCoord i 0)
      flRademacherStreamMeasure flRademacherStreamMeasure :=
  ⟨(measurable_flRademacherCoord i t).aemeasurable,
    (measurable_flRademacherCoord i 0).aemeasurable,
    by rw [map_flRademacherCoord i t, map_flRademacherCoord i 0]⟩

/-- Joint measurability of `Function.uncurry (rademacherAddOracle grad dir)` when `grad` is
measurable. -/
theorem measurable_uncurry_rademacherAddOracle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {grad : E → E} (hgrad : Measurable grad) (dir : E) :
    Measurable (Function.uncurry (rademacherAddOracle grad dir)) := by
  have hfun : Function.uncurry (rademacherAddOracle grad dir) =
      fun p : E × ℝ ↦ grad p.1 + p.2 • dir := by
    ext ⟨x, ξ⟩
    simp
  rw [hfun]
  have hsmul : Measurable fun p : E × ℝ ↦ p.2 • dir :=
    (continuous_snd.smul continuous_const).measurable
  exact (hgrad.comp measurable_fst).add hsmul

/-- Whenever `P.map ξ = TauCeti.Probability.rademacherMeasure`, the additive Rademacher oracle
`rademacherAddOracle grad dir` is an unbiased estimator of `grad`. -/
theorem integral_rademacherAddOracle_of_map_eq {E Ω : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} (hξ_map : P.map ξ = TauCeti.Probability.rademacherMeasure)
    (grad : E → E) (dir x : E) :
    ∫ ω, rademacherAddOracle grad dir x (ξ ω) ∂P = grad x := by
  have hξ_aem : AEMeasurable ξ P :=
    TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure hξ_map
  have hcont : Continuous (fun t : ℝ ↦ rademacherAddOracle grad dir x t) := by
    have hfun : (fun t : ℝ ↦ rademacherAddOracle grad dir x t) = fun t ↦ grad x + t • dir := by
      ext t
      simp
    rw [hfun]
    exact continuous_const.add (continuous_id.smul continuous_const)
  rw [← integral_map hξ_aem hcont.aestronglyMeasurable, hξ_map,
    TauCeti.Probability.integral_rademacherMeasure]
  simp only [rademacherAddOracle_apply, smul_add, smul_smul]
  module

/-- Whenever `P` is a probability measure, `ξ` is measurable with law `rademacherMeasure`, and
`‖dir‖ = 1`, the additive Rademacher gradient noise has `HasNormSubgaussian _ 1 P`. -/
theorem hasNormSubgaussian_rademacherAddOracle_of_map_eq {E Ω : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} (hξ_map : P.map ξ = TauCeti.Probability.rademacherMeasure)
    (hξ_meas : Measurable ξ) (grad : E → E) {dir : E} (hdir : ‖dir‖ = 1) (x : E) :
    HasNormSubgaussian (fun ω ↦ rademacherAddOracle grad dir x (ξ ω) - grad x) 1 P := by
  have hfun : (fun ω ↦ rademacherAddOracle grad dir x (ξ ω) - grad x) =
      fun ω ↦ (ξ ω) • dir := by
    ext ω
    simp [rademacherAddOracle_apply]
  rw [hfun]
  have hae : ∀ᵐ ω ∂P, ‖(ξ ω) • dir‖ ≤ 1 := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      hξ_map] with ω hω
    rw [norm_smul, hdir, mul_one, Real.norm_eq_abs]
    rcases hω with h1 | h1 <;> simp [h1]
  exact HasNormSubgaussian.of_norm_le one_pos
    (hξ_meas.stronglyMeasurable.smul_const dir).aestronglyMeasurable hae

/-- Under `P.map ξ = TauCeti.Probability.rademacherMeasure` and `‖dir‖ = 1`, the additive
Rademacher gradient noise has unit second moment `∫ ω, ‖noise ω‖ ^ 2 ∂P = 1`. -/
theorem integral_norm_sq_rademacherAddOracle_noise_eq_one {E Ω : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} (hξ_map : P.map ξ = TauCeti.Probability.rademacherMeasure)
    (grad : E → E) {dir : E} (hdir : ‖dir‖ = 1) (x : E) :
    ∫ ω, ‖rademacherAddOracle grad dir x (ξ ω) - grad x‖ ^ 2 ∂P = 1 := by
  have hae : (fun ω ↦ ‖rademacherAddOracle grad dir x (ξ ω) - grad x‖ ^ 2) =ᵐ[P]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      hξ_map] with ω hω
    rw [rademacherAddOracle_apply, add_sub_cancel_left, norm_smul, hdir, mul_one,
      Real.norm_eq_abs, sq_abs]
    rcases hω with h1 | h1 <;> simp [h1]
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]

end RademacherOracles

/-! ### Joint satisfiability and theorem instantiation witnesses -/

section WitnessTheorems

private lemma log_hundred_pos : 0 < Real.log 100 :=
  Real.log_pos (by norm_num)

private lemma log_hundred_lt_five : Real.log 100 < 5 := by
  have hexp : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (100 : ℝ) < Real.exp 5 := by
    calc (100 : ℝ) < (2.7 : ℝ) ^ 5 := by norm_num
      _ ≤ (Real.exp 1) ^ 5 := by gcongr
      _ = Real.exp 5 := by
        rw [← Real.exp_nat_mul]
        norm_num
  calc Real.log 100 < Real.log (Real.exp 5) := Real.log_lt_log (by norm_num) hpow
    _ = 5 := Real.log_exp 5

private lemma norm_sq_one_one :
    ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp
  norm_num

private lemma anisoQuadObj_one_one_sub_pos {L : ℝ} (hL : 1 ≤ L) :
    0 < anisoQuadObj L (WithLp.toLp 2 ![1, 1]) - anisoQuadObj L 0 := by
  have h0 : anisoQuadObj L 0 = 0 := by simp [anisoQuadObj_apply]
  have hx0 : anisoQuadObj L (WithLp.toLp 2 ![1, 1]) = (L + 1) / 2 := by
    simp only [anisoQuadObj_apply, norm_sq_one_one]
    simp
    ring
  linarith

private lemma sineQuadObj_one_one_sub_pos :
    0 < sineQuadObj (WithLp.toLp 2 ![1, 1]) - sineQuadObj 0 := by
  have h0 : sineQuadObj 0 = 0 := by simp [sineQuadObj_apply]
  have hcos : 0 ≤ 1 - Real.cos 1 := sub_nonneg.mpr (Real.cos_le_one 1)
  have hx0 : sineQuadObj (WithLp.toLp 2 ![1, 1]) = (1 - Real.cos 1) + 1 / 2 := by
    simp [sineQuadObj_apply]
  linarith

private lemma flNoiseDir_norm (i : Fin 2) :
    ‖if i = 0 then unitDirA else unitDirB‖ = 1 := by
  by_cases hi : i = 0
  · simp [hi, norm_unitDirA]
  · simp [hi, norm_unitDirB]

/-- Non-vacuity and concrete instantiation witness for `sgd_noise_sq_norm_high_prob`,
`batchedSgd_noise_sq_norm_high_prob`, `batchedSgd_stronglyConvex_horizon_bound`, and
`batchedSgd_stronglyConvex_convergence` on the anisotropic strongly convex quadratic
`anisoQuadObj L` in dimension `d = 2` with `T = 100`, `K = 20`, `H = 5`, `μ = 1`,
`L = 5 / Real.log 100 > 1`, `α = 1 / (2 * L)`, `δ = 1 / 2`, `x₀ = (1, 1)`, and unit-variance
Rademacher noise along `unitDirA`. -/
theorem exists_stronglyConvex_batchedSgd_witness :
    ∃ (L α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      L = 5 / Real.log 100 ∧ α = 1 / (2 * L) ∧ x₀ = WithLp.toLp 2 ![1, 1] ∧ 0 < c ∧
        1 < L ∧ (20 : ℝ) = 4 * (L / 1) * Real.log (100 : ℕ) ∧
        TauCeti.HasLipschitzGrad L (anisoQuadObj L) (anisoQuadGrad L) ∧
        StrongConvexOn Set.univ 1 (anisoQuadObj L) ∧
        IsMinOn (anisoQuadObj L) Set.univ 0 ∧
        0 < anisoQuadObj L x₀ - anisoQuadObj L 0 ∧
        Measurable (Function.uncurry (rademacherAddOracle (anisoQuadGrad L) unitDirA)) ∧
        (∀ t, Measurable (rademacherCoord t)) ∧
        iIndepFun rademacherCoord rademacherStreamMeasure ∧
        (∀ t, IdentDistrib (rademacherCoord t) (rademacherCoord 0)
          rademacherStreamMeasure rademacherStreamMeasure) ∧
        (∀ x, ∫ ω, rademacherAddOracle (anisoQuadGrad L) unitDirA x (rademacherCoord 0 ω)
          ∂rademacherStreamMeasure = anisoQuadGrad L x) ∧
        (∀ x, HasNormSubgaussian (fun ω ↦
          rademacherAddOracle (anisoQuadGrad L) unitDirA x (rademacherCoord 0 ω) -
            anisoQuadGrad L x) 1 rademacherStreamMeasure) ∧
        (∀ x, ∫ ω, ‖rademacherAddOracle (anisoQuadGrad L) unitDirA x (rademacherCoord 0 ω) -
          anisoQuadGrad L x‖ ^ 2 ∂rademacherStreamMeasure = 1) ∧
        (1 - 1 / 2 : ℝ) ≤ rademacherStreamMeasure.real {ω | ∀ t < 100,
          ‖sgdNoise (rademacherAddOracle (anisoQuadGrad L) unitDirA) (anisoQuadGrad L)
            rademacherCoord α x₀ t ω‖ ^ 2 ≤
            (1 : ℝ) ^ 2 * Real.log ((100 : ℝ) * Real.exp 1 / (1 / 2))} ∧
        (1 - 1 / 2 : ℝ) ≤ rademacherStreamMeasure.real {ω | ∀ k < 20,
          ‖batchedSgdNoise (anisoQuadGrad L) (rademacherAddOracle (anisoQuadGrad L) unitDirA)
            rademacherCoord α 5 x₀ k ω‖ ^ 2 ≤
            c ^ 2 * (1 : ℝ) ^ 2 / (5 : ℝ) * Real.log (2 * (2 : ℝ) * (100 : ℝ) / (1 / 2))} ∧
        (1 - 1 / 2 : ℝ) ≤ rademacherStreamMeasure.real {ω |
          anisoQuadObj L (batchedSgdIter (rademacherAddOracle (anisoQuadGrad L) unitDirA)
            rademacherCoord α 5 x₀ 20 ω) - anisoQuadObj L 0 ≤
            (1 - α * 1 / 2) ^ 20 * (anisoQuadObj L x₀ - anisoQuadObj L 0) +
              4 * c ^ 2 * (1 : ℝ) ^ 2 / (1 * (5 : ℝ)) *
                Real.log (2 * (2 : ℝ) * (100 : ℝ) / (1 / 2))} ∧
        (1 - 1 / 2 : ℝ) ≤ rademacherStreamMeasure.real {ω |
          anisoQuadObj L (batchedSgdIter (rademacherAddOracle (anisoQuadGrad L) unitDirA)
            rademacherCoord α 5 x₀ 20 ω) - anisoQuadObj L 0 ≤
            (anisoQuadObj L x₀ - anisoQuadObj L 0) / (100 : ℝ) +
              16 * c ^ 2 * (L / 1) * (1 : ℝ) ^ 2 / (1 * (100 : ℝ)) *
                Real.log (100 : ℝ) * Real.log (2 * (2 : ℝ) * (100 : ℝ) / (1 / 2))} := by
  let L : ℝ := 5 / Real.log 100
  let α : ℝ := 1 / (2 * L)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let g := rademacherAddOracle (anisoQuadGrad L) unitDirA
  have hL_gt : 1 < L := (one_lt_div log_hundred_pos).mpr log_hundred_lt_five
  have hL_le : 1 ≤ L := hL_gt.le
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt
  have hK_eq : (20 : ℝ) = 4 * (L / 1) * Real.log (100 : ℕ) := by
    have hlog0 : Real.log 100 ≠ 0 := log_hundred_pos.ne'
    dsimp only [L]
    norm_num
    field_simp
    ring
  have hsmooth : TauCeti.HasLipschitzGrad L (anisoQuadObj L) (anisoQuadGrad L) :=
    hasLipschitzGrad_anisoQuadObj hL_le
  have hconv : StrongConvexOn Set.univ 1 (anisoQuadObj L) :=
    strongConvexOn_anisoQuadObj hL_le
  have hmin : IsMinOn (anisoQuadObj L) Set.univ 0 := isMinOn_anisoQuadObj hL_le
  have hgap : 0 < anisoQuadObj L x₀ - anisoQuadObj L 0 := anisoQuadObj_one_one_sub_pos hL_le
  have hg_meas : Measurable (Function.uncurry g) :=
    measurable_uncurry_rademacherAddOracle hsmooth.continuous_grad.measurable unitDirA
  have hunbiased :
      ∀ x, ∫ ω, g x (rademacherCoord 0 ω) ∂rademacherStreamMeasure = anisoQuadGrad L x :=
    fun x ↦ integral_rademacherAddOracle_of_map_eq (map_rademacherCoord 0)
      (anisoQuadGrad L) unitDirA x
  have hnsg : ∀ x, HasNormSubgaussian
      (fun ω ↦ g x (rademacherCoord 0 ω) - anisoQuadGrad L x) 1 rademacherStreamMeasure :=
    fun x ↦ hasNormSubgaussian_rademacherAddOracle_of_map_eq (map_rademacherCoord 0)
      (measurable_rademacherCoord 0) (anisoQuadGrad L) norm_unitDirA x
  have hvar : ∀ x, ∫ ω, ‖g x (rademacherCoord 0 ω) - anisoQuadGrad L x‖ ^ 2
      ∂rademacherStreamMeasure = 1 :=
    fun x ↦ integral_norm_sq_rademacherAddOracle_noise_eq_one (map_rademacherCoord 0)
      (anisoQuadGrad L) norm_unitDirA x
  have hsgd_noise := sgd_noise_sq_norm_high_prob (T := 100) (L := L) (σ := 1) (δ := 1 / 2)
    (α := α) (x₀ := x₀) (by decide) hsmooth hg_meas measurable_rademacherCoord
    iIndepFun_rademacherCoord identDistrib_rademacherCoord hnsg (by norm_num) (by norm_num)
  obtain ⟨c₁, hc₁, hbn⟩ := batchedSgd_noise_sq_norm_high_prob
  have hb_noise := hbn (d := 2) (T := 100) (K := 20) (H := 5) (σ := 1) (δ := 1 / 2)
    (α := α) (x₀ := x₀) (by decide) (by decide) (by decide) rfl
    hsmooth.continuous_grad.measurable hg_meas measurable_rademacherCoord
    iIndepFun_rademacherCoord identDistrib_rademacherCoord hunbiased hnsg
    (by norm_num) (by norm_num)
  obtain ⟨c₂, hc₂, hbh⟩ := batchedSgd_stronglyConvex_horizon_bound
  have hb_hor := hbh (d := 2) (T := 100) (K := 20) (H := 5) (L := L) (μ := 1) (σ := 1)
    (δ := 1 / 2) (α := α) (x₀ := x₀) (xStar := 0)
    (by decide) (by decide) (by decide) rfl hL_pos one_pos hsmooth hconv hmin hg_meas
    measurable_rademacherCoord iIndepFun_rademacherCoord identDistrib_rademacherCoord
    hunbiased hnsg (by norm_num) (by norm_num) (by dsimp only [α]; positivity) le_rfl
  obtain ⟨c₃, hc₃, hbc⟩ := batchedSgd_stronglyConvex_convergence
  have hb_conv := hbc (d := 2) (T := 100) (K := 20) (H := 5) (L := L) (μ := 1) (σ := 1)
    (δ := 1 / 2) (α := α) (x₀ := x₀) (xStar := 0)
    (by decide) (by decide) (by decide) rfl hK_eq hL_pos one_pos hsmooth hconv hmin hg_meas
    measurable_rademacherCoord iIndepFun_rademacherCoord identDistrib_rademacherCoord
    hunbiased hnsg (by norm_num) (by norm_num) rfl
  let c : ℝ := max c₁ (max c₂ c₃)
  have hc_pos : 0 < c := lt_of_lt_of_le hc₁ (le_max_left _ _)
  have hc1_le : c₁ ^ 2 ≤ c ^ 2 := by
    have h1 : c₁ ≤ c := le_max_left _ _
    nlinarith
  have hc2_le : c₂ ^ 2 ≤ c ^ 2 := by
    have h2 : c₂ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
    nlinarith
  have hc3_le : c₃ ^ 2 ≤ c ^ 2 := by
    have h3 : c₃ ≤ c := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith
  have hlog2 : 0 ≤ Real.log (2 * (2 : ℝ) * (100 : ℝ) / (1 / 2)) :=
    Real.log_nonneg (by norm_num)
  have hb_noise' : (1 - 1 / 2 : ℝ) ≤ rademacherStreamMeasure.real {ω | ∀ k < 20,
      ‖batchedSgdNoise (anisoQuadGrad L) g rademacherCoord α 5 x₀ k ω‖ ^ 2 ≤
        c ^ 2 * (1 : ℝ) ^ 2 / (5 : ℝ) * Real.log (2 * (2 : ℝ) * (100 : ℝ) / (1 / 2))} := by
    refine hb_noise.trans (measureReal_mono fun ω hω k hk ↦ ?_)
    have hk1 := hω k hk
    have hmono : c₁ ^ 2 * (1 : ℝ) ^ 2 / (5 : ℝ) *
        Real.log (2 * (2 : ℝ) * (100 : ℝ) / (1 / 2)) ≤
        c ^ 2 * (1 : ℝ) ^ 2 / (5 : ℝ) * Real.log (2 * (2 : ℝ) * (100 : ℝ) / (1 / 2)) := by
      gcongr
    exact hk1.trans hmono
  have hb_hor' : (1 - 1 / 2 : ℝ) ≤ rademacherStreamMeasure.real {ω |
      anisoQuadObj L (batchedSgdIter g rademacherCoord α 5 x₀ 20 ω) - anisoQuadObj L 0 ≤
        (1 - α * 1 / 2) ^ 20 * (anisoQuadObj L x₀ - anisoQuadObj L 0) +
          4 * c ^ 2 * (1 : ℝ) ^ 2 / (1 * (5 : ℝ)) *
            Real.log (2 * (2 : ℝ) * (100 : ℝ) / (1 / 2))} := by
    refine hb_hor.trans (measureReal_mono fun ω hω ↦ ?_)
    have hmono : 4 * c₂ ^ 2 * (1 : ℝ) ^ 2 / (1 * (5 : ℝ)) *
        Real.log (2 * (2 : ℝ) * (100 : ℝ) / (1 / 2)) ≤
        4 * c ^ 2 * (1 : ℝ) ^ 2 / (1 * (5 : ℝ)) *
          Real.log (2 * (2 : ℝ) * (100 : ℝ) / (1 / 2)) := by
      gcongr
    simp only [Set.mem_ofPred_eq, Nat.cast_ofNat] at hω ⊢
    exact hω.trans (add_le_add_right hmono _)
  have hb_conv' : (1 - 1 / 2 : ℝ) ≤ rademacherStreamMeasure.real {ω |
      anisoQuadObj L (batchedSgdIter g rademacherCoord α 5 x₀ 20 ω) - anisoQuadObj L 0 ≤
        (anisoQuadObj L x₀ - anisoQuadObj L 0) / (100 : ℝ) +
          16 * c ^ 2 * (L / 1) * (1 : ℝ) ^ 2 / (1 * (100 : ℝ)) *
            Real.log (100 : ℝ) * Real.log (2 * (2 : ℝ) * (100 : ℝ) / (1 / 2))} := by
    refine hb_conv.trans (measureReal_mono fun ω hω ↦ ?_)
    have hlog100 : 0 ≤ Real.log (100 : ℝ) := log_hundred_pos.le
    have hmono : 16 * c₃ ^ 2 * (L / 1) * (1 : ℝ) ^ 2 / (1 * (100 : ℝ)) *
        Real.log (100 : ℝ) * Real.log (2 * (2 : ℝ) * (100 : ℝ) / (1 / 2)) ≤
        16 * c ^ 2 * (L / 1) * (1 : ℝ) ^ 2 / (1 * (100 : ℝ)) *
          Real.log (100 : ℝ) * Real.log (2 * (2 : ℝ) * (100 : ℝ) / (1 / 2)) := by
      gcongr
    simp only [Set.mem_ofPred_eq, Nat.cast_ofNat] at hω ⊢
    exact hω.trans (add_le_add_right hmono _)
  refine ⟨L, α, x₀, c, rfl, rfl, rfl, hc_pos, hL_gt, hK_eq, hsmooth, hconv, hmin, hgap,
    hg_meas, measurable_rademacherCoord, iIndepFun_rademacherCoord, identDistrib_rademacherCoord,
    hunbiased, hnsg, hvar, hsgd_noise, hb_noise', hb_hor', hb_conv'⟩

/-- Non-vacuity and concrete instantiation witness for `batchedSgd_nonconvex_convergence` on the
non-convex smooth objective `sineQuadObj` in dimension `d = 2` with `T = 16`, `K = 4`, `H = 4`,
`L = 1`, `α = 1 / 2`, `σ = 1`, `δ = 1 / 2`, `x₀ = (1, 1)`, and unit-variance Rademacher noise
along `unitDirA`. -/
theorem exists_nonconvex_batchedSgd_witness :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      x₀ = WithLp.toLp 2 ![1, 1] ∧ 0 < c ∧
        (4 : ℝ) = Real.sqrt (16 : ℕ) ∧ (1 / 2 : ℝ) = 1 / (2 * 1) ∧
        TauCeti.HasLipschitzGrad 1 sineQuadObj sineQuadGrad ∧
        ¬ ConvexOn ℝ Set.univ sineQuadObj ∧
        IsMinOn sineQuadObj Set.univ 0 ∧
        0 < sineQuadObj x₀ - sineQuadObj 0 ∧
        Measurable (Function.uncurry (rademacherAddOracle sineQuadGrad unitDirA)) ∧
        (∀ t, Measurable (rademacherCoord t)) ∧
        iIndepFun rademacherCoord rademacherStreamMeasure ∧
        (∀ t, IdentDistrib (rademacherCoord t) (rademacherCoord 0)
          rademacherStreamMeasure rademacherStreamMeasure) ∧
        (∀ x, ∫ ω, rademacherAddOracle sineQuadGrad unitDirA x (rademacherCoord 0 ω)
          ∂rademacherStreamMeasure = sineQuadGrad x) ∧
        (∀ x, HasNormSubgaussian (fun ω ↦
          rademacherAddOracle sineQuadGrad unitDirA x (rademacherCoord 0 ω) - sineQuadGrad x)
          1 rademacherStreamMeasure) ∧
        (∀ x, ∫ ω, ‖rademacherAddOracle sineQuadGrad unitDirA x (rademacherCoord 0 ω) -
          sineQuadGrad x‖ ^ 2 ∂rademacherStreamMeasure = 1) ∧
        (1 - 1 / 2 : ℝ) ≤ rademacherStreamMeasure.real {ω |
          (4 : ℝ)⁻¹ * ∑ k : Fin 4, ‖sineQuadGrad (batchedSgdIter
            (rademacherAddOracle sineQuadGrad unitDirA) rademacherCoord (1 / 2) 4 x₀ k ω)‖ ^ 2 ≤
            8 * 1 * (sineQuadObj x₀ - sineQuadObj 0) / Real.sqrt (16 : ℕ) +
              8 * c ^ 2 * (1 : ℝ) ^ 2 / Real.sqrt (16 : ℕ) *
                Real.log (2 * (2 : ℝ) * (16 : ℝ) / (1 / 2))} := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let g := rademacherAddOracle sineQuadGrad unitDirA
  have hsqrt : (4 : ℝ) = Real.sqrt (16 : ℕ) := by
    rw [show (16 : ℕ) = 4 ^ 2 by norm_num, Nat.cast_pow, Real.sqrt_sq (by norm_num)]
    norm_cast
  have hα : (1 / 2 : ℝ) = 1 / (2 * 1) := by norm_num
  have hsmooth := hasLipschitzGrad_sineQuadObj
  have hmin := isMinOn_sineQuadObj
  have hgap : 0 < sineQuadObj x₀ - sineQuadObj 0 := sineQuadObj_one_one_sub_pos
  have hg_meas : Measurable (Function.uncurry g) :=
    measurable_uncurry_rademacherAddOracle hsmooth.continuous_grad.measurable unitDirA
  have hunbiased :
      ∀ x, ∫ ω, g x (rademacherCoord 0 ω) ∂rademacherStreamMeasure = sineQuadGrad x :=
    fun x ↦ integral_rademacherAddOracle_of_map_eq (map_rademacherCoord 0)
      sineQuadGrad unitDirA x
  have hnsg : ∀ x, HasNormSubgaussian
      (fun ω ↦ g x (rademacherCoord 0 ω) - sineQuadGrad x) 1 rademacherStreamMeasure :=
    fun x ↦ hasNormSubgaussian_rademacherAddOracle_of_map_eq (map_rademacherCoord 0)
      (measurable_rademacherCoord 0) sineQuadGrad norm_unitDirA x
  have hvar : ∀ x, ∫ ω, ‖g x (rademacherCoord 0 ω) - sineQuadGrad x‖ ^ 2
      ∂rademacherStreamMeasure = 1 :=
    fun x ↦ integral_norm_sq_rademacherAddOracle_noise_eq_one (map_rademacherCoord 0)
      sineQuadGrad norm_unitDirA x
  obtain ⟨c, hc, hnc⟩ := batchedSgd_nonconvex_convergence
  have hbound := hnc (d := 2) (T := 16) (K := 4) (H := 4) (L := 1) (σ := 1) (δ := 1 / 2)
    (α := 1 / 2) (x₀ := x₀) (xStar := 0)
    (by decide) (by decide) (by decide) rfl hsqrt one_pos hsmooth hmin hg_meas
    measurable_rademacherCoord iIndepFun_rademacherCoord identDistrib_rademacherCoord
    hunbiased hnsg (by norm_num) (by norm_num) hα
  exact ⟨x₀, c, rfl, hc, hsqrt, hα, hsmooth, not_convexOn_sineQuadObj, hmin, hgap, hg_meas,
    measurable_rademacherCoord, iIndepFun_rademacherCoord, identDistrib_rademacherCoord,
    hunbiased, hnsg, hvar, hbound⟩

/-- Non-vacuity and concrete instantiation witness for `batchedFl_noise_sq_norm_high_prob` and
`batchedFl_stronglyConvex_convergence` with `M = 2` heterogeneous, individually non-convex local
objectives `hetScLocalObj L`, `d = 2`, `T = 50`, `K = 25`, `H = 2`, `μ = 1`,
`L = 25 / (4 * Real.log 100) > 1`, `α = 1 / (2 * L)`, `δ = 1 / 2`, `x₀ = (1, 1)`, and
unit-variance Rademacher noise along distinct directions `unitDirA` and `unitDirB`. -/
theorem exists_stronglyConvex_batchedFl_witness :
    ∃ (L α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      L = 25 / (4 * Real.log 100) ∧ α = 1 / (2 * L) ∧ x₀ = WithLp.toLp 2 ![1, 1] ∧ 0 < c ∧
        1 < L ∧ (25 : ℝ) = 4 * (L / 1) * Real.log ((2 : ℝ) * (50 : ℝ)) ∧
        (∀ i x, HasFDerivAt (hetScLocalObj L i) (innerSL ℝ (hetScLocalGrad L i x)) x) ∧
        TauCeti.HasLipschitzGrad L (flGlobalObj 2 (hetScLocalObj L))
          (flGlobalGrad 2 (hetScLocalGrad L)) ∧
        StrongConvexOn Set.univ 1 (flGlobalObj 2 (hetScLocalObj L)) ∧
        IsMinOn (flGlobalObj 2 (hetScLocalObj L)) Set.univ 0 ∧
        ¬ ConvexOn ℝ Set.univ (hetScLocalObj L 0) ∧
        ¬ ConvexOn ℝ Set.univ (hetScLocalObj L 1) ∧
        hetScLocalObj L 0 ≠ hetScLocalObj L 1 ∧
        0 < flGlobalObj 2 (hetScLocalObj L) x₀ - flGlobalObj 2 (hetScLocalObj L) 0 ∧
        (∀ i, Measurable (Function.uncurry
          (rademacherAddOracle (hetScLocalGrad L i) (if i = 0 then unitDirA else unitDirB)))) ∧
        (∀ i t, Measurable (flRademacherCoord i t)) ∧
        iIndepFun (fun i ω (t : ℕ) ↦ flRademacherCoord i t ω) flRademacherStreamMeasure ∧
        (∀ i, iIndepFun (flRademacherCoord i) flRademacherStreamMeasure) ∧
        (∀ i t, IdentDistrib (flRademacherCoord i t) (flRademacherCoord i 0)
          flRademacherStreamMeasure flRademacherStreamMeasure) ∧
        (∀ i x, ∫ ω, rademacherAddOracle (hetScLocalGrad L i)
          (if i = 0 then unitDirA else unitDirB) x (flRademacherCoord i 0 ω)
          ∂flRademacherStreamMeasure = hetScLocalGrad L i x) ∧
        (∀ i x, HasNormSubgaussian (fun ω ↦ rademacherAddOracle (hetScLocalGrad L i)
          (if i = 0 then unitDirA else unitDirB) x (flRademacherCoord i 0 ω) -
          hetScLocalGrad L i x) 1 flRademacherStreamMeasure) ∧
        (∀ i x, ∫ ω, ‖rademacherAddOracle (hetScLocalGrad L i)
          (if i = 0 then unitDirA else unitDirB) x (flRademacherCoord i 0 ω) -
          hetScLocalGrad L i x‖ ^ 2 ∂flRademacherStreamMeasure = 1) ∧
        (1 - 1 / 2 : ℝ) ≤ flRademacherStreamMeasure.real {ω | ∀ k < 25,
          ‖batchedFlAvgNoise 2 (flGlobalGrad 2 (hetScLocalGrad L))
            (fun i ↦ rademacherAddOracle (hetScLocalGrad L i)
              (if i = 0 then unitDirA else unitDirB))
            flRademacherCoord α 2 x₀ k ω‖ ^ 2 ≤
            c ^ 2 * (1 : ℝ) ^ 2 / ((2 : ℝ) * (2 : ℝ)) *
              Real.log (2 * (2 : ℝ) * (50 : ℝ) / (1 / 2))} ∧
        (1 - 1 / 2 : ℝ) ≤ flRademacherStreamMeasure.real {ω |
          flGlobalObj 2 (hetScLocalObj L) (batchedFlGlobalIter 2
            (fun i ↦ rademacherAddOracle (hetScLocalGrad L i)
              (if i = 0 then unitDirA else unitDirB))
            flRademacherCoord α 2 x₀ 25 ω) - flGlobalObj 2 (hetScLocalObj L) 0 ≤
            (flGlobalObj 2 (hetScLocalObj L) x₀ - flGlobalObj 2 (hetScLocalObj L) 0) /
                ((2 : ℝ) * (50 : ℝ)) +
              16 * c ^ 2 * (L / 1) * (1 : ℝ) ^ 2 / (1 * ((2 : ℝ) * (50 : ℝ))) *
                Real.log ((2 : ℝ) * (50 : ℝ)) * Real.log (2 * (2 : ℝ) * (50 : ℝ) / (1 / 2))} := by
  let L : ℝ := 25 / (4 * Real.log 100)
  let α : ℝ := 1 / (2 * L)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let dir : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then unitDirA else unitDirB
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ rademacherAddOracle (hetScLocalGrad L i) (dir i)
  have hL_gt : 1 < L := by
    rw [show L = 25 / (4 * Real.log 100) by rfl, one_lt_div (mul_pos (by norm_num) log_hundred_pos)]
    linarith [log_hundred_lt_five]
  have hL_le : 1 ≤ L := hL_gt.le
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt
  have hK_eq : (25 : ℝ) = 4 * (L / 1) * Real.log ((2 : ℝ) * (50 : ℝ)) := by
    have hlog0 : Real.log 100 ≠ 0 := log_hundred_pos.ne'
    dsimp only [L]
    norm_num
    field_simp
  have hderiv : ∀ i x, HasFDerivAt (hetScLocalObj L i) (innerSL ℝ (hetScLocalGrad L i x)) x :=
    hasFDerivAt_hetScLocalObj L
  have hsmooth : TauCeti.HasLipschitzGrad L (flGlobalObj 2 (hetScLocalObj L))
      (flGlobalGrad 2 (hetScLocalGrad L)) := by
    rw [flGlobalObj_hetScLocalObj, flGlobalGrad_hetScLocalGrad]
    exact hasLipschitzGrad_anisoQuadObj hL_le
  have hconv : StrongConvexOn Set.univ 1 (flGlobalObj 2 (hetScLocalObj L)) := by
    rw [flGlobalObj_hetScLocalObj]
    exact strongConvexOn_anisoQuadObj hL_le
  have hmin : IsMinOn (flGlobalObj 2 (hetScLocalObj L)) Set.univ 0 := by
    rw [flGlobalObj_hetScLocalObj]
    exact isMinOn_anisoQuadObj hL_le
  have hgap : 0 < flGlobalObj 2 (hetScLocalObj L) x₀ - flGlobalObj 2 (hetScLocalObj L) 0 := by
    rw [flGlobalObj_hetScLocalObj]
    exact anisoQuadObj_one_one_sub_pos hL_le
  have hgradFi : ∀ i, Measurable (hetScLocalGrad L i) :=
    fun i ↦ measurable_of_forall_hasFDerivAt_euclidean (hderiv i)
  have hg_meas : ∀ i, Measurable (Function.uncurry (g i)) :=
    fun i ↦ measurable_uncurry_rademacherAddOracle (hgradFi i) (dir i)
  have hunbiased : ∀ i x, ∫ ω, g i x (flRademacherCoord i 0 ω) ∂flRademacherStreamMeasure =
      hetScLocalGrad L i x :=
    fun i x ↦ integral_rademacherAddOracle_of_map_eq (map_flRademacherCoord i 0)
      (hetScLocalGrad L i) (dir i) x
  have hnsg : ∀ i x, HasNormSubgaussian
      (fun ω ↦ g i x (flRademacherCoord i 0 ω) - hetScLocalGrad L i x) 1
      flRademacherStreamMeasure :=
    fun i x ↦ hasNormSubgaussian_rademacherAddOracle_of_map_eq (map_flRademacherCoord i 0)
      (measurable_flRademacherCoord i 0) (hetScLocalGrad L i) (flNoiseDir_norm i) x
  have hvar : ∀ i x, ∫ ω, ‖g i x (flRademacherCoord i 0 ω) - hetScLocalGrad L i x‖ ^ 2
      ∂flRademacherStreamMeasure = 1 :=
    fun i x ↦ integral_norm_sq_rademacherAddOracle_noise_eq_one (map_flRademacherCoord i 0)
      (hetScLocalGrad L i) (flNoiseDir_norm i) x
  obtain ⟨c₁, hc₁, hfln⟩ := batchedFl_noise_sq_norm_high_prob
  have hb_noise := hfln (d := 2) (M := 2) (T := 50) (K := 25) (H := 2) (σ := 1) (δ := 1 / 2)
    (α := α) (x₀ := x₀) (by decide) (by decide) (by decide) (by decide) rfl
    hgradFi hg_meas measurable_flRademacherCoord iIndepFun_flRademacherStream
    iIndepFun_flRademacherCoord identDistrib_flRademacherCoord hunbiased hnsg
    (by norm_num) (by norm_num)
  obtain ⟨c₂, hc₂, hflc⟩ := batchedFl_stronglyConvex_convergence
  have hb_conv := hflc (d := 2) (M := 2) (T := 50) (K := 25) (H := 2) (L := L) (μ := 1) (σ := 1)
    (δ := 1 / 2) (α := α) (x₀ := x₀) (xStar := 0) (by decide) (by decide) (by decide) (by decide)
    rfl hK_eq hL_pos one_pos hderiv hsmooth hconv hmin hg_meas measurable_flRademacherCoord
    iIndepFun_flRademacherStream iIndepFun_flRademacherCoord identDistrib_flRademacherCoord
    hunbiased hnsg (by norm_num) (by norm_num) rfl
  let c : ℝ := max c₁ c₂
  have hc_pos : 0 < c := lt_of_lt_of_le hc₁ (le_max_left _ _)
  have hc1_le : c₁ ^ 2 ≤ c ^ 2 := by
    have h1 : c₁ ≤ c := le_max_left _ _
    nlinarith
  have hc2_le : c₂ ^ 2 ≤ c ^ 2 := by
    have h2 : c₂ ≤ c := le_max_right _ _
    nlinarith
  have hlog2 : 0 ≤ Real.log (2 * (2 : ℝ) * (50 : ℝ) / (1 / 2)) :=
    Real.log_nonneg (by norm_num)
  have hlog100 : 0 ≤ Real.log ((2 : ℝ) * (50 : ℝ)) := by
    simpa only [show (2 : ℝ) * (50 : ℝ) = 100 by norm_num] using log_hundred_pos.le
  have hb_noise' : (1 - 1 / 2 : ℝ) ≤ flRademacherStreamMeasure.real {ω | ∀ k < 25,
      ‖batchedFlAvgNoise 2 (flGlobalGrad 2 (hetScLocalGrad L)) g flRademacherCoord α 2 x₀ k ω‖ ^ 2 ≤
        c ^ 2 * (1 : ℝ) ^ 2 / ((2 : ℝ) * (2 : ℝ)) *
          Real.log (2 * (2 : ℝ) * (50 : ℝ) / (1 / 2))} := by
    refine hb_noise.trans (measureReal_mono fun ω hω k hk ↦ ?_)
    have hk1 := hω k hk
    have hmono : c₁ ^ 2 * (1 : ℝ) ^ 2 / ((2 : ℝ) * (2 : ℝ)) *
        Real.log (2 * (2 : ℝ) * (50 : ℝ) / (1 / 2)) ≤
        c ^ 2 * (1 : ℝ) ^ 2 / ((2 : ℝ) * (2 : ℝ)) *
          Real.log (2 * (2 : ℝ) * (50 : ℝ) / (1 / 2)) := by
      gcongr
    exact hk1.trans hmono
  have hb_conv' : (1 - 1 / 2 : ℝ) ≤ flRademacherStreamMeasure.real {ω |
      flGlobalObj 2 (hetScLocalObj L) (batchedFlGlobalIter 2 g flRademacherCoord α 2 x₀ 25 ω) -
          flGlobalObj 2 (hetScLocalObj L) 0 ≤
        (flGlobalObj 2 (hetScLocalObj L) x₀ - flGlobalObj 2 (hetScLocalObj L) 0) /
            ((2 : ℝ) * (50 : ℝ)) +
          16 * c ^ 2 * (L / 1) * (1 : ℝ) ^ 2 / (1 * ((2 : ℝ) * (50 : ℝ))) *
            Real.log ((2 : ℝ) * (50 : ℝ)) * Real.log (2 * (2 : ℝ) * (50 : ℝ) / (1 / 2))} := by
    refine hb_conv.trans (measureReal_mono fun ω hω ↦ ?_)
    have hmono : 16 * c₂ ^ 2 * (L / 1) * (1 : ℝ) ^ 2 / (1 * ((2 : ℝ) * (50 : ℝ))) *
        Real.log ((2 : ℝ) * (50 : ℝ)) * Real.log (2 * (2 : ℝ) * (50 : ℝ) / (1 / 2)) ≤
        16 * c ^ 2 * (L / 1) * (1 : ℝ) ^ 2 / (1 * ((2 : ℝ) * (50 : ℝ))) *
          Real.log ((2 : ℝ) * (50 : ℝ)) * Real.log (2 * (2 : ℝ) * (50 : ℝ) / (1 / 2)) := by
      gcongr
    simp only [Set.mem_ofPred_eq, Nat.cast_ofNat] at hω ⊢
    exact hω.trans (add_le_add_right hmono _)
  refine ⟨L, α, x₀, c, rfl, rfl, rfl, hc_pos, hL_gt, hK_eq, hderiv, hsmooth, hconv, hmin,
    not_convexOn_hetScLocalObj_zero L, not_convexOn_hetScLocalObj_one L,
    hetScLocalObj_zero_ne_one L, hgap, hg_meas, measurable_flRademacherCoord,
    iIndepFun_flRademacherStream, iIndepFun_flRademacherCoord, identDistrib_flRademacherCoord,
    hunbiased, hnsg, hvar, hb_noise', hb_conv'⟩

/-- Non-vacuity and concrete instantiation witness for `batchedFl_nonconvex_convergence` with
`M = 2` heterogeneous local objectives `hetNcLocalObj`, non-convex global average `sineQuadObj`,
`d = 2`, `T = 8`, `K = 4`, `H = 2`, `L = 1`, `α = 1 / 2`, `σ = 1`, `δ = 1 / 2`, `x₀ = (1, 1)`,
and unit-variance Rademacher noise along distinct directions `unitDirA` and `unitDirB`. -/
theorem exists_nonconvex_batchedFl_witness :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      x₀ = WithLp.toLp 2 ![1, 1] ∧ 0 < c ∧
        (4 : ℝ) = Real.sqrt ((2 : ℝ) * (8 : ℝ)) ∧ (1 / 2 : ℝ) = 1 / (2 * 1) ∧
        (∀ i x, HasFDerivAt (hetNcLocalObj i) (innerSL ℝ (hetNcLocalGrad i x)) x) ∧
        TauCeti.HasLipschitzGrad 1 (flGlobalObj 2 hetNcLocalObj)
          (flGlobalGrad 2 hetNcLocalGrad) ∧
        IsMinOn (flGlobalObj 2 hetNcLocalObj) Set.univ 0 ∧
        ¬ ConvexOn ℝ Set.univ (flGlobalObj 2 hetNcLocalObj) ∧
        hetNcLocalObj 0 ≠ hetNcLocalObj 1 ∧
        0 < flGlobalObj 2 hetNcLocalObj x₀ - flGlobalObj 2 hetNcLocalObj 0 ∧
        (∀ i, Measurable (Function.uncurry
          (rademacherAddOracle (hetNcLocalGrad i) (if i = 0 then unitDirA else unitDirB)))) ∧
        (∀ i t, Measurable (flRademacherCoord i t)) ∧
        iIndepFun (fun i ω (t : ℕ) ↦ flRademacherCoord i t ω) flRademacherStreamMeasure ∧
        (∀ i, iIndepFun (flRademacherCoord i) flRademacherStreamMeasure) ∧
        (∀ i t, IdentDistrib (flRademacherCoord i t) (flRademacherCoord i 0)
          flRademacherStreamMeasure flRademacherStreamMeasure) ∧
        (∀ i x, ∫ ω, rademacherAddOracle (hetNcLocalGrad i)
          (if i = 0 then unitDirA else unitDirB) x (flRademacherCoord i 0 ω)
          ∂flRademacherStreamMeasure = hetNcLocalGrad i x) ∧
        (∀ i x, HasNormSubgaussian (fun ω ↦ rademacherAddOracle (hetNcLocalGrad i)
          (if i = 0 then unitDirA else unitDirB) x (flRademacherCoord i 0 ω) -
          hetNcLocalGrad i x) 1 flRademacherStreamMeasure) ∧
        (∀ i x, ∫ ω, ‖rademacherAddOracle (hetNcLocalGrad i)
          (if i = 0 then unitDirA else unitDirB) x (flRademacherCoord i 0 ω) -
          hetNcLocalGrad i x‖ ^ 2 ∂flRademacherStreamMeasure = 1) ∧
        (1 - 1 / 2 : ℝ) ≤ flRademacherStreamMeasure.real {ω |
          (4 : ℝ)⁻¹ * ∑ k : Fin 4,
            ‖flGlobalGrad 2 hetNcLocalGrad (batchedFlGlobalIter 2
              (fun i ↦ rademacherAddOracle (hetNcLocalGrad i)
                (if i = 0 then unitDirA else unitDirB))
              flRademacherCoord (1 / 2) 2 x₀ k ω)‖ ^ 2 ≤
            8 * 1 * (flGlobalObj 2 hetNcLocalObj x₀ - flGlobalObj 2 hetNcLocalObj 0) /
                Real.sqrt ((2 : ℝ) * (8 : ℝ)) +
              8 * c ^ 2 * (1 : ℝ) ^ 2 / Real.sqrt ((2 : ℝ) * (8 : ℝ)) *
                Real.log (2 * (2 : ℝ) * (8 : ℝ) / (1 / 2))} := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let dir : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then unitDirA else unitDirB
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ rademacherAddOracle (hetNcLocalGrad i) (dir i)
  have hsqrt : (4 : ℝ) = Real.sqrt ((2 : ℝ) * (8 : ℝ)) := by
    rw [show (2 : ℝ) * (8 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hα : (1 / 2 : ℝ) = 1 / (2 * 1) := by norm_num
  have hderiv : ∀ i x, HasFDerivAt (hetNcLocalObj i) (innerSL ℝ (hetNcLocalGrad i x)) x :=
    hasFDerivAt_hetNcLocalObj
  have hsmooth : TauCeti.HasLipschitzGrad 1 (flGlobalObj 2 hetNcLocalObj)
      (flGlobalGrad 2 hetNcLocalGrad) := by
    rw [flGlobalObj_hetNcLocalObj, flGlobalGrad_hetNcLocalGrad]
    exact hasLipschitzGrad_sineQuadObj
  have hmin : IsMinOn (flGlobalObj 2 hetNcLocalObj) Set.univ 0 := by
    rw [flGlobalObj_hetNcLocalObj]
    exact isMinOn_sineQuadObj
  have hnc : ¬ ConvexOn ℝ Set.univ (flGlobalObj 2 hetNcLocalObj) := by
    rw [flGlobalObj_hetNcLocalObj]
    exact not_convexOn_sineQuadObj
  have hgap : 0 < flGlobalObj 2 hetNcLocalObj x₀ - flGlobalObj 2 hetNcLocalObj 0 := by
    rw [flGlobalObj_hetNcLocalObj]
    exact sineQuadObj_one_one_sub_pos
  have hgradFi : ∀ i, Measurable (hetNcLocalGrad i) :=
    fun i ↦ measurable_of_forall_hasFDerivAt_euclidean (hderiv i)
  have hg_meas : ∀ i, Measurable (Function.uncurry (g i)) :=
    fun i ↦ measurable_uncurry_rademacherAddOracle (hgradFi i) (dir i)
  have hunbiased : ∀ i x, ∫ ω, g i x (flRademacherCoord i 0 ω) ∂flRademacherStreamMeasure =
      hetNcLocalGrad i x :=
    fun i x ↦ integral_rademacherAddOracle_of_map_eq (map_flRademacherCoord i 0)
      (hetNcLocalGrad i) (dir i) x
  have hnsg : ∀ i x, HasNormSubgaussian
      (fun ω ↦ g i x (flRademacherCoord i 0 ω) - hetNcLocalGrad i x) 1
      flRademacherStreamMeasure :=
    fun i x ↦ hasNormSubgaussian_rademacherAddOracle_of_map_eq (map_flRademacherCoord i 0)
      (measurable_flRademacherCoord i 0) (hetNcLocalGrad i) (flNoiseDir_norm i) x
  have hvar : ∀ i x, ∫ ω, ‖g i x (flRademacherCoord i 0 ω) - hetNcLocalGrad i x‖ ^ 2
      ∂flRademacherStreamMeasure = 1 :=
    fun i x ↦ integral_norm_sq_rademacherAddOracle_noise_eq_one (map_flRademacherCoord i 0)
      (hetNcLocalGrad i) (flNoiseDir_norm i) x
  obtain ⟨c, hc, hflnc⟩ := batchedFl_nonconvex_convergence
  have hbound := hflnc (d := 2) (M := 2) (T := 8) (K := 4) (H := 2) (L := 1) (σ := 1)
    (δ := 1 / 2) (α := 1 / 2) (x₀ := x₀) (xStar := 0)
    (by decide) (by decide) (by decide) (by decide) rfl hsqrt one_pos hderiv hsmooth hmin
    hg_meas measurable_flRademacherCoord iIndepFun_flRademacherStream iIndepFun_flRademacherCoord
    identDistrib_flRademacherCoord hunbiased hnsg (by norm_num) (by norm_num) hα
  exact ⟨x₀, c, rfl, hc, hsqrt, hα, hderiv, hsmooth, hmin, hnc, hetNcLocalObj_zero_ne_one, hgap,
    hg_meas, measurable_flRademacherCoord, iIndepFun_flRademacherStream,
    iIndepFun_flRademacherCoord, identDistrib_flRademacherCoord, hunbiased, hnsg, hvar, hbound⟩

end WitnessTheorems

end Papers.arxiv_2609_12765.Optimization

end

end
