module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff Murugan, Hendrik J. R. van Zyl, "A
   Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics", arXiv:2602.02106 (v2),
   https://arxiv.org/abs/2602.02106. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import Papers.arxiv_2602_02106.KeldyshAction
public import Papers.arxiv_2602_02106.SchwingerKeldysh
public import Papers.arxiv_2602_02106.SemiclassicalFlow
public import Papers.arxiv_2602_02106.TightBinding
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Topology.Instances.Matrix
import PaperLib.Probability.FunctionalLimit.Donsker
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Krylov Fluctuations from the Schwinger--Keldysh Loop Expansion

Appendix B and Section 7 loop-susceptibility scaling of Murugan and van Zyl (`arXiv:2602.02106v2`),
proved under standard Lean axioms.
* Appendix B (lines 1188--1248): `msrjdLinearAction`, `deriv_keldyshAction_eq_msrjdLinearAction`,
  `msrjdLinearAction_eq_zero_of_trajectory`, `stabilityMatrix`, `trace_stabilityMatrix`,
  `det_stabilityMatrix`, `stabilityMatrix_growingManifold`, `symplecticResponse`,
  `hasDerivAt_msrjdIntegrand_fluctuation`, `skQuadraticAction`, `re_mul_I_skQuadraticAction_nonpos`.
* Appendix B.1 (lines 1249--1293): `IsPropagator`, `IsRetardedPropagator`, `retardedOfPropagator`,
  `fundamentalPropagator`, `det_eq_one_of_trace_eq_zero`, `duhamelSolution`,
  `hasDerivAt_duhamelSolution`, `eq_duhamelSolution_of_hasDerivAt`, `fluctuationCovariance`,
  `loopPositionVariance`, `transpose_fluctuationCovariance`, `fluctuationCovariance_posSemidef`,
  `loopPositionVariance_nonneg`, `hasDerivAt_fluctuationCovariance`.
* Stochastic Wiener-integral Langevin realization (`main.tex:1257-1291`): `duhamelKernelLp`,
  `duhamelKernelLp_ae_eq`, `duhamelNoiseVec`, `integral_duhamelNoiseVec_eq_zero`,
  `hasGaussianLaw_duhamelNoiseVec`, `covariance_duhamelNoiseVec`, `variance_duhamelNoiseVec`,
  and unconditional witness `exists_duhamelNoiseVec_witness` on two independent standard
  Brownian motions.
* Appendix B.2 & Section 7 (lines 1294--1312, 1070--1093): `growingManifoldPropagator`,
  `hasDerivAt_growingManifoldPropagator`, `loopPositionVariance_growingManifoldPropagator`,
  `loopPositionVariance_crossover_bounds`, `growingManifoldPropagator_transverse_integral_bounds`,
  `loopPositionVariance_postCrossover_ge`, `rescaled_loopPositionVariance_ge`,
  `loopPositionVariance_linear_fixedPoint`.
* Errata: Appendix B.1 (lines 1236--1248) pairs `∂_t - A(t)` with `symplecticResponse (η_q t) =
  (p_q, -n_q)`; Section 7 (lines 1081--1093) & Appendix B.2 (lines 1294--1312) have `Var[n(t)] ~
  e^{4 α t}` for `b'(n) ≥ α > 0`, so linear `Θ(t_*)` scaling holds for `Var[n(t_*)]` and
  `e^{-4 α (t - t_*)} Var[n(t)]`.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_02106

open Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.Operator Topology
attribute [local instance] Matrix.linftyOpTopologicalSpace

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ
private def matEntryCLM (i j : Fin 2) : Mat2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous ⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun M ↦ by
    rw [one_mul]; exact Matrix.norm_apply_le_linfty_opNorm M i j
@[simp] private lemma matEntryCLM_apply (i j : Fin 2) (M : Mat2) : matEntryCLM i j M = M i j := rfl
private def mulVecCLM (P : Mat2) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mkContinuous ⟨⟨fun v ↦ P *ᵥ v, Matrix.mulVec_add P⟩, fun _ _ ↦ by
    simp [Matrix.mulVec_smul]⟩ ‖P‖ fun v ↦ Matrix.linfty_opNorm_mulVec P v
private def leftRightMulCLM (P Q : Mat2) : Mat2 →L[ℝ] Mat2 :=
  LinearMap.mkContinuous ⟨⟨fun M ↦ P * M * Q, fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]⟩,
    fun _ _ ↦ by ext; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
      RingHom.id_apply]⟩ (‖P‖ * ‖Q‖) fun M ↦ (Matrix.linfty_opNorm_mul (P * M) Q).trans
        ((mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul P M) (norm_nonneg Q)).trans_eq
          (by ring))
private lemma sq_exp (x : ℝ) : Real.exp x ^ 2 = Real.exp (2 * x) := by
  rw [sq, ← Real.exp_add, two_mul]
private lemma continuous_matrix_iff {α : Type*} [TopologicalSpace α] {M : α → Mat2} :
    Continuous M ↔ ∀ i j : Fin 2, Continuous (fun s ↦ M s i j) := by
  rw [Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℝ]
  exact ⟨fun h i j ↦ h.matrix_elem i j, continuous_matrix⟩
private def transposeCLE : Mat2 ≃L[ℝ] Mat2 where
  toFun := Matrix.transpose
  invFun := Matrix.transpose
  left_inv := Matrix.transpose_transpose
  right_inv := Matrix.transpose_transpose
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := by ext; simp
  continuous_toFun := continuous_matrix_iff.mpr fun i j ↦ (matEntryCLM j i).continuous
  continuous_invFun := continuous_matrix_iff.mpr fun i j ↦ (matEntryCLM j i).continuous
private lemma continuousOn_matrix_iff {S : Set ℝ} {M : ℝ → Mat2} :
    ContinuousOn M S ↔ ∀ i j : Fin 2, ContinuousOn (fun s ↦ M s i j) S := by
  simp only [continuousOn_iff_continuous_domRestrict]; exact continuous_matrix_iff
private lemma continuous_mulVec {α : Type*} [TopologicalSpace α] {M : α → Mat2} {v : α → Fin 2 → ℝ}
    (hM : Continuous M) (hv : Continuous v) : Continuous (fun s ↦ M s *ᵥ v s) := by
  rw [Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℝ] at hM; exact hM.matrix_mulVec hv
private lemma continuous_matrix_mul {α : Type*} [TopologicalSpace α] {M N : α → Mat2}
    (hM : Continuous M) (hN : Continuous N) : Continuous (fun s ↦ M s * N s) := by
  rw [Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℝ] at hM hN ⊢; exact hM.matrix_mul hN
private lemma continuousOn_matrix_mul {S : Set ℝ} {M N : ℝ → Mat2} (hM : ContinuousOn M S)
    (hN : ContinuousOn N S) : ContinuousOn (fun s ↦ M s * N s) S := by
  rw [continuousOn_iff_continuous_domRestrict] at hM hN ⊢; exact continuous_matrix_mul hM hN
private lemma matrix_eq_sum_basis (M : Mat2) : M = M 0 0 • Matrix.of ![![1, 0], ![0, 0]] +
    M 0 1 • Matrix.of ![![0, 1], ![0, 0]] + M 1 0 • Matrix.of ![![0, 0], ![1, 0]] +
    M 1 1 • Matrix.of ![![0, 0], ![0, 1]] := by ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma hasDerivAt_matrix_iff {M : ℝ → Mat2} {M' : Mat2} {t : ℝ} :
    HasDerivAt M M' t ↔ ∀ i j : Fin 2, HasDerivAt (fun u ↦ M u i j) (M' i j) t := by
  refine ⟨fun h i j ↦ (matEntryCLM i j).hasFDerivAt.comp_hasDerivAt t h, fun h ↦ ?_⟩
  have hs := (((h 0 0).smul_const (Matrix.of ![![(1 : ℝ), 0], ![0, 0]])).add
    ((h 0 1).smul_const (Matrix.of ![![(0 : ℝ), 1], ![0, 0]]))).add
    ((h 1 0).smul_const (Matrix.of ![![(0 : ℝ), 0], ![1, 0]])) |>.add
    ((h 1 1).smul_const (Matrix.of ![![(0 : ℝ), 0], ![0, 1]]))
  exact (hs.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
    simp only [Pi.add_apply]; exact matrix_eq_sum_basis (M u))).congr_deriv
    (matrix_eq_sum_basis M').symm
private lemma hasDerivAt_matrix_mul {M N : ℝ → Mat2} {M' N' : Mat2} {t : ℝ}
    (hM : HasDerivAt M M' t) (hN : HasDerivAt N N' t) :
    HasDerivAt (fun u ↦ M u * N u) (M' * N t + M t * N') t := by
  rw [hasDerivAt_matrix_iff] at hM hN ⊢; intro i j
  refine ((((hM i 0).mul (hN 0 j)).add ((hM i 1).mul (hN 1 j))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two])).congr_deriv
    (by simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring)
private lemma hasDerivAt_mulVec {M : ℝ → Mat2} {M' : Mat2} {v : ℝ → Fin 2 → ℝ} {v' : Fin 2 → ℝ}
    {t : ℝ} (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun u ↦ M u *ᵥ v u) (M' *ᵥ v t + M t *ᵥ v') t := by
  rw [hasDerivAt_matrix_iff] at hM; rw [hasDerivAt_pi] at hv ⊢; intro i
  exact ((((hM i 0).mul (hv 0)).add ((hM i 1).mul (hv 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]))
    |>.congr_deriv (by simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
private lemma continuous_matrix_inv {X : ℝ → Mat2} (hX : Continuous X)
    (hdet : ∀ t : ℝ, (X t).det ≠ 0) : Continuous (fun t ↦ (X t)⁻¹) := by
  rw [Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℝ] at hX
  exact continuous_matrix_iff.mpr fun i j ↦ by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact (hX.matrix_det.inv₀ hdet).mul (hX.matrix_adjugate.matrix_elem i j)
private lemma hasDerivAt_matrix_inv {X : ℝ → Mat2} {X' : Mat2} {t : ℝ}
    (hX : HasDerivAt X X' t) (hdet : (X t).det ≠ 0) :
    HasDerivAt (fun s ↦ (X s)⁻¹) (-(X t)⁻¹ * X' * (X t)⁻¹) t := by
  have hXd (i j : Fin 2) := (hasDerivAt_matrix_iff.mp hX i j).differentiableAt
  have hdd : DifferentiableAt ℝ (fun s ↦ (X s).det) t := by
    simp only [Matrix.det_fin_two]; exact ((hXd 0 0).mul (hXd 1 1)).sub ((hXd 0 1).mul (hXd 1 0))
  obtain ⟨Y', hY'⟩ : ∃ Y', HasDerivAt (fun s ↦ (X s)⁻¹) Y' t := ⟨_, hasDerivAt_matrix_iff.mpr
    fun i j ↦ DifferentiableAt.hasDerivAt (by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_fin_two,
        smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exacts [(hdd.inv hdet).mul (hXd 1 1), (hdd.inv hdet).mul (hXd 0 1).neg,
        (hdd.inv hdet).mul (hXd 1 0).neg, (hdd.inv hdet).mul (hXd 0 0)])⟩
  have hev : (fun s ↦ X s * (X s)⁻¹) =ᶠ[𝓝 t] fun _ ↦ (1 : Mat2) := by
    filter_upwards [hdd.continuousAt.eventually_ne hdet] with s hs
    exact Matrix.mul_nonsing_inv (X s) (isUnit_iff_ne_zero.mpr hs)
  have h0 := (hasDerivAt_matrix_mul hX hY').unique
    ((hasDerivAt_const t (1 : Mat2)).congr_of_eventuallyEq hev)
  have hY : Y' = -(X t)⁻¹ * X' * (X t)⁻¹ := by
    rw [← Matrix.one_mul Y', ← Matrix.nonsing_inv_mul (X t) (isUnit_iff_ne_zero.mpr hdet),
      Matrix.mul_assoc, eq_neg_of_add_eq_zero_right h0]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  exact hY ▸ hY'
private lemma integral_ge_of_Icc {f : ℝ → ℝ} {t c : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Set.Icc 0 t)) (h : ∀ s ∈ Set.Icc 0 t, c ≤ f s) :
    c * t ≤ ∫ s in (0 : ℝ)..t, f s := by
  have hm := intervalIntegral.integral_mono_on (μ := volume) ht intervalIntegrable_const
    ((Set.uIcc_of_le ht ▸ hf).intervalIntegrable) (f := fun _ ↦ c) h
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t c] at hm
private lemma integral_le_of_Icc {f : ℝ → ℝ} {t d : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Set.Icc 0 t)) (h : ∀ s ∈ Set.Icc 0 t, f s ≤ d) :
    (∫ s in (0 : ℝ)..t, f s) ≤ d * t := by
  have hm := intervalIntegral.integral_mono_on (μ := volume) ht
    ((Set.uIcc_of_le ht ▸ hf).intervalIntegrable) intervalIntegrable_const (g := fun _ ↦ d) h
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t d] at hm

/-! ## 1. Linearized MSRJD Action -/

/-- First-order MSRJD action from expanding `keldyshAction` to linear order in `(n_q, p_q)`. -/
@[nolint defsWithUnderscore]
def msrjdLinearAction (b b' n_c p_c n_q p_q : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (p_q t * (deriv n_c t + 2 * b (n_c t) * Real.sin (p_c t)) +
    n_q t * (-deriv p_c t - 2 * b' (n_c t) * Real.cos (p_c t)))
/-- Unapplied definitional equation for `msrjdLinearAction`. -/
theorem msrjdLinearAction_def : msrjdLinearAction = fun b b' n_c p_c n_q p_q T ↦
    ∫ t in (0 : ℝ)..T, (p_q t * (deriv n_c t + 2 * b (n_c t) * Real.sin (p_c t)) +
      n_q t * (-deriv p_c t - 2 * b' (n_c t) * Real.cos (p_c t))) := by ext; rw [msrjdLinearAction]
/-- Evaluation formula for `msrjdLinearAction`. -/
@[simp] theorem msrjdLinearAction_apply (b b' n_c p_c n_q p_q : ℝ → ℝ) (T : ℝ) :
    msrjdLinearAction b b' n_c p_c n_q p_q T =
      ∫ t in (0 : ℝ)..T, (p_q t * (deriv n_c t + 2 * b (n_c t) * Real.sin (p_c t)) +
        n_q t * (-deriv p_c t - 2 * b' (n_c t) * Real.cos (p_c t))) := by rw [msrjdLinearAction]
/-- First variation of `keldyshAction (semiclassicalHam b)` along `C¹` quantum fluctuations. -/
theorem hasDerivAt_keldyshAction_eq_msrjdLinearAction {b n_c p_c n_q p_q : ℝ → ℝ}
    (hb : ContDiff ℝ 1 b) (hnc : ContDiff ℝ 1 n_c) (hpc : ContDiff ℝ 1 p_c)
    (hnq : ContDiff ℝ 1 n_q) (hpq : ContDiff ℝ 1 p_q) {T : ℝ} (h0 : n_q 0 = 0) (hT : n_q T = 0) :
    HasDerivAt (fun ε : ℝ ↦
      keldyshAction (semiclassicalHam b) n_c (fun t ↦ ε * n_q t) p_c (fun t ↦ ε * p_q t) T)
      (msrjdLinearAction b (deriv b) n_c p_c n_q p_q T) 0 := by
  have hH : ContDiff ℝ 1 (Function.uncurry (semiclassicalHam b)) := by
    rw [show Function.uncurry (semiclassicalHam b) = fun x : ℝ × ℝ ↦ 2 * b x.1 * Real.cos x.2 from
      funext fun ⟨n, p⟩ ↦ semiclassicalHam_apply b n p]
    exact (contDiff_const.mul (hb.comp contDiff_fst)).mul (Real.contDiff_cos.comp contDiff_snd)
  refine (hasDerivAt_keldyshAction hH hnc hpc hnq hpq h0 hT).congr_deriv ?_
  rw [msrjdLinearAction_apply]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [(hasDerivAt_semiclassicalHam_p b (n_c t) (p_c t)).deriv,
    (hasDerivAt_semiclassicalHam_n ((hb.differentiable one_ne_zero (n_c t)).hasDerivAt)).deriv]
  ring
/-- Scalar derivative form of the agreement between `msrjdLinearAction` and `keldyshAction`. -/
theorem deriv_keldyshAction_eq_msrjdLinearAction {b n_c p_c n_q p_q : ℝ → ℝ} (hb : ContDiff ℝ 1 b)
    (hnc : ContDiff ℝ 1 n_c) (hpc : ContDiff ℝ 1 p_c) (hnq : ContDiff ℝ 1 n_q)
    (hpq : ContDiff ℝ 1 p_q) {T : ℝ} (h0 : n_q 0 = 0) (hT : n_q T = 0) :
    deriv (fun ε : ℝ ↦
      keldyshAction (semiclassicalHam b) n_c (fun t ↦ ε * n_q t) p_c (fun t ↦ ε * p_q t) T) 0 =
      msrjdLinearAction b (deriv b) n_c p_c n_q p_q T :=
  (hasDerivAt_keldyshAction_eq_msrjdLinearAction hb hnc hpc hnq hpq h0 hT).deriv
/-- Along any semiclassical trajectory `(n_c, p_c)`, `msrjdLinearAction` vanishes identically. -/
theorem msrjdLinearAction_eq_zero_of_trajectory {b b' n_c p_c : ℝ → ℝ}
    (htraj : IsSemiclassicalTrajectory b b' n_c p_c) (n_q p_q : ℝ → ℝ) (T : ℝ) :
    msrjdLinearAction b b' n_c p_c n_q p_q T = 0 := by
  rw [msrjdLinearAction_apply, isSemiclassicalTrajectory_iff] at *
  refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦ ?_).trans
    intervalIntegral.integral_zero
  obtain ⟨hn, hp⟩ := htraj t; rw [hn.deriv, hp.deriv]; ring

/-! ## 2. Stability Matrix and Quadratic Fluctuation Action -/

/-- Instantaneous `2 × 2` stability matrix `A(n, p)` of the semiclassical Krylov flow. -/
@[nolint defsWithUnderscore]
def stabilityMatrix (b b' b'' : ℝ → ℝ) (n p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-2 * b' n * Real.sin p, -2 * b n * Real.cos p],
              ![-2 * b'' n * Real.cos p, 2 * b' n * Real.sin p]]
/-- Unapplied definitional equation for `stabilityMatrix`. -/
theorem stabilityMatrix_def : stabilityMatrix = fun b b' b'' n p ↦
    Matrix.of ![![-2 * b' n * Real.sin p, -2 * b n * Real.cos p],
                ![-2 * b'' n * Real.cos p, 2 * b' n * Real.sin p]] := by ext; rw [stabilityMatrix]
/-- Entry evaluation formula for `stabilityMatrix`. -/
@[simp] theorem stabilityMatrix_apply (b b' b'' : ℝ → ℝ) (n p : ℝ) (i j : Fin 2) :
    stabilityMatrix b b' b'' n p i j =
      Matrix.of ![![-2 * b' n * Real.sin p, -2 * b n * Real.cos p],
                  ![-2 * b'' n * Real.cos p, 2 * b' n * Real.sin p]] i j := by rw [stabilityMatrix]
/-- Liouville volume-preservation identity: `stabilityMatrix` is trace-free everywhere. -/
@[simp] theorem trace_stabilityMatrix (b b' b'' : ℝ → ℝ) (n p : ℝ) :
    (stabilityMatrix b b' b'' n p).trace = 0 := by rw [Matrix.trace_fin_two]; simp
/-- Exact determinant of `stabilityMatrix`. -/
theorem det_stabilityMatrix (b b' b'' : ℝ → ℝ) (n p : ℝ) : (stabilityMatrix b b' b'' n p).det =
    -4 * (b' n) ^ 2 * Real.sin p ^ 2 - 4 * b n * b'' n * Real.cos p ^ 2 := by
  rw [Matrix.det_fin_two]; simp only [stabilityMatrix_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring
/-- On the growing manifold `p = -π / 2`, `stabilityMatrix` is `diag(2 * b'(n), -2 * b'(n))`. -/
theorem stabilityMatrix_growingManifold (b b' b'' : ℝ → ℝ) (n : ℝ) :
    stabilityMatrix b b' b'' n (-Real.pi / 2) = Matrix.diagonal ![2 * b' n, -2 * b' n] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [neg_div, Real.sin_neg, Real.cos_neg]
/-- Symplectic response map `η_q = (n_q, p_q) ↦ (p_q, -n_q)` coupling quantum fluctuations. -/
@[nolint defsWithUnderscore]
def symplecticResponse (η_q : Fin 2 → ℝ) : Fin 2 → ℝ := ![η_q 1, -η_q 0]
/-- Unapplied definitional equation for `symplecticResponse`. -/
theorem symplecticResponse_def : symplecticResponse = fun η_q : Fin 2 → ℝ ↦ ![η_q 1, -η_q 0] := by
  ext; rw [symplecticResponse]
/-- Component evaluation formula for `symplecticResponse`. -/
@[simp] theorem symplecticResponse_apply (η_q : Fin 2 → ℝ) (i : Fin 2) :
    symplecticResponse η_q i = ![η_q 1, -η_q 0] i := by rw [symplecticResponse]
/-- Pointwise linearization of the `msrjdLinearAction` integrand around `(nStar, pStar)`. -/
theorem hasDerivAt_msrjdIntegrand_fluctuation {b b' b'' nStar pStar : ℝ → ℝ}
    (hb : ∀ x : ℝ, HasDerivAt b (b' x) x) (hb' : ∀ x : ℝ, HasDerivAt b' (b'' x) x)
    (htraj : IsSemiclassicalTrajectory b b' nStar pStar) {η_c η_q : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hηc : DifferentiableAt ℝ η_c t) : HasDerivAt (fun ε : ℝ ↦
      η_q t 1 * (deriv (fun s ↦ nStar s + ε * η_c s 0) t +
          2 * b (nStar t + ε * η_c t 0) * Real.sin (pStar t + ε * η_c t 1)) +
        η_q t 0 * (-deriv (fun s ↦ pStar s + ε * η_c s 1) t -
          2 * b' (nStar t + ε * η_c t 0) * Real.cos (pStar t + ε * η_c t 1)))
      (dotProduct (symplecticResponse (η_q t))
        (deriv η_c t - stabilityMatrix b b' b'' (nStar t) (pStar t) *ᵥ η_c t)) 0 := by
  obtain ⟨hnStar, hpStar⟩ := (isSemiclassicalTrajectory_iff b b' nStar pStar).mp htraj t
  have hη (i : Fin 2) := hasDerivAt_pi.mp hηc.hasDerivAt i
  have hsh (c v : ℝ) : HasDerivAt (fun ε : ℝ ↦ c + ε * v) v 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const v).const_add c).congr_deriv (by ring)
  have ht1 := (((hasDerivAt_id (0 : ℝ)).mul_const (deriv η_c t 0)).const_add
    (-2 * b (nStar t) * Real.sin (pStar t))).add
      ((((hb (nStar t + 0 * η_c t 0)).comp (0 : ℝ) (hsh _ _)).const_mul 2).mul
        (hsh (pStar t) (η_c t 1)).sin) |>.const_mul (η_q t 1)
  have ht2 := ((((hasDerivAt_id (0 : ℝ)).mul_const (deriv η_c t 1)).const_add
    (-2 * b' (nStar t) * Real.cos (pStar t))).neg.sub
      ((((hb' (nStar t + 0 * η_c t 0)).comp (0 : ℝ) (hsh _ _)).const_mul 2).mul
        (hsh (pStar t) (η_c t 1)).cos)).const_mul (η_q t 0)
  refine ((ht1.add ht2).congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
  · have hd0 : deriv (fun s ↦ nStar s + ε * η_c s 0) t =
        -2 * b (nStar t) * Real.sin (pStar t) + ε * deriv η_c t 0 :=
      ((hnStar.add ((hη 0).const_mul ε)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).deriv
    have hd1 : deriv (fun s ↦ pStar s + ε * η_c s 1) t =
        -2 * b' (nStar t) * Real.cos (pStar t) + ε * deriv η_c t 1 :=
      ((hpStar.add ((hη 1).const_mul ε)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).deriv
    dsimp; rw [hd0, hd1]
  · simp only [Function.comp_apply, dotProduct, Fin.sum_univ_two, symplecticResponse_apply,
      Pi.sub_apply, Matrix.mulVec, stabilityMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, add_zero, one_mul]; ring
/-- Complex quadratic Schwinger--Keldysh fluctuation action combining `∂_t - A(t)` and `D(t)`. -/
@[nolint defsWithUnderscore]
def skQuadraticAction (A D : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (η_c η_q : ℝ → Fin 2 → ℝ) (T : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..T, (((dotProduct (symplecticResponse (η_q t))
      (deriv η_c t - A t *ᵥ η_c t) : ℝ) : ℂ) + (Complex.I / 2) *
    ((dotProduct (symplecticResponse (η_q t)) (D t *ᵥ symplecticResponse (η_q t)) : ℝ) : ℂ))
/-- Unapplied definitional equation for `skQuadraticAction`. -/
theorem skQuadraticAction_def : skQuadraticAction = fun A D η_c η_q T ↦
    ∫ t in (0 : ℝ)..T, (((dotProduct (symplecticResponse (η_q t))
        (deriv η_c t - A t *ᵥ η_c t) : ℝ) : ℂ) + (Complex.I / 2) *
      ((dotProduct (symplecticResponse (η_q t)) (D t *ᵥ symplecticResponse (η_q t)) : ℝ) : ℂ)) := by
  ext; rw [skQuadraticAction]
/-- Evaluation formula for `skQuadraticAction`. -/
@[simp] theorem skQuadraticAction_apply (A D : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (η_c η_q : ℝ → Fin 2 → ℝ) (T : ℝ) : skQuadraticAction A D η_c η_q T =
      ∫ t in (0 : ℝ)..T, (((dotProduct (symplecticResponse (η_q t))
          (deriv η_c t - A t *ᵥ η_c t) : ℝ) : ℂ) + (Complex.I / 2) *
        ((dotProduct (symplecticResponse (η_q t))
          (D t *ᵥ symplecticResponse (η_q t)) : ℝ) : ℂ)) := by rw [skQuadraticAction]
/-- Gaussian damping `Re(i * skQuadraticAction A D η_c η_q T) ≤ 0` for positive-semidefinite `D`. -/
theorem re_mul_I_skQuadraticAction_nonpos {A D : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {η_c η_q : ℝ → Fin 2 → ℝ} {T : ℝ} (hT : 0 ≤ T) (hA : Continuous A) (hD : Continuous D)
    (hηc : ContDiff ℝ 1 η_c) (hηq : Continuous η_q)
    (hD_psd : ∀ t ∈ Set.Icc 0 T, ∀ w : Fin 2 → ℝ, 0 ≤ dotProduct w (D t *ᵥ w)) :
    (Complex.I * skQuadraticAction A D η_c η_q T).re ≤ 0 := by
  have hdηc : Continuous (deriv η_c) := continuous_pi_iff.mpr fun i ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.comp
      hηc).continuous_deriv le_rfl).congr
      fun t ↦ (hasDerivAt_pi.mp (hηc.differentiable one_ne_zero t).hasDerivAt i).deriv
  have hr : Continuous (fun t ↦ symplecticResponse (η_q t)) := continuous_pi_iff.mpr fun i ↦ by
    fin_cases i; exacts [(continuous_apply 1).comp hηq, ((continuous_apply 0).comp hηq).neg]
  let f : ℝ → ℝ := fun t ↦ dotProduct (symplecticResponse (η_q t)) (deriv η_c t - A t *ᵥ η_c t)
  let g : ℝ → ℝ := fun t ↦ dotProduct (symplecticResponse (η_q t))
    (D t *ᵥ symplecticResponse (η_q t))
  have hf : Continuous f := hr.dotProduct (hdηc.sub (continuous_mulVec hA hηc.continuous))
  have hg : Continuous g := hr.dotProduct (continuous_mulVec hD hr)
  have hint : IntervalIntegrable (fun t ↦ ((f t : ℝ) : ℂ) + (Complex.I / 2) * ((g t : ℝ) : ℂ))
      volume 0 T := (((Complex.continuous_ofReal.comp hf).add
        ((continuous_const : Continuous fun _ : ℝ ↦ Complex.I / 2).mul
          (Complex.continuous_ofReal.comp hg))).congr fun _ ↦ rfl).intervalIntegrable 0 T
  rw [skQuadraticAction_apply, show ∀ z : ℂ, (Complex.I * z).re = -RCLike.im z from fun z ↦ by simp]
  change -(RCLike.im (∫ t in (0 : ℝ)..T, (((f t : ℝ) : ℂ) + (Complex.I / 2) * ((g t : ℝ) : ℂ)))) ≤ 0
  have him : (∫ t in (0 : ℝ)..T, RCLike.im (((f t : ℝ) : ℂ) + (Complex.I / 2) * ((g t : ℝ) : ℂ))) =
      ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * g t :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp [div_eq_mul_inv]
  rw [← intervalIntegral.intervalIntegral_im hint, him]
  exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hT fun t ht ↦
    mul_nonneg (by norm_num) (hD_psd t ht (symplecticResponse (η_q t))))

/-! ## 3. Retarded Propagator, Duhamel Langevin Solution, and Fluctuation Covariance -/

/-- Two-time fundamental propagator `Φ(t, s)` satisfying `Φ(s, s) = 1` and `∂_t Φ = A(t) Φ`. -/
@[nolint defsWithUnderscore]
def IsPropagator (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (Φ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ s : ℝ, Φ s s = 1) ∧ ∀ t s : ℝ, HasDerivAt (fun u ↦ Φ u s) (A t * Φ t s) t
/-- Unapplied definitional equation for `IsPropagator`. -/
theorem isPropagator_def : IsPropagator = fun A Φ ↦
    (∀ s : ℝ, Φ s s = 1) ∧ ∀ t s : ℝ, HasDerivAt (fun u ↦ Φ u s) (A t * Φ t s) t := by
  ext; rw [IsPropagator]
/-- Characterization of `IsPropagator`. -/
@[simp] theorem isPropagator_iff (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (Φ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) : IsPropagator A Φ ↔
      (∀ s : ℝ, Φ s s = 1) ∧ ∀ t s : ℝ, HasDerivAt (fun u ↦ Φ u s) (A t * Φ t s) t := by
  rw [IsPropagator]
/-- Retarded Green's function `G(t, s)` of `∂_t - A(t)` with causality and unit jump. -/
@[nolint defsWithUnderscore]
def IsRetardedPropagator (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ t s : ℝ, t < s → G t s = 0) ∧ (∀ s : ℝ, G s s = 1) ∧
    ∀ s t : ℝ, s ≤ t → HasDerivWithinAt (fun u ↦ G u s) (A t * G t s) (Set.Ici s) t
/-- Unapplied definitional equation for `IsRetardedPropagator`. -/
theorem isRetardedPropagator_def : IsRetardedPropagator = fun A G ↦
    (∀ t s : ℝ, t < s → G t s = 0) ∧ (∀ s : ℝ, G s s = 1) ∧
      ∀ s t : ℝ, s ≤ t → HasDerivWithinAt (fun u ↦ G u s) (A t * G t s) (Set.Ici s) t := by
  ext; rw [IsRetardedPropagator]
/-- Characterization of `IsRetardedPropagator`. -/
@[simp] theorem isRetardedPropagator_iff (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) : IsRetardedPropagator A G ↔
      (∀ t s : ℝ, t < s → G t s = 0) ∧ (∀ s : ℝ, G s s = 1) ∧
        ∀ s t : ℝ, s ≤ t → HasDerivWithinAt (fun u ↦ G u s) (A t * G t s) (Set.Ici s) t := by
  rw [IsRetardedPropagator]
/-- Causal Heaviside truncation `θ(t - s) Φ(t, s)` of a two-time propagator `Φ`. -/
@[nolint defsWithUnderscore]
def retardedOfPropagator (Φ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t s : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := if s ≤ t then Φ t s else 0
/-- Unapplied definitional equation for `retardedOfPropagator`. -/
theorem retardedOfPropagator_def : retardedOfPropagator = fun Φ t s ↦
    if s ≤ t then Φ t s else 0 := by ext; rw [retardedOfPropagator]
/-- Equal-time evaluation of `retardedOfPropagator`. -/
@[simp] theorem retardedOfPropagator_self (Φ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    retardedOfPropagator Φ s s = Φ s s := by simp [retardedOfPropagator]
/-- Any global `IsPropagator` induces an `IsRetardedPropagator` via `retardedOfPropagator`. -/
theorem IsPropagator.isRetardedPropagator {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {Φ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hΦ : IsPropagator A Φ) :
    IsRetardedPropagator A (retardedOfPropagator Φ) := by
  rw [isPropagator_iff] at hΦ; rw [isRetardedPropagator_iff]
  refine ⟨fun t s h ↦ by simp [retardedOfPropagator, not_le.mpr h],
    fun s ↦ (retardedOfPropagator_self Φ s).trans (hΦ.1 s), fun s t hst ↦ ?_⟩
  have hle {u : ℝ} (hu : s ≤ u) : retardedOfPropagator Φ u s = Φ u s := by
    simp [retardedOfPropagator, hu]
  rw [hle hst]; exact (hΦ.2 t s).hasDerivWithinAt.congr (fun _ hu ↦ hle (Set.mem_Ici.mp hu))
    (hle hst)
/-- Two-time propagator `Φ(t, s) = X(t) X(s)⁻¹` of an invertible fundamental matrix `X(t)`. -/
@[nolint defsWithUnderscore]
def fundamentalPropagator (X : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t s : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := X t * (X s)⁻¹
/-- Unapplied definitional equation for `fundamentalPropagator`. -/
theorem fundamentalPropagator_def : fundamentalPropagator = fun X t s ↦ X t * (X s)⁻¹ := by
  ext; rw [fundamentalPropagator]
/-- Evaluation formula for `fundamentalPropagator`. -/
@[simp] theorem fundamentalPropagator_apply (X : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t s : ℝ) :
    fundamentalPropagator X t s = X t * (X s)⁻¹ := by rw [fundamentalPropagator]
/-- Any nonsingular fundamental matrix solving `X' = A X` generates an `IsPropagator`. -/
theorem isPropagator_fundamentalPropagator {A X : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (A t * X t) t) (hdet : ∀ t : ℝ, (X t).det ≠ 0) :
    IsPropagator A (fundamentalPropagator X) := by
  rw [isPropagator_iff]; refine ⟨fun s ↦ (fundamentalPropagator_apply X s s).trans
    (Matrix.mul_nonsing_inv (X s) (isUnit_iff_ne_zero.mpr (hdet s))), fun t s ↦ ?_⟩
  simpa only [fundamentalPropagator_apply, Matrix.mul_assoc, Matrix.mul_zero, add_zero] using
    hasDerivAt_matrix_mul (hX t) (hasDerivAt_const t (X s)⁻¹)
/-- Liouville--Jacobi conservation: for trace-free `A`, `X' = A X` and `X 0 = 1` give `det X = 1`.
-/
theorem det_eq_one_of_trace_eq_zero {A X : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (A t * X t) t) (htrace : ∀ t : ℝ, (A t).trace = 0)
    (hX0 : X 0 = 1) (t : ℝ) : (X t).det = 1 := by
  have hd (s : ℝ) : HasDerivAt (fun u ↦ (X u).det) 0 s := by
    have hs := hasDerivAt_matrix_iff.mp (hX s)
    have htr : A s 0 0 + A s 1 1 = 0 := by simpa [Matrix.trace_fin_two] using htrace s
    refine ((((hs 0 0).mul (hs 1 1)).sub ((hs 0 1).mul (hs 1 0))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by
        simp only [Pi.sub_apply, Pi.mul_apply, Matrix.det_fin_two])).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (X s 0 0 * X s 1 1 - X s 0 1 * X s 1 0) * htr
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
  rwa [hX0, Matrix.det_one] at hc
/-- Duhamel solution `η_c(t) = ∫₀ᵗ G(t, s) ξ(s) ds` of `∂_t η_c(t) = A(t) η_c(t) + ξ(t)`. -/
@[nolint defsWithUnderscore]
def duhamelSolution (G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (ξ : ℝ → Fin 2 → ℝ) (t : ℝ) :
    Fin 2 → ℝ := ∫ s in (0 : ℝ)..t, G t s *ᵥ ξ s
/-- Unapplied definitional equation for `duhamelSolution`. -/
theorem duhamelSolution_def : duhamelSolution = fun G ξ t ↦ ∫ s in (0 : ℝ)..t, G t s *ᵥ ξ s := by
  ext; rw [duhamelSolution]
/-- Evaluation formula for `duhamelSolution`. -/
@[simp] theorem duhamelSolution_apply (G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (ξ : ℝ → Fin 2 → ℝ)
    (t : ℝ) : duhamelSolution G ξ t = ∫ s in (0 : ℝ)..t, G t s *ᵥ ξ s := by rw [duhamelSolution]
/-- Initial condition `duhamelSolution G ξ 0 = 0`. -/
theorem duhamelSolution_zero (G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (ξ : ℝ → Fin 2 → ℝ) :
    duhamelSolution G ξ 0 = 0 := by simp
/-- Duhamel variation-of-constants theorem for `duhamelSolution (fundamentalPropagator X) ξ`. -/
theorem hasDerivAt_duhamelSolution {A X : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (A t * X t) t) (hdet : ∀ t : ℝ, (X t).det ≠ 0)
    {ξ : ℝ → Fin 2 → ℝ} (hξ : Continuous ξ) (t : ℝ) :
    HasDerivAt (duhamelSolution (fundamentalPropagator X) ξ)
      (A t *ᵥ duhamelSolution (fundamentalPropagator X) ξ t + ξ t) t := by
  let g : ℝ → Fin 2 → ℝ := fun s ↦ (X s)⁻¹ *ᵥ ξ s
  have hg_c : Continuous g := continuous_mulVec
    (continuous_matrix_inv (Differentiable.continuous fun s ↦ (hX s).differentiableAt) hdet) hξ
  have hfac (u : ℝ) :
      duhamelSolution (fundamentalPropagator X) ξ u = X u *ᵥ ∫ s in (0 : ℝ)..u, g s := by
    rw [duhamelSolution_apply, show (fun s ↦ fundamentalPropagator X u s *ᵥ ξ s) =
      fun s ↦ mulVecCLM (X u) (g s) from funext fun _ ↦ by
        simp [mulVecCLM, g, Matrix.mulVec_mulVec]]
    exact (mulVecCLM (X u)).intervalIntegral_comp_comm (hg_c.intervalIntegrable 0 u)
  have hI := intervalIntegral.integral_hasDerivAt_right (hg_c.intervalIntegrable 0 t)
    (hg_c.stronglyMeasurableAtFilter volume (𝓝 t)) hg_c.continuousAt
  refine ((hasDerivAt_mulVec (hX t) hI).congr_of_eventuallyEq (Eventually.of_forall hfac))
    |>.congr_deriv ?_
  rw [← Matrix.mulVec_mulVec, ← hfac t]
  simp [g, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (X t) (isUnit_iff_ne_zero.mpr (hdet t))]
/-- Uniqueness of the driven linear Langevin solution with initial condition `η(0) = 0`. -/
theorem eq_duhamelSolution_of_hasDerivAt {A X : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (A t * X t) t) (hdet : ∀ t : ℝ, (X t).det ≠ 0)
    {ξ η : ℝ → Fin 2 → ℝ} (hξ : Continuous ξ)
    (hη : ∀ t : ℝ, HasDerivAt η (A t *ᵥ η t + ξ t) t) (hη0 : η 0 = 0) (t : ℝ) :
    η t = duhamelSolution (fundamentalPropagator X) ξ t := by
  let δ : ℝ → Fin 2 → ℝ := fun u ↦ η u - duhamelSolution (fundamentalPropagator X) ξ u
  have hδ (u : ℝ) : HasDerivAt δ (A u *ᵥ δ u) u :=
    ((hη u).sub (hasDerivAt_duhamelSolution hX hdet hξ u)).congr_deriv (by
      ext i; simp only [δ, Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring)
  let w : ℝ → Fin 2 → ℝ := fun u ↦ (X u)⁻¹ *ᵥ δ u
  have hw (u : ℝ) : HasDerivAt w 0 u := by
    refine (hasDerivAt_mulVec (hasDerivAt_matrix_inv (hX u) (hdet u)) (hδ u)).congr_deriv ?_
    have hs : -(X u)⁻¹ * (A u * X u) * (X u)⁻¹ = -(X u)⁻¹ * A u := by
      rw [← Matrix.mul_assoc (-(X u)⁻¹), Matrix.mul_assoc _ (X u),
        Matrix.mul_nonsing_inv (X u) (isUnit_iff_ne_zero.mpr (hdet u)), Matrix.mul_one]
    rw [hs, ← Matrix.mulVec_mulVec]; ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hw_eq : w t = w 0 := by
    ext i; have hi := fun u ↦ hasDerivAt_pi.mp (hw u) i
    exact is_const_of_deriv_eq_zero (fun u ↦ (hi u).differentiableAt) (fun u ↦ (hi u).deriv) t 0
  refine sub_eq_zero.mp ?_; change δ t = 0
  rw [← Matrix.one_mulVec (δ t),
    ← Matrix.mul_nonsing_inv (X t) (isUnit_iff_ne_zero.mpr (hdet t)), ← Matrix.mulVec_mulVec]
  change X t *ᵥ w t = 0; rw [hw_eq]; simp [w, δ, hη0]
/-- One-loop fluctuation covariance matrix `Cov(t) = ∫₀ᵗ G(t, s) D(s) G(t, s)ᵀ ds`. -/
@[nolint defsWithUnderscore]
def fluctuationCovariance (G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (D : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∫ s in (0 : ℝ)..t, G t s * D s * (G t s)ᵀ
/-- Unapplied definitional equation for `fluctuationCovariance`. -/
theorem fluctuationCovariance_def :
    fluctuationCovariance = fun G D t ↦ ∫ s in (0 : ℝ)..t, G t s * D s * (G t s)ᵀ := by
  ext; rw [fluctuationCovariance]
/-- Evaluation formula for `fluctuationCovariance`. -/
@[simp] theorem fluctuationCovariance_apply (G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (D : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    fluctuationCovariance G D t = ∫ s in (0 : ℝ)..t, G t s * D s * (G t s)ᵀ := by
  rw [fluctuationCovariance]
/-- Second cumulant (loop position variance) `κ₂(t) = Var[n(t)] = [Cov(t)]₀₀` of Krylov position. -/
@[nolint defsWithUnderscore]
def loopPositionVariance (G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (D : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : ℝ := fluctuationCovariance G D t 0 0
/-- Unapplied definitional equation for `loopPositionVariance`. -/
theorem loopPositionVariance_def :
    loopPositionVariance = fun G D t ↦ fluctuationCovariance G D t 0 0 := by
  ext; rw [loopPositionVariance]
/-- Evaluation formula for `loopPositionVariance`. -/
@[simp] theorem loopPositionVariance_apply (G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (D : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    loopPositionVariance G D t = fluctuationCovariance G D t 0 0 := by rw [loopPositionVariance]
/-- Symmetry `(fluctuationCovariance G D t)ᵀ = fluctuationCovariance G D t` for symmetric `D`. -/
theorem transpose_fluctuationCovariance (G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {D : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hD : ∀ s : ℝ, (D s)ᵀ = D s) (t : ℝ) :
    (fluctuationCovariance G D t)ᵀ = fluctuationCovariance G D t := by
  let F : ℝ → Mat2 := fun s ↦ G t s * D s * (G t s)ᵀ
  have hF (s : ℝ) : transposeCLE (F s) = F s := by
    simp [transposeCLE, F, Matrix.transpose_mul, hD s, Matrix.mul_assoc]
  have hset (S : Set ℝ) : transposeCLE (∫ s in S, F s) = ∫ s in S, F s := by
    rw [← transposeCLE.integral_comp_comm]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ hF s)
  rw [fluctuationCovariance_apply, intervalIntegral]
  change transposeCLE ((∫ s in Set.Ioc 0 t, F s) - ∫ s in Set.Ioc t 0, F s) = _
  rw [map_sub, hset (Set.Ioc 0 t), hset (Set.Ioc t 0)]
/-- Positive semidefiniteness of `fluctuationCovariance G D t` for `0 ≤ t` and PSD `D`. -/
theorem fluctuationCovariance_posSemidef {G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {D : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hG : ContinuousOn (fun s ↦ G t s) (Set.Icc 0 t)) (hD : ContinuousOn D (Set.Icc 0 t))
    (hD_psd : ∀ s ∈ Set.Icc 0 t, ∀ w : Fin 2 → ℝ, 0 ≤ dotProduct w (D s *ᵥ w))
    (v : Fin 2 → ℝ) : 0 ≤ dotProduct v (fluctuationCovariance G D t *ᵥ v) := by
  let F : ℝ → Mat2 := fun s ↦ G t s * D s * (G t s)ᵀ
  have hF_int : IntervalIntegrable F volume 0 t :=
    (Set.uIcc_of_le ht ▸ continuousOn_matrix_mul (continuousOn_matrix_mul hG hD)
      (continuousOn_matrix_iff.mpr fun i j ↦ continuousOn_matrix_iff.mp hG j i)).intervalIntegrable
  let Q : Mat2 →L[ℝ] ℝ := (v 0 * v 0) • matEntryCLM 0 0 + (v 0 * v 1) • matEntryCLM 0 1 +
    (v 1 * v 0) • matEntryCLM 1 0 + (v 1 * v 1) • matEntryCLM 1 1
  have hQ (M : Mat2) : dotProduct v (M *ᵥ v) = Q M := by
    simp only [Q, add_apply, smul_apply, matEntryCLM_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two]; ring
  rw [fluctuationCovariance_apply, hQ, ← Q.intervalIntegral_comp_comm hF_int]
  refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
  rw [← hQ, show dotProduct v (F s *ᵥ v) = dotProduct ((G t s)ᵀ *ᵥ v) (D s *ᵥ ((G t s)ᵀ *ᵥ v)) by
    simp only [F, Matrix.mul_assoc, Matrix.mul_apply, dotProduct, Fin.sum_univ_two,
      Matrix.mulVec, Matrix.transpose_apply]; ring]
  exact hD_psd s hs ((G t s)ᵀ *ᵥ v)
/-- Non-negativity `0 ≤ loopPositionVariance G D t` for `0 ≤ t` and positive-semidefinite `D`. -/
theorem loopPositionVariance_nonneg {G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {D : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hG : ContinuousOn (fun s ↦ G t s) (Set.Icc 0 t)) (hD : ContinuousOn D (Set.Icc 0 t))
    (hD_psd : ∀ s ∈ Set.Icc 0 t, ∀ w : Fin 2 → ℝ, 0 ≤ dotProduct w (D s *ᵥ w)) :
    0 ≤ loopPositionVariance G D t := by
  simpa [loopPositionVariance_apply, dotProduct, Fin.sum_univ_two, Matrix.mulVec] using
    fluctuationCovariance_posSemidef ht hG hD hD_psd ![1, 0]
/-- Differential Lyapunov equation `d/dt Cov(t) = A(t) Cov(t) + Cov(t) A(t)ᵀ + D(t)`. -/
theorem hasDerivAt_fluctuationCovariance {A X D : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (A t * X t) t) (hdet : ∀ t : ℝ, (X t).det ≠ 0)
    (hD : Continuous D) (t : ℝ) :
    HasDerivAt (fluctuationCovariance (fundamentalPropagator X) D)
      (A t * fluctuationCovariance (fundamentalPropagator X) D t +
        fluctuationCovariance (fundamentalPropagator X) D t * (A t)ᵀ + D t) t := by
  have hinv_c := continuous_matrix_inv
    (Differentiable.continuous fun s ↦ (hX s).differentiableAt) hdet
  let M : ℝ → Mat2 := fun s ↦ (X s)⁻¹ * D s * ((X s)⁻¹)ᵀ
  have hM_c : Continuous M := continuous_matrix_mul (continuous_matrix_mul hinv_c hD)
    (continuous_matrix_iff.mpr fun i j ↦ continuous_matrix_iff.mp hinv_c j i)
  have hfac (u : ℝ) : fluctuationCovariance (fundamentalPropagator X) D u =
      (X u * ∫ s in (0 : ℝ)..u, M s) * (X u)ᵀ := by
    rw [fluctuationCovariance_apply, show (fun s ↦
        fundamentalPropagator X u s * D s * (fundamentalPropagator X u s)ᵀ) =
      fun s ↦ leftRightMulCLM (X u) (X u)ᵀ (M s) from funext fun _ ↦ by
        simp [leftRightMulCLM, M, Matrix.transpose_mul, Matrix.mul_assoc]]
    exact (leftRightMulCLM (X u) (X u)ᵀ).intervalIntegral_comp_comm (hM_c.intervalIntegrable 0 u)
  have hJ := intervalIntegral.integral_hasDerivAt_right (hM_c.intervalIntegrable 0 t)
    (hM_c.stronglyMeasurableAtFilter volume (𝓝 t)) hM_c.continuousAt
  have hXT : HasDerivAt (fun u ↦ (X u)ᵀ) ((X t)ᵀ * (A t)ᵀ) t :=
    (hasDerivAt_matrix_iff.mpr fun i j ↦ hasDerivAt_matrix_iff.mp (hX t) j i).congr_deriv
      (Matrix.transpose_mul (A t) (X t))
  refine ((hasDerivAt_matrix_mul (hasDerivAt_matrix_mul (hX t) hJ) hXT).congr_of_eventuallyEq
    (Eventually.of_forall hfac)).congr_deriv ?_
  have hXMXT : X t * M t * (X t)ᵀ = D t := by
    have hu := isUnit_iff_ne_zero.mpr (hdet t)
    calc X t * ((X t)⁻¹ * D t * ((X t)⁻¹)ᵀ) * (X t)ᵀ
        = (X t * (X t)⁻¹) * D t * (X t * (X t)⁻¹)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = D t := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.transpose_one, Matrix.one_mul,
          Matrix.mul_one]
  let I := ∫ s in (0 : ℝ)..t, M s
  calc (A t * X t * I + X t * M t) * (X t)ᵀ + (X t * I) * ((X t)ᵀ * (A t)ᵀ)
      = A t * ((X t * I) * (X t)ᵀ) + ((X t * I) * (X t)ᵀ) * (A t)ᵀ + X t * M t * (X t)ᵀ := by
        simp only [Matrix.add_mul, Matrix.mul_assoc]; abel
    _ = _ := by dsimp only [I]; rw [← hfac t, hXMXT]

/-! ## 4. Exact Growing-Manifold Propagator and Parametric Crossover Enhancement -/

/-- Exact two-time diagonal propagator along a growing-manifold trajectory `n_*' = 2 * b(n_*)`. -/
@[nolint defsWithUnderscore]
def growingManifoldPropagator (b nStar : ℝ → ℝ) (t s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![b (nStar t) / b (nStar s), b (nStar s) / b (nStar t)]
/-- Unapplied definitional equation for `growingManifoldPropagator`. -/
theorem growingManifoldPropagator_def : growingManifoldPropagator = fun b nStar t s ↦
    Matrix.diagonal ![b (nStar t) / b (nStar s), b (nStar s) / b (nStar t)] := by
  ext; rw [growingManifoldPropagator]
/-- Entry evaluation formula for `growingManifoldPropagator`. -/
@[simp] theorem growingManifoldPropagator_apply (b nStar : ℝ → ℝ) (t s : ℝ) (i j : Fin 2) :
    growingManifoldPropagator b nStar t s i j =
      Matrix.diagonal ![b (nStar t) / b (nStar s), b (nStar s) / b (nStar t)] i j := by
  rw [growingManifoldPropagator]
/-- Equal-time normalization `growingManifoldPropagator b nStar s s = 1` when `b(n_*(s)) ≠ 0`. -/
theorem growingManifoldPropagator_self {b nStar : ℝ → ℝ} {s : ℝ} (hb : b (nStar s) ≠ 0) :
    growingManifoldPropagator b nStar s s = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [div_self hb]
/-- Time-derivative equation `∂_t G(t, s) = A(n_*(t), -π / 2) G(t, s)` on the growing manifold. -/
theorem hasDerivAt_growingManifoldPropagator {b b' nStar : ℝ → ℝ} (b'' : ℝ → ℝ)
    (hb : ∀ x : ℝ, HasDerivAt b (b' x) x) (hn : ∀ u : ℝ, HasDerivAt nStar (2 * b (nStar u)) u)
    {t : ℝ} (hbt : b (nStar t) ≠ 0) (s : ℝ) :
    HasDerivAt (fun u ↦ growingManifoldPropagator b nStar u s)
      (stabilityMatrix b b' b'' (nStar t) (-Real.pi / 2) *
        growingManifoldPropagator b nStar t s) t := by
  have hB : HasDerivAt (fun u ↦ b (nStar u)) (2 * b' (nStar t) * b (nStar t)) t :=
    ((hb (nStar t)).comp t (hn t)).congr_deriv (by ring)
  rw [stabilityMatrix_growingManifold, hasDerivAt_matrix_iff]
  intro i j; fin_cases i <;> fin_cases j
  · exact (hB.div_const (b (nStar s))).congr_deriv (by
      simp only [Fin.zero_eta, Matrix.diagonal_mul, growingManifoldPropagator_apply,
        Matrix.diagonal_apply_eq, Matrix.cons_val_zero]; ring)
  · simpa [Matrix.diagonal_mul] using hasDerivAt_const t (0 : ℝ)
  · simpa [Matrix.diagonal_mul] using hasDerivAt_const t (0 : ℝ)
  · refine (((hB.inv hbt).const_mul (b (nStar s))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv])).congr_deriv ?_
    simp only [Fin.mk_one, Matrix.diagonal_mul, growingManifoldPropagator_apply,
      Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp
/-- Closed-form integral representation `Var[n(t)] = b(n_*(t))² ∫₀ᵗ D₀₀(s) / b(n_*(s))² ds`. -/
theorem loopPositionVariance_growingManifoldPropagator {b b' nStar : ℝ → ℝ}
    {D : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (hb : ∀ x : ℝ, HasDerivAt b (b' x) x) (hn : ∀ u : ℝ, HasDerivAt nStar (2 * b (nStar u)) u)
    (hbn : ∀ s ∈ Set.uIcc 0 t, b (nStar s) ≠ 0) (hD : ContinuousOn D (Set.uIcc 0 t)) :
    loopPositionVariance (growingManifoldPropagator b nStar) D t =
      (b (nStar t)) ^ 2 * ∫ s in (0 : ℝ)..t, D s 0 0 / (b (nStar s)) ^ 2 := by
  have hB : ContinuousOn (fun s ↦ b (nStar s)) (Set.uIcc 0 t) :=
    (Differentiable.continuous fun s ↦ ((hb (nStar s)).comp s (hn s)).differentiableAt).continuousOn
  let G := growingManifoldPropagator b nStar
  have hG_c : ContinuousOn (fun s ↦ G t s) (Set.uIcc 0 t) := continuousOn_matrix_iff.mpr fun i j ↦
    by
      fin_cases i <;> fin_cases j
      · exact ((continuousOn_const : ContinuousOn (fun _ ↦ b (nStar t)) _).div hB hbn).congr
          fun _ _ ↦ by simp [G]
      · exact (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _).congr fun _ _ ↦ by simp [G]
      · exact (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) _).congr fun _ _ ↦ by simp [G]
      · exact (hB.div_const (b (nStar t))).congr fun _ _ ↦ by simp [G]
  have hF_c : ContinuousOn (fun s ↦ G t s * D s * (G t s)ᵀ) (Set.uIcc 0 t) :=
    continuousOn_matrix_mul (continuousOn_matrix_mul hG_c hD)
      (continuousOn_matrix_iff.mpr fun i j ↦ continuousOn_matrix_iff.mp hG_c j i)
  have hentry :=
    ((matEntryCLM 0 0).intervalIntegral_comp_comm (hF_c.intervalIntegrable (μ := volume))).symm
  simp only [matEntryCLM_apply] at hentry
  rw [loopPositionVariance_apply, fluctuationCovariance_apply, hentry,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun _ _ ↦ ?_
  simp only [G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    growingManifoldPropagator_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
    Fin.isValue, zero_ne_one, not_false_eq_true, Matrix.cons_val_zero]; ring
private lemma b_nStar_pos_and_mono_on_Icc {b b' nStar : ℝ → ℝ} {a c : ℝ}
    (hb : ∀ x : ℝ, HasDerivAt b (b' x) x) (hn : ∀ u : ℝ, HasDerivAt nStar (2 * b (nStar u)) u)
    (hba : 0 < b (nStar a)) (hb' : ∀ u ∈ Set.Icc a c, 0 ≤ b' (nStar u)) :
    (∀ u ∈ Set.Icc a c, 0 < b (nStar u)) ∧ MonotoneOn (fun u ↦ b (nStar u)) (Set.Icc a c) := by
  let B : ℝ → ℝ := fun u ↦ b (nStar u)
  have hB (u : ℝ) : HasDerivAt B (2 * b' (nStar u) * B u) u :=
    ((hb (nStar u)).comp u (hn u)).congr_deriv (by ring)
  have hB_c : Continuous B := Differentiable.continuous fun u ↦ (hB u).differentiableAt
  have hpos : ∀ u ∈ Set.Icc a c, 0 < B u := by
    by_contra hnot; push Not at hnot; obtain ⟨u₁, hu₁_mem, hu₁_le⟩ := hnot
    let E : Set ℝ := Set.Icc a c ∩ {u : ℝ | B u ≤ 0}
    have hE_bdd : BddBelow E := ⟨a, fun _ hu ↦ hu.1.1⟩
    have hu₀ := (isClosed_Icc.inter (isClosed_le hB_c continuous_const)).csInf_mem
      ⟨u₁, hu₁_mem, hu₁_le⟩ hE_bdd
    have hle := monotoneOn_of_deriv_nonneg (convex_Icc a (sInf E)) hB_c.continuousOn
      (fun u _ ↦ (hB u).differentiableAt.differentiableWithinAt) (fun u hu ↦ by
        rw [interior_Icc] at hu; rw [(hB u).deriv]
        have hu_Icc : u ∈ Set.Icc a c := ⟨hu.1.le, hu.2.le.trans hu₀.1.2⟩
        exact mul_nonneg (mul_nonneg zero_le_two (hb' u hu_Icc))
          (lt_of_not_ge fun hle ↦ not_le_of_gt hu.2 (csInf_le hE_bdd ⟨hu_Icc, hle⟩)).le)
      ⟨le_rfl, hu₀.1.1⟩ ⟨hu₀.1.1, le_rfl⟩ hu₀.1.1
    have hba' : 0 < B a := hba; have hu₀_le : B (sInf E) ≤ 0 := hu₀.2; linarith
  refine ⟨hpos, monotoneOn_of_deriv_nonneg (convex_Icc a c) hB_c.continuousOn
    (fun u _ ↦ (hB u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_⟩
  rw [interior_Icc] at hu; rw [(hB u).deriv]
  exact mul_nonneg (mul_nonneg zero_le_two (hb' u ⟨hu.1.le, hu.2.le⟩))
    (hpos u ⟨hu.1.le, hu.2.le⟩).le
private lemma b_nStar_exp_lower_bound {b b' nStar : ℝ → ℝ} {a c α : ℝ}
    (hb : ∀ x : ℝ, HasDerivAt b (b' x) x) (hn : ∀ u : ℝ, HasDerivAt nStar (2 * b (nStar u)) u)
    (hac : a ≤ c) (hba : 0 < b (nStar a)) (hα : 0 ≤ α)
    (hb' : ∀ u ∈ Set.Icc a c, α ≤ b' (nStar u)) :
    b (nStar a) * Real.exp (2 * α * (c - a)) ≤ b (nStar c) := by
  obtain ⟨hpos, _⟩ := b_nStar_pos_and_mono_on_Icc hb hn hba fun u hu ↦ hα.trans (hb' u hu)
  let g : ℝ → ℝ := fun u ↦ Real.exp (-2 * α * (u - a)) * b (nStar u)
  have hg (u : ℝ) : HasDerivAt g
      (Real.exp (-2 * α * (u - a)) * (2 * (b' (nStar u) - α) * b (nStar u))) u :=
    (((((hasDerivAt_id u).sub_const a).const_mul (-2 * α)).exp).mul
      ((hb (nStar u)).comp u (hn u))).congr_deriv (by dsimp; ring)
  have hle : g a ≤ g c := monotoneOn_of_deriv_nonneg (convex_Icc a c)
    (Differentiable.continuous fun u ↦ (hg u).differentiableAt).continuousOn
    (fun u _ ↦ (hg u).differentiableAt.differentiableWithinAt) (fun u hu ↦ by
      rw [interior_Icc] at hu; rw [(hg u).deriv]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg zero_le_two
        (sub_nonneg.mpr (hb' u ⟨hu.1.le, hu.2.le⟩))) (hpos u ⟨hu.1.le, hu.2.le⟩).le))
    ⟨le_rfl, hac⟩ ⟨hac, le_rfl⟩ hac
  simp only [g, sub_self, mul_zero, Real.exp_zero, one_mul] at hle
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans_eq
    (by rw [mul_comm _ (b (nStar c)), mul_assoc, ← Real.exp_add]; simp)
private lemma variance_eq_and_integrand_cont {b b' nStar : ℝ → ℝ} {D : ℝ → Mat2} {t : ℝ}
    (hb : ∀ x : ℝ, HasDerivAt b (b' x) x) (hn : ∀ u : ℝ, HasDerivAt nStar (2 * b (nStar u)) u)
    (ht : 0 ≤ t) (hpos : ∀ s ∈ Set.Icc 0 t, 0 < b (nStar s)) (hD : ContinuousOn D (Set.Icc 0 t)) :
    loopPositionVariance (growingManifoldPropagator b nStar) D t =
        (∫ s in (0 : ℝ)..t, D s 0 0 * (b (nStar t) / b (nStar s)) ^ 2) ∧
      ContinuousOn (fun s ↦ D s 0 0 * (b (nStar t) / b (nStar s)) ^ 2) (Set.Icc 0 t) := by
  have hu : Set.uIcc 0 t = Set.Icc 0 t := Set.uIcc_of_le ht
  have hB : ContinuousOn (fun s ↦ b (nStar s)) (Set.Icc 0 t) :=
    (Differentiable.continuous fun s ↦ ((hb (nStar s)).comp s (hn s)).differentiableAt).continuousOn
  refine ⟨?_, (continuousOn_matrix_iff.mp hD 0 0).mul
    ((continuousOn_const.div hB fun s hs ↦ (hpos s hs).ne').pow 2)⟩
  rw [loopPositionVariance_growingManifoldPropagator hb hn (hu ▸ fun s hs ↦ (hpos s hs).ne')
    (hu ▸ hD), ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring
/-- Two-sided linear crossover bounds `dMin * tStar ≤ Var[n(tStar)] ≤ dMax * exp(2 * M) * tStar`. -/
theorem loopPositionVariance_crossover_bounds {b b' nStar : ℝ → ℝ}
    {D : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {tStar M dMin dMax : ℝ}
    (hb : ∀ x : ℝ, HasDerivAt b (b' x) x) (hn : ∀ u : ℝ, HasDerivAt nStar (2 * b (nStar u)) u)
    (htStar : 0 ≤ tStar) (hb0 : 0 < b (nStar 0))
    (hb'_nonneg : ∀ u ∈ Set.Icc 0 tStar, 0 ≤ b' (nStar u))
    (hstretch : b (nStar tStar) / b (nStar 0) ≤ Real.exp M) (hD : ContinuousOn D (Set.Icc 0 tStar))
    (hdMin : 0 ≤ dMin) (hD_bounds : ∀ s ∈ Set.Icc 0 tStar, dMin ≤ D s 0 0 ∧ D s 0 0 ≤ dMax) :
    dMin * tStar ≤ loopPositionVariance (growingManifoldPropagator b nStar) D tStar ∧
      loopPositionVariance (growingManifoldPropagator b nStar) D tStar ≤
        dMax * Real.exp (2 * M) * tStar := by
  obtain ⟨hpos, hmono⟩ := b_nStar_pos_and_mono_on_Icc hb hn hb0 hb'_nonneg
  obtain ⟨hvar, hf_c⟩ := variance_eq_and_integrand_cont hb hn htStar hpos hD
  rw [hvar]; refine ⟨integral_ge_of_Icc htStar hf_c fun s hs ↦ ?_,
    integral_le_of_Icc htStar hf_c fun s hs ↦ ?_⟩
  · have hr := (one_le_div (hpos s hs)).mpr (hmono hs ⟨htStar, le_rfl⟩ hs.2)
    have hsq : 1 ≤ (b (nStar tStar) / b (nStar s)) ^ 2 := by nlinarith
    nlinarith [(hD_bounds s hs).1, hdMin]
  · have hbt := hpos tStar ⟨htStar, le_rfl⟩
    have hr := (div_le_div_of_nonneg_left hbt.le hb0
      (hmono ⟨le_rfl, htStar⟩ hs hs.1)).trans hstretch
    exact mul_le_mul (hD_bounds s hs).2 ((pow_le_pow_left₀ (div_nonneg hbt.le (hpos s hs).le) hr
      2).trans_eq (sq_exp M)) (sq_nonneg _) ((hdMin.trans (hD_bounds s hs).1).trans
      (hD_bounds s hs).2)
/-- Two-sided linear bounds for the transverse `(1, 1)` squared propagator integral on `[0, tStar]`.
-/
theorem growingManifoldPropagator_transverse_integral_bounds {b b' nStar : ℝ → ℝ} {tStar M : ℝ}
    (hb : ∀ x : ℝ, HasDerivAt b (b' x) x) (hn : ∀ u : ℝ, HasDerivAt nStar (2 * b (nStar u)) u)
    (htStar : 0 ≤ tStar) (hb0 : 0 < b (nStar 0))
    (hb'_nonneg : ∀ u ∈ Set.Icc 0 tStar, 0 ≤ b' (nStar u))
    (hstretch : b (nStar tStar) / b (nStar 0) ≤ Real.exp M) :
    tStar * Real.exp (-2 * M) ≤
        ∫ s in (0 : ℝ)..tStar, (growingManifoldPropagator b nStar tStar s 1 1) ^ 2 ∧
      (∫ s in (0 : ℝ)..tStar, (growingManifoldPropagator b nStar tStar s 1 1) ^ 2) ≤ tStar := by
  obtain ⟨hpos, hmono⟩ := b_nStar_pos_and_mono_on_Icc hb hn hb0 hb'_nonneg
  have hbt : 0 < b (nStar tStar) := hpos tStar ⟨htStar, le_rfl⟩
  have hf_c : ContinuousOn (fun s ↦ (growingManifoldPropagator b nStar tStar s 1 1) ^ 2)
      (Set.Icc 0 tStar) := (((Differentiable.continuous fun s ↦
        ((hb (nStar s)).comp s (hn s)).differentiableAt).div_const
          (b (nStar tStar))).pow 2).continuousOn.congr fun _ _ ↦ by simp
  refine ⟨(mul_comm tStar _).trans_le (integral_ge_of_Icc htStar hf_c fun s hs ↦ ?_),
    (integral_le_of_Icc htStar hf_c (d := 1) fun s hs ↦ ?_).trans_eq (one_mul tStar)⟩
  · simp only [growingManifoldPropagator_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    have hr : Real.exp (-M) ≤ b (nStar s) / b (nStar tStar) := (le_div_iff₀ hbt).mpr
      ((mul_le_mul_of_nonneg_left (by linarith [(div_le_iff₀ hb0).mp hstretch])
        (Real.exp_pos _).le).trans ((by
          rw [← mul_assoc, mul_comm (Real.exp (-M)), mul_assoc, ← Real.exp_add]; simp :
          Real.exp (-M) * (b (nStar 0) * Real.exp M) = b (nStar 0)).trans_le
          (hmono ⟨le_rfl, htStar⟩ hs hs.1)))
    exact ((by rw [sq_exp]; ring_nf : Real.exp (-2 * M) = Real.exp (-M) ^ 2)).trans_le
      (pow_le_pow_left₀ (Real.exp_pos _).le hr 2)
  · simp only [growingManifoldPropagator_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    simpa using pow_le_pow_left₀ (div_nonneg (hpos s hs).le hbt.le)
      ((div_le_one hbt).mpr (hmono hs ⟨htStar, le_rfl⟩ hs.2)) 2
/-- Post-crossover exponential amplification `dMin * tStar * exp(4 * α * (t - tStar)) ≤ Var[n(t)]`.
-/
theorem loopPositionVariance_postCrossover_ge {b b' nStar : ℝ → ℝ}
    {D : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {tStar t α dMin : ℝ}
    (hb : ∀ x : ℝ, HasDerivAt b (b' x) x) (hn : ∀ u : ℝ, HasDerivAt nStar (2 * b (nStar u)) u)
    (htStar : 0 ≤ tStar) (ht : tStar ≤ t) (hb0 : 0 < b (nStar 0))
    (hb'_weak : ∀ u ∈ Set.Icc 0 tStar, 0 ≤ b' (nStar u)) (hα : 0 ≤ α)
    (hb'_chaotic : ∀ u ∈ Set.Icc tStar t, α ≤ b' (nStar u)) (hD : ContinuousOn D (Set.Icc 0 t))
    (hdMin : 0 ≤ dMin) (hD_weak : ∀ s ∈ Set.Icc 0 tStar, dMin ≤ D s 0 0)
    (hD_post : ∀ s ∈ Set.Icc tStar t, 0 ≤ D s 0 0) :
    dMin * tStar * Real.exp (4 * α * (t - tStar)) ≤
      loopPositionVariance (growingManifoldPropagator b nStar) D t := by
  obtain ⟨hpos, hmono⟩ := b_nStar_pos_and_mono_on_Icc hb hn hb0 fun u hu ↦ by
    rcases le_total u tStar with hut | htu
    · exact hb'_weak u ⟨hu.1, hut⟩
    · exact hα.trans (hb'_chaotic u ⟨htu, hu.2⟩)
  have hexp := b_nStar_exp_lower_bound hb hn ht (hpos tStar ⟨htStar, ht⟩) hα hb'_chaotic
  obtain ⟨hvar, hf_c⟩ := variance_eq_and_integrand_cont hb hn (htStar.trans ht) hpos hD
  have hf1_c := hf_c.mono (Set.Icc_subset_Icc_right ht)
  have hf2 := (hf_c.mono (Set.uIcc_of_le ht ▸ Set.Icc_subset_Icc_left htStar)).intervalIntegrable
    (μ := volume)
  rw [hvar, ← intervalIntegral.integral_add_adjacent_intervals
    (Set.uIcc_of_le htStar ▸ hf1_c).intervalIntegrable hf2]
  have hpost := intervalIntegral.integral_nonneg (μ := volume) ht fun s hs ↦
    mul_nonneg (hD_post s hs) (sq_nonneg (b (nStar t) / b (nStar s)))
  have hlow := integral_ge_of_Icc htStar hf1_c (c := dMin * Real.exp (4 * α * (t - tStar)))
    fun s hs ↦ by
      have hr : Real.exp (2 * α * (t - tStar)) ≤ b (nStar t) / b (nStar s) :=
        (le_div_iff₀ (hpos s ⟨hs.1, hs.2.trans ht⟩)).mpr
          ((mul_le_mul_of_nonneg_left (hmono ⟨hs.1, hs.2.trans ht⟩ ⟨htStar, ht⟩ hs.2)
            (Real.exp_pos _).le).trans (mul_comm (b (nStar tStar)) _ ▸ hexp))
      have hsq : Real.exp (4 * α * (t - tStar)) ≤ (b (nStar t) / b (nStar s)) ^ 2 :=
        ((by rw [sq_exp]; ring_nf :
          Real.exp (4 * α * (t - tStar)) = Real.exp (2 * α * (t - tStar)) ^ 2)).trans_le
          (pow_le_pow_left₀ (Real.exp_pos _).le hr 2)
      exact mul_le_mul (hD_weak s hs) hsq (Real.exp_pos _).le (hdMin.trans (hD_weak s hs))
  linarith
/-- Rescaled chaotic-prefactor bound `dMin * tStar ≤ exp(-4 * α * (t - tStar)) * Var[n(t)]`. -/
theorem rescaled_loopPositionVariance_ge {b b' nStar : ℝ → ℝ}
    {D : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {tStar t α dMin : ℝ}
    (hb : ∀ x : ℝ, HasDerivAt b (b' x) x) (hn : ∀ u : ℝ, HasDerivAt nStar (2 * b (nStar u)) u)
    (htStar : 0 ≤ tStar) (ht : tStar ≤ t) (hb0 : 0 < b (nStar 0))
    (hb'_weak : ∀ u ∈ Set.Icc 0 tStar, 0 ≤ b' (nStar u)) (hα : 0 ≤ α)
    (hb'_chaotic : ∀ u ∈ Set.Icc tStar t, α ≤ b' (nStar u)) (hD : ContinuousOn D (Set.Icc 0 t))
    (hdMin : 0 ≤ dMin) (hD_weak : ∀ s ∈ Set.Icc 0 tStar, dMin ≤ D s 0 0)
    (hD_post : ∀ s ∈ Set.Icc tStar t, 0 ≤ D s 0 0) :
    dMin * tStar ≤ Real.exp (-4 * α * (t - tStar)) *
      loopPositionVariance (growingManifoldPropagator b nStar) D t := by
  have h := loopPositionVariance_postCrossover_ge hb hn htStar ht hb0 hb'_weak hα hb'_chaotic hD
    hdMin hD_weak hD_post
  exact (by rw [mul_comm (dMin * tStar), ← mul_assoc, ← Real.exp_add]; simp :
    dMin * tStar = Real.exp (-4 * α * (t - tStar)) *
      (dMin * tStar * Real.exp (4 * α * (t - tStar)))).trans_le
    (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
/-- Exact closed-form variance at the linear chaotic fixed point `b(n) = α * n` (`α ≠ 0`, `n₀ ≠ 0`).
-/
theorem loopPositionVariance_linear_fixedPoint {α n₀ d₀ d₁ : ℝ} (hα : α ≠ 0) (hn₀ : n₀ ≠ 0)
    (t : ℝ) : loopPositionVariance
      (growingManifoldPropagator (fun x ↦ α * x) (fun u ↦ n₀ * Real.exp (2 * α * u)))
      (fun _ ↦ Matrix.diagonal ![d₀, d₁]) t = d₀ * (Real.exp (4 * α * t) - 1) / (4 * α) := by
  have hb (x : ℝ) : HasDerivAt (fun y ↦ α * y) α x :=
    ((hasDerivAt_id x).const_mul α).congr_deriv (by ring)
  have hn (u : ℝ) : HasDerivAt (fun r ↦ n₀ * Real.exp (2 * α * r))
      (2 * (α * (n₀ * Real.exp (2 * α * u)))) u :=
    (((hasDerivAt_id u).const_mul (2 * α)).exp.const_mul n₀).congr_deriv (by dsimp; ring)
  rw [loopPositionVariance_growingManifoldPropagator hb hn
    (fun _ _ ↦ mul_ne_zero hα (mul_ne_zero hn₀ (Real.exp_ne_zero _))) continuousOn_const]
  have heq : (fun s : ℝ ↦ (Matrix.diagonal ![d₀, d₁] : Mat2) 0 0 /
        (α * (n₀ * Real.exp (2 * α * s))) ^ 2) =
      fun s : ℝ ↦ (d₀ / (α * n₀) ^ 2) * Real.exp (-4 * α * s) := funext fun s ↦ by
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    rw [mul_pow, mul_pow, sq_exp, show 2 * (2 * α * s) = 4 * α * s by ring,
      show -4 * α * s = -(4 * α * s) by ring, Real.exp_neg]; field_simp
  have hant : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun u ↦ Real.exp (-4 * α * u) / (-4 * α)) (Real.exp (-4 * α * s)) s :=
    fun s _ ↦ by
      have h1 : HasDerivAt (fun u ↦ -4 * α * u) (-4 * α) s :=
        ((hasDerivAt_id s).const_mul (-4 * α)).congr_deriv (by ring)
      have : (-4 : ℝ) * α ≠ 0 := mul_ne_zero (by norm_num) hα
      exact (h1.exp.div_const (-4 * α)).congr_deriv (by field_simp)
  have hint : ∫ s in (0 : ℝ)..t, Real.exp (-4 * α * s) =
      Real.exp (-4 * α * t) / (-4 * α) - 1 / (-4 * α) := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hant
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
  rw [heq, intervalIntegral.integral_const_mul, hint, mul_pow, mul_pow, sq_exp,
    show 2 * (2 * α * t) = 4 * α * t by ring, show -4 * α * t = -(4 * α * t) by ring, Real.exp_neg]
  have : (4 : ℝ) * α ≠ 0 := mul_ne_zero (by norm_num) hα
  have : Real.exp (4 * α * t) ≠ 0 := Real.exp_ne_zero _
  field_simp; ring

/-! ## 5. Stochastic Duhamel Langevin Realization via Wiener Integrals (`main.tex:1257-1291`) -/

section StochasticLangevin

open ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

private lemma memLp_of_continuousOn_timeMeasure {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 t)) :
    MemLp (fun s : ℝ≥0 ↦ f (s : ℝ)) 2 (TauCeti.Probability.timeMeasure ⟨t, ht⟩) := by
  let T : ℝ≥0 := ⟨t, ht⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hf).isBounded.exists_norm_le
  have hcont : ContinuousOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Set.Icc (0 : ℝ≥0) T) :=
    hf.comp NNReal.continuous_coe.continuousOn fun _ hs ↦ ⟨hs.1, hs.2⟩
  have hmeas : AEStronglyMeasurable
      ((Set.Icc (0 : ℝ≥0) T).indicator (fun s : ℝ≥0 ↦ f (s : ℝ)))
      (TauCeti.Probability.timeMeasure T) :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
      (hcont.aestronglyMeasurable measurableSet_Icc)
  have hsupp : MemLp ((Set.Icc (0 : ℝ≥0) T).indicator (fun s : ℝ≥0 ↦ f (s : ℝ))) 2
      (TauCeti.Probability.timeMeasure T) := by
    refine MemLp.of_bound hmeas (max C 0) ?_
    filter_upwards with s
    by_cases hs : s ∈ Set.Icc (0 : ℝ≥0) T
    · rw [Set.indicator_of_mem hs]
      exact (hC (f (s : ℝ)) ⟨(s : ℝ), ⟨hs.1, hs.2⟩, rfl⟩).trans (le_max_left C 0)
    · rw [Set.indicator_of_notMem hs, norm_zero]
      exact le_max_right C 0
  refine hsupp.ae_eq ?_
  have hae : ∀ᵐ s ∂TauCeti.Probability.timeMeasure T, s ∈ Set.Ioc 0 T := by
    rw [TauCeti.Probability.timeMeasure_def]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [hae] with s hs
  exact Set.indicator_of_mem (Set.Ioc_subset_Icc_self hs) _

private lemma integral_timeMeasure_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ≥0) (f : ℝ → E)
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    ∫ s, f (s : ℝ) ∂TauCeti.Probability.timeMeasure T = ∫ u in (0 : ℝ)..T, f u := by
  have hsub : Set.Ioc (0 : ℝ) T ⊆ Set.Ici (0 : ℝ) := fun _ hu ↦ Set.mem_Ici.mpr hu.1.le
  have hmap : (TauCeti.Probability.timeMeasure T).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc (0 : ℝ) T) := by
    rw [TauCeti.Probability.timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici, Set.inter_eq_right.mpr hsub]
  have hint : IntegrableOn f (Set.Ioc (0 : ℝ) T) volume :=
    (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hmeas : AEStronglyMeasurable f ((TauCeti.Probability.timeMeasure T).map ((↑) : ℝ≥0 → ℝ)) :=
    by rw [hmap]; exact hint.aestronglyMeasurable
  have hmap_int := integral_map (φ := ((↑) : ℝ≥0 → ℝ))
    NNReal.continuous_coe.measurable.aemeasurable hmeas
  rw [intervalIntegral.integral_of_le T.coe_nonneg, ← hmap, hmap_int]

private lemma indepFun_wienerIntegralL2_indicator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B₀ B₁ : ℝ≥0 → Ω → ℝ}
    (hB₀ : IsPreBrownianReal B₀ P) (hB₁ : IsPreBrownianReal B₁ P)
    (hind : IndepFun (fun ω s ↦ B₀ s ω) (fun ω s ↦ B₁ s ω) P) (T : ℝ≥0)
    {a₁ b₁ a₂ b₂ : ℝ≥0} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    IndepFun
      (hB₀.wienerIntegralL2 T (indicatorConstLp 2 (s := Set.Ioc a₁ b₁) measurableSet_Ioc
        (measure_ne_top _ _) 1))
      (hB₁.wienerIntegralL2 T (indicatorConstLp 2 (s := Set.Ioc a₂ b₂) measurableSet_Ioc
        (measure_ne_top _ _) 1)) P := by
  have heq₀ : (hB₀.wienerIntegralL2 T (indicatorConstLp 2 (s := Set.Ioc a₁ b₁) measurableSet_Ioc
      (measure_ne_top _ _) 1) : Lp ℝ 2 P) =ᵐ[P]
      fun ω ↦ B₀ (min b₁ T) ω - B₀ (min a₁ T) ω := by
    rw [hB₀.wienerIntegralL2_indicatorConstLp_Ioc_of_le T h₁, one_smul]
    filter_upwards [Lp.coeFn_sub (hB₀.toL2 (min b₁ T)) (hB₀.toL2 (min a₁ T)),
      hB₀.coeFn_toL2 (min b₁ T), hB₀.coeFn_toL2 (min a₁ T)] with ω hsub hb ha
    rw [hsub, Pi.sub_apply, hb, ha]
  have heq₁ : (hB₁.wienerIntegralL2 T (indicatorConstLp 2 (s := Set.Ioc a₂ b₂) measurableSet_Ioc
      (measure_ne_top _ _) 1) : Lp ℝ 2 P) =ᵐ[P]
      fun ω ↦ B₁ (min b₂ T) ω - B₁ (min a₂ T) ω := by
    rw [hB₁.wienerIntegralL2_indicatorConstLp_Ioc_of_le T h₂, one_smul]
    filter_upwards [Lp.coeFn_sub (hB₁.toL2 (min b₂ T)) (hB₁.toL2 (min a₂ T)),
      hB₁.coeFn_toL2 (min b₂ T), hB₁.coeFn_toL2 (min a₂ T)] with ω hsub hb ha
    rw [hsub, Pi.sub_apply, hb, ha]
  have hm₁ : Measurable (fun x : ℝ≥0 → ℝ ↦ x (min b₁ T) - x (min a₁ T)) :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hm₂ : Measurable (fun x : ℝ≥0 → ℝ ↦ x (min b₂ T) - x (min a₂ T)) :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  exact (hind.comp hm₁ hm₂).congr heq₀.symm heq₁.symm

private lemma inner_wienerIntegralL2_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B₀ B₁ : ℝ≥0 → Ω → ℝ}
    (hB₀ : IsPreBrownianReal B₀ P) (hB₁ : IsPreBrownianReal B₁ P)
    (hind : IndepFun (fun ω s ↦ B₀ s ω) (fun ω s ↦ B₁ s ω) P) (T : ℝ≥0)
    (f g : Lp ℝ 2 (TauCeti.Probability.timeMeasure T)) :
    ⟪hB₀.wienerIntegralL2 T f, hB₁.wienerIntegralL2 T g⟫_ℝ = 0 := by
  have := (hB₀.hasLaw ∅).isProbabilityMeasure
  have hind_cov {u v : Lp ℝ 2 P} (huv : IndepFun u v P)
      (hu : ∫ ω, u ω ∂P = 0) (hv : ∫ ω, v ω ∂P = 0) : ⟪u, v⟫_ℝ = 0 := by
    have hcov := huv.covariance_eq_zero (Lp.memLp u) (Lp.memLp v)
    rw [covariance_eq_sub (Lp.memLp u) (Lp.memLp v), hu, hv, mul_zero, sub_zero] at hcov
    rw [L2.inner_def, ← hcov]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [RCLike.inner_apply, mul_comm])
  have hstep (f' : Lp ℝ 2 (TauCeti.Probability.timeMeasure T)) {a₂ b₂ : ℝ≥0} (h₂ : a₂ ≤ b₂) :
      ⟪hB₀.wienerIntegralL2 T f', hB₁.wienerIntegralL2 T (indicatorConstLp 2
        (s := Set.Ioc a₂ b₂) measurableSet_Ioc (measure_ne_top _ _) 1)⟫_ℝ = 0 := by
    let e₂ := indicatorConstLp (μ := TauCeti.Probability.timeMeasure T) 2
      (s := Set.Ioc a₂ b₂) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
    let K := (Submodule.span ℝ {hB₁.wienerIntegralL2 T e₂})ᗮ
    let proj : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P := K.subtypeL.comp K.orthogonalProjectionOnto
    let L : Lp ℝ 2 (TauCeti.Probability.timeMeasure T) →L[ℝ] Lp ℝ 2 P :=
      proj.comp (hB₀.wienerIntegralL2 T).toContinuousLinearMap
    have hL : L = (hB₀.wienerIntegralL2 T).toContinuousLinearMap := by
      refine hB₀.eq_wienerIntegralL2_of_indicatorConstLp_Ioc T L fun a₁ b₁ h₁ ↦ ?_
      have horth := hind_cov (indepFun_wienerIntegralL2_indicator hB₀ hB₁ hind T h₁ h₂)
        (hB₀.integral_wienerIntegralL2_eq_zero T _) (hB₁.integral_wienerIntegralL2_eq_zero T _)
      have hmem : hB₀.wienerIntegralL2 T (indicatorConstLp 2 (s := Set.Ioc a₁ b₁)
          measurableSet_Ioc (measure_ne_top _ _) 1) ∈ K := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact (real_inner_comm _ _).trans horth
      have hself := congrArg K.subtype
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩)
      simp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, proj,
        Submodule.coe_subtypeL]
      change K.subtype (K.orthogonalProjectionOnto _) = _
      rw [hself]
      change hB₀.wienerIntegralL2 T _ = _
      rw [hB₀.wienerIntegralL2_indicatorConstLp_Ioc_of_le T h₁, one_smul]
    have hmem' : hB₀.wienerIntegralL2 T f' ∈ K := by
      have hfun := DFunLike.congr_fun hL f'
      simp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, proj,
        Submodule.coe_subtypeL] at hfun
      rw [← hfun]; exact (K.orthogonalProjectionOnto (hB₀.wienerIntegralL2 T f')).2
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem'
  let K₂ := (Submodule.span ℝ {hB₀.wienerIntegralL2 T f})ᗮ
  let proj₂ : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P := K₂.subtypeL.comp K₂.orthogonalProjectionOnto
  let L₂ : Lp ℝ 2 (TauCeti.Probability.timeMeasure T) →L[ℝ] Lp ℝ 2 P :=
    proj₂.comp (hB₁.wienerIntegralL2 T).toContinuousLinearMap
  have hL₂ : L₂ = (hB₁.wienerIntegralL2 T).toContinuousLinearMap := by
    refine hB₁.eq_wienerIntegralL2_of_indicatorConstLp_Ioc T L₂ fun a₂ b₂ h₂ ↦ ?_
    have hmem : hB₁.wienerIntegralL2 T (indicatorConstLp 2 (s := Set.Ioc a₂ b₂)
        measurableSet_Ioc (measure_ne_top _ _) 1) ∈ K₂ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact (real_inner_comm _ _).trans (hstep f h₂)
    have hself := congrArg K₂.subtype
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩)
    simp only [L₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, proj₂,
      Submodule.coe_subtypeL]
    change K₂.subtype (K₂.orthogonalProjectionOnto _) = _
    rw [hself]
    change hB₁.wienerIntegralL2 T _ = _
    rw [hB₁.wienerIntegralL2_indicatorConstLp_Ioc_of_le T h₂, one_smul]
  have hmem'' : hB₁.wienerIntegralL2 T g ∈ K₂ := by
    have hfun := DFunLike.congr_fun hL₂ g
    simp only [L₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, proj₂,
      Submodule.coe_subtypeL] at hfun
    rw [← hfun]; exact (K₂.orthogonalProjectionOnto (hB₁.wienerIntegralL2 T g)).2
  rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem''

private lemma covariance_wienerIntegralL2_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B₀ B₁ : ℝ≥0 → Ω → ℝ}
    (hB₀ : IsPreBrownianReal B₀ P) (hB₁ : IsPreBrownianReal B₁ P)
    (hind : IndepFun (fun ω s ↦ B₀ s ω) (fun ω s ↦ B₁ s ω) P) (T : ℝ≥0)
    (f g : Lp ℝ 2 (TauCeti.Probability.timeMeasure T)) :
    cov[hB₀.wienerIntegralL2 T f, hB₁.wienerIntegralL2 T g; P] = 0 := by
  have := (hB₀.hasLaw ∅).isProbabilityMeasure
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), hB₀.integral_wienerIntegralL2_eq_zero,
    hB₁.integral_wienerIntegralL2_eq_zero, mul_zero, sub_zero,
    ← inner_wienerIntegralL2_of_indepFun hB₀ hB₁ hind T f g, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [RCLike.inner_apply, mul_comm])

private lemma hasLaw_wienerIntegralL2_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B₀ B₁ : ℝ≥0 → Ω → ℝ}
    (hB₀ : IsPreBrownianReal B₀ P) (hB₁ : IsPreBrownianReal B₁ P)
    (hind : IndepFun (fun ω s ↦ B₀ s ω) (fun ω s ↦ B₁ s ω) P) (T : ℝ≥0)
    (f g : Lp ℝ 2 (TauCeti.Probability.timeMeasure T)) :
    HasLaw (hB₀.wienerIntegralL2 T f + hB₁.wienerIntegralL2 T g)
      (gaussianReal 0 (‖f‖₊ ^ 2 + ‖g‖₊ ^ 2)) P := by
  have := (hB₀.hasLaw ∅).isProbabilityMeasure
  let ι := {p : ℝ≥0 × ℝ≥0 // p.1 ≤ p.2}
  let basis : ι → Lp ℝ 2 (TauCeti.Probability.timeMeasure T) := fun p ↦
    indicatorConstLp 2 (s := Set.Ioc p.1.1 p.1.2) measurableSet_Ioc (measure_ne_top _ _) 1
  let S : Submodule ℝ (Lp ℝ 2 (TauCeti.Probability.timeMeasure T)) :=
    Submodule.span ℝ (Set.range basis)
  have hdense (h : Lp ℝ 2 (TauCeti.Probability.timeMeasure T)) : h ∈ S.topologicalClosure := by
    let K := S.topologicalClosure
    let proj := K.subtypeL.comp K.orthogonalProjectionOnto
    let Q := (hB₀.wienerIntegralL2 T).toContinuousLinearMap.comp proj
    have hQ : Q = (hB₀.wienerIntegralL2 T).toContinuousLinearMap := by
      refine hB₀.eq_wienerIntegralL2_of_indicatorConstLp_Ioc T Q fun a b hab ↦ ?_
      have hmem : basis ⟨(a, b), hab⟩ ∈ K :=
        S.le_topologicalClosure (Submodule.subset_span ⟨⟨(a, b), hab⟩, rfl⟩)
      have hself := congrArg K.subtype
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩)
      simp only [Q, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        proj, Submodule.coe_subtypeL]
      change (hB₀.wienerIntegralL2 T)
        (K.subtype (K.orthogonalProjectionOnto (basis ⟨(a, b), hab⟩))) = _
      rw [hself]
      change (hB₀.wienerIntegralL2 T) (indicatorConstLp 2 (s := Set.Ioc a b) measurableSet_Ioc
        (measure_ne_top _ _) 1) = _
      rw [hB₀.wienerIntegralL2_indicatorConstLp_Ioc_of_le T hab, one_smul]
    have heq := (hB₀.wienerIntegralL2 T).injective (DFunLike.congr_fun hQ h)
    exact heq ▸ (K.orthogonalProjectionOnto h).2
  have hind_span {u v : Lp ℝ 2 (TauCeti.Probability.timeMeasure T)} (hu : u ∈ S) (hv : v ∈ S) :
      IndepFun (hB₀.wienerIntegralL2 T u) (hB₁.wienerIntegralL2 T v) P := by
    obtain ⟨μ, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
    obtain ⟨ν, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
    have hmap_eq {B' : ℝ≥0 → Ω → ℝ} (hB' : IsPreBrownianReal B' P) (ρ : ι →₀ ℝ) :
        (hB'.wienerIntegralL2 T (ρ.sum fun p c ↦ c • basis p) : Lp ℝ 2 P) =ᵐ[P]
          fun ω ↦ ∑ p ∈ ρ.support,
            ρ p * (B' (min p.1.2 T) ω - B' (min p.1.1 T) ω) := by
      rw [Finsupp.sum, map_sum]
      have hsum := Lp.coeFn_finsetSum (s := ρ.support)
        (fun p ↦ hB'.wienerIntegralL2 T (ρ p • basis p))
      have hterms : ∀ᶠ ω in ae P, ∀ p ∈ ρ.support,
          (hB'.wienerIntegralL2 T (ρ p • basis p) : Lp ℝ 2 P) ω =
            ρ p * (B' (min p.1.2 T) ω - B' (min p.1.1 T) ω) :=
        eventually_all_finset ρ.support |>.mpr fun p _ ↦ by
          rw [map_smul, hB'.wienerIntegralL2_indicatorConstLp_Ioc_of_le T p.2, one_smul]
          filter_upwards [Lp.coeFn_smul (ρ p) (hB'.toL2 (min p.1.2 T) - hB'.toL2 (min p.1.1 T)),
            Lp.coeFn_sub (hB'.toL2 (min p.1.2 T)) (hB'.toL2 (min p.1.1 T)),
            hB'.coeFn_toL2 (min p.1.2 T), hB'.coeFn_toL2 (min p.1.1 T)] with ω hs hsub hb ha
          rw [hs, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hb, ha]
      filter_upwards [hsum, hterms] with ω hs ht'
      rw [hs, Finset.sum_apply, Finset.sum_congr rfl ht']
    have hm₀ : Measurable fun x : ℝ≥0 → ℝ ↦
        ∑ p ∈ μ.support, μ p * (x (min p.1.2 T) - x (min p.1.1 T)) :=
      Finset.measurable_sum _ fun _ _ ↦
        measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
    have hm₁ : Measurable fun x : ℝ≥0 → ℝ ↦
        ∑ p ∈ ν.support, ν p * (x (min p.1.2 T) - x (min p.1.1 T)) :=
      Finset.measurable_sum _ fun _ _ ↦
        measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
    exact (hind.comp hm₀ hm₁).congr (hmap_eq hB₀ μ).symm (hmap_eq hB₁ ν).symm
  have hstep {u v : Lp ℝ 2 (TauCeti.Probability.timeMeasure T)} (hu : u ∈ S) (hv : v ∈ S) :
      HasLaw (hB₀.wienerIntegralL2 T u + hB₁.wienerIntegralL2 T v)
        (gaussianReal 0 (‖u‖₊ ^ 2 + ‖v‖₊ ^ 2)) P := by
    have hG_add : HasGaussianLaw
        (⇑(hB₀.wienerIntegralL2 T u) + ⇑(hB₁.wienerIntegralL2 T v)) P :=
      iIndepFun.hasGaussianLaw_add (hB₀.hasGaussianLaw_wienerIntegralL2 T u)
        (hB₁.hasGaussianLaw_wienerIntegralL2 T v) (hind_span hu hv)
    have hG : HasGaussianLaw (hB₀.wienerIntegralL2 T u + hB₁.wienerIntegralL2 T v) P :=
      hG_add.congr (Lp.coeFn_add _ _).symm
    refine ⟨hG.aemeasurable, ?_⟩
    rw [hG.map_eq_gaussianReal]
    have hmean :
        ∫ ω, (hB₀.wienerIntegralL2 T u + hB₁.wienerIntegralL2 T v : Lp ℝ 2 P) ω ∂P = 0 := by
      have hae : (hB₀.wienerIntegralL2 T u + hB₁.wienerIntegralL2 T v : Lp ℝ 2 P) =ᵐ[P]
          fun ω ↦ hB₀.wienerIntegralL2 T u ω + hB₁.wienerIntegralL2 T v ω := by
        filter_upwards [Lp.coeFn_add (hB₀.wienerIntegralL2 T u)
          (hB₁.wienerIntegralL2 T v)] with ω hω
        simpa [Pi.add_apply] using hω
      rw [integral_congr_ae hae, integral_add ((Lp.memLp _).integrable one_le_two)
        ((Lp.memLp _).integrable one_le_two), hB₀.integral_wienerIntegralL2_eq_zero,
        hB₁.integral_wienerIntegralL2_eq_zero, add_zero]
    have hvar : Var[hB₀.wienerIntegralL2 T u + hB₁.wienerIntegralL2 T v; P] =
        ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [variance_congr (Lp.coeFn_add _ _), variance_add (Lp.memLp _) (Lp.memLp _),
        hB₀.variance_wienerIntegralL2, hB₁.variance_wienerIntegralL2,
        covariance_wienerIntegralL2_of_indepFun hB₀ hB₁ hind T u v, mul_zero, add_zero]
    rw [hmean, hvar]
    congr 1; ext
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_add, NNReal.coe_pow, NNReal.coe_pow,
      coe_nnNorm, coe_nnNorm]
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hdense f)
  obtain ⟨v, hv_mem, hv_tend⟩ := mem_closure_iff_seq_limit.mp (hdense g)
  let seq : ℕ → Lp ℝ 2 P := fun n ↦ hB₀.wienerIntegralL2 T (u n) + hB₁.wienerIntegralL2 T (v n)
  let target : Lp ℝ 2 P := hB₀.wienerIntegralL2 T f + hB₁.wienerIntegralL2 T g
  have hseq_tend : Tendsto seq atTop (𝓝 target) :=
    ((hB₀.wienerIntegralL2 T).continuous.tendsto f |>.comp hu_tend).add
      ((hB₁.wienerIntegralL2 T).continuous.tendsto g |>.comp hv_tend)
  have heLp : Tendsto (fun n ↦ eLpNorm (⇑(seq n) - ⇑target) 2 P) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖seq n - target‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hseq_tend
    have hcoe : (fun n ↦ ENNReal.ofReal ‖seq n - target‖) =
        fun n ↦ eLpNorm (⇑(seq n) - ⇑target) 2 P := by
      ext n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae (Lp.coeFn_sub (seq n) target)]
    rw [← hcoe, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  have hdist : TendstoInDistribution (fun n ↦ ⇑(seq n)) atTop (⇑target) (fun _ ↦ P) P :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp).tendstoInDistribution
      fun n ↦ (Lp.stronglyMeasurable (seq n)).aemeasurable
  refine ⟨(Lp.stronglyMeasurable target).aemeasurable, ?_⟩
  apply Measure.ext_of_charFun; ext r
  have hcf := hdist.tendsto_charFun r
  have hcf_n : (fun n ↦ charFun (P.map (⇑(seq n))) r) = fun n ↦
      Complex.exp (Complex.ofReal (-((‖u n‖ ^ 2 + ‖v n‖ ^ 2) * r ^ 2 / 2))) := by
    ext n
    rw [(hstep (hu_mem n) (hv_mem n)).map_eq, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_add, NNReal.coe_pow,
      coe_nnNorm, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_ofNat, zero_sub]
  have hcf_lim : Tendsto
      (fun n ↦ Complex.exp (Complex.ofReal (-((‖u n‖ ^ 2 + ‖v n‖ ^ 2) * r ^ 2 / 2)))) atTop
      (𝓝 (Complex.exp (Complex.ofReal (-((‖f‖ ^ 2 + ‖g‖ ^ 2) * r ^ 2 / 2))))) := by
    have hvn : Tendsto (fun n ↦ ‖u n‖ ^ 2 + ‖v n‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2 + ‖g‖ ^ 2)) :=
      (((continuous_norm.tendsto f).comp hu_tend).pow 2).add
        (((continuous_norm.tendsto g).comp hv_tend).pow 2)
    exact (Complex.continuous_exp.tendsto _).comp
      ((Complex.continuous_ofReal.tendsto _).comp (((hvn.mul_const (r ^ 2)).div_const 2).neg))
  rw [hcf_n] at hcf
  change charFun (P.map (⇑target)) r = charFun (gaussianReal 0 (‖f‖₊ ^ 2 + ‖g‖₊ ^ 2)) r
  rw [tendsto_nhds_unique hcf hcf_lim, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_add, NNReal.coe_pow,
    coe_nnNorm, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_ofNat, zero_sub]

/-- `L²(timeMeasure t)` kernel `(G(t, ·) σ(·))_{i, k}` driving the Duhamel stochastic integral. -/
@[nolint defsWithUnderscore]
def duhamelKernelLp (G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (σ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) {t : ℝ} (ht : 0 ≤ t) (i k : Fin 2) :
    Lp ℝ 2 (TauCeti.Probability.timeMeasure ⟨t, ht⟩) :=
  let φ : ℝ≥0 → ℝ := fun s ↦ (G t (s : ℝ) * σ (s : ℝ)) i k
  by classical exact if h : MemLp φ 2 (TauCeti.Probability.timeMeasure ⟨t, ht⟩) then h.toLp φ else 0

/-- Almost-everywhere evaluation of `duhamelKernelLp G σ ht i k` for continuous-on `(G t, σ)`. -/
theorem duhamelKernelLp_ae_eq {G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {σ : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hG : ContinuousOn (fun s ↦ G t s) (Set.Icc 0 t))
    (hσ : ContinuousOn σ (Set.Icc 0 t)) (i k : Fin 2) :
    ⇑(duhamelKernelLp G σ ht i k) =ᵐ[TauCeti.Probability.timeMeasure ⟨t, ht⟩]
      fun s : ℝ≥0 ↦ (G t (s : ℝ) * σ (s : ℝ)) i k := by
  have hm := memLp_of_continuousOn_timeMeasure ht
    (continuousOn_matrix_iff.mp (continuousOn_matrix_mul hG hσ) i k)
  classical
  simp only [duhamelKernelLp, hm, ↓reduceDIte]
  exact hm.coeFn_toLp

/-- Genuine stochastic Duhamel Langevin random vector
`η_c(t)_i = ∑_{k=0}^1 ∫₀ᵗ (G(t, s) σ(s))_{i, k} dB^{(k)}_s` in `Lp ℝ 2 P` solving
`dη_c(t) = A(t) η_c(t) dt + σ(t) dB_t` for noise covariance `D(s) = σ(s) σ(s)ᵀ`. -/
@[nolint defsWithUnderscore]
def duhamelNoiseVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin 2 → ℝ≥0 → Ω → ℝ} (hB : ∀ k : Fin 2, IsPreBrownianReal (B k) P)
    (G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) : Lp ℝ 2 P :=
  ∑ k : Fin 2, (hB k).wienerIntegralL2 ⟨t, ht⟩ (duhamelKernelLp G σ ht i k)

/-- Mean-zero property `E[η_c(t)_i] = 0` of the stochastic Duhamel Langevin solution. -/
theorem integral_duhamelNoiseVec_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin 2 → ℝ≥0 → Ω → ℝ} (hB : ∀ k : Fin 2, IsPreBrownianReal (B k) P)
    (G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    ∫ ω, duhamelNoiseVec hB G σ ht i ω ∂P = 0 := by
  have := ((hB 0).hasLaw ∅).isProbabilityMeasure
  rw [duhamelNoiseVec]
  have hsum := Lp.coeFn_finsetSum (s := (Finset.univ : Finset (Fin 2)))
    (fun k ↦ (hB k).wienerIntegralL2 ⟨t, ht⟩ (duhamelKernelLp G σ ht i k))
  rw [integral_congr_ae (by filter_upwards [hsum] with ω hω; rw [hω, Finset.sum_apply]),
    integral_finsetSum _ fun k _ ↦ (Lp.memLp _).integrable one_le_two]
  exact Finset.sum_eq_zero fun k _ ↦ (hB k).integral_wienerIntegralL2_eq_zero ⟨t, ht⟩ _

/-- Exact covariance matrix identity `cov[η_c(t)_i, η_c(t)_j; P] = Cov(t)_{i, j}` for
`D(s) = σ(s) σ(s)ᵀ`, rigorously deriving `fluctuationCovariance` from two independent
pre-Brownian motions `B 0, B 1`. -/
theorem covariance_duhamelNoiseVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin 2 → ℝ≥0 → Ω → ℝ} (hB : ∀ k : Fin 2, IsPreBrownianReal (B k) P)
    (hind : IndepFun (fun ω s ↦ B 0 s ω) (fun ω s ↦ B 1 s ω) P)
    {G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hG : ContinuousOn (fun s ↦ G t s) (Set.Icc 0 t))
    (hσ : ContinuousOn σ (Set.Icc 0 t)) (i j : Fin 2) :
    cov[duhamelNoiseVec hB G σ ht i, duhamelNoiseVec hB G σ ht j; P] =
      fluctuationCovariance G (fun s ↦ σ s * (σ s)ᵀ) t i j := by
  have := ((hB 0).hasLaw ∅).isProbabilityMeasure
  let T : ℝ≥0 := ⟨t, ht⟩
  let X := fun (m : Fin 2) (k : Fin 2) ↦ (hB k).wienerIntegralL2 T (duhamelKernelLp G σ ht m k)
  have hsum_eq (m : Fin 2) : (duhamelNoiseVec hB G σ ht m : Lp ℝ 2 P) =ᵐ[P]
      fun ω ↦ ∑ k : Fin 2, X m k ω := by
    rw [duhamelNoiseVec]
    filter_upwards [Lp.coeFn_finsetSum (s := (Finset.univ : Finset (Fin 2)))
      (fun k ↦ X m k)] with ω hω
    simpa only [Finset.sum_apply] using hω
  have hmem_sum (m : Fin 2) : MemLp (fun ω ↦ ∑ k : Fin 2, X m k ω) 2 P :=
    (Lp.memLp (∑ k : Fin 2, X m k)).ae_eq
      (Lp.coeFn_finsetSum (s := (Finset.univ : Finset (Fin 2))) (X m))
  have hcov_eq : cov[duhamelNoiseVec hB G σ ht i, duhamelNoiseVec hB G σ ht j; P] =
      cov[fun ω ↦ ∑ k : Fin 2, X i k ω, fun ω ↦ ∑ k : Fin 2, X j k ω; P] := by
    rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), covariance_eq_sub (hmem_sum i) (hmem_sum j),
      integral_congr_ae (hsum_eq i), integral_congr_ae (hsum_eq j),
      integral_congr_ae ((hsum_eq i).mul (hsum_eq j))]
  rw [hcov_eq, covariance_fun_sum_fun_sum' (fun k _ ↦ Lp.memLp _) (fun l _ ↦ Lp.memLp _)]
  have hoff : (∑ k : Fin 2, ∑ l : Fin 2, cov[X i k, X j l; P]) =
      ∑ k : Fin 2, cov[X i k, X j k; P] := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_eq_single k (fun l _ hlk ↦ ?_)
      fun hk ↦ absurd (Finset.mem_univ k) hk
    fin_cases k <;> fin_cases l
    · exact absurd rfl hlk
    · exact covariance_wienerIntegralL2_of_indepFun (hB 0) (hB 1) hind T _ _
    · rw [covariance_comm]
      exact covariance_wienerIntegralL2_of_indepFun (hB 0) (hB 1) hind T _ _
    · exact absurd rfl hlk
  rw [hoff]
  have hGS_c (m k : Fin 2) : ContinuousOn (fun s ↦ (G t s * σ s) m k) (Set.Icc 0 t) :=
    continuousOn_matrix_iff.mp (continuousOn_matrix_mul hG hσ) m k
  have hterm (k : Fin 2) : cov[X i k, X j k; P] =
      ∫ u in (0 : ℝ)..t, (G t u * σ u) i k * (G t u * σ u) j k := by
    rw [(hB k).covariance_wienerIntegralL2 T, L2.inner_def]
    have hint_ae : ∫ s, ⟪duhamelKernelLp G σ ht i k s, duhamelKernelLp G σ ht j k s⟫_ℝ
          ∂TauCeti.Probability.timeMeasure T =
        ∫ s, (G t (s : ℝ) * σ (s : ℝ)) i k * (G t (s : ℝ) * σ (s : ℝ)) j k
          ∂TauCeti.Probability.timeMeasure T := by
      refine integral_congr_ae ?_
      filter_upwards [duhamelKernelLp_ae_eq ht hG hσ i k,
        duhamelKernelLp_ae_eq ht hG hσ j k] with s hsi hsj
      rw [hsi, hsj, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hint_ae]
    exact integral_timeMeasure_eq_intervalIntegral T
      (fun u ↦ (G t u * σ u) i k * (G t u * σ u) j k) ((hGS_c i k).mul (hGS_c j k))
  simp_rw [hterm]
  have hint_prod (k : Fin 2) :
      IntervalIntegrable (fun s ↦ (G t s * σ s) i k * (G t s * σ s) j k) volume 0 t :=
    (Set.uIcc_of_le ht ▸ ((hGS_c i k).mul (hGS_c j k))).intervalIntegrable
  rw [← intervalIntegral.integral_finsetSum fun k _ ↦ hint_prod k]
  have hF_c : ContinuousOn (fun s ↦ G t s * (σ s * (σ s)ᵀ) * (G t s)ᵀ) (Set.Icc 0 t) :=
    continuousOn_matrix_mul (continuousOn_matrix_mul hG (continuousOn_matrix_mul hσ
      (continuousOn_matrix_iff.mpr fun a b ↦ continuousOn_matrix_iff.mp hσ b a)))
      (continuousOn_matrix_iff.mpr fun a b ↦ continuousOn_matrix_iff.mp hG b a)
  have hF_int :
      IntervalIntegrable (fun s ↦ G t s * (σ s * (σ s)ᵀ) * (G t s)ᵀ) volume 0 t :=
    (Set.uIcc_of_le ht ▸ hF_c).intervalIntegrable
  have hcomm := ((matEntryCLM i j).intervalIntegral_comp_comm hF_int).symm
  simp only [matEntryCLM_apply] at hcomm
  rw [fluctuationCovariance_apply, hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring

/-- Exact position variance identity `Var[η_c(t)_0; P] = loopPositionVariance G (σ σᵀ) t`. -/
theorem variance_duhamelNoiseVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin 2 → ℝ≥0 → Ω → ℝ} (hB : ∀ k : Fin 2, IsPreBrownianReal (B k) P)
    (hind : IndepFun (fun ω s ↦ B 0 s ω) (fun ω s ↦ B 1 s ω) P)
    {G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hG : ContinuousOn (fun s ↦ G t s) (Set.Icc 0 t))
    (hσ : ContinuousOn σ (Set.Icc 0 t)) :
    Var[duhamelNoiseVec hB G σ ht 0; P] =
      loopPositionVariance G (fun s ↦ σ s * (σ s)ᵀ) t := by
  rw [← covariance_self (Lp.stronglyMeasurable _).aemeasurable,
    covariance_duhamelNoiseVec hB hind ht hG hσ 0 0, loopPositionVariance_apply]

/-- Joint multivariate Gaussian law of the stochastic Duhamel vector `ω ↦ (η_c(t)_0 ω, η_c(t)_1 ω)`
on `Fin 2 → ℝ` under `P`. -/
theorem hasGaussianLaw_duhamelNoiseVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin 2 → ℝ≥0 → Ω → ℝ} (hB : ∀ k : Fin 2, IsPreBrownianReal (B k) P)
    (hind : IndepFun (fun ω s ↦ B 0 s ω) (fun ω s ↦ B 1 s ω) P)
    (G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasGaussianLaw (fun ω (i : Fin 2) ↦ duhamelNoiseVec hB G σ ht i ω) P := by
  have := ((hB 0).hasLaw ∅).isProbabilityMeasure
  let T : ℝ≥0 := ⟨t, ht⟩
  have haemeas : AEMeasurable (fun ω (i : Fin 2) ↦ duhamelNoiseVec hB G σ ht i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (Lp.stronglyMeasurable _).aemeasurable
  refine ⟨haemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let c : Fin 2 → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eval (v : Fin 2 → ℝ) : L v = c 0 * v 0 + c 1 * v 1 := by
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [c]; ring
  let F : Fin 2 → Lp ℝ 2 (TauCeti.Probability.timeMeasure T) := fun k ↦
    c 0 • duhamelKernelLp G σ ht 0 k + c 1 • duhamelKernelLp G σ ht 1 k
  refine ⟨0, ‖F 0‖₊ ^ 2 + ‖F 1‖₊ ^ 2, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable haemeas]
  have hae : L ∘ (fun ω (i : Fin 2) ↦ duhamelNoiseVec hB G σ ht i ω) =ᵐ[P]
      ((hB 0).wienerIntegralL2 T (F 0) + (hB 1).wienerIntegralL2 T (F 1) : Lp ℝ 2 P) := by
    have hcomp (i : Fin 2) : (duhamelNoiseVec hB G σ ht i : Lp ℝ 2 P) =ᵐ[P]
        fun ω ↦ (hB 0).wienerIntegralL2 T (duhamelKernelLp G σ ht i 0) ω +
          (hB 1).wienerIntegralL2 T (duhamelKernelLp G σ ht i 1) ω := by
      rw [duhamelNoiseVec, Fin.sum_univ_two]
      filter_upwards [Lp.coeFn_add
        ((hB 0).wienerIntegralL2 T (duhamelKernelLp G σ ht i 0))
        ((hB 1).wienerIntegralL2 T (duhamelKernelLp G σ ht i 1))] with ω hω
      simpa only [Pi.add_apply] using hω
    have hF (k : Fin 2) : (hB k).wienerIntegralL2 T (F k) =
        c 0 • (hB k).wienerIntegralL2 T (duhamelKernelLp G σ ht 0 k) +
          c 1 • (hB k).wienerIntegralL2 T (duhamelKernelLp G σ ht 1 k) := by
      simp [F, map_add, map_smul]
    have hF_ae (k : Fin 2) : ((hB k).wienerIntegralL2 T (F k) : Lp ℝ 2 P) =ᵐ[P] fun ω ↦
        c 0 * (hB k).wienerIntegralL2 T (duhamelKernelLp G σ ht 0 k) ω +
          c 1 * (hB k).wienerIntegralL2 T (duhamelKernelLp G σ ht 1 k) ω := by
      rw [hF k]
      filter_upwards [
        Lp.coeFn_add (c 0 • (hB k).wienerIntegralL2 T (duhamelKernelLp G σ ht 0 k))
          (c 1 • (hB k).wienerIntegralL2 T (duhamelKernelLp G σ ht 1 k)),
        Lp.coeFn_smul (c 0) ((hB k).wienerIntegralL2 T (duhamelKernelLp G σ ht 0 k)),
        Lp.coeFn_smul (c 1) ((hB k).wienerIntegralL2 T (duhamelKernelLp G σ ht 1 k))] with
        ω hadd hs0 hs1
      rw [hadd, Pi.add_apply, hs0, hs1]; simp [Pi.smul_apply, smul_eq_mul]
    filter_upwards [hcomp 0, hcomp 1, hF_ae 0, hF_ae 1,
      Lp.coeFn_add ((hB 0).wienerIntegralL2 T (F 0))
        ((hB 1).wienerIntegralL2 T (F 1))] with ω hc0 hc1 hf0 hf1 hadd
    simp only [Function.comp_apply, hL_eval, hc0, hc1]
    rw [hadd, Pi.add_apply, hf0, hf1]; ring
  rw [Measure.map_congr hae,
    (hasLaw_wienerIntegralL2_add_of_indepFun (hB 0) (hB 1) hind T (F 0) (F 1)).map_eq]

/-- Unconditional probability-space witness on `stdWienerInfinitePi.prod stdWienerInfinitePi`
realizing two independent pre-Brownian motions `B 0, B 1` and the genuine centered Gaussian
stochastic Duhamel Langevin vector with exact covariance `fluctuationCovariance` and variance
`loopPositionVariance`. -/
theorem exists_duhamelNoiseVec_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ k : Fin 2, IsPreBrownianReal (B k) P),
      IndepFun (fun ω s ↦ B 0 s ω) (fun ω s ↦ B 1 s ω) P ∧
      ∀ {G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
        (ht : 0 ≤ t),
        ContinuousOn (fun s ↦ G t s) (Set.Icc 0 t) → ContinuousOn σ (Set.Icc 0 t) →
        (∀ i : Fin 2, ∫ ω, duhamelNoiseVec hB G σ ht i ω ∂P = 0) ∧
        HasGaussianLaw (fun ω (i : Fin 2) ↦ duhamelNoiseVec hB G σ ht i ω) P ∧
        (∀ i j : Fin 2, cov[duhamelNoiseVec hB G σ ht i, duhamelNoiseVec hB G σ ht j; P] =
          fluctuationCovariance G (fun s ↦ σ s * (σ s)ᵀ) t i j) ∧
        Var[duhamelNoiseVec hB G σ ht 0; P] =
          loopPositionVariance G (fun s ↦ σ s * (σ s)ᵀ) t := by
  let Ω₀ := ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω₀ := stdWienerInfinitePi
  let Ω := Ω₀ × Ω₀
  let P : Measure Ω := P₀.prod P₀
  let B : Fin 2 → ℝ≥0 → Ω → ℝ := fun k t ω ↦
    if k = 0 then gluedWienerProcess t ω.1 else gluedWienerProcess t ω.2
  have hB₀ : IsPreBrownianReal (B 0) P :=
    ⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp
      (measurePreserving_fst (μ := P₀) (ν := P₀)).hasLaw⟩
  have hB₁ : IsPreBrownianReal (B 1) P :=
    ⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp
      (measurePreserving_snd (μ := P₀) (ν := P₀)).hasLaw⟩
  have hB : ∀ k : Fin 2, IsPreBrownianReal (B k) P := fun k ↦ by
    fin_cases k; exacts [hB₀, hB₁]
  have hm_glued : Measurable (fun (ω : Ω₀) (s : ℝ≥0) ↦ gluedWienerProcess s ω) := by
    refine measurable_pi_iff.mpr fun s ↦ ?_
    simp_rw [gluedWienerProcess_def]
    let τ : unitInterval := ⟨(s : ℝ) - (⌊(s : ℝ)⌋₊ : ℝ),
      ⟨sub_nonneg.mpr (Nat.floor_le s.coe_nonneg),
        sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one (s : ℝ)).le⟩⟩
    refine (Finset.measurable_sum _ fun k _ ↦ ?_).add ?_
    · exact ((ContinuousMap.measurable_eval 1).comp (measurable_pi_apply k)).sub
        ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply k))
    · exact ((ContinuousMap.measurable_eval τ).comp (measurable_pi_apply ⌊(s : ℝ)⌋₊)).sub
        ((ContinuousMap.measurable_eval (0 : unitInterval)).comp
          (measurable_pi_apply ⌊(s : ℝ)⌋₊))
  have hind : IndepFun (fun ω s ↦ B 0 s ω) (fun ω s ↦ B 1 s ω) P := by
    simpa [B] using indepFun_prod hm_glued hm_glued (μ := P₀) (ν := P₀)
  refine ⟨Ω, inferInstance, P, inferInstance, B, hB, hind, fun ht hG hσ ↦
    ⟨fun i ↦ integral_duhamelNoiseVec_eq_zero hB _ _ ht i,
      hasGaussianLaw_duhamelNoiseVec hB hind _ _ ht,
      fun i j ↦ covariance_duhamelNoiseVec hB hind ht hG hσ i j,
      variance_duhamelNoiseVec hB hind ht hG hσ⟩⟩

end StochasticLangevin

end Papers.arxiv_2602_02106
end
