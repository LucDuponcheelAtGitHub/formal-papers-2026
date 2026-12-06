/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Cattani, "A Delayed Generalized
   Lotka--Volterra Model for Threshold Instability and Structural Recognition",
   arXiv:2606.20685, https://arxiv.org/abs/2606.20685. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20685.FundamentalMatrix

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Laplace Transform, Resolvent Decay, and Contour-Shift Exponential Bound

Establishes the Laplace transform identity $\mathcal{L}[Y](s) = (s I - M(s))^{-1}$ for
$\mathrm{Re}(s) > \sigma_{\mathrm{pic}}$, uniform $O(1/(1 + \mathrm{Im}(s)^2))$ resolvent decay
on vertical strips free of characteristic roots, Fourier inversion, and Cauchy contour shifting to
deduce $\|Y(\tau)\| \le K e^{\gamma \tau}$ whenever $\Delta(\lambda) \ne 0$ on
$\{\mathrm{Re}(\lambda) \ge \gamma\}$.

## Main declarations

* `Papers.arxiv_2606_20685.laplaceEntry`,
  `Papers.arxiv_2606_20685.laplaceMat`,
  `Papers.arxiv_2606_20685.resolventMatrix`,
  `Papers.arxiv_2606_20685.laplaceMat_mul_eq_one`,
  `Papers.arxiv_2606_20685.laplaceMat_eq_inv`,
  `Papers.arxiv_2606_20685.exists_norm_fundamentalMatrix_le_exp_of_forall_charDet_ne_zero`.

## Source correspondence

* Supports Section 5 (`\label{thm:linearized-stability-principle}`, L1492–1521, and
  `\label{thm:small-delay-stability}`, L1531–1568) of
  `4_delayed.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20685

open Complex Filter MeasureTheory Metric Set Topology
open scoped FourierTransform Matrix RealInnerProductSpace

/-! ### 1. Laplace Transform of the Fundamental Matrix -/

section ResolventLaplace

/-- Entrywise Laplace transform
$L_{ij}(s) = \int_0^\infty e^{-s \tau} Y_{ij}(\tau)\,d\tau$ of the fundamental matrix. -/
noncomputable def laplaceEntry {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (s : ℂ) (i j : ι) : ℂ :=
  ∫ τ in Ioi (0 : ℝ), Complex.exp (-s * (τ : ℂ)) * (fundamentalMatrix A δ xStar τ i j : ℂ)

/-- Definitional unfolding of `laplaceEntry`. -/
theorem laplaceEntry_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (s : ℂ) (i j : ι) :
    laplaceEntry A δ xStar s i j =
      ∫ τ in Ioi (0 : ℝ), Complex.exp (-s * (τ : ℂ)) * (fundamentalMatrix A δ xStar τ i j : ℂ) := by
  rfl

/-- Matrix-valued Laplace transform $L(s) = \int_0^\infty e^{-s \tau} Y(\tau)\,d\tau$. -/
noncomputable def laplaceMat {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (s : ℂ) : Matrix ι ι ℂ :=
  Matrix.of (laplaceEntry A δ xStar s)

/-- Entrywise evaluation of `laplaceMat`. -/
theorem laplaceMat_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (s : ℂ) (i j : ι) :
    laplaceMat A δ xStar s i j = laplaceEntry A δ xStar s i j := by rfl

/-- Characteristic resolvent matrix $(s I - M(s))^{-1}$ over $\mathbb{C}$. -/
noncomputable def resolventMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (s : ℂ) : Matrix ι ι ℂ :=
  (s • (1 : Matrix ι ι ℂ) - charMatrix A δ xStar s)⁻¹

/-- Definitional unfolding of `resolventMatrix`. -/
theorem resolventMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (s : ℂ) :
    resolventMatrix A δ xStar s = (s • (1 : Matrix ι ι ℂ) - charMatrix A δ xStar s)⁻¹ := by rfl

private noncomputable def entryCLM {ι : Type*} [Fintype ι] (i j : ι) : (ι → ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M : ι → ι → ℝ ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M : ι → ι → ℝ ↦ by
      rw [one_mul]
      exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)

private lemma entryCLM_apply {ι : Type*} [Fintype ι] (i j : ι) (M : ι → ι → ℝ) :
    entryCLM i j M = M i j := rfl

private lemma norm_exp_neg_mul_real (s : ℂ) (t : ℝ) :
    ‖Complex.exp (-s * (t : ℂ))‖ = Real.exp (-s.re * t) := by
  rw [Complex.norm_exp]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]

private lemma integrableOn_exp_neg_mul_fundamentalMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {s : ℂ}
    (hs : picardRate A xStar < s.re) (i j : ι) :
    IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-s * (τ : ℂ)) * (fundamentalMatrix A δ xStar τ i j : ℂ))
      (Ioi (0 : ℝ)) volume := by
  let a : ℝ := picardRate A xStar - s.re
  have ha : a < 0 := sub_neg.mpr hs
  have hdom : IntegrableOn (fun τ : ℝ ↦ (2 : ℝ) * Real.exp (a * τ)) (Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul 2
  have hmY : Measurable fun τ : ℝ ↦ (fundamentalMatrix A δ xStar τ i j : ℂ) := by
    have hc : Continuous (fun M : ι → ι → ℝ ↦ (M i j : ℂ)) := by fun_prop
    exact hc.measurable.comp (measurable_fundamentalMatrix A hδ xStar)
  have hm : AEStronglyMeasurable (fun τ : ℝ ↦
      Complex.exp (-s * (τ : ℂ)) * (fundamentalMatrix A δ xStar τ i j : ℂ))
      (volume.restrict (Ioi 0)) :=
    ((Continuous.measurable (by fun_prop)).mul hmY).aestronglyMeasurable
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have hY : |fundamentalMatrix A δ xStar τ i j| ≤ 2 * Real.exp (picardRate A xStar * τ) :=
    ((norm_le_pi_norm (fundamentalMatrix A δ xStar τ i) j).trans
      (norm_le_pi_norm (fundamentalMatrix A δ xStar τ) i)).trans
      (norm_fundamentalMatrix_le A hδ xStar hτ.le)
  calc ‖Complex.exp (-s * (τ : ℂ)) * (fundamentalMatrix A δ xStar τ i j : ℂ)‖
      = Real.exp (-s.re * τ) * |fundamentalMatrix A δ xStar τ i j| := by
        rw [norm_mul, norm_exp_neg_mul_real, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ Real.exp (-s.re * τ) * (2 * Real.exp (picardRate A xStar * τ)) :=
        mul_le_mul_of_nonneg_left hY (Real.exp_pos _).le
    _ = 2 * Real.exp (a * τ) := by
        rw [show a * τ = -s.re * τ + picardRate A xStar * τ by dsimp [a]; ring, Real.exp_add]
        ring

private lemma intervalIntegrable_exp_neg_mul_fundamentalMatrix_of_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    (xStar : ι → ℝ) (s : ℂ) {a b : ℝ} (hab : a ≤ b) (k j : ι) :
    IntervalIntegrable (fun τ : ℝ ↦
      Complex.exp (-s * (τ : ℂ)) * (fundamentalMatrix A δ xStar τ k j : ℂ)) volume a b := by
  let R : ℝ := max (|a|) (|b|)
  let M : ℝ := Real.exp (|s.re| * R) * (2 * Real.exp (picardRate A xStar * R))
  have hc_entry : Continuous fun N : ι → ι → ℝ ↦ (N k j : ℂ) := by fun_prop
  have hmY : Measurable fun τ : ℝ ↦ (fundamentalMatrix A δ xStar τ k j : ℂ) :=
    hc_entry.measurable.comp (measurable_fundamentalMatrix A hδ xStar)
  have hm : Measurable fun τ : ℝ ↦
      Complex.exp (-s * (τ : ℂ)) * (fundamentalMatrix A δ xStar τ k j : ℂ) :=
    (Continuous.measurable (by fun_prop)).mul hmY
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hτ_le : |τ| ≤ R := abs_le.mpr
    ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hτ.1.le),
      hτ.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  have hexp : Real.exp (-s.re * τ) ≤ Real.exp (|s.re| * R) := by
    refine Real.exp_le_exp.mpr ?_
    calc -s.re * τ ≤ |-s.re * τ| := le_abs_self _
      _ = |s.re| * |τ| := by rw [abs_mul, abs_neg]
      _ ≤ |s.re| * R := mul_le_mul_of_nonneg_left hτ_le (abs_nonneg _)
  have hY : |fundamentalMatrix A δ xStar τ k j| ≤ 2 * Real.exp (picardRate A xStar * R) :=
    ((norm_le_pi_norm (fundamentalMatrix A δ xStar τ k) j).trans
      (norm_le_pi_norm (fundamentalMatrix A δ xStar τ) k)).trans
      (norm_fundamentalMatrix_le_of_le A hδ xStar ((le_abs_self τ).trans hτ_le))
  rw [norm_mul, norm_exp_neg_mul_real, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul hexp hY (abs_nonneg _) (Real.exp_pos _).le

private lemma intervalIntegrable_exp_neg_mul_fundamentalMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    (xStar : ι → ℝ) (s : ℂ) (a b : ℝ) (k j : ι) :
    IntervalIntegrable (fun τ : ℝ ↦
      Complex.exp (-s * (τ : ℂ)) * (fundamentalMatrix A δ xStar τ k j : ℂ)) volume a b := by
  rcases le_total a b with hab | hba
  · exact intervalIntegrable_exp_neg_mul_fundamentalMatrix_of_le A hδ xStar s hab k j
  · exact (intervalIntegrable_exp_neg_mul_fundamentalMatrix_of_le A hδ xStar s hba k j).symm

private lemma fundamentalMatrix_entry_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (i j : ι) :
    (fundamentalMatrix A δ xStar τ i j : ℂ) = (idKernel i j : ℂ) +
      ∫ u in (0 : ℝ)..τ,
        (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ) := by
  have hint := intervalIntegrable_delayedLVMatrixOp_fundamentalMatrix A hδ xStar 0 τ
  have hreal : fundamentalMatrix A δ xStar τ i j = idKernel i j +
      ∫ u in (0 : ℝ)..τ, delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j := by
    have hmat := congrFun (congrFun (fundamentalMatrix_eq_integral A hδ xStar hτ) i) j
    have heval := ((entryCLM i j).intervalIntegral_comp_comm hint).symm
    simp only [entryCLM_apply] at heval
    simpa [Pi.add_apply, heval] using hmat
  have hint_ij : IntervalIntegrable
      (fun u ↦ delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j) volume 0 τ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ] at hint ⊢
    dsimp only [IntegrableOn]
    simpa only [entryCLM_apply] using (entryCLM i j).integrable_comp hint
  have hcast : ((∫ u in (0 : ℝ)..τ,
      delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℝ) : ℂ) =
      ∫ u in (0 : ℝ)..τ,
        (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ) :=
    (Complex.ofRealCLM.intervalIntegral_comp_comm hint_ij).symm
  rw [hreal, Complex.ofReal_add, hcast]

private lemma norm_delayedLVMatrixOp_fundamentalMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {u T : ℝ} (huT : u ≤ T) (i j : ι) :
    ‖(delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)‖ ≤
      linearOpCoeffBound A xStar * (2 * Real.exp (picardRate A xStar * T)) := by
  rw [Complex.norm_real, Real.norm_eq_abs, delayedLVMatrixOp_apply]
  have hM : 0 ≤ 2 * Real.exp (picardRate A xStar * T) := by positivity
  have hrow : |xStar i * ∑ k : ι, A i k * fundamentalMatrix A δ xStar (u - δ i k) k j| ≤
      (∑ k : ι, |xStar i| * |A i k|) * (2 * Real.exp (picardRate A xStar * T)) := by
    rw [abs_mul, Finset.sum_mul]
    calc |xStar i| * |∑ k : ι, A i k * fundamentalMatrix A δ xStar (u - δ i k) k j|
        ≤ |xStar i| * ∑ k : ι, |A i k * fundamentalMatrix A δ xStar (u - δ i k) k j| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ k : ι, |xStar i| * |A i k| * |fundamentalMatrix A δ xStar (u - δ i k) k j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, mul_assoc]
      _ ≤ ∑ k : ι, |xStar i| * |A i k| * (2 * Real.exp (picardRate A xStar * T)) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hle : u - δ i k ≤ T := by linarith [hδ i k]
          exact ((norm_le_pi_norm (fundamentalMatrix A δ xStar (u - δ i k) k) j).trans
            (norm_le_pi_norm (fundamentalMatrix A δ xStar (u - δ i k)) k)).trans
            (norm_fundamentalMatrix_le_of_le A hδ xStar hle)
  have hsum : ∑ k : ι, |xStar i| * |A i k| ≤ linearOpCoeffBound A xStar :=
    Finset.single_le_sum (f := fun i' ↦ ∑ k : ι, |xStar i'| * |A i' k|)
      (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
  exact hrow.trans (mul_le_mul_of_nonneg_right hsum hM)

private lemma intervalIntegrable_delayedLVMatrixOp_entry_ℂ_of_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    (xStar : ι → ℝ) {a b : ℝ} (hab : a ≤ b) (i j : ι) :
    IntervalIntegrable (fun u ↦
      (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)) volume a b := by
  have hint := intervalIntegrable_delayedLVMatrixOp_fundamentalMatrix A hδ xStar a b
  have hreal : IntervalIntegrable
      (fun u ↦ delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint ⊢
    dsimp only [IntegrableOn]
    simpa only [entryCLM_apply] using (entryCLM i j).integrable_comp hint
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hreal ⊢
  exact Complex.ofRealCLM.integrable_comp hreal

private lemma intervalIntegrable_delayedLVMatrixOp_entry_ℂ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    (a b : ℝ) (i j : ι) :
    IntervalIntegrable (fun u ↦
      (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)) volume a b := by
  rcases le_total a b with hab | hba
  · exact intervalIntegrable_delayedLVMatrixOp_entry_ℂ_of_le A hδ xStar hab i j
  · exact (intervalIntegrable_delayedLVMatrixOp_entry_ℂ_of_le A hδ xStar hba i j).symm

private lemma intervalIntegral_exp_neg_mul_fundamentalMatrix_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    (xStar : ι → ℝ) {s : ℂ} (hs : s ≠ 0) {T : ℝ} (hT : 0 ≤ T) (i j : ι) :
    s * (∫ τ in (0 : ℝ)..T,
        Complex.exp (-s * (τ : ℂ)) * (fundamentalMatrix A δ xStar τ i j : ℂ)) =
      (idKernel i j : ℂ) * (1 - Complex.exp (-s * (T : ℂ))) +
        (∫ u in (0 : ℝ)..T, Complex.exp (-s * (u : ℂ)) *
          (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)) -
        Complex.exp (-s * (T : ℂ)) * (∫ u in (0 : ℝ)..T,
          (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)) := by
  let g : ℝ → ℂ := fun u ↦ (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)
  let K : ℝ → ℝ → ℂ := fun τ u ↦ if u ≤ τ then Complex.exp (-s * (τ : ℂ)) * g u else 0
  have hg_int : IntervalIntegrable g volume 0 T :=
    intervalIntegrable_delayedLVMatrixOp_entry_ℂ A hδ xStar 0 T i j
  have hmY := measurable_fundamentalMatrix A hδ xStar
  have hmg : Measurable g := by
    have hmL : Measurable fun u : ℝ ↦
        delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j := by
      change Measurable fun u : ℝ ↦
        xStar i * ∑ k : ι, A i k * fundamentalMatrix A δ xStar (u - δ i k) k j
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
      refine measurable_const.mul ?_
      exact (Continuous.measurable (by fun_prop) : Measurable fun M : ι → ι → ℝ ↦ M k j).comp
        (hmY.comp (measurable_id.sub measurable_const))
    exact Complex.continuous_ofReal.measurable.comp hmL
  have hmK : Measurable (Function.uncurry K) := by
    refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
    have hm_exp : Measurable fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) :=
      Continuous.measurable (by fun_prop)
    exact (hm_exp.comp measurable_fst).mul (hmg.comp measurable_snd)
  let C : ℝ := Real.exp (|s.re| * T) *
    (linearOpCoeffBound A xStar * (2 * Real.exp (picardRate A xStar * T)))
  have hK_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, ‖K τ u‖ ≤ C := by
    intro τ hτ u hu
    dsimp [K]
    split_ifs
    · have hexp : Real.exp (-s.re * τ) ≤ Real.exp (|s.re| * T) := by
        refine Real.exp_le_exp.mpr ?_
        calc -s.re * τ ≤ |-s.re * τ| := le_abs_self _
          _ = |s.re| * τ := by rw [abs_mul, abs_neg, abs_of_nonneg hτ.1]
          _ ≤ |s.re| * T := mul_le_mul_of_nonneg_left hτ.2 (abs_nonneg _)
      rw [norm_mul, norm_exp_neg_mul_real]
      exact mul_le_mul hexp (norm_delayedLVMatrixOp_fundamentalMatrix_le A hδ xStar hu.2 i j)
        (norm_nonneg _) (Real.exp_pos _).le
    · rw [norm_zero]
      have := linearOpCoeffBound_nonneg A xStar
      positivity
  have hK_intOn : IntegrableOn (Function.uncurry K) (uIoc 0 T ×ˢ uIoc 0 T) volume := by
    have hfin : volume (uIoc (0 : ℝ) T ×ˢ uIoc (0 : ℝ) T) ≠ ⊤ := by
      rw [uIoc_of_le hT, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
    refine Measure.integrableOn_of_bounded (M := C) hfin hmK.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)] with p hp
    rw [uIoc_of_le hT] at hp
    exact hK_bound p.1 ⟨hp.1.1.le, hp.1.2⟩ p.2 ⟨hp.2.1.le, hp.2.2⟩
  have hK_fst : ∀ τ ∈ Icc (0 : ℝ) T, IntervalIntegrable (K τ) volume 0 T := fun τ hτ ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
      hmK.of_uncurry_left.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hK_bound τ hτ u ⟨hu.1.le, hu.2⟩
  have hK_snd : ∀ u ∈ Icc (0 : ℝ) T, IntervalIntegrable (fun τ ↦ K τ u) volume 0 T := fun u hu ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
      hmK.of_uncurry_right.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hK_bound τ ⟨hτ.1.le, hτ.2⟩ u hu
  have hsplit_tau : ∫ τ in (0 : ℝ)..T,
        Complex.exp (-s * (τ : ℂ)) * (fundamentalMatrix A δ xStar τ i j : ℂ) =
      (idKernel i j : ℂ) * ((1 - Complex.exp (-s * (T : ℂ))) / s) +
        ∫ τ in (0 : ℝ)..T, ∫ u in (0 : ℝ)..T, K τ u := by
    have hLHS_congr : ∫ τ in (0 : ℝ)..T,
          Complex.exp (-s * (τ : ℂ)) * (fundamentalMatrix A δ xStar τ i j : ℂ) =
        ∫ τ in (0 : ℝ)..T, (Complex.exp (-s * (τ : ℂ)) * (idKernel i j : ℂ) +
          ∫ u in (0 : ℝ)..T, K τ u) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hT] at hτ
      rw [fundamentalMatrix_entry_eq_integral A hδ xStar hτ.1 i j, mul_add]
      congr 1
      have h1 : IntervalIntegrable (K τ) volume 0 τ :=
        (hK_fst τ hτ).mono_set
          (by rw [uIcc_of_le hτ.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hτ.2)
      have h2 : IntervalIntegrable (K τ) volume τ T :=
        (hK_fst τ hτ).mono_set
          (by rw [uIcc_of_le hτ.2, uIcc_of_le hT]; exact Icc_subset_Icc_left hτ.1)
      have hzero : ∫ u in τ..T, K τ u = 0 := by
        rw [intervalIntegral.integral_of_le hτ.2]
        refine setIntegral_eq_zero_of_forall_eq_zero fun u hu_mem ↦ ?_
        simp [K, not_le.mpr hu_mem.1]
      have hpos : ∫ u in (0 : ℝ)..τ, K τ u =
          Complex.exp (-s * (τ : ℂ)) * ∫ u in (0 : ℝ)..τ, g u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hτ.1] at hu
        simp [K, hu.2]
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hzero, add_zero, hpos]
    have hK_left_int : IntervalIntegrable (fun τ ↦ ∫ u in (0 : ℝ)..T, K τ u) volume 0 T := by
      have hintOn : IntegrableOn (Function.uncurry K) (Ioc 0 T ×ˢ Ioc 0 T) volume := by
        simpa only [uIoc_of_le hT] using hK_intOn
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hintOn
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      refine hintOn.integral_prod_left.congr (ae_of_all _ fun τ ↦ ?_)
      dsimp [Function.uncurry]
      rw [intervalIntegral.integral_of_le hT]
    have hexp_int : IntervalIntegrable (fun τ ↦ Complex.exp (-s * (τ : ℂ)) * (idKernel i j : ℂ))
        volume 0 T :=
      Continuous.intervalIntegrable (by fun_prop) 0 T
    have hexp_val : ∫ τ in (0 : ℝ)..T, Complex.exp (-s * (τ : ℂ)) * (idKernel i j : ℂ) =
        (idKernel i j : ℂ) * ((1 - Complex.exp (-s * (T : ℂ))) / s) := by
      rw [intervalIntegral.integral_mul_const,
        integral_exp_mul_complex (a := (0 : ℝ)) (b := T) (c := -s) (neg_ne_zero.mpr hs)]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring
    rw [hLHS_congr, intervalIntegral.integral_add hexp_int hK_left_int, hexp_val]
  have hfubini : ∫ τ in (0 : ℝ)..T, ∫ u in (0 : ℝ)..T, K τ u =
      (∫ u in (0 : ℝ)..T, Complex.exp (-s * (u : ℂ)) * g u) / s -
        (Complex.exp (-s * (T : ℂ)) * ∫ u in (0 : ℝ)..T, g u) / s := by
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hK_intOn]
    have hinner : ∫ u in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..T, K τ u =
        ∫ u in (0 : ℝ)..T,
          (Complex.exp (-s * (u : ℂ)) * g u - Complex.exp (-s * (T : ℂ)) * g u) / s := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hT] at hu
      have h1 : IntervalIntegrable (fun τ ↦ K τ u) volume 0 u :=
        (hK_snd u hu).mono_set
          (by rw [uIcc_of_le hu.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hu.2)
      have h2 : IntervalIntegrable (fun τ ↦ K τ u) volume u T :=
        (hK_snd u hu).mono_set
          (by rw [uIcc_of_le hu.2, uIcc_of_le hT]; exact Icc_subset_Icc_left hu.1)
      have hzero : ∫ τ in (0 : ℝ)..u, K τ u = 0 := by
        rw [intervalIntegral.integral_of_le hu.1]
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        have hne : ∀ᵐ τ : ℝ ∂volume, τ ≠ u := ae_iff.mpr (by simp)
        filter_upwards [hne] with τ hτ_ne hτ_mem
        have hlt : τ < u := lt_of_le_of_ne hτ_mem.2 hτ_ne
        simp [K, not_le.mpr hlt]
      have hpos : ∫ τ in u..T, K τ u =
          (Complex.exp (-s * (u : ℂ)) * g u - Complex.exp (-s * (T : ℂ)) * g u) / s := by
        have hcongr : ∫ τ in u..T, K τ u = ∫ τ in u..T, Complex.exp (-s * (τ : ℂ)) * g u := by
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [uIcc_of_le hu.2] at hτ
          simp [K, hτ.1]
        rw [hcongr, intervalIntegral.integral_mul_const,
          integral_exp_mul_complex (a := u) (b := T) (c := -s) (neg_ne_zero.mpr hs)]
        ring
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hzero, zero_add, hpos]
    have h_es_g : IntervalIntegrable (fun u ↦ Complex.exp (-s * (u : ℂ)) * g u) volume 0 T :=
      hg_int.continuousOn_mul (by fun_prop)
    have h_eT_g : IntervalIntegrable (fun u ↦ Complex.exp (-s * (T : ℂ)) * g u) volume 0 T :=
      hg_int.const_mul _
    rw [hinner]
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_sub h_es_g h_eT_g, intervalIntegral.integral_const_mul]
    ring
  rw [hsplit_tau, hfubini]
  field_simp [hs]
  ring

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a : ι → ℂ}
    (hf : ∀ k ∈ s, Tendsto (f k) atTop (𝓝 (a k))) :
    Tendsto (fun T : ℝ ↦ ∑ k ∈ s, f k T) atTop (𝓝 (∑ k ∈ s, a k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (hf k (Finset.mem_insert_self k s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_exp_neg_mul_integral_delayedLVMatrixOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {s : ℂ}
    (hs : picardRate A xStar < s.re) (i j : ι) :
    Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..T, Complex.exp (-s * (u : ℂ)) *
        (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ))
      atTop (𝓝 (∑ k : ι, charMatrix A δ xStar s i k * laplaceEntry A δ xStar s k j)) := by
  have hT_eq : ∀ᶠ T : ℝ in atTop,
      (∫ u in (0 : ℝ)..T, Complex.exp (-s * (u : ℂ)) *
        (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)) =
      ∑ k : ι, charMatrix A δ xStar s i k * ∫ v in (0 : ℝ)..(T - δ i k),
        Complex.exp (-s * (v : ℂ)) * (fundamentalMatrix A δ xStar v k j : ℂ) := by
    filter_upwards [eventually_ge_atTop (maxDelay δ)] with T hT
    let f : ι → ℝ → ℂ := fun k u ↦ (xStar i : ℂ) * (A i k : ℂ) *
      (Complex.exp (-s * (u : ℂ)) * (fundamentalMatrix A δ xStar (u - δ i k) k j : ℂ))
    have hsum_fn : (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) *
        (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)) =
        fun u ↦ ∑ k : ι, f k u := by
      ext u
      simp only [f, delayedLVMatrixOp_apply, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hexp_split : ∀ (k : ι) (u : ℝ), Complex.exp (-s * (u : ℂ)) =
        Complex.exp (-s * (δ i k : ℂ)) * Complex.exp (-s * ((u - δ i k : ℝ) : ℂ)) :=
      fun k u ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hconst : ∀ k : ι, f k = fun u : ℝ ↦
        charMatrix A δ xStar s i k *
          (Complex.exp (-s * ((u - δ i k : ℝ) : ℂ)) *
            (fundamentalMatrix A δ xStar (u - δ i k) k j : ℂ)) := fun k ↦ by
      ext u
      change (xStar i : ℂ) * (A i k : ℂ) *
          (Complex.exp (-s * (u : ℂ)) * (fundamentalMatrix A δ xStar (u - δ i k) k j : ℂ)) =
        ((xStar i : ℂ) * (A i k : ℂ) * Complex.exp (-s * (δ i k : ℂ))) *
          (Complex.exp (-s * ((u - δ i k : ℝ) : ℂ)) *
            (fundamentalMatrix A δ xStar (u - δ i k) k j : ℂ))
      rw [hexp_split k u]
      ring
    have hf_int : ∀ k : ι, IntervalIntegrable (f k) volume 0 T := fun k ↦ by
      have hg : IntervalIntegrable (fun v : ℝ ↦
          Complex.exp (-s * (v : ℂ)) * (fundamentalMatrix A δ xStar v k j : ℂ))
          volume (0 - δ i k) (T - δ i k) :=
        intervalIntegrable_exp_neg_mul_fundamentalMatrix A hδ xStar s _ _ k j
      have hsub := hg.comp_sub_right (δ i k)
      simp only [sub_add_cancel] at hsub
      rw [hconst k]
      exact hsub.const_mul _
    rw [hsum_fn, intervalIntegral.integral_finsetSum fun k _ ↦ hf_int k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hconst k, intervalIntegral.integral_const_mul]
    congr 1
    let g_k : ℝ → ℂ := fun v ↦ Complex.exp (-s * (v : ℂ)) * (fundamentalMatrix A δ xStar v k j : ℂ)
    change ∫ u in (0 : ℝ)..T, g_k (u - δ i k) = ∫ v in (0 : ℝ)..(T - δ i k), g_k v
    rw [intervalIntegral.integral_comp_sub_right g_k (δ i k)]
    have h1 := intervalIntegrable_exp_neg_mul_fundamentalMatrix A hδ xStar s (0 - δ i k) 0 k j
    have h2 := intervalIntegrable_exp_neg_mul_fundamentalMatrix A hδ xStar s 0 (T - δ i k) k j
    have hzero : ∫ v in (0 - δ i k)..(0 : ℝ), g_k v = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith [hδ i k])]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      have hne : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hne] with v hv_ne hv_mem
      have hlt : v < 0 := lt_of_le_of_ne hv_mem.2 hv_ne
      simp [g_k, fundamentalMatrix_of_neg A δ xStar hlt]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hzero, zero_add]
  refine Tendsto.congr' (EventuallyEq.symm hT_eq) ?_
  refine tendsto_finset_sum_nhds Finset.univ fun k _ ↦ ?_
  refine tendsto_const_nhds.mul ?_
  exact intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_exp_neg_mul_fundamentalMatrix A hδ xStar hs k j)
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + δ i k, fun x hx ↦ by linarith⟩)

/-- Right-inverse identity $(s I - M(s)) L(s) = I$ for $\mathrm{Re}(s) > \sigma_{\mathrm{pic}}$. -/
theorem laplaceMat_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {s : ℂ}
    (hs : picardRate A xStar < s.re) :
    (s • (1 : Matrix ι ι ℂ) - charMatrix A δ xStar s) * laplaceMat A δ xStar s = 1 := by
  have hs0 : s ≠ 0 := by
    intro h0
    have hpos : 0 < s.re := (picardRate_pos A xStar).trans hs
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  ext i j
  have hL_tend : Tendsto (fun T : ℝ ↦ s * ∫ τ in (0 : ℝ)..T,
      Complex.exp (-s * (τ : ℂ)) * (fundamentalMatrix A δ xStar τ i j : ℂ))
      atTop (𝓝 (s * laplaceEntry A δ xStar s i j)) :=
    tendsto_const_nhds.mul (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_exp_neg_mul_fundamentalMatrix A hδ xStar hs i j) tendsto_id)
  have hexp_zero : Tendsto (fun T : ℝ ↦ Complex.exp (-s * (T : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : Tendsto (fun T : ℝ ↦ Real.exp (-s.re * T)) atTop (𝓝 0) := by
      have hspos : -s.re < 0 := neg_neg_of_pos ((picardRate_pos A xStar).trans hs)
      exact Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by linarith) tendsto_id)
    simpa only [norm_exp_neg_mul_real] using hre
  have h1_tend : Tendsto (fun T : ℝ ↦ (idKernel i j : ℂ) * (1 - Complex.exp (-s * (T : ℂ))))
      atTop (𝓝 (idKernel i j : ℂ)) := by
    simpa only [sub_zero, mul_one] using
      (tendsto_const_nhds (x := (idKernel i j : ℂ))).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).sub hexp_zero)
  have h2_tend := tendsto_exp_neg_mul_integral_delayedLVMatrixOp A hδ xStar hs i j
  have h3_tend : Tendsto (fun T : ℝ ↦ Complex.exp (-s * (T : ℂ)) * ∫ u in (0 : ℝ)..T,
      (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let σ := picardRate A xStar
    let C := 2 * linearOpCoeffBound A xStar
    have hσ : 0 < σ := picardRate_pos A xStar
    have hC : 0 ≤ C := by dsimp [C]; positivity [linearOpCoeffBound_nonneg A xStar]
    have hbound : ∀ T : ℝ, 0 ≤ T →
        ‖Complex.exp (-s * (T : ℂ)) * ∫ u in (0 : ℝ)..T,
          (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)‖ ≤
          (C / σ) * Real.exp ((σ - s.re) * T) := fun T hT ↦ by
      have hint := intervalIntegrable_delayedLVMatrixOp_entry_ℂ A hδ xStar 0 T i j
      have hnorm : ‖∫ u in (0 : ℝ)..T,
          (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)‖ ≤
          C * ((Real.exp (σ * T) - 1) / σ) := by
        calc ‖∫ u in (0 : ℝ)..T,
              (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)‖
            ≤ ∫ u in (0 : ℝ)..T,
              ‖(delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hT
          _ ≤ ∫ u in (0 : ℝ)..T, C * Real.exp (σ * u) := by
              refine intervalIntegral.integral_mono_on hT hint.norm
                (Continuous.intervalIntegrable (by fun_prop) 0 T) fun u hu ↦ ?_
              have hbound_u := norm_delayedLVMatrixOp_fundamentalMatrix_le A hδ xStar
                (le_refl u) i j
              exact hbound_u.trans_eq (by dsimp [C, σ]; ring)
          _ = C * ((Real.exp (σ * T) - 1) / σ) := by
              rw [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_comp_mul_left Real.exp hσ.ne', mul_zero, integral_exp,
                Real.exp_zero, smul_eq_mul, div_eq_inv_mul]
      have hquot : (Real.exp (σ * T) - 1) / σ ≤ Real.exp (σ * T) / σ :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (σ * T)]) hσ.le
      rw [norm_mul, norm_exp_neg_mul_real]
      calc Real.exp (-s.re * T) * ‖∫ u in (0 : ℝ)..T,
              (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)‖
          ≤ Real.exp (-s.re * T) * (C * (Real.exp (σ * T) / σ)) :=
            mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_left hquot hC))
              (Real.exp_pos _).le
        _ = (C / σ) * (Real.exp (-s.re * T) * Real.exp (σ * T)) := by ring
        _ = (C / σ) * Real.exp ((σ - s.re) * T) := by
            rw [← Real.exp_add, show -s.re * T + σ * T = (σ - s.re) * T by ring]
    have hlim_top : Tendsto (fun T : ℝ ↦ (C / σ) * Real.exp ((σ - s.re) * T)) atTop (𝓝 0) := by
      have ha : σ - s.re < 0 := sub_neg.mpr hs
      have he : Tendsto (fun T : ℝ ↦ Real.exp ((σ - s.re) * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by linarith) tendsto_id)
      simpa only [mul_zero] using tendsto_const_nhds.mul he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_top
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact hbound T hT
  have hR_tend := (h1_tend.add h2_tend).sub h3_tend
  have hL_eq : ∀ᶠ T : ℝ in atTop,
      s * (∫ τ in (0 : ℝ)..T,
        Complex.exp (-s * (τ : ℂ)) * (fundamentalMatrix A δ xStar τ i j : ℂ)) =
      (idKernel i j : ℂ) * (1 - Complex.exp (-s * (T : ℂ))) +
        (∫ u in (0 : ℝ)..T, Complex.exp (-s * (u : ℂ)) *
          (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)) -
        Complex.exp (-s * (T : ℂ)) * (∫ u in (0 : ℝ)..T,
          (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u i j : ℂ)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact intervalIntegral_exp_neg_mul_fundamentalMatrix_eq A hδ xStar hs0 hT i j
  have heq : s * laplaceEntry A δ xStar s i j =
      (idKernel i j : ℂ) + ∑ k : ι, charMatrix A δ xStar s i k * laplaceEntry A δ xStar s k j := by
    have hL' := hL_tend.congr' hL_eq
    simpa only [sub_zero] using tendsto_nhds_unique hL' hR_tend
  rw [Matrix.mul_apply]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    laplaceMat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  have hsum1 : (∑ x : ι, (s * if i = x then (1 : ℂ) else 0) * laplaceEntry A δ xStar s x j) =
      s * laplaceEntry A δ xStar s i j := by
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [hsum1, heq, idKernel_apply]
  split_ifs <;> push_cast <;> ring

/-- Laplace transform of the fundamental matrix equals the resolvent
$(s I - M(s))^{-1}$ for $\mathrm{Re}(s) > \sigma_{\mathrm{pic}}$. -/
theorem laplaceMat_eq_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {s : ℂ}
    (hs : picardRate A xStar < s.re) :
    laplaceMat A δ xStar s = resolventMatrix A δ xStar s :=
  (Matrix.inv_eq_right_inv (laplaceMat_mul_eq_one A hδ xStar hs)).symm

end ResolventLaplace

/-! ### 2. Resolvent Holomorphy and Strip $O(1/(1 + \mathrm{Im}(s)^2))$ Decay -/

section ResolventEstimates

private lemma differentiable_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z : ℂ ↦ ∏ i ∈ s, f i z) := by
  have hp : Differentiable ℂ (∏ i ∈ s, f i) :=
    Finset.prod_induction f (fun g : ℂ → ℂ ↦ Differentiable ℂ g)
      (fun _ _ ha hb ↦ ha.mul hb) (differentiable_const 1) hf
  simpa only [← Finset.prod_apply] using hp

private lemma differentiable_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℂ → Matrix ι ι ℂ) (hM : ∀ r c : ι, Differentiable ℂ (fun s ↦ M s r c)) :
    Differentiable ℂ (fun s ↦ (M s).det) := by
  simp_rw [Matrix.det_apply']
  refine Differentiable.fun_sum fun σ _ ↦ ?_
  refine (differentiable_const _).mul (differentiable_finset_prod Finset.univ fun i _ ↦ ?_)
  exact hM (σ i) i

private lemma differentiable_charMatrixOp {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (r c : ι) :
    Differentiable ℂ (fun s : ℂ ↦ (s • (1 : Matrix ι ι ℂ) - charMatrix A δ xStar s) r c) := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, charMatrix_apply]
  have h1 : Differentiable ℂ (fun s : ℂ ↦ s * (if r = c then (1 : ℂ) else 0)) :=
    differentiable_id.mul (differentiable_const _)
  have h2 : Differentiable ℂ (fun s : ℂ ↦
      (xStar r : ℂ) * (A r c : ℂ) * Complex.exp (-s * (δ r c : ℂ))) :=
    (differentiable_const _).mul ((differentiable_id.neg.mul (differentiable_const _)).cexp)
  exact h1.sub h2

private lemma differentiableAt_resolventMatrix_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ) (xStar : ι → ℝ) {s₀ : ℂ}
    (hdet : charDet A δ xStar s₀ ≠ 0) (i j : ι) :
    DifferentiableAt ℂ (fun s : ℂ ↦ resolventMatrix A δ xStar s i j) s₀ := by
  let M : ℂ → Matrix ι ι ℂ := fun s ↦ s • (1 : Matrix ι ι ℂ) - charMatrix A δ xStar s
  have hM : ∀ r c : ι, Differentiable ℂ (fun s ↦ M s r c) :=
    differentiable_charMatrixOp A δ xStar
  have hdet_diff : Differentiable ℂ (fun s ↦ (M s).det) := differentiable_matrix_det M hM
  have hadj_diff : Differentiable ℂ (fun s ↦ (M s).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    refine differentiable_matrix_det (fun s ↦ (M s).updateRow j (Pi.single i 1)) fun r c ↦ ?_
    by_cases hrj : r = j
    · subst hrj
      simp only [Matrix.updateRow_self]
      exact differentiable_const _
    · simp only [Matrix.updateRow_ne hrj]
      exact hM r c
  have hform : (fun s : ℂ ↦ resolventMatrix A δ xStar s i j) =
      fun s ↦ ((M s).det)⁻¹ * (M s).adjugate i j := by
    ext s
    change (M s)⁻¹ i j = _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hform]
  exact ((hdet_diff s₀).inv hdet).mul (hadj_diff s₀)

private lemma norm_charMatrix_row_sum_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {γ : ℝ} {s : ℂ}
    (hs : γ ≤ s.re) (i : ι) :
    ∑ k : ι, ‖charMatrix A δ xStar s i k‖ ≤
      linearOpCoeffBound A xStar * Real.exp (|γ| * maxDelay δ) := by
  have hrow : ∑ k : ι, ‖charMatrix A δ xStar s i k‖ ≤
      (∑ k : ι, |xStar i| * |A i k|) * Real.exp (|γ| * maxDelay δ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [charMatrix_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-s * (δ i k : ℂ)).re ≤ |γ| * maxDelay δ := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      calc -s.re * δ i k ≤ (-γ) * δ i k := mul_le_mul_of_nonneg_right (neg_le_neg hs) (hδ i k)
        _ ≤ |γ| * δ i k := mul_le_mul_of_nonneg_right (neg_le_abs γ) (hδ i k)
        _ ≤ |γ| * maxDelay δ := mul_le_mul_of_nonneg_left (le_maxDelay δ i k) (abs_nonneg γ)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)
  have hsum : ∑ k : ι, |xStar i| * |A i k| ≤ linearOpCoeffBound A xStar :=
    Finset.single_le_sum (f := fun i' ↦ ∑ k : ι, |xStar i'| * |A i' k|)
      (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
  exact hrow.trans (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le)

private lemma norm_resolventMatrix_entry_le_of_large {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {γ : ℝ}
    {s : ℂ} (hs : γ ≤ s.re) (hdet : charDet A δ xStar s ≠ 0)
    (hs_large : 2 * (linearOpCoeffBound A xStar * Real.exp (|γ| * maxDelay δ)) + 1 ≤ ‖s‖)
    (i j : ι) :
    ‖resolventMatrix A δ xStar s i j‖ ≤ 2 / ‖s‖ := by
  let B := linearOpCoeffBound A xStar * Real.exp (|γ| * maxDelay δ)
  have hB : 0 ≤ B := mul_nonneg (linearOpCoeffBound_nonneg A xStar) (Real.exp_pos _).le
  have hs_pos : 0 < ‖s‖ := by linarith
  let X := resolventMatrix A δ xStar s
  have hne : Nonempty ι := ⟨i⟩
  obtain ⟨i₀, _, himax⟩ := Finset.exists_max_image Finset.univ (fun r : ι ↦ ‖X r j‖)
    Finset.univ_nonempty
  have hmul : (s • (1 : Matrix ι ι ℂ) - charMatrix A δ xStar s) * X = 1 :=
    Matrix.mul_nonsing_inv _ (Ne.isUnit hdet)
  have hrow := congrFun (congrFun hmul i₀) j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib] at hrow
  have h1 : (∑ x : ι, (s * (1 : Matrix ι ι ℂ) i₀ x) * X x j) = s * X i₀ j := by
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [h1] at hrow
  have hsplit : s * X i₀ j =
      (1 : Matrix ι ι ℂ) i₀ j + ∑ k : ι, charMatrix A δ xStar s i₀ k * X k j := by
    rw [← hrow]
    ring
  have hnorm_row : ‖s‖ * ‖X i₀ j‖ ≤ 1 + B * ‖X i₀ j‖ := by
    rw [← norm_mul, hsplit]
    calc ‖(1 : Matrix ι ι ℂ) i₀ j + ∑ k : ι, charMatrix A δ xStar s i₀ k * X k j‖
        ≤ ‖(1 : Matrix ι ι ℂ) i₀ j‖ + ‖∑ k : ι, charMatrix A δ xStar s i₀ k * X k j‖ :=
          norm_add_le _ _
      _ ≤ 1 + ∑ k : ι, ‖charMatrix A δ xStar s i₀ k‖ * ‖X k j‖ := by
          refine add_le_add ?_ ?_
          · simp only [Matrix.one_apply]
            split_ifs <;> simp
          · calc ‖∑ k : ι, charMatrix A δ xStar s i₀ k * X k j‖
                ≤ ∑ k : ι, ‖charMatrix A δ xStar s i₀ k * X k j‖ := norm_sum_le _ _
              _ = ∑ k : ι, ‖charMatrix A δ xStar s i₀ k‖ * ‖X k j‖ := by
                  simp only [norm_mul]
      _ ≤ 1 + (∑ k : ι, ‖charMatrix A δ xStar s i₀ k‖) * ‖X i₀ j‖ := by
          refine add_le_add le_rfl ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (himax k (Finset.mem_univ k)) (norm_nonneg _)
      _ ≤ 1 + B * ‖X i₀ j‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (norm_charMatrix_row_sum_le A hδ xStar hs i₀) (norm_nonneg _))
  have hhalf : (‖s‖ / 2) * ‖X i₀ j‖ ≤ 1 := by
    have hB_le : B ≤ ‖s‖ / 2 := by linarith
    calc (‖s‖ / 2) * ‖X i₀ j‖ = ‖s‖ * ‖X i₀ j‖ - (‖s‖ / 2) * ‖X i₀ j‖ := by ring
      _ ≤ 1 + B * ‖X i₀ j‖ - (‖s‖ / 2) * ‖X i₀ j‖ := sub_le_sub_right hnorm_row _
      _ ≤ 1 + (‖s‖ / 2) * ‖X i₀ j‖ - (‖s‖ / 2) * ‖X i₀ j‖ := by
          have := mul_le_mul_of_nonneg_right hB_le (norm_nonneg (X i₀ j))
          linarith
      _ = 1 := by ring
  have hm_le : ‖X i₀ j‖ ≤ 2 / ‖s‖ := by
    rw [le_div_iff₀ hs_pos]
    linarith
  exact (himax i (Finset.mem_univ i)).trans hm_le

private lemma resolvent_sub_scalar_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (c₀ : ℝ) {s : ℂ} (hdet : charDet A δ xStar s ≠ 0)
    (hsc : s - (c₀ : ℂ) ≠ 0) (i j : ι) :
    resolventMatrix A δ xStar s i j - (idKernel i j : ℂ) / (s - (c₀ : ℂ)) =
      (s - (c₀ : ℂ))⁻¹ * ∑ k : ι, resolventMatrix A δ xStar s i k *
        (charMatrix A δ xStar s k j - (c₀ : ℂ) * (idKernel k j : ℂ)) := by
  let X := resolventMatrix A δ xStar s
  let M := charMatrix A δ xStar s
  have hX : X * (s • (1 : Matrix ι ι ℂ) - M) = 1 :=
    Matrix.nonsing_inv_mul _ (Ne.isUnit hdet)
  have hmat : X - (s - (c₀ : ℂ))⁻¹ • (1 : Matrix ι ι ℂ) =
      (s - (c₀ : ℂ))⁻¹ • (X * (M - (c₀ : ℂ) • (1 : Matrix ι ι ℂ))) := by
    have hid : (s • (1 : Matrix ι ι ℂ) - M) + (M - (c₀ : ℂ) • (1 : Matrix ι ι ℂ)) =
        (s - (c₀ : ℂ)) • (1 : Matrix ι ι ℂ) := by
      ext r c
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      split_ifs <;> ring
    have hmul : X * (M - (c₀ : ℂ) • (1 : Matrix ι ι ℂ)) =
        (s - (c₀ : ℂ)) • X - (1 : Matrix ι ι ℂ) := by
      calc X * (M - (c₀ : ℂ) • (1 : Matrix ι ι ℂ))
          = X * ((s - (c₀ : ℂ)) • (1 : Matrix ι ι ℂ) - (s • (1 : Matrix ι ι ℂ) - M)) := by
            congr 1
            rw [← hid]
            abel
        _ = X * ((s - (c₀ : ℂ)) • (1 : Matrix ι ι ℂ)) - X * (s • (1 : Matrix ι ι ℂ) - M) := by
            rw [Matrix.mul_sub]
        _ = (s - (c₀ : ℂ)) • X - 1 := by
            rw [Matrix.mul_smul, Matrix.mul_one, hX]
    rw [hmul, smul_sub, smul_smul, inv_mul_cancel₀ hsc, one_smul]
  have hij := congrFun (congrFun hmat i) j
  dsimp [M, X] at hij
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
    div_eq_mul_inv, idKernel_apply] at hij ⊢
  convert hij using 2
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    split_ifs <;> simp

private lemma exists_resolventDiff_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {γ σ₀ : ℝ} (_hγσ : γ ≤ σ₀) (hno_root : ∀ lam : ℂ, γ ≤ lam.re → charDet A δ xStar lam ≠ 0)
    (i j : ι) :
    ∃ C_R ≥ (0 : ℝ), ∀ s : ℂ, γ ≤ s.re → s.re ≤ σ₀ →
      ‖resolventMatrix A δ xStar s i j - (idKernel i j : ℂ) / (s - ((γ - 1 : ℝ) : ℂ))‖ ≤
        C_R / (1 + s.im ^ 2) := by
  let c₀ : ℝ := γ - 1
  let B : ℝ := linearOpCoeffBound A xStar * Real.exp (|γ| * maxDelay δ)
  have hB : 0 ≤ B := mul_nonneg (linearOpCoeffBound_nonneg A xStar) (Real.exp_pos _).le
  let R₀ : ℝ := max (2 * B + 1) (2 * |c₀| + 1)
  have hR₀_ge1 : 1 ≤ R₀ := le_trans (by linarith [abs_nonneg c₀]) (le_max_right _ _)
  let K_set : Set ℂ := {s : ℂ | γ ≤ s.re ∧ s.re ≤ σ₀ ∧ ‖s‖ ≤ R₀}
  have hK_compact : IsCompact K_set := by
    have hclosed : IsClosed K_set :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
          (isClosed_le continuous_norm continuous_const))
    exact (isCompact_closedBall (0 : ℂ) R₀).of_isClosed_subset hclosed fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hs.2.2
  let g_cont : ℂ → ℝ := fun s ↦
    ‖resolventMatrix A δ xStar s i j - (idKernel i j : ℂ) / (s - (c₀ : ℂ))‖ * (1 + s.im ^ 2)
  have hg_cont : ContinuousOn g_cont K_set := by
    intro s hs
    have hsc : s - (c₀ : ℂ) ≠ 0 := by
      intro h0
      have hre : (s - (c₀ : ℂ)).re = 0 := by rw [h0, Complex.zero_re]
      simp only [Complex.sub_re, Complex.ofReal_re, c₀] at hre
      linarith [hs.1]
    have hdiff_res : DifferentiableAt ℂ (fun z : ℂ ↦ resolventMatrix A δ xStar z i j) s :=
      differentiableAt_resolventMatrix_entry A δ xStar (hno_root s hs.1) i j
    have hdiff_pol : DifferentiableAt ℂ (fun z : ℂ ↦ (idKernel i j : ℂ) / (z - (c₀ : ℂ))) s :=
      (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) hsc
    have hc1 : ContinuousAt (fun z : ℂ ↦
        ‖resolventMatrix A δ xStar z i j - (idKernel i j : ℂ) / (z - (c₀ : ℂ))‖) s :=
      (hdiff_res.sub hdiff_pol).continuousAt.norm
    have hc2 : ContinuousAt (fun z : ℂ ↦ 1 + z.im ^ 2) s := by fun_prop
    exact (hc1.mul hc2).continuousWithinAt
  let C_far : ℝ := 8 * (B + |c₀|)
  have hC_far_nn : 0 ≤ C_far := by dsimp [C_far]; positivity
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ ≥ (0 : ℝ), ∀ s ∈ K_set, g_cont s ≤ K₀ := by
    rcases K_set.eq_empty_or_nonempty with hEmp | hNe
    · exact ⟨0, le_rfl, fun s hs ↦ by rw [hEmp] at hs; exact False.elim hs⟩
    · obtain ⟨s₀, _, hs₀⟩ := hK_compact.exists_isMaxOn hNe hg_cont
      refine ⟨max (g_cont s₀) 0, le_max_right _ _, fun s hs ↦ ?_⟩
      exact (hs₀ hs).trans (le_max_left _ _)
  refine ⟨max K₀ C_far, le_trans hC_far_nn (le_max_right _ _), fun s hs_ge hs_le ↦ ?_⟩
  have h1im : 0 < 1 + s.im ^ 2 := by positivity
  by_cases hs_norm : ‖s‖ ≤ R₀
  · have hmem : s ∈ K_set := ⟨hs_ge, hs_le, hs_norm⟩
    have hg_le : g_cont s ≤ max K₀ C_far := (hK₀.2 s hmem).trans (le_max_left _ _)
    rw [le_div_iff₀ h1im]
    exact hg_le
  · push Not at hs_norm
    have hs_ge_B : 2 * B + 1 ≤ ‖s‖ := (le_max_left _ _).trans hs_norm.le
    have hs_ge_c₀ : 2 * |c₀| + 1 ≤ ‖s‖ := (le_max_right _ _).trans hs_norm.le
    have hdet : charDet A δ xStar s ≠ 0 := hno_root s hs_ge
    have hsc : s - (c₀ : ℂ) ≠ 0 := by
      intro h0
      have hre : (s - (c₀ : ℂ)).re = 0 := by rw [h0, Complex.zero_re]
      simp only [Complex.sub_re, Complex.ofReal_re, c₀] at hre
      linarith
    have hdiff_eq := resolvent_sub_scalar_eq A δ xStar c₀ hdet hsc i j
    have hsc_norm : ‖s‖ / 2 ≤ ‖s - (c₀ : ℂ)‖ := by
      have htri : ‖s‖ - ‖(c₀ : ℂ)‖ ≤ ‖s - (c₀ : ℂ)‖ := norm_sub_norm_le s (c₀ : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      linarith
    have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le zero_lt_one (hR₀_ge1.trans hs_norm.le)
    have hinv_le : ‖(s - (c₀ : ℂ))⁻¹‖ ≤ 2 / ‖s‖ := by
      rw [norm_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div]
      exact hsc_norm
    have hM_sum : ∑ k : ι, ‖charMatrix A δ xStar s k j - (c₀ : ℂ) * (idKernel k j : ℂ)‖ ≤
        B + |c₀| := by
      calc ∑ k : ι, ‖charMatrix A δ xStar s k j - (c₀ : ℂ) * (idKernel k j : ℂ)‖
          ≤ ∑ k : ι, (‖charMatrix A δ xStar s k j‖ + |c₀| * (if k = j then (1 : ℝ) else 0)) := by
            refine Finset.sum_le_sum fun k _ ↦ (norm_sub_le _ _).trans ?_
            refine add_le_add le_rfl ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, idKernel_apply]
            split_ifs <;> simp
        _ = (∑ k : ι, ‖charMatrix A δ xStar s k j‖) + |c₀| := by
            rw [Finset.sum_add_distrib]
            congr 1
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ ≤ B + |c₀| := by
            refine add_le_add ?_ le_rfl
            calc ∑ k : ι, ‖charMatrix A δ xStar s k j‖
                ≤ ∑ k : ι, |xStar k| * |A k j| * Real.exp (|γ| * maxDelay δ) := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  rw [charMatrix_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_exp]
                  have hre : (-s * (δ k j : ℂ)).re ≤ |γ| * maxDelay δ := by
                    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
                      Complex.ofReal_im, mul_zero, sub_zero]
                    calc -s.re * δ k j ≤ (-γ) * δ k j :=
                          mul_le_mul_of_nonneg_right (neg_le_neg hs_ge) (hδ k j)
                      _ ≤ |γ| * δ k j := mul_le_mul_of_nonneg_right (neg_le_abs γ) (hδ k j)
                      _ ≤ |γ| * maxDelay δ :=
                          mul_le_mul_of_nonneg_left (le_maxDelay δ k j) (abs_nonneg γ)
                  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)
              _ = (∑ k : ι, |xStar k| * |A k j|) * Real.exp (|γ| * maxDelay δ) := by
                  rw [Finset.sum_mul]
              _ ≤ B := by
                  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                  change ∑ k : ι, |xStar k| * |A k j| ≤ ∑ i' : ι, ∑ j' : ι, |xStar i'| * |A i' j'|
                  exact Finset.sum_le_sum fun k _ ↦ Finset.single_le_sum
                    (f := fun j' ↦ |xStar k| * |A k j'|) (fun _ _ ↦ by positivity)
                    (Finset.mem_univ j)
    have hsum_bound : ‖∑ k : ι, resolventMatrix A δ xStar s i k *
        (charMatrix A δ xStar s k j - (c₀ : ℂ) * (idKernel k j : ℂ))‖ ≤
        (2 / ‖s‖) * (B + |c₀|) := by
      calc ‖∑ k : ι, resolventMatrix A δ xStar s i k *
              (charMatrix A δ xStar s k j - (c₀ : ℂ) * (idKernel k j : ℂ))‖
          ≤ ∑ k : ι, ‖resolventMatrix A δ xStar s i k‖ *
              ‖charMatrix A δ xStar s k j - (c₀ : ℂ) * (idKernel k j : ℂ)‖ := by
            calc _ ≤ ∑ k : ι, ‖resolventMatrix A δ xStar s i k *
                      (charMatrix A δ xStar s k j - (c₀ : ℂ) * (idKernel k j : ℂ))‖ :=
                    norm_sum_le _ _
              _ = _ := by simp only [norm_mul]
        _ ≤ ∑ k : ι, (2 / ‖s‖) *
              ‖charMatrix A δ xStar s k j - (c₀ : ℂ) * (idKernel k j : ℂ)‖ :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
              (norm_resolventMatrix_entry_le_of_large A hδ xStar hs_ge hdet hs_ge_B i k)
              (norm_nonneg _)
        _ = (2 / ‖s‖) * ∑ k : ι, ‖charMatrix A δ xStar s k j - (c₀ : ℂ) * (idKernel k j : ℂ)‖ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (2 / ‖s‖) * (B + |c₀|) := mul_le_mul_of_nonneg_left hM_sum (by positivity)
    have hnorm_sq : 1 + s.im ^ 2 ≤ 2 * ‖s‖ ^ 2 := by
      have h1 : (1 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith [hR₀_ge1.trans hs_norm.le]
      have h2 : s.im ^ 2 ≤ ‖s‖ ^ 2 := by
        have hns : s.re ^ 2 + s.im ^ 2 = ‖s‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          ring
        nlinarith [sq_nonneg s.re]
      linarith
    have hmain : ‖resolventMatrix A δ xStar s i j - (idKernel i j : ℂ) / (s - (c₀ : ℂ))‖ ≤
        C_far / (1 + s.im ^ 2) := by
      rw [hdiff_eq, norm_mul]
      calc ‖(s - (c₀ : ℂ))⁻¹‖ * ‖∑ k : ι, resolventMatrix A δ xStar s i k *
              (charMatrix A δ xStar s k j - (c₀ : ℂ) * (idKernel k j : ℂ))‖
          ≤ (2 / ‖s‖) * ((2 / ‖s‖) * (B + |c₀|)) :=
            mul_le_mul hinv_le hsum_bound (norm_nonneg _) (by positivity)
        _ = (4 * (B + |c₀|)) / ‖s‖ ^ 2 := by ring
        _ ≤ (4 * (B + |c₀|)) / ((1 + s.im ^ 2) / 2) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            linarith
        _ = C_far / (1 + s.im ^ 2) := by
            rw [show (1 + s.im ^ 2) / 2 = (1 + s.im ^ 2) * (1 / 2) by ring,
              div_mul_eq_div_div]
            dsimp [C_far]
            ring
    exact hmain.trans (div_le_div_of_nonneg_right (le_max_right _ _) h1im.le)

end ResolventEstimates

/-! ### 3. Fourier Inversion and Cauchy Contour Shift -/

section ContourShift

private lemma continuous_weightedSubCurve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    (σ₀ c₀ : ℝ) (i j : ι) :
    Continuous (fun τ : ℝ ↦ if τ < 0 then (0 : ℂ)
      else Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) *
        ((fundamentalMatrix A δ xStar τ i j : ℂ) -
          (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ)))) := by
  let f : ℝ → ℂ := fun τ ↦ if τ < 0 then (0 : ℂ)
    else Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) *
      ((fundamentalMatrix A δ xStar τ i j : ℂ) -
        (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ)))
  have hc_pos : ContinuousOn f (Ici 0) := by
    have hY_cont : ContinuousOn (fun τ : ℝ ↦ (fundamentalMatrix A δ xStar τ i j : ℂ)) (Ici 0) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((continuous_apply j).comp_continuousOn
          ((continuous_apply i).comp_continuousOn (continuousOn_fundamentalMatrix A hδ xStar)))
    have h_expr : ContinuousOn (fun τ : ℝ ↦ Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) *
        ((fundamentalMatrix A δ xStar τ i j : ℂ) -
          (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ)))) (Ici 0) :=
      (Continuous.continuousOn (by fun_prop)).mul
        (hY_cont.sub ((continuousOn_const).mul (Continuous.continuousOn (by fun_prop))))
    exact h_expr.congr fun τ hτ ↦ by simp [f, not_lt.mpr (mem_Ici.mp hτ)]
  have hc_neg : ContinuousOn f (Iic 0) := by
    refine continuousOn_const (c := (0 : ℂ)) |>.congr fun τ hτ ↦ ?_
    rcases (mem_Iic.mp hτ).lt_or_eq with hlt | rfl
    · simp [f, hlt]
    · simp [f, fundamentalMatrix_zero]
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  exact hc_neg.union_of_isClosed hc_pos isClosed_Iic isClosed_Ici

private lemma integrable_weightedSubCurve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {σ₀ c₀ : ℝ} (hσ₀_pic : picardRate A xStar < σ₀) (hσ₀_c₀ : c₀ < σ₀) (i j : ι) :
    Integrable (fun τ : ℝ ↦ if τ < 0 then (0 : ℂ)
      else Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) *
        ((fundamentalMatrix A δ xStar τ i j : ℂ) -
          (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ)))) := by
  let f : ℝ → ℂ := fun τ ↦ if τ < 0 then (0 : ℂ)
    else Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) *
      ((fundamentalMatrix A δ xStar τ i j : ℂ) -
        (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ)))
  have hsupp : Function.support f ⊆ Ioi (0 : ℝ) := by
    intro τ hτ
    by_contra hle
    rw [mem_Ioi, not_lt] at hle
    rcases hle.lt_or_eq with hlt | rfl
    · exact hτ (by simp [f, hlt])
    · exact hτ (by simp [f, fundamentalMatrix_zero])
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  have ha₁ : picardRate A xStar - σ₀ < 0 := sub_neg.mpr hσ₀_pic
  have ha₂ : c₀ - σ₀ < 0 := sub_neg.mpr hσ₀_c₀
  have hdom : IntegrableOn (fun τ : ℝ ↦
      2 * Real.exp ((picardRate A xStar - σ₀) * τ) + Real.exp ((c₀ - σ₀) * τ))
      (Ioi (0 : ℝ)) volume :=
    ((integrableOn_exp_mul_Ioi ha₁ 0).const_mul 2).add (integrableOn_exp_mul_Ioi ha₂ 0)
  have hc := continuous_weightedSubCurve A hδ xStar σ₀ c₀ i j
  refine hdom.mono' hc.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  dsimp [f]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ.le), norm_mul]
  have hexp_sig : ‖Complex.exp (-((σ₀ : ℂ) * (τ : ℂ)))‖ = Real.exp (-σ₀ * τ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_mul]
  have hY : ‖(fundamentalMatrix A δ xStar τ i j : ℂ)‖ ≤
      2 * Real.exp (picardRate A xStar * τ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact ((norm_le_pi_norm (fundamentalMatrix A δ xStar τ i) j).trans
      (norm_le_pi_norm (fundamentalMatrix A δ xStar τ) i)).trans
      (norm_fundamentalMatrix_le A hδ xStar hτ.le)
  have hI : ‖(idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ))‖ ≤ Real.exp (c₀ * τ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hI_le : |idKernel i j| ≤ 1 := by rw [idKernel_apply]; split_ifs <;> norm_num
    exact (mul_le_mul_of_nonneg_right hI_le (Real.exp_pos _).le).trans_eq (one_mul _)
  rw [hexp_sig]
  calc Real.exp (-σ₀ * τ) *
        ‖(fundamentalMatrix A δ xStar τ i j : ℂ) -
          (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ))‖
      ≤ Real.exp (-σ₀ * τ) * (2 * Real.exp (picardRate A xStar * τ) + Real.exp (c₀ * τ)) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hY hI))
          (Real.exp_pos _).le
    _ = 2 * Real.exp ((picardRate A xStar - σ₀) * τ) + Real.exp ((c₀ - σ₀) * τ) := by
        rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-σ₀ * τ)) 2, mul_assoc, ← Real.exp_add,
          ← Real.exp_add]
        ring_nf

private lemma fourier_weightedSubCurve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {σ₀ c₀ : ℝ} (hσ₀_pic : picardRate A xStar < σ₀) (hσ₀_c₀ : c₀ < σ₀) (i j : ι) (y : ℝ) :
    𝓕 (fun τ : ℝ ↦ if τ < 0 then (0 : ℂ)
      else Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) *
        ((fundamentalMatrix A δ xStar τ i j : ℂ) -
          (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ)))) y =
      resolventMatrix A δ xStar ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I) i j -
        (idKernel i j : ℂ) / ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I - (c₀ : ℂ)) := by
  let s : ℂ := (σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I
  have hs_re : s.re = σ₀ := by simp [s]
  have hs_pic : picardRate A xStar < s.re := hs_re ▸ hσ₀_pic
  have hs_c₀ : (-(s - (c₀ : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.sub_re, hs_re, Complex.ofReal_re]
    linarith
  let f : ℝ → ℂ := fun τ ↦ if τ < 0 then (0 : ℂ)
    else Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) *
      ((fundamentalMatrix A δ xStar τ i j : ℂ) -
        (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ)))
  rw [Real.fourier_eq']
  have hzero : ∀ τ : ℝ, τ ∉ Ioi (0 : ℝ) →
      Complex.exp (((-2 * Real.pi * ⟪τ, y⟫ : ℝ) : ℂ) * I) • f τ = 0 := by
    intro τ hτ
    rw [mem_Ioi, not_lt] at hτ
    rcases hτ.lt_or_eq with hlt | rfl
    · simp [f, hlt]
    · simp [f, fundamentalMatrix_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hset : ∫ τ in Ioi (0 : ℝ),
        Complex.exp (((-2 * Real.pi * ⟪τ, y⟫ : ℝ) : ℂ) * I) • f τ =
      ∫ τ in Ioi (0 : ℝ),
        (Complex.exp (-s * (τ : ℂ)) * (fundamentalMatrix A δ xStar τ i j : ℂ) -
          (idKernel i j : ℂ) * Complex.exp (-(s - (c₀ : ℂ)) * (τ : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    have hnn : ¬ τ < 0 := not_lt.mpr (mem_Ioi.mp hτ).le
    rw [Real.inner_apply]
    dsimp [f]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnn]
    rw [mul_sub, mul_sub]
    congr 1
    · rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      dsimp [s]
      push_cast
      ring
    · rw [← mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
      congr 2
      dsimp [s]
      push_cast
      ring
  rw [hset]
  have hi1 := integrableOn_exp_neg_mul_fundamentalMatrix A hδ xStar hs_pic i j
  have hi2 : IntegrableOn (fun τ : ℝ ↦ (idKernel i j : ℂ) * Complex.exp (-(s - (c₀ : ℂ)) * (τ : ℂ)))
      (Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_complex_Ioi hs_c₀ 0).const_mul _
  rw [integral_sub hi1 hi2, integral_const_mul, integral_exp_mul_complex_Ioi hs_c₀ 0]
  have hlap :
      ∫ τ in Ioi (0 : ℝ), Complex.exp (-s * (τ : ℂ)) * (fundamentalMatrix A δ xStar τ i j : ℂ) =
        resolventMatrix A δ xStar s i j := by
    have hmat := congrFun (congrFun (laplaceMat_eq_inv A hδ xStar hs_pic) i) j
    exact hmat
  rw [hlap]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_mul_inv, inv_neg]
  ring

private lemma contour_shift_vertical_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {γ σ₀ : ℝ} (hγσ : γ ≤ σ₀) (hno_root : ∀ lam : ℂ, γ ≤ lam.re → charDet A δ xStar lam ≠ 0)
    (i j : ι) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ v : ℝ, Complex.exp ((τ : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) *
        (resolventMatrix A δ xStar ((σ₀ : ℂ) + (v : ℂ) * I) i j -
          (idKernel i j : ℂ) / ((σ₀ : ℂ) + (v : ℂ) * I - ((γ - 1 : ℝ) : ℂ))) =
      ∫ v : ℝ, Complex.exp ((τ : ℂ) * ((γ : ℂ) + (v : ℂ) * I)) *
        (resolventMatrix A δ xStar ((γ : ℂ) + (v : ℂ) * I) i j -
          (idKernel i j : ℂ) / ((γ : ℂ) + (v : ℂ) * I - ((γ - 1 : ℝ) : ℂ))) := by
  let c₀ : ℝ := γ - 1
  let R : ℂ → ℂ := fun s ↦
    resolventMatrix A δ xStar s i j - (idKernel i j : ℂ) / (s - (c₀ : ℂ))
  let H : ℂ → ℂ := fun s ↦ Complex.exp ((τ : ℂ) * s) * R s
  obtain ⟨C_R, hCR_nn, hCR⟩ := exists_resolventDiff_bound A hδ xStar hγσ hno_root i j
  have hH_diff : DifferentiableOn ℂ H {s : ℂ | γ ≤ s.re} := by
    intro s hs
    have hsc : s - (c₀ : ℂ) ≠ 0 := by
      intro h0
      have hre : (s - (c₀ : ℂ)).re = 0 := by rw [h0, Complex.zero_re]
      simp only [Complex.sub_re, Complex.ofReal_re, c₀] at hre
      linarith [show γ ≤ s.re from hs]
    have hdiff_exp : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp ((τ : ℂ) * z)) s :=
      ((differentiableAt_const _).mul differentiableAt_id).cexp
    have hdiff_res : DifferentiableAt ℂ (fun z : ℂ ↦ resolventMatrix A δ xStar z i j) s :=
      differentiableAt_resolventMatrix_entry A δ xStar (hno_root s hs) i j
    have hdiff_pol : DifferentiableAt ℂ (fun z : ℂ ↦ (idKernel i j : ℂ) / (z - (c₀ : ℂ))) s :=
      (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) hsc
    exact (hdiff_exp.mul (hdiff_res.sub hdiff_pol)).differentiableWithinAt
  have hH_int : ∀ x : ℝ, γ ≤ x → x ≤ σ₀ → Integrable (fun v : ℝ ↦ H ((x : ℂ) + (v : ℂ) * I)) := by
    intro x hx_ge hx_le
    have hcont : Continuous fun v : ℝ ↦ H ((x : ℂ) + (v : ℂ) * I) :=
      hH_diff.continuousOn.comp_continuous (by fun_prop) fun v ↦ by simpa using hx_ge
    have hdom : Integrable (fun v : ℝ ↦ (Real.exp (τ * x) * C_R) * (1 + v ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    dsimp [H]
    rw [norm_mul]
    have hexp : ‖Complex.exp ((τ : ℂ) * ((x : ℂ) + (v : ℂ) * I))‖ = Real.exp (τ * x) := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    have hs_im : ((x : ℂ) + (v : ℂ) * I).im = v := by simp
    have hR := hCR ((x : ℂ) + (v : ℂ) * I) (by simp [hx_ge]) (by simp [hx_le])
    rw [hs_im, div_eq_mul_inv] at hR
    rw [hexp]
    exact (mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le).trans_eq (by ring)
  have hrect : ∀ T : ℝ, 0 < T →
      (∫ x in γ..σ₀, H ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x in γ..σ₀, H ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ v in (-T)..T, H ((σ₀ : ℂ) + (v : ℂ) * I)) -
        I • (∫ v in (-T)..T, H ((γ : ℂ) + (v : ℂ) * I)) = 0 := by
    intro T _
    let z : ℂ := (γ : ℂ) + ((-T : ℝ) : ℂ) * I
    let w : ℂ := (σ₀ : ℂ) + (T : ℂ) * I
    have hz_re : z.re = γ := by simp [z]
    have hz_im : z.im = -T := by simp [z]
    have hw_re : w.re = σ₀ := by simp [w]
    have hw_im : w.im = T := by simp [w]
    have hmem : uIcc z.re w.re ×ℂ uIcc z.im w.im ⊆ {s : ℂ | γ ≤ s.re} := by
      intro s hs
      have hre := hs.1
      rw [hz_re, hw_re, uIcc_of_le hγσ] at hre
      exact hre.1
    simpa only [hz_re, hz_im, hw_re, hw_im] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn H z w (hH_diff.mono hmem)
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ ↦ ∫ x in γ..σ₀, H ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let M₀ : ℝ := (Real.exp (τ * σ₀) * C_R) * |σ₀ - γ|
    have hM₀ : 0 ≤ M₀ := mul_nonneg (mul_nonneg (Real.exp_pos _).le hCR_nn) (abs_nonneg _)
    have hbound : ∀ T : ℝ,
        ‖∫ x in γ..σ₀, H ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ M₀ / (1 + T ^ 2) := fun T ↦ by
      have hconst : ∀ x ∈ uIoc γ σ₀,
          ‖H ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
            (Real.exp (τ * σ₀) * C_R) / (1 + T ^ 2) := fun x hx ↦ by
        rw [uIoc_of_le hγσ] at hx
        dsimp [H]
        rw [norm_mul]
        have hexp : ‖Complex.exp ((τ : ℂ) * ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I))‖ =
            Real.exp (τ * x) := by
          rw [Complex.norm_exp]
          simp [Complex.mul_re]
        have hexp_le : Real.exp (τ * x) ≤ Real.exp (τ * σ₀) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hτ)
        have hs_im : ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I).im = sgn * T := by simp
        have hR := hCR ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
          (by simp [hx.1.le]) (by simp [hx.2])
        have him_sq : (sgn * T) ^ 2 = T ^ 2 := by
          rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
        rw [hs_im, him_sq] at hR
        rw [hexp]
        calc Real.exp (τ * x) * ‖R ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
            ≤ Real.exp (τ * σ₀) * (C_R / (1 + T ^ 2)) :=
              mul_le_mul hexp_le hR (norm_nonneg _) (Real.exp_pos _).le
          _ = (Real.exp (τ * σ₀) * C_R) / (1 + T ^ 2) := by ring
      calc ‖∫ x in γ..σ₀, H ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
          ≤ ((Real.exp (τ * σ₀) * C_R) / (1 + T ^ 2)) * |σ₀ - γ| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hconst
        _ = M₀ / (1 + T ^ 2) := by dsimp [M₀]; ring
    have hdiv : Tendsto (fun T : ℝ ↦ M₀ / (1 + T ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun T : ℝ ↦ 1 + T ^ 2) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      exact tendsto_const_nhds.div_atTop hsq
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun _ ↦ norm_nonneg _) hbound
  have h1 : Tendsto (fun T : ℝ ↦ ∫ x in γ..σ₀, H ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    simpa only [neg_one_mul] using hhoriz (-1) (by simp)
  have h2 : Tendsto (fun T : ℝ ↦ ∫ x in γ..σ₀, H ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) := by
    simpa only [one_mul] using hhoriz 1 (by simp)
  have h3 : Tendsto (fun T : ℝ ↦ I • ∫ v in (-T)..T, H ((σ₀ : ℂ) + (v : ℂ) * I)) atTop
      (𝓝 (I • ∫ v : ℝ, H ((σ₀ : ℂ) + (v : ℂ) * I))) :=
    tendsto_const_nhds.smul (intervalIntegral_tendsto_integral
      (hH_int σ₀ hγσ le_rfl) tendsto_neg_atTop_atBot tendsto_id)
  have h4 : Tendsto (fun T : ℝ ↦ I • ∫ v in (-T)..T, H ((γ : ℂ) + (v : ℂ) * I)) atTop
      (𝓝 (I • ∫ v : ℝ, H ((γ : ℂ) + (v : ℂ) * I))) :=
    tendsto_const_nhds.smul (intervalIntegral_tendsto_integral
      (hH_int γ le_rfl hγσ) tendsto_neg_atTop_atBot tendsto_id)
  have hlim_lhs : Tendsto (fun T : ℝ ↦
      (∫ x in γ..σ₀, H ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x in γ..σ₀, H ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ v in (-T)..T, H ((σ₀ : ℂ) + (v : ℂ) * I)) -
        I • (∫ v in (-T)..T, H ((γ : ℂ) + (v : ℂ) * I)))
      atTop (𝓝 (I • (∫ v : ℝ, H ((σ₀ : ℂ) + (v : ℂ) * I)) -
        I • (∫ v : ℝ, H ((γ : ℂ) + (v : ℂ) * I)))) := by
    simpa only [sub_self, zero_add] using ((h1.sub h2).add h3).sub h4
  have hlim_zero : Tendsto (fun T : ℝ ↦
      (∫ x in γ..σ₀, H ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x in γ..σ₀, H ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ v in (-T)..T, H ((σ₀ : ℂ) + (v : ℂ) * I)) -
        I • (∫ v in (-T)..T, H ((γ : ℂ) + (v : ℂ) * I))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun T hT ↦ (hrect T (by linarith)).symm⟩)
  have hdiff0 := tendsto_nhds_unique hlim_lhs hlim_zero
  rw [sub_eq_zero, smul_eq_mul, smul_eq_mul] at hdiff0
  exact mul_left_cancel₀ Complex.I_ne_zero hdiff0

/-- **Contour-shift exponential bound on the fundamental matrix**: if the characteristic
determinant $\Delta(\lambda)$ has no roots in the closed right half-plane
$\{\lambda \in \mathbb{C} : \mathrm{Re}(\lambda) \ge \gamma\}$, then there exists a constant
$K \ge 0$ such that $\|Y(\tau)\| \le K e^{\gamma \tau}$ for all $\tau \ge 0$. -/
theorem exists_norm_fundamentalMatrix_le_exp_of_forall_charDet_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    (xStar : ι → ℝ) {γ : ℝ} (hno_root : ∀ lam : ℂ, γ ≤ lam.re → charDet A δ xStar lam ≠ 0) :
    ∃ K ≥ (0 : ℝ), ∀ τ ≥ (0 : ℝ), ‖fundamentalMatrix A δ xStar τ‖ ≤ K * Real.exp (γ * τ) := by
  let σ₀ : ℝ := max (picardRate A xStar + 1) (γ + 1)
  have hσ₀_pic : picardRate A xStar < σ₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hγ_lt : γ < σ₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let c₀ : ℝ := γ - 1
  have hσ₀_c₀ : c₀ < σ₀ := by dsimp [c₀]; linarith
  have hc₀_γ : c₀ ≤ γ := by dsimp [c₀]; linarith
  have hentry : ∀ i j : ι, ∃ K_ij ≥ (0 : ℝ), ∀ τ ≥ (0 : ℝ),
      |fundamentalMatrix A δ xStar τ i j| ≤ K_ij * Real.exp (γ * τ) := by
    intro i j
    obtain ⟨C_R, hCR_nn, hCR⟩ := exists_resolventDiff_bound A hδ xStar hγ_lt.le hno_root i j
    let I_sq : ℝ := ∫ v : ℝ, (1 + v ^ 2)⁻¹
    have hI_sq_nn : 0 ≤ I_sq := integral_nonneg fun _ ↦ by positivity
    let K_ij : ℝ := (C_R * I_sq) / (2 * Real.pi) + 1
    refine ⟨K_ij, by dsimp [K_ij]; positivity, fun τ hτ ↦ ?_⟩
    let W : ℝ → ℂ := fun t ↦ if t < 0 then (0 : ℂ)
      else Complex.exp (-((σ₀ : ℂ) * (t : ℂ))) *
        ((fundamentalMatrix A δ xStar t i j : ℂ) -
          (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (t : ℂ)))
    have hW_cont : Continuous W := continuous_weightedSubCurve A hδ xStar σ₀ c₀ i j
    have hW_int : Integrable W := integrable_weightedSubCurve A hδ xStar hσ₀_pic hσ₀_c₀ i j
    have hFW_eq : ∀ y : ℝ, 𝓕 W y =
        resolventMatrix A δ xStar ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I) i j -
          (idKernel i j : ℂ) / ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I - (c₀ : ℂ)) :=
      fourier_weightedSubCurve A hδ xStar hσ₀_pic hσ₀_c₀ i j
    have hFW_int : Integrable (𝓕 W) := by
      have hcont_F : Continuous (𝓕 W) := by
        have hF_fn : 𝓕 W = fun y : ℝ ↦
            resolventMatrix A δ xStar ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I) i j -
              (idKernel i j : ℂ) / ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I - (c₀ : ℂ)) :=
          funext hFW_eq
        rw [hF_fn]
        have hdiff_res : ∀ y : ℝ, DifferentiableAt ℂ (fun s ↦ resolventMatrix A δ xStar s i j)
            ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I) := fun y ↦
          differentiableAt_resolventMatrix_entry A δ xStar
            (hno_root _ (by simp [hγ_lt.le])) i j
        have hcont_res : Continuous fun y : ℝ ↦
            resolventMatrix A δ xStar ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I) i j :=
          continuous_iff_continuousAt.mpr fun y ↦
            (hdiff_res y).continuousAt.comp
              (f := fun z : ℝ ↦ (σ₀ : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * I) (by fun_prop)
        have hcont_pol : Continuous fun y : ℝ ↦
            (idKernel i j : ℂ) / ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I - (c₀ : ℂ)) := by
          refine continuous_const.div (by fun_prop) fun y h0 ↦ ?_
          have hre : (((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I) - (c₀ : ℂ)).re = 0 := by
            rw [h0, Complex.zero_re]
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im] at hre
          linarith
        exact hcont_res.sub hcont_pol
      have hdom : Integrable fun y : ℝ ↦ C_R * (1 + (2 * Real.pi * y) ^ 2)⁻¹ :=
        (integrable_inv_one_add_sq.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0)).const_mul _
      refine hdom.mono' hcont_F.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [hFW_eq y]
      have hbd := hCR ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I)
        (by simp [hγ_lt.le]) (by simp)
      dsimp [c₀]
      simpa [div_eq_mul_inv] using hbd
    have hinv : W τ = 𝓕⁻ (𝓕 W) τ := (congrFun (hW_cont.fourierInv_fourier_eq hW_int hFW_int) τ).symm
    rw [Real.fourierInv_eq'] at hinv
    have hcomp : ∫ y : ℝ, Complex.exp ((τ : ℂ) * ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I)) *
          (resolventMatrix A δ xStar ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I) i j -
            (idKernel i j : ℂ) / ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I - (c₀ : ℂ))) =
        (2 * Real.pi : ℝ)⁻¹ • ∫ v : ℝ, Complex.exp ((τ : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) *
          (resolventMatrix A δ xStar ((σ₀ : ℂ) + (v : ℂ) * I) i j -
            (idKernel i j : ℂ) / ((σ₀ : ℂ) + (v : ℂ) * I - (c₀ : ℂ))) := by
      have hmul := Measure.integral_comp_mul_left (fun v : ℝ ↦
        Complex.exp ((τ : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) *
          (resolventMatrix A δ xStar ((σ₀ : ℂ) + (v : ℂ) * I) i j -
            (idKernel i j : ℂ) / ((σ₀ : ℂ) + (v : ℂ) * I - (c₀ : ℂ)))) (2 * Real.pi)
      rwa [abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))] at hmul
    have hscaled : (2 * Real.pi : ℂ) *
        ((fundamentalMatrix A δ xStar τ i j : ℂ) -
          (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ))) =
        ∫ v : ℝ, Complex.exp ((τ : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) *
          (resolventMatrix A δ xStar ((σ₀ : ℂ) + (v : ℂ) * I) i j -
            (idKernel i j : ℂ) / ((σ₀ : ℂ) + (v : ℂ) * I - (c₀ : ℂ))) := by
      have hW_eq : Complex.exp ((σ₀ : ℂ) * (τ : ℂ)) * W τ =
          (fundamentalMatrix A δ xStar τ i j : ℂ) -
            (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ)) := by
        dsimp [W]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ), ← mul_assoc,
          ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      have hW_int_eq : Complex.exp ((σ₀ : ℂ) * (τ : ℂ)) * W τ =
          ∫ y : ℝ, Complex.exp ((τ : ℂ) * ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I)) *
            (resolventMatrix A δ xStar ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I) i j -
              (idKernel i j : ℂ) / ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I - (c₀ : ℂ))) := by
        rw [hinv, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [hFW_eq y, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, Real.inner_apply]
        congr 2
        push_cast
        ring
      rw [← hW_eq, hW_int_eq, hcomp, real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
        norm_cast
        exact mul_ne_zero two_ne_zero Real.pi_ne_zero
      rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
    rw [contour_shift_vertical_integral A hδ xStar hγ_lt.le hno_root i j hτ] at hscaled
    have hnorm_diff : (2 * Real.pi) *
        ‖(fundamentalMatrix A δ xStar τ i j : ℂ) -
          (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ))‖ ≤
        (C_R * I_sq) * Real.exp (γ * τ) := by
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      calc (2 * Real.pi) * ‖(fundamentalMatrix A δ xStar τ i j : ℂ) -
              (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ))‖
          = ‖(2 * Real.pi : ℂ) * ((fundamentalMatrix A δ xStar τ i j : ℂ) -
              (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ)))‖ := by
            rw [norm_mul, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pi_pos]
        _ = ‖∫ v : ℝ, Complex.exp ((τ : ℂ) * ((γ : ℂ) + (v : ℂ) * I)) *
              (resolventMatrix A δ xStar ((γ : ℂ) + (v : ℂ) * I) i j -
                (idKernel i j : ℂ) / ((γ : ℂ) + (v : ℂ) * I - (c₀ : ℂ)))‖ := by
            rw [hscaled]
        _ ≤ ∫ v : ℝ, ‖Complex.exp ((τ : ℂ) * ((γ : ℂ) + (v : ℂ) * I)) *
              (resolventMatrix A δ xStar ((γ : ℂ) + (v : ℂ) * I) i j -
                (idKernel i j : ℂ) / ((γ : ℂ) + (v : ℂ) * I - (c₀ : ℂ)))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ v : ℝ, (C_R * Real.exp (γ * τ)) * (1 + v ^ 2)⁻¹ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_inv_one_add_sq.const_mul _) (ae_of_all _ fun v ↦ ?_)
            dsimp only
            rw [norm_mul]
            have hexp : ‖Complex.exp ((τ : ℂ) * ((γ : ℂ) + (v : ℂ) * I))‖ = Real.exp (γ * τ) := by
              rw [Complex.norm_exp]
              simp [Complex.mul_re, mul_comm]
            have hR := hCR ((γ : ℂ) + (v : ℂ) * I) (by simp) (by simp [hγ_lt.le])
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at hR
            dsimp [c₀]
            rw [hexp]
            calc Real.exp (γ * τ) *
                  ‖resolventMatrix A δ xStar ((γ : ℂ) + (v : ℂ) * I) i j -
                    (idKernel i j : ℂ) / ((γ : ℂ) + (v : ℂ) * I - (c₀ : ℂ))‖
                ≤ Real.exp (γ * τ) * (C_R / (1 + v ^ 2)) :=
                  mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le
              _ = (C_R * Real.exp (γ * τ)) * (1 + v ^ 2)⁻¹ := by
                  rw [div_eq_mul_inv]; ring
        _ = (C_R * I_sq) * Real.exp (γ * τ) := by
            rw [integral_const_mul]
            dsimp [I_sq]
            ring
    have hdiff_le : ‖(fundamentalMatrix A δ xStar τ i j : ℂ) -
          (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ))‖ ≤
        ((C_R * I_sq) / (2 * Real.pi)) * Real.exp (γ * τ) := by
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ h2pi_pos, mul_comm _ (2 * Real.pi)]
      exact hnorm_diff
    have hI_le : ‖(idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ))‖ ≤ Real.exp (γ * τ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hId : |idKernel i j| ≤ 1 := by rw [idKernel_apply]; split_ifs <;> norm_num
      have hexp_le : Real.exp (c₀ * τ) ≤ Real.exp (γ * τ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc₀_γ hτ)
      exact (mul_le_mul hId hexp_le (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
    calc |fundamentalMatrix A δ xStar τ i j|
        = ‖(fundamentalMatrix A δ xStar τ i j : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖((fundamentalMatrix A δ xStar τ i j : ℂ) -
              (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ))) +
              (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ))‖ := by
            congr 1; ring
      _ ≤ ‖(fundamentalMatrix A δ xStar τ i j : ℂ) -
              (idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ))‖ +
            ‖(idKernel i j : ℂ) * Complex.exp ((c₀ : ℂ) * (τ : ℂ))‖ := norm_add_le _ _
      _ ≤ ((C_R * I_sq) / (2 * Real.pi)) * Real.exp (γ * τ) + Real.exp (γ * τ) :=
          add_le_add hdiff_le hI_le
      _ = K_ij * Real.exp (γ * τ) := by
          dsimp [K_ij]
          ring
  choose K_ij hK_nn hK_bd using hentry
  let K : ℝ := ∑ i : ι, ∑ j : ι, K_ij i j
  have hK_total : 0 ≤ K :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hK_nn i j
  refine ⟨K, hK_total, fun τ hτ ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK_total (Real.exp_pos _).le)).mpr fun i ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK_total (Real.exp_pos _).le)).mpr fun j ↦ ?_
  have hle : K_ij i j ≤ K :=
    (Finset.single_le_sum (f := fun j' ↦ K_ij i j')
      (fun j' _ ↦ hK_nn i j') (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i' ↦ ∑ j' : ι, K_ij i' j')
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hK_nn i' j') (Finset.mem_univ i))
  exact (hK_bd i j τ hτ).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)

end ContourShift

end Papers.arxiv_2606_20685
