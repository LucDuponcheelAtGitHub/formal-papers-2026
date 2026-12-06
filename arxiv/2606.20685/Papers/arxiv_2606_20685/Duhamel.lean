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

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Duhamel Variation-of-Constants Representation for Linearized Delayed GLV

Establishes the variation-of-constants (Duhamel) formula expressing solutions of the forced
linearized delayed Lotka–Volterra equation $\dot{u}(\tau) = \mathcal{L} u_\tau + g(\tau)$ in
terms of the fundamental matrix $Y(\tau)$, together with uniqueness on $[-\delta_{\max}, T]$ and
an exponential norm estimate parameterized by an exponential bound on $Y$.

## Main declarations

* `Papers.arxiv_2606_20685.matVec`,
  `Papers.arxiv_2606_20685.duhamelInitForcing`,
  `Papers.arxiv_2606_20685.duhamelCurve`,
  `Papers.arxiv_2606_20685.duhamelHomConst`,
  `Papers.arxiv_2606_20685.duhamelCurve_eqOn_init`,
  `Papers.arxiv_2606_20685.continuousOn_duhamelCurve`,
  `Papers.arxiv_2606_20685.continuousOn_duhamelCurve_Ici`,
  `Papers.arxiv_2606_20685.duhamelCurve_eq_integral`,
  `Papers.arxiv_2606_20685.isRetardedLipschitz_delayedLVLinearPathOp`,
  `Papers.arxiv_2606_20685.duhamel_representation`,
  `Papers.arxiv_2606_20685.duhamel_representation_of_hasDerivWithinAt`,
  `Papers.arxiv_2606_20685.norm_duhamelCurve_le_of_exp_bound`.

## Source correspondence

* Supports Section 5 (`\label{thm:linearized-stability-principle}`, L1492–1521, and
  `\label{thm:small-delay-stability}`, L1531–1568) of
  `4_delayed.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20685

open Filter MeasureTheory Metric Set Topology
open scoped Matrix

/-! ### 1. Matrix-Vector Action on `ι → ι → ℝ` -/

section MatVec

/-- Action of a matrix represented on `ι → ι → ℝ` on a vector `v : ι → ℝ`. -/
@[expose]
def matVec {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun i ↦ ∑ j : ι, M i j * v j

/-- Coordinatewise evaluation of `matVec`. -/
@[simp, grind =]
theorem matVec_apply {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (v : ι → ℝ) (i : ι) :
    matVec M v i = ∑ j : ι, M i j * v j := rfl

/-- Identity kernel acts trivially by `matVec`. -/
@[simp, grind =]
theorem matVec_idKernel {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    matVec idKernel v = v := by
  ext i
  simp [matVec_apply, idKernel_apply]

/-- Zero vector is preserved by `matVec`. -/
@[simp, grind =]
theorem matVec_zero_right {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) :
    matVec M 0 = 0 := by
  ext i
  simp [matVec_apply]

private lemma matVec_zero_left {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    matVec (0 : ι → ι → ℝ) v = 0 := by
  ext i
  simp [matVec_apply]

/-- Matrix-vector norm bound $\|M v\| \le |\iota| \|M\| \|v\|$. -/
theorem norm_matVec_le {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (v : ι → ℝ) :
    ‖matVec M v‖ ≤ (Fintype.card ι : ℝ) * ‖M‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  change |∑ j : ι, M i j * v j| ≤ _
  calc |∑ j : ι, M i j * v j|
      ≤ ∑ j : ι, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, ‖M‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul ((norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i))
          (norm_le_pi_norm v j) (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card ι : ℝ) * ‖M‖ * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

private lemma matVec_add_left {ι : Type*} [Fintype ι] (M₁ M₂ : ι → ι → ℝ) (v : ι → ℝ) :
    matVec (M₁ + M₂) v = matVec M₁ v + matVec M₂ v := by
  ext i
  simp [matVec_apply, add_mul, Finset.sum_add_distrib]

private lemma matVec_add_right {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (v w : ι → ℝ) :
    matVec M (v + w) = matVec M v + matVec M w := by
  ext i
  simp [matVec_apply, mul_add, Finset.sum_add_distrib]

private noncomputable def matVecRightCLM {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (ι → ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ matVec M v
      map_add' := fun M₁ M₂ ↦ matVec_add_left M₁ M₂ v
      map_smul' := fun c M ↦ by
        ext i
        simp [matVec_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
    ((Fintype.card ι : ℝ) * ‖v‖)
    fun M ↦ (norm_matVec_le M v).trans_eq (by ring)

private noncomputable def coordCLM {ι : Type*} [Fintype ι] (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun v ↦ by
      change |v i| ≤ 1 * ‖v‖
      simpa only [one_mul, Real.norm_eq_abs] using norm_le_pi_norm v i

private lemma continuous_matVec {ι : Type*} [Fintype ι] :
    Continuous fun p : (ι → ι → ℝ) × (ι → ℝ) ↦ matVec p.1 p.2 := by
  rw [continuous_pi_iff]
  intro i
  change Continuous fun p : (ι → ι → ℝ) × (ι → ℝ) ↦ ∑ j : ι, p.1 i j * p.2 j
  fun_prop

end MatVec

/-! ### 2. Duhamel Forcing, Kernel, and Integral Equation -/

section Duhamel

/-- Initial-history forcing contribution
$h_0(s)_i = x_i^\ast \sum_k a_{ik} \mathbf{1}_{s < \delta_{ik}} \phi_k(s - \delta_{ik})$
entering the variation-of-constants formula. -/
@[expose]
noncomputable def duhamelInitForcing {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (xStar : ι → ℝ) (ϕ : ℝ → ι → ℝ) (s : ℝ) : ι → ℝ :=
  fun i ↦ xStar i * ∑ k : ι, A i k * (if s - δ i k < 0 then ϕ (s - δ i k) k else 0)

/-- Entrywise evaluation of `duhamelInitForcing`. -/
@[simp, grind =]
theorem duhamelInitForcing_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (xStar : ι → ℝ) (ϕ : ℝ → ι → ℝ) (s : ℝ) (i : ι) :
    duhamelInitForcing A δ xStar ϕ s i =
      xStar i * ∑ k : ι, A i k * (if s - δ i k < 0 then ϕ (s - δ i k) k else 0) := rfl

/-- Zero initial history yields zero forcing contribution. -/
@[simp, grind =]
theorem duhamelInitForcing_zero {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (xStar : ι → ℝ) (s : ℝ) :
    duhamelInitForcing A δ xStar 0 s = 0 := by
  ext i
  simp [duhamelInitForcing_apply]

/-- Initial-history forcing vanishes for $s \ge \delta_{\max}$. -/
theorem duhamelInitForcing_eq_zero_of_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (ϕ : ℝ → ι → ℝ) {s : ℝ} (hs : maxDelay δ ≤ s) :
    duhamelInitForcing A δ xStar ϕ s = 0 := by
  ext i
  simp only [duhamelInitForcing_apply, Pi.zero_apply]
  have hzero : ∀ k : ι, ¬ (s - δ i k < 0) := fun k ↦
    not_lt.mpr (sub_nonneg.mpr ((le_maxDelay δ i k).trans hs))
  simp [hzero]

/-- Bound $\|h_0(s)\| \le C_{\mathcal{L}} \|\phi\|_{\delta_{\max}}$ for $s \ge 0$ when $\phi$ is
continuous on $[-\delta_{\max}, 0]$. -/
theorem norm_duhamelInitForcing_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (xStar : ι → ℝ) {ϕ : ℝ → ι → ℝ}
    (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) {s : ℝ} (hs : 0 ≤ s) :
    ‖duhamelInitForcing A δ xStar ϕ s‖ ≤
      linearOpCoeffBound A xStar * ODE.historySupNorm (maxDelay δ) ϕ := by
  set M := ODE.historySupNorm (maxDelay δ) ϕ
  have hM : 0 ≤ M := ODE.historySupNorm_nonneg _ _
  have hC : 0 ≤ linearOpCoeffBound A xStar := linearOpCoeffBound_nonneg A xStar
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC hM)).mpr fun i ↦ ?_
  change |xStar i * ∑ k : ι, A i k * (if s - δ i k < 0 then ϕ (s - δ i k) k else 0)| ≤ _
  have hrow : |xStar i * ∑ k : ι, A i k * (if s - δ i k < 0 then ϕ (s - δ i k) k else 0)| ≤
      (∑ k : ι, |xStar i| * |A i k|) * M := by
    rw [abs_mul, Finset.sum_mul]
    calc |xStar i| * |∑ k : ι, A i k * (if s - δ i k < 0 then ϕ (s - δ i k) k else 0)|
        ≤ |xStar i| * ∑ k : ι, |A i k * (if s - δ i k < 0 then ϕ (s - δ i k) k else 0)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ k : ι, |xStar i| * |A i k| * |if s - δ i k < 0 then ϕ (s - δ i k) k else 0| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, mul_assoc]
      _ ≤ ∑ k : ι, |xStar i| * |A i k| * M := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          split_ifs with hlt
          · have hmem : s - δ i k ∈ Icc (-maxDelay δ) 0 :=
              ⟨by linarith [le_maxDelay δ i k], hlt.le⟩
            exact (norm_le_pi_norm (ϕ (s - δ i k)) k).trans
              (ODE.norm_apply_le_historySupNorm hϕ hmem)
          · simpa only [abs_zero] using hM
  have hsum : ∑ k : ι, |xStar i| * |A i k| ≤ linearOpCoeffBound A xStar :=
    Finset.single_le_sum (f := fun i' ↦ ∑ k : ι, |xStar i'| * |A i' k|)
      (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
  exact hrow.trans (mul_le_mul_of_nonneg_right hsum hM)

/-- Duhamel variation-of-constants curve
$z(\tau) = Y(\tau)\phi(0) + \int_0^\tau Y(\tau - s)(g(s) + h_0(s))\,ds$ for $\tau \ge 0$,
and $z(\tau) = \phi(\tau)$ for $\tau < 0$. -/
noncomputable def duhamelCurve {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (ϕ g : ℝ → ι → ℝ) (t : ℝ) : ι → ℝ :=
  if t < 0 then ϕ t
  else matVec (fundamentalMatrix A δ xStar t) (ϕ 0) +
    ∫ s in (0 : ℝ)..t, matVec (fundamentalMatrix A δ xStar (t - s))
      (g s + duhamelInitForcing A δ xStar ϕ s)

/-- Definitional unfolding of `duhamelCurve`. -/
theorem duhamelCurve_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (ϕ g : ℝ → ι → ℝ) (t : ℝ) :
    duhamelCurve A δ xStar ϕ g t =
      (if t < 0 then ϕ t
      else matVec (fundamentalMatrix A δ xStar t) (ϕ 0) +
        ∫ s in (0 : ℝ)..t, matVec (fundamentalMatrix A δ xStar (t - s))
          (g s + duhamelInitForcing A δ xStar ϕ s)) := by rfl

/-- `duhamelCurve` agrees with initial history $\phi$ on $[-\delta_{\max}, 0]$. -/
theorem duhamelCurve_eqOn_init {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (ϕ g : ℝ → ι → ℝ) :
    EqOn (duhamelCurve A δ xStar ϕ g) ϕ (Icc (-maxDelay δ) 0) := by
  intro t ht
  rcases ht.2.lt_or_eq with hlt | rfl
  · simp [duhamelCurve, hlt]
  · simp [duhamelCurve]

private lemma intervalIntegrable_of_measurable_bounded {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} {T C : ℝ} (hT : 0 ≤ T)
    (hm : Measurable f) (hb : ∀ s ∈ Icc (0 : ℝ) T, ‖f s‖ ≤ C) :
    IntervalIntegrable f volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hb s ⟨hs.1.le, hs.2⟩

private noncomputable def projInit {ι : Type*} [Finite ι] {δ : ι → ι → ℝ}
    (hδ : IsInteractionDelay δ) (ϕ : ℝ → ι → ℝ) (t : ℝ) : ι → ℝ :=
  ϕ (projIcc (-maxDelay δ) 0 (neg_nonpos.mpr (maxDelay_nonneg hδ)) t)

private noncomputable def projPos {ι : Type*} (g : ℝ → ι → ℝ) (s : ℝ) : ι → ℝ :=
  g (max 0 s)

private lemma continuous_projInit {ι : Type*} [Finite ι] {δ : ι → ι → ℝ}
    (hδ : IsInteractionDelay δ) {ϕ : ℝ → ι → ℝ} (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) :
    Continuous (projInit hδ ϕ) :=
  hϕ.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun t ↦ (projIcc (-maxDelay δ) 0 _ t).2

private lemma continuous_projPos {ι : Type*} {g : ℝ → ι → ℝ} (hg : ContinuousOn g (Ici 0)) :
    Continuous (projPos g) :=
  hg.comp_continuous (continuous_const.max continuous_id) fun s ↦ le_max_left 0 s

private lemma duhamelInitForcing_projInit_eqOn {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) (ϕ : ℝ → ι → ℝ) :
    EqOn (duhamelInitForcing A δ xStar (projInit hδ ϕ))
      (duhamelInitForcing A δ xStar ϕ) (Ici 0) := by
  intro s hs
  ext i
  simp only [duhamelInitForcing_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hlt
  · have hmem : s - δ i k ∈ Icc (-maxDelay δ) 0 :=
      ⟨by linarith [mem_Ici.mp hs, le_maxDelay δ i k], hlt.le⟩
    simp [projInit, projIcc_of_mem (neg_nonpos.mpr (maxDelay_nonneg hδ)) hmem]
  · rfl

private lemma measurable_duhamelInitForcing_proj {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {ϕ : ℝ → ι → ℝ}
    (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) :
    Measurable (duhamelInitForcing A δ xStar (projInit hδ ϕ)) := by
  rw [measurable_pi_iff]
  intro i
  change Measurable fun s ↦ xStar i * ∑ k : ι, A i k *
    (if s - δ i k < 0 then projInit hδ ϕ (s - δ i k) k else 0)
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  refine measurable_const.mul ?_
  have hs_set : MeasurableSet {s : ℝ | s - δ i k < 0} :=
    measurableSet_lt (measurable_id.sub measurable_const) measurable_const
  have hc_term : Measurable fun s : ℝ ↦ projInit hδ ϕ (s - δ i k) k :=
    ((continuous_apply k).comp ((continuous_projInit hδ hϕ).comp
      (continuous_id.sub continuous_const))).measurable
  exact Measurable.ite hs_set hc_term measurable_const

private noncomputable def kernelProj {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) (ϕ g : ℝ → ι → ℝ)
    (u s : ℝ) : ι → ℝ :=
  matVec (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) (u - s))
    (projPos g s + duhamelInitForcing A δ xStar (projInit hδ ϕ) s)

private lemma delayedLVMatrixOp_fundamentalMatrix_of_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {τ : ℝ} (hτ : τ < 0) :
    delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) τ = 0 := by
  ext i j
  have hzero : ∀ k : ι, fundamentalMatrix A δ xStar (τ - δ i k) k j = 0 := fun k ↦ by
    have hlt : τ - δ i k < 0 := by linarith [hδ i k]
    simp [fundamentalMatrix_of_neg A δ xStar hlt]
  simp [delayedLVMatrixOp_apply, hzero]

private lemma measurable_kernelProj {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {ϕ g : ℝ → ι → ℝ}
    (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0)) :
    Measurable (Function.uncurry (kernelProj A hδ xStar ϕ g)) := by
  have hmY := measurable_fundamentalMatrix A hδ xStar
  have hmL : Measurable fun p : ℝ × ℝ ↦
      delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) (p.1 - p.2) := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    change Measurable fun p : ℝ × ℝ ↦
      xStar i * ∑ k : ι, A i k * fundamentalMatrix A δ xStar (p.1 - p.2 - δ i k) k j
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
    refine measurable_const.mul ?_
    have hcoord : Measurable (fun M : ι → ι → ℝ ↦ M k j) := Continuous.measurable (by fun_prop)
    exact hcoord.comp (hmY.comp ((measurable_fst.sub measurable_snd).sub measurable_const))
  have hmF : Measurable fun s ↦
      projPos g s + duhamelInitForcing A δ xStar (projInit hδ ϕ) s :=
    (continuous_projPos hg).measurable.add (measurable_duhamelInitForcing_proj A hδ xStar hϕ)
  change Measurable fun p : ℝ × ℝ ↦
    matVec (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) (p.1 - p.2))
      (projPos g p.2 + duhamelInitForcing A δ xStar (projInit hδ ϕ) p.2)
  exact continuous_matVec.measurable.comp (hmL.prodMk (hmF.comp measurable_snd))

private lemma norm_forcingProj_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ}
    (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {ϕ g : ℝ → ι → ℝ}
    (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ M_F ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) T,
      ‖projPos g s + duhamelInitForcing A δ xStar (projInit hδ ϕ) s‖ ≤ M_F := by
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hg.mono Icc_subset_Ici_self)
  have hMg_nn : 0 ≤ Mg := (norm_nonneg (g 0)).trans (hMg 0 ⟨le_rfl, hT⟩)
  have hC_nn := linearOpCoeffBound_nonneg A xStar
  have hM_nn := ODE.historySupNorm_nonneg (maxDelay δ) ϕ
  refine ⟨Mg + linearOpCoeffBound A xStar * ODE.historySupNorm (maxDelay δ) ϕ,
    add_nonneg hMg_nn (mul_nonneg hC_nn hM_nn), fun s hs ↦ ?_⟩
  have hg_n : ‖projPos g s‖ ≤ Mg := by simpa [projPos, max_eq_right hs.1] using hMg s hs
  have hh0_n : ‖duhamelInitForcing A δ xStar (projInit hδ ϕ) s‖ ≤
      linearOpCoeffBound A xStar * ODE.historySupNorm (maxDelay δ) ϕ := by
    rw [duhamelInitForcing_projInit_eqOn A hδ xStar ϕ hs.1]
    exact norm_duhamelInitForcing_le A xStar hϕ hs.1
  exact (norm_add_le _ _).trans (add_le_add hg_n hh0_n)

private lemma norm_kernelProj_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {ϕ g : ℝ → ι → ℝ}
    (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T,
      ‖kernelProj A hδ xStar ϕ g u s‖ ≤ C := by
  obtain ⟨M_F, hMF_nn, hMF⟩ := norm_forcingProj_le A hδ xStar hϕ hg hT
  let M_Y : ℝ := 2 * Real.exp (picardRate A xStar * T)
  have hMY_nn : 0 ≤ M_Y := by positivity
  have hC_nn := linearOpCoeffBound_nonneg A xStar
  refine ⟨(Fintype.card ι : ℝ) * (linearOpCoeffBound A xStar * M_Y) * M_F,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC_nn hMY_nn)) hMF_nn, ?_⟩
  intro u hu s hs
  have hL_norm : ‖delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) (u - s)‖ ≤
      linearOpCoeffBound A xStar * M_Y := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC_nn hMY_nn)).mpr fun i ↦ ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC_nn hMY_nn)).mpr fun j ↦ ?_
    change |xStar i * ∑ k : ι, A i k * fundamentalMatrix A δ xStar (u - s - δ i k) k j| ≤ _
    have hrow : |xStar i * ∑ k : ι, A i k *
          fundamentalMatrix A δ xStar (u - s - δ i k) k j| ≤
        (∑ k : ι, |xStar i| * |A i k|) * M_Y := by
      rw [abs_mul, Finset.sum_mul]
      calc |xStar i| * |∑ k : ι, A i k *
              fundamentalMatrix A δ xStar (u - s - δ i k) k j|
          ≤ |xStar i| * ∑ k : ι, |A i k *
              fundamentalMatrix A δ xStar (u - s - δ i k) k j| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
        _ = ∑ k : ι, |xStar i| * |A i k| *
              |fundamentalMatrix A δ xStar (u - s - δ i k) k j| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, mul_assoc]
        _ ≤ ∑ k : ι, |xStar i| * |A i k| * M_Y := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle_T : u - s - δ i k ≤ T := by linarith [hu.2, hs.1, hδ i k]
            exact ((norm_le_pi_norm (fundamentalMatrix A δ xStar (u - s - δ i k) k) j).trans
              (norm_le_pi_norm (fundamentalMatrix A δ xStar (u - s - δ i k)) k)).trans
              (norm_fundamentalMatrix_le_of_le A hδ xStar hle_T)
    have hsum : ∑ k : ι, |xStar i| * |A i k| ≤ linearOpCoeffBound A xStar :=
      Finset.single_le_sum (f := fun i' ↦ ∑ k : ι, |xStar i'| * |A i' k|)
        (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
    exact hrow.trans (mul_le_mul_of_nonneg_right hsum hMY_nn)
  exact (norm_matVec_le _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hL_norm (Nat.cast_nonneg _)) (hMF s hs)
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC_nn hMY_nn)))

private lemma integrableOn_kernelProj {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {ϕ g : ℝ → ι → ℝ}
    (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (Function.uncurry (kernelProj A hδ xStar ϕ g)) (uIoc 0 T ×ˢ uIoc 0 T) volume := by
  obtain ⟨C, _, hC⟩ := norm_kernelProj_le A hδ xStar hϕ hg hT
  have hfin : volume (uIoc (0 : ℝ) T ×ˢ uIoc (0 : ℝ) T) ≠ ⊤ := by
    rw [uIoc_of_le hT, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
  refine Measure.integrableOn_of_bounded (M := C) hfin
    (measurable_kernelProj A hδ xStar hϕ hg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)] with p hp
  rw [uIoc_of_le hT] at hp
  exact hC p.1 ⟨hp.1.1.le, hp.1.2⟩ p.2 ⟨hp.2.1.le, hp.2.2⟩

private lemma intervalIntegrable_kernelProj_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {ϕ g : ℝ → ι → ℝ} (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0))
    {T u : ℝ} (hT : 0 ≤ T) (hu : u ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (kernelProj A hδ xStar ϕ g u) volume 0 T := by
  obtain ⟨C, _, hC⟩ := norm_kernelProj_le A hδ xStar hϕ hg hT
  have hm : Measurable (kernelProj A hδ xStar ϕ g u) :=
    (measurable_kernelProj A hδ xStar hϕ hg).of_uncurry_left
  exact intervalIntegrable_of_measurable_bounded (C := C) hT hm (fun s hs ↦ hC u hu s hs)

private lemma intervalIntegrable_kernelProj_snd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {ϕ g : ℝ → ι → ℝ} (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0))
    {T s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun u ↦ kernelProj A hδ xStar ϕ g u s) volume 0 T := by
  obtain ⟨C, _, hC⟩ := norm_kernelProj_le A hδ xStar hϕ hg hT
  have hm : Measurable (fun u ↦ kernelProj A hδ xStar ϕ g u s) :=
    (measurable_kernelProj A hδ xStar hϕ hg).of_uncurry_right
  exact intervalIntegrable_of_measurable_bounded (C := C) hT hm (fun u hu ↦ hC u hu s hs)

private lemma intervalIntegrable_forcingProj {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {ϕ g : ℝ → ι → ℝ}
    (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s ↦ projPos g s +
      duhamelInitForcing A δ xStar (projInit hδ ϕ) s) volume 0 T := by
  obtain ⟨M_F, _, hMF⟩ := norm_forcingProj_le A hδ xStar hϕ hg hT
  exact intervalIntegrable_of_measurable_bounded hT
    ((continuous_projPos hg).measurable.add (measurable_duhamelInitForcing_proj A hδ xStar hϕ))
    hMF

private lemma intervalIntegrable_matVec_fundMat_Fp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {ϕ g : ℝ → ι → ℝ} (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0))
    {T τ : ℝ} (hT : 0 ≤ T) (hτ : τ ≤ T) :
    IntervalIntegrable (fun s ↦ matVec (fundamentalMatrix A δ xStar (τ - s))
      (projPos g s + duhamelInitForcing A δ xStar (projInit hδ ϕ) s)) volume 0 T := by
  obtain ⟨M_F, _, hMF⟩ := norm_forcingProj_le A hδ xStar hϕ hg hT
  let M_Y : ℝ := 2 * Real.exp (picardRate A xStar * T)
  have hmY := measurable_fundamentalMatrix A hδ xStar
  have hmF : Measurable fun s ↦ projPos g s + duhamelInitForcing A δ xStar (projInit hδ ϕ) s :=
    (continuous_projPos hg).measurable.add (measurable_duhamelInitForcing_proj A hδ xStar hϕ)
  refine intervalIntegrable_of_measurable_bounded (C := (Fintype.card ι : ℝ) * M_Y * M_F) hT
    (continuous_matVec.measurable.comp ((hmY.comp (measurable_const.sub measurable_id)).prodMk hmF))
    fun s hs ↦ ?_
  have hY_n : ‖fundamentalMatrix A δ xStar (τ - s)‖ ≤ M_Y :=
    norm_fundamentalMatrix_le_of_le A hδ xStar (by linarith [hs.1])
  exact (norm_matVec_le _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hY_n (Nat.cast_nonneg _)) (hMF s hs)
      (norm_nonneg _) (by positivity))

private lemma intervalIntegrable_fundMat_mul_forcing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {ϕ g : ℝ → ι → ℝ} (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ matVec (fundamentalMatrix A δ xStar (t - s))
      (g s + duhamelInitForcing A δ xStar ϕ s)) volume 0 t := by
  have hFp := intervalIntegrable_matVec_fundMat_Fp A hδ xStar hϕ hg ht le_rfl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hFp ⊢
  refine hFp.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
  simp [projPos, max_eq_right hs.1.le, duhamelInitForcing_projInit_eqOn A hδ xStar ϕ hs.1.le]

private lemma duhamel_integrand_eq_linearPathOp_on_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {ϕ g : ℝ → ι → ℝ} (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ} (hu : u ∈ Icc 0 T) :
    matVec (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u) (ϕ 0) +
        (∫ s in (0 : ℝ)..T, kernelProj A hδ xStar ϕ g u s) +
        duhamelInitForcing A δ xStar ϕ u + g u =
      delayedLVLinearPathOp A δ xStar
        (ODE.historySegment (duhamelCurve A δ xStar ϕ g) u) + g u := by
  have hint_s := intervalIntegrable_kernelProj_fst A hδ xStar hϕ hg hT hu
  let Fp : ℝ → ι → ℝ := fun s ↦ projPos g s + duhamelInitForcing A δ xStar (projInit hδ ϕ) s
  ext i
  simp only [Pi.add_apply, delayedLVLinearPathOp_apply, ODE.historySegment_apply]
  have heval_int : (∫ s in (0 : ℝ)..T, kernelProj A hδ xStar ϕ g u s) i =
      ∫ s in (0 : ℝ)..T, kernelProj A hδ xStar ϕ g u s i :=
    ((coordCLM i).intervalIntegral_comp_comm hint_s).symm
  rw [heval_int]
  let term : ι → ℝ → ℝ := fun k s ↦
    A i k * (matVec (fundamentalMatrix A δ xStar (u - δ i k - s)) (Fp s) k)
  have hkernel_eq : ∀ s : ℝ, kernelProj A hδ xStar ϕ g u s i =
      xStar i * ∑ k : ι, term k s := by
    intro s
    simp only [kernelProj, Fp, matVec_apply, delayedLVMatrixOp_apply, term]
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_right_comm u s (δ i k)]
  have hterm_int : ∀ k : ι, IntervalIntegrable (term k) volume 0 T := fun k ↦ by
    have hτ := intervalIntegrable_matVec_fundMat_Fp A hδ xStar hϕ hg hT (τ := u - δ i k)
      (by linarith [hu.2, hδ i k])
    have hk : IntervalIntegrable (fun s ↦
        coordCLM k (matVec (fundamentalMatrix A δ xStar (u - δ i k - s)) (Fp s)))
        volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hτ ⊢
      exact (coordCLM k).integrable_comp hτ
    exact hk.const_mul (A i k)
  have hsum_int : (∫ s in (0 : ℝ)..T, kernelProj A hδ xStar ϕ g u s i) =
      xStar i * ∑ k : ι, A i k * ∫ s in (0 : ℝ)..T,
        matVec (fundamentalMatrix A δ xStar (u - δ i k - s)) (Fp s) k := by
    simp_rw [hkernel_eq, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ hterm_int k]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul (A i k) _
  have hmat_lhs : matVec (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u) (ϕ 0) i =
      xStar i * ∑ k : ι, A i k * matVec (fundamentalMatrix A δ xStar (u - δ i k)) (ϕ 0) k := by
    simp only [matVec_apply, delayedLVMatrixOp_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [hsum_int, hmat_lhs, duhamelInitForcing_apply]
  have hcombine : ∀ (S₁ S₂ S₃ : ι → ℝ),
      ((xStar i * ∑ k : ι, A i k * S₁ k + xStar i * ∑ k : ι, A i k * S₂ k) +
        xStar i * ∑ k : ι, A i k * S₃ k) + g u i =
      xStar i * ∑ k : ι, A i k * (S₁ k + S₂ k + S₃ k) + g u i := by
    intro S₁ S₂ S₃
    congr 1
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hcombine]
  simp_rw [← sub_eq_add_neg u]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  set τ : ℝ := u - δ i k
  by_cases hneg : τ < 0
  · have hY0 : fundamentalMatrix A δ xStar τ = 0 := fundamentalMatrix_of_neg A δ xStar hneg
    have hint0 : ∫ s in (0 : ℝ)..T, matVec (fundamentalMatrix A δ xStar (τ - s)) (Fp s) k = 0 := by
      rw [intervalIntegral.integral_of_le hT]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hlt : τ - s < 0 := by linarith [hs.1]
      simp [fundamentalMatrix_of_neg A δ xStar hlt]
    rw [hY0, matVec_zero_left, Pi.zero_apply, hint0, zero_add,
      ite_eq_left_iff.mpr fun h ↦ absurd hneg h, zero_add, duhamelCurve,
      ite_eq_left_iff.mpr fun h ↦ absurd hneg h]
  · have hτ0 : 0 ≤ τ := not_lt.mp hneg
    have hτT : τ ≤ T := by linarith [hu.2, hδ i k]
    have hτ_int := intervalIntegrable_matVec_fundMat_Fp A hδ xStar hϕ hg hT hτT
    have hsub1 : uIcc 0 τ ⊆ uIcc 0 T := by
      rw [uIcc_of_le hτ0, uIcc_of_le hT]; exact Icc_subset_Icc_right hτT
    have hsub2 : uIcc τ T ⊆ uIcc 0 T := by
      rw [uIcc_of_le hτT, uIcc_of_le hT]; exact Icc_subset_Icc_left hτ0
    have hsplit : ∫ s in (0 : ℝ)..T, matVec (fundamentalMatrix A δ xStar (τ - s)) (Fp s) k =
        ∫ s in (0 : ℝ)..τ, matVec (fundamentalMatrix A δ xStar (τ - s)) (Fp s) k := by
      have h1 : IntervalIntegrable
          (fun s ↦ matVec (fundamentalMatrix A δ xStar (τ - s)) (Fp s) k) volume 0 τ := by
        have hm := hτ_int.mono_set hsub1
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ0] at hm ⊢
        exact (coordCLM k).integrable_comp hm
      have h2 : IntervalIntegrable
          (fun s ↦ matVec (fundamentalMatrix A δ xStar (τ - s)) (Fp s) k) volume τ T := by
        have hm := hτ_int.mono_set hsub2
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτT] at hm ⊢
        exact (coordCLM k).integrable_comp hm
      have hzero : ∫ s in τ..T, matVec (fundamentalMatrix A δ xStar (τ - s)) (Fp s) k = 0 := by
        rw [intervalIntegral.integral_of_le hτT]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        simp [fundamentalMatrix_of_neg A δ xStar (by linarith [hs.1] : τ - s < 0)]
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hzero, add_zero]
    have hcongr_k : ∫ s in (0 : ℝ)..τ,
          matVec (fundamentalMatrix A δ xStar (τ - s)) (Fp s) k =
        (∫ s in (0 : ℝ)..τ, matVec (fundamentalMatrix A δ xStar (τ - s))
          (g s + duhamelInitForcing A δ xStar ϕ s)) k := by
      have hfor := intervalIntegrable_fundMat_mul_forcing A hδ xStar hϕ hg hτ0
      have hcomm : ∫ s in (0 : ℝ)..τ, matVec (fundamentalMatrix A δ xStar (τ - s))
            (g s + duhamelInitForcing A δ xStar ϕ s) k =
          (∫ s in (0 : ℝ)..τ, matVec (fundamentalMatrix A δ xStar (τ - s))
            (g s + duhamelInitForcing A δ xStar ϕ s)) k :=
        (coordCLM k).intervalIntegral_comp_comm hfor
      rw [← hcomm]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hτ0] at hs
      simp [Fp, projPos, max_eq_right hs.1, duhamelInitForcing_projInit_eqOn A hδ xStar ϕ hs.1]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg, add_zero, hsplit, hcongr_k,
      duhamelCurve, ite_eq_right_iff.mpr fun h ↦ absurd h hneg, Pi.add_apply]

private lemma intervalIntegrable_kernelProj_left_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {ϕ g : ℝ → ι → ℝ} (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun u ↦ ∫ s in (0 : ℝ)..T, kernelProj A hδ xStar ϕ g u s) volume 0 T := by
  have hintOn : IntegrableOn (Function.uncurry (kernelProj A hδ xStar ϕ g))
      (Ioc 0 T ×ˢ Ioc 0 T) volume := by
    simpa only [uIoc_of_le hT] using integrableOn_kernelProj A hδ xStar hϕ hg hT
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hintOn
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  refine hintOn.integral_prod_left.congr (ae_of_all _ fun u ↦ ?_)
  dsimp [Function.uncurry]
  rw [intervalIntegral.integral_of_le hT]

/-- Fundamental Volterra integral identity satisfied by `duhamelCurve` for all $t \ge 0$. -/
theorem duhamelCurve_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {ϕ g : ℝ → ι → ℝ}
    (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    duhamelCurve A δ xStar ϕ g t = ϕ 0 + ∫ u in (0 : ℝ)..t,
      (delayedLVLinearPathOp A δ xStar
        (ODE.historySegment (duhamelCurve A δ xStar ϕ g) u) + g u) := by
  let Fp : ℝ → ι → ℝ := fun s ↦ projPos g s + duhamelInitForcing A δ xStar (projInit hδ ϕ) s
  have hY_phi0 : matVec (fundamentalMatrix A δ xStar t) (ϕ 0) =
      ϕ 0 + ∫ u in (0 : ℝ)..t,
        matVec (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u) (ϕ 0) := by
    have hint_op := intervalIntegrable_delayedLVMatrixOp_fundamentalMatrix A hδ xStar 0 t
    calc matVec (fundamentalMatrix A δ xStar t) (ϕ 0)
        = matVec (idKernel + ∫ u in (0 : ℝ)..t,
            delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u) (ϕ 0) := by
            rw [fundamentalMatrix_eq_integral A hδ xStar ht]
      _ = ϕ 0 + matVec (∫ u in (0 : ℝ)..t,
            delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u) (ϕ 0) := by
            rw [matVec_add_left, matVec_idKernel]
      _ = ϕ 0 + ∫ u in (0 : ℝ)..t,
            matVec (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u) (ϕ 0) := by
            congr 1
            exact ((matVecRightCLM (ϕ 0)).intervalIntegral_comp_comm hint_op).symm
  have hint_prod := integrableOn_kernelProj A hδ xStar hϕ hg ht
  have hint_Fp := intervalIntegrable_forcingProj A hδ xStar hϕ hg ht
  have hint_u_fn : IntervalIntegrable (fun s ↦ ∫ u in (0 : ℝ)..t,
      kernelProj A hδ xStar ϕ g u s) volume 0 t := by
    have hintOn : IntegrableOn (Function.uncurry (kernelProj A hδ xStar ϕ g))
        (Ioc 0 t ×ˢ Ioc 0 t) volume := by rwa [uIoc_of_le ht] at hint_prod
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hintOn
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine hintOn.integral_prod_right.congr (ae_of_all _ fun s ↦ ?_)
    dsimp [Function.uncurry]
    rw [intervalIntegral.integral_of_le ht]
  have hconv_eq : ∫ s in (0 : ℝ)..t, matVec (fundamentalMatrix A δ xStar (t - s))
        (g s + duhamelInitForcing A δ xStar ϕ s) =
      (∫ u in (0 : ℝ)..t, Fp u) + ∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..t,
        kernelProj A hδ xStar ϕ g u s := by
    have h1 : ∫ s in (0 : ℝ)..t, matVec (fundamentalMatrix A δ xStar (t - s))
          (g s + duhamelInitForcing A δ xStar ϕ s) =
        ∫ s in (0 : ℝ)..t, (Fp s + ∫ u in (0 : ℝ)..t, kernelProj A hδ xStar ϕ g u s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hF_eq : g s + duhamelInitForcing A δ xStar ϕ s = Fp s := by
        simp [Fp, projPos, max_eq_right hs.1, duhamelInitForcing_projInit_eqOn A hδ xStar ϕ hs.1]
      rw [hF_eq, fundamentalMatrix_eq_integral A hδ xStar hts, matVec_add_left, matVec_idKernel]
      congr 1
      have hint_op := intervalIntegrable_delayedLVMatrixOp_fundamentalMatrix A hδ xStar 0 (t - s)
      have hshift : ∫ r in (0 : ℝ)..(t - s), kernelProj A hδ xStar ϕ g (r + s) s =
          ∫ u in s..t, kernelProj A hδ xStar ϕ g u s := by
        have hcomp := intervalIntegral.integral_comp_add_right
          (fun u ↦ kernelProj A hδ xStar ϕ g u s) s (a := 0) (b := t - s)
        simpa only [zero_add, sub_add_cancel] using hcomp
      have hzero_seg : ∫ u in (0 : ℝ)..s, kernelProj A hδ xStar ϕ g u s = 0 := by
        rw [intervalIntegral.integral_of_le hs.1]
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        have hne_ae : ∀ᵐ u ∂volume, u ≠ s := ae_iff.mpr (by simp)
        filter_upwards [hne_ae] with u hne hu
        have hlt : u - s < 0 := sub_neg.mpr (lt_of_le_of_ne hu.2 hne)
        simp [kernelProj, delayedLVMatrixOp_fundamentalMatrix_of_neg A hδ xStar hlt,
          matVec_zero_left]
      have hsub1 : uIcc 0 s ⊆ uIcc 0 t := by
        rw [uIcc_of_le hs.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hs.2
      have hsub2 : uIcc s t ⊆ uIcc 0 t := by
        rw [uIcc_of_le hs.2, uIcc_of_le ht]; exact Icc_subset_Icc_left hs.1
      have hs1 := (intervalIntegrable_kernelProj_snd A hδ xStar hϕ hg ht hs).mono_set hsub1
      have hs2 := (intervalIntegrable_kernelProj_snd A hδ xStar hϕ hg ht hs).mono_set hsub2
      calc matVec (∫ r in (0 : ℝ)..(t - s),
            delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) r) (Fp s)
          = ∫ r in (0 : ℝ)..(t - s),
              matVec (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) r) (Fp s) :=
            ((matVecRightCLM (Fp s)).intervalIntegral_comp_comm hint_op).symm
        _ = ∫ r in (0 : ℝ)..(t - s), kernelProj A hδ xStar ϕ g (r + s) s := by
            refine intervalIntegral.integral_congr fun r _ ↦ ?_
            simp [kernelProj, Fp]
        _ = ∫ u in s..t, kernelProj A hδ xStar ϕ g u s := hshift
        _ = ∫ u in (0 : ℝ)..t, kernelProj A hδ xStar ϕ g u s := by
            rw [← intervalIntegral.integral_add_adjacent_intervals hs1 hs2, hzero_seg, zero_add]
    rw [h1, intervalIntegral.integral_add hint_Fp hint_u_fn,
      MeasureTheory.intervalIntegral_intervalIntegral_swap hint_prod]
  have hint_mat_phi : IntervalIntegrable (fun u ↦
      matVec (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u) (ϕ 0)) volume 0 t := by
    have hop := intervalIntegrable_delayedLVMatrixOp_fundamentalMatrix A hδ xStar 0 t
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hop ⊢
    exact (matVecRightCLM (ϕ 0)).integrable_comp hop
  have hint_s_fn := intervalIntegrable_kernelProj_left_int A hδ xStar hϕ hg ht
  rw [duhamelCurve, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht), hY_phi0, hconv_eq]
  have hcomb : ϕ 0 + (∫ u in (0 : ℝ)..t,
        matVec (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u) (ϕ 0)) +
      ((∫ u in (0 : ℝ)..t, Fp u) +
        ∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..t, kernelProj A hδ xStar ϕ g u s) =
      ϕ 0 + ∫ u in (0 : ℝ)..t,
        (matVec (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u) (ϕ 0) +
          (∫ s in (0 : ℝ)..t, kernelProj A hδ xStar ϕ g u s) + Fp u) := by
    rw [show ϕ 0 + (∫ u in (0 : ℝ)..t,
          matVec (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u) (ϕ 0)) +
        ((∫ u in (0 : ℝ)..t, Fp u) +
          ∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..t, kernelProj A hδ xStar ϕ g u s) =
        ϕ 0 + (((∫ u in (0 : ℝ)..t,
          matVec (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u) (ϕ 0)) +
          ∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..t, kernelProj A hδ xStar ϕ g u s) +
          ∫ u in (0 : ℝ)..t, Fp u) by abel]
    rw [← intervalIntegral.integral_add hint_mat_phi hint_s_fn,
      ← intervalIntegral.integral_add (hint_mat_phi.add hint_s_fn) hint_Fp]
  rw [hcomb]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le ht] at hu
  have hFp_u : Fp u = g u + duhamelInitForcing A δ xStar ϕ u := by
    simp [Fp, projPos, max_eq_right hu.1, duhamelInitForcing_projInit_eqOn A hδ xStar ϕ hu.1]
  rw [hFp_u]
  simpa [add_assoc, add_left_comm, add_comm] using
    duhamel_integrand_eq_linearPathOp_on_Icc A hδ xStar hϕ hg ht hu

/-- Continuity of `duhamelCurve` on $[-\delta_{\max}, T]$ for any $T \ge 0$. -/
theorem continuousOn_duhamelCurve {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {ϕ g : ℝ → ι → ℝ}
    (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (duhamelCurve A δ xStar ϕ g) (Icc (-maxDelay δ) T) := by
  let Fp : ℝ → ι → ℝ := fun s ↦ projPos g s + duhamelInitForcing A δ xStar (projInit hδ ϕ) s
  have hint_Fp := intervalIntegrable_forcingProj A hδ xStar hϕ hg hT
  have hint_mat_phi : IntervalIntegrable (fun u ↦
      matVec (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u) (ϕ 0)) volume 0 T := by
    have hop := intervalIntegrable_delayedLVMatrixOp_fundamentalMatrix A hδ xStar 0 T
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hop ⊢
    exact (matVecRightCLM (ϕ 0)).integrable_comp hop
  have hint_s_fn := intervalIntegrable_kernelProj_left_int A hδ xStar hϕ hg hT
  have hint_sum : IntervalIntegrable (fun u ↦ delayedLVLinearPathOp A δ xStar
      (ODE.historySegment (duhamelCurve A δ xStar ϕ g) u) + g u) volume 0 T := by
    have hsum := (hint_mat_phi.add hint_s_fn).add hint_Fp
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hsum ⊢
    refine hsum.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
    have hu_mem : u ∈ Icc 0 T := ⟨hu.1.le, hu.2⟩
    have hFp_u : projPos g u + duhamelInitForcing A δ xStar (projInit hδ ϕ) u =
        duhamelInitForcing A δ xStar ϕ u + g u := by
      simp [projPos, max_eq_right hu_mem.1,
        duhamelInitForcing_projInit_eqOn A hδ xStar ϕ hu_mem.1, add_comm]
    change (matVec (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) u) (ϕ 0) +
        ∫ s in (0 : ℝ)..T, kernelProj A hδ xStar ϕ g u s) +
        (projPos g u + duhamelInitForcing A δ xStar (projInit hδ ϕ) u) = _
    rw [hFp_u]
    simpa only [add_assoc] using
      duhamel_integrand_eq_linearPathOp_on_Icc A hδ xStar hϕ hg hT hu_mem
  have hprim : ContinuousOn (fun t ↦ ϕ 0 + ∫ u in (0 : ℝ)..t, (delayedLVLinearPathOp A δ xStar
      (ODE.historySegment (duhamelCurve A δ xStar ϕ g) u) + g u)) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hint_sum left_mem_uIcc
    rw [uIcc_of_le hT] at h
    exact continuousOn_const.add h
  have hc_pos : ContinuousOn (duhamelCurve A δ xStar ϕ g) (Icc 0 T) :=
    hprim.congr fun t ht ↦ duhamelCurve_eq_integral A hδ xStar hϕ hg ht.1
  have hc_neg : ContinuousOn (duhamelCurve A δ xStar ϕ g) (Icc (-maxDelay δ) 0) :=
    hϕ.congr fun t ht ↦ duhamelCurve_eqOn_init A δ xStar ϕ g ht
  rw [← Icc_union_Icc_eq_Icc (neg_nonpos.mpr (maxDelay_nonneg hδ)) hT]
  exact hc_neg.union_of_isClosed hc_pos isClosed_Icc isClosed_Icc

/-- Forward continuity of `duhamelCurve` on $[-\delta_{\max}, \infty)$. -/
theorem continuousOn_duhamelCurve_Ici {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {ϕ g : ℝ → ι → ℝ}
    (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (duhamelCurve A δ xStar ϕ g) (Ici (-maxDelay δ)) := by
  intro t ht
  obtain ⟨T, hT0, htT, hlt⟩ : ∃ T : ℝ, 0 ≤ T ∧ t ∈ Icc (-maxDelay δ) T ∧ t < T :=
    ⟨max t 0 + 1, by positivity, ⟨ht, by linarith [le_max_left t 0]⟩,
      by linarith [le_max_left t 0]⟩
  have hc := continuousOn_duhamelCurve A hδ xStar hϕ hg hT0 t htT
  have hnhds : Icc (-maxDelay δ) T ∈ 𝓝[Ici (-maxDelay δ)] t :=
    mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hlt, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact hc.mono_of_mem_nhdsWithin hnhds

/-- The linearized delayed path operator is history-Lipschitz with constant
`linearOpCoeffBound A xStar`. -/
theorem isRetardedLipschitz_delayedLVLinearPathOp {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) :
    ODE.IsRetardedLipschitz (delayedLVLinearPathOp A δ xStar) (maxDelay δ)
      (linearOpCoeffBound A xStar) := by
  refine ⟨linearOpCoeffBound_nonneg A xStar, fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩
  have hsub : delayedLVLinearPathOp A δ xStar φ₁ - delayedLVLinearPathOp A δ xStar φ₂ =
      delayedLVLinearPathOp A δ xStar (φ₁ - φ₂) := by
    ext i
    simp [delayedLVLinearPathOp_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hsub]
  set M := ODE.historySupNorm (maxDelay δ) (φ₁ - φ₂)
  have hM : 0 ≤ M := ODE.historySupNorm_nonneg _ _
  have hC := linearOpCoeffBound_nonneg A xStar
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC hM)).mpr fun i ↦ ?_
  change |xStar i * ∑ j : ι, A i j * (φ₁ - φ₂) (-δ i j) j| ≤ _
  have hrow : |xStar i * ∑ j : ι, A i j * (φ₁ - φ₂) (-δ i j) j| ≤
      (∑ j : ι, |xStar i| * |A i j|) * M := by
    rw [abs_mul, Finset.sum_mul]
    calc |xStar i| * |∑ j : ι, A i j * (φ₁ - φ₂) (-δ i j) j|
        ≤ |xStar i| * ∑ j : ι, |A i j * (φ₁ - φ₂) (-δ i j) j| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ j : ι, |xStar i| * |A i j| * |(φ₁ - φ₂) (-δ i j) j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, mul_assoc]
      _ ≤ ∑ j : ι, |xStar i| * |A i j| * M := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (norm_le_pi_norm ((φ₁ - φ₂) (-δ i j)) j).trans
            (ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂) (neg_delay_mem_Icc hδ i j))
  have hsum : ∑ j : ι, |xStar i| * |A i j| ≤ linearOpCoeffBound A xStar :=
    Finset.single_le_sum (f := fun i' ↦ ∑ j : ι, |xStar i'| * |A i' j|)
      (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
  exact hrow.trans (mul_le_mul_of_nonneg_right hsum hM)

/-- **Duhamel representation (integral form)**: any continuous curve $u$ on $[-\delta_{\max}, T]$
agreeing with $\phi$ on $[-\delta_{\max}, 0]$ and solving the Volterra equation
$u(t) = \phi(0) + \int_0^t (\mathcal{L} u_s + g(s))\,ds$ on $[0, T]$ coincides with
`duhamelCurve A δ xStar ϕ g` on $[-\delta_{\max}, T]$. -/
theorem duhamel_representation {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {ϕ g u : ℝ → ι → ℝ}
    (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) (hu_init : EqOn u ϕ (Icc (-maxDelay δ) 0))
    (hu_cont : ContinuousOn u (Icc (-maxDelay δ) T))
    (hu_int : ∀ t ∈ Icc 0 T, u t = ϕ 0 + ∫ s in (0 : ℝ)..t,
      (delayedLVLinearPathOp A δ xStar (ODE.historySegment u s) + g s)) :
    EqOn u (duhamelCurve A δ xStar ϕ g) (Icc (-maxDelay δ) T) := by
  let z := duhamelCurve A δ xStar ϕ g
  let w := u - z
  have hL := isRetardedLipschitz_delayedLVLinearPathOp A hδ xStar
  have hz_cont := continuousOn_duhamelCurve A hδ xStar hϕ hg hT
  have hw_init : EqOn w 0 (Icc (-maxDelay δ) 0) := fun t ht ↦ by
    change u t - z t = 0
    dsimp only [z]
    rw [hu_init ht, duhamelCurve_eqOn_init A δ xStar ϕ g ht, sub_self]
  have hw_cont : ContinuousOn w (Icc (-maxDelay δ) T) := hu_cont.sub hz_cont
  have hw_int : ∀ t ∈ Icc 0 T, w t = (0 : ι → ℝ) + ∫ s in (0 : ℝ)..t,
      delayedLVLinearPathOp A δ xStar (ODE.historySegment w s) := by
    intro t ht
    have hsub : u t - z t = (ϕ 0 + ∫ s in (0 : ℝ)..t,
        (delayedLVLinearPathOp A δ xStar (ODE.historySegment u s) + g s)) -
        (ϕ 0 + ∫ s in (0 : ℝ)..t,
          (delayedLVLinearPathOp A δ xStar (ODE.historySegment z s) + g s)) := by
      rw [hu_int t ht]
      congr 1
      exact duhamelCurve_eq_integral A hδ xStar hϕ hg ht.1
    have hsub_Icc : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have hsub_Ici : uIcc 0 t ⊆ Ici 0 := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Ici_self
    have hLu : IntervalIntegrable
        (fun s ↦ delayedLVLinearPathOp A δ xStar (ODE.historySegment u s) + g s) volume 0 t :=
      (((hL.continuousOn_historySegment (maxDelay_nonneg hδ) hu_cont).mono hsub_Icc).add
        (hg.mono hsub_Ici)).intervalIntegrable
    have hLz : IntervalIntegrable
        (fun s ↦ delayedLVLinearPathOp A δ xStar (ODE.historySegment z s) + g s) volume 0 t :=
      (((hL.continuousOn_historySegment (maxDelay_nonneg hδ) hz_cont).mono hsub_Icc).add
        (hg.mono hsub_Ici)).intervalIntegrable
    have hdiff : ∀ s : ℝ,
        (delayedLVLinearPathOp A δ xStar (ODE.historySegment u s) + g s) -
          (delayedLVLinearPathOp A δ xStar (ODE.historySegment z s) + g s) =
        delayedLVLinearPathOp A δ xStar (ODE.historySegment w s) := by
      intro s
      ext i
      simp [w, delayedLVLinearPathOp_apply, ODE.historySegment_apply, mul_sub,
        Finset.sum_sub_distrib]
    change u t - z t = 0 + _
    rw [hsub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hLu hLz, zero_add]
    exact intervalIntegral.integral_congr fun s _ ↦ hdiff s
  obtain ⟨x₀, _, _, _, _, huniq⟩ := ODE.existsUnique_on_Icc_of_isRetardedLipschitz
    (maxDelay_nonneg hδ) hT hL (continuousOn_const (c := (0 : ι → ℝ)))
  have hw_eq := huniq w hw_init hw_cont hw_int
  have h0_eq : EqOn (0 : ℝ → ι → ℝ) x₀ (Icc (-maxDelay δ) T) :=
    huniq 0 (fun _ _ ↦ rfl) continuousOn_const fun t _ ↦ by
      have hz_op : (fun s : ℝ ↦ delayedLVLinearPathOp A δ xStar (ODE.historySegment 0 s)) = 0 := by
        ext s i
        simp [delayedLVLinearPathOp_apply, ODE.historySegment_apply]
      rw [hz_op]
      change (0 : ι → ℝ) = 0 + ∫ _ in (0 : ℝ)..t, (0 : ι → ℝ)
      rw [intervalIntegral.integral_zero, add_zero]
  intro t ht
  exact sub_eq_zero.mp ((hw_eq ht).trans (h0_eq ht).symm)

/-- **Duhamel representation (differential form)**: any continuous curve $u$ on
$[-\delta_{\max}, T]$ satisfying $\dot{u}(\tau) = \mathcal{L} u_\tau + g(\tau)$ within
$[0, T]$ coincides with `duhamelCurve A δ xStar ϕ g` on $[-\delta_{\max}, T]$. -/
theorem duhamel_representation_of_hasDerivWithinAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {ϕ g u : ℝ → ι → ℝ} (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0)) (hg : ContinuousOn g (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) (hu_init : EqOn u ϕ (Icc (-maxDelay δ) 0))
    (hu_cont : ContinuousOn u (Icc (-maxDelay δ) T))
    (hu_deriv : ∀ τ ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt u (delayedLVLinearPathOp A δ xStar (ODE.historySegment u τ) + g τ)
        (Icc 0 T) τ) :
    EqOn u (duhamelCurve A δ xStar ϕ g) (Icc (-maxDelay δ) T) := by
  refine duhamel_representation A hδ xStar hϕ hg hT hu_init hu_cont fun t ht ↦ ?_
  have hL := isRetardedLipschitz_delayedLVLinearPathOp A hδ xStar
  have hsub_Icc : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hsub_Ici : uIcc 0 t ⊆ Ici 0 := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Ici_self
  have hint : IntervalIntegrable
      (fun s ↦ delayedLVLinearPathOp A δ xStar (ODE.historySegment u s) + g s) volume 0 t :=
    (((hL.continuousOn_historySegment (maxDelay_nonneg hδ) hu_cont).mono hsub_Icc).add
      (hg.mono hsub_Ici)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hu_cont.mono ((Icc_subset_Icc_left (neg_nonpos.mpr (maxDelay_nonneg hδ))).trans
      (Icc_subset_Icc_right ht.2)))
    (fun s hs ↦ (hu_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
    hint
  have hu0 : u 0 = ϕ 0 := hu_init ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩
  rw [hftc, hu0]
  abel

/-- Homogeneous Duhamel constant
$C_{\mathrm{hom}} = |\iota| K (1 + C_{\mathcal{L}} \delta_{\max} e^{|\gamma| \delta_{\max}})$. -/
@[expose]
noncomputable def duhamelHomConst (ι : Type*) [Fintype ι] (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (xStar : ι → ℝ) (K γ : ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * K *
    (1 + linearOpCoeffBound A xStar * maxDelay δ * Real.exp (|γ| * maxDelay δ))

/-- **Exponential norm estimate for `duhamelCurve`**: any exponential bound
$\|Y(\tau)\| \le K e^{\gamma \tau}$ ($\tau \ge 0$, valid for $\gamma \in \mathbb{R}$ of any sign)
yields $\|z(\tau)\| \le C_{\mathrm{hom}} \|\phi\|_{\delta_{\max}} e^{\gamma \tau} +
|\iota| K \int_0^\tau e^{\gamma(\tau - s)} \|g(s)\|\,ds$ for all $\tau \ge 0$. -/
theorem norm_duhamelCurve_le_of_exp_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ)
    {ϕ g : ℝ → ι → ℝ} (hϕ : ContinuousOn ϕ (Icc (-maxDelay δ) 0))
    (hg : ContinuousOn g (Ici 0)) {K γ : ℝ} (hK : 0 ≤ K)
    (hY : ∀ τ ≥ (0 : ℝ), ‖fundamentalMatrix A δ xStar τ‖ ≤ K * Real.exp (γ * τ))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖duhamelCurve A δ xStar ϕ g t‖ ≤
      duhamelHomConst ι A δ xStar K γ * ODE.historySupNorm (maxDelay δ) ϕ * Real.exp (γ * t) +
        (Fintype.card ι : ℝ) * K *
          (∫ s in (0 : ℝ)..t, Real.exp (γ * (t - s)) * ‖g s‖) := by
  let M := ODE.historySupNorm (maxDelay δ) ϕ
  have hM : 0 ≤ M := ODE.historySupNorm_nonneg _ _
  have hφ0 : ‖ϕ 0‖ ≤ M :=
    ODE.norm_apply_le_historySupNorm hϕ ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩
  have hterm1 : ‖matVec (fundamentalMatrix A δ xStar t) (ϕ 0)‖ ≤
      (Fintype.card ι : ℝ) * K * M * Real.exp (γ * t) := by
    calc ‖matVec (fundamentalMatrix A δ xStar t) (ϕ 0)‖
        ≤ (Fintype.card ι : ℝ) * ‖fundamentalMatrix A δ xStar t‖ * ‖ϕ 0‖ :=
          norm_matVec_le _ _
      _ ≤ (Fintype.card ι : ℝ) * (K * Real.exp (γ * t)) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hY t ht) (Nat.cast_nonneg _))
            hφ0 (norm_nonneg _) (by positivity)
      _ = (Fintype.card ι : ℝ) * K * M * Real.exp (γ * t) := by ring
  have hint_g : IntervalIntegrable
      (fun s ↦ matVec (fundamentalMatrix A δ xStar (t - s)) (g s)) volume 0 t := by
    simpa only [duhamelInitForcing_zero, add_zero] using
      intervalIntegrable_fundMat_mul_forcing A hδ xStar (ϕ := (0 : ℝ → ι → ℝ)) continuousOn_const
        hg ht
  have hint_h0 : IntervalIntegrable
      (fun s ↦ matVec (fundamentalMatrix A δ xStar (t - s))
        (duhamelInitForcing A δ xStar ϕ s)) volume 0 t := by
    simpa only [Pi.zero_apply, zero_add] using
      intervalIntegrable_fundMat_mul_forcing A hδ xStar hϕ (g := (0 : ℝ → ι → ℝ))
        continuousOn_const ht
  have hsplit_int : ∫ s in (0 : ℝ)..t, matVec (fundamentalMatrix A δ xStar (t - s))
        (g s + duhamelInitForcing A δ xStar ϕ s) =
      (∫ s in (0 : ℝ)..t, matVec (fundamentalMatrix A δ xStar (t - s)) (g s)) +
        ∫ s in (0 : ℝ)..t,
          matVec (fundamentalMatrix A δ xStar (t - s)) (duhamelInitForcing A δ xStar ϕ s) := by
    rw [← intervalIntegral.integral_add hint_g hint_h0]
    refine intervalIntegral.integral_congr fun s _ ↦ matVec_add_right _ _ _
  have hterm_g : ‖∫ s in (0 : ℝ)..t, matVec (fundamentalMatrix A δ xStar (t - s)) (g s)‖ ≤
      (Fintype.card ι : ℝ) * K * (∫ s in (0 : ℝ)..t, Real.exp (γ * (t - s)) * ‖g s‖) := by
    have hcont_r : ContinuousOn (fun s ↦ (Fintype.card ι : ℝ) * K *
        (Real.exp (γ * (t - s)) * ‖g s‖)) (Icc 0 t) :=
      continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).mul
        ((hg.mono Icc_subset_Ici_self).norm))
    calc ‖∫ s in (0 : ℝ)..t, matVec (fundamentalMatrix A δ xStar (t - s)) (g s)‖
        ≤ ∫ s in (0 : ℝ)..t, ‖matVec (fundamentalMatrix A δ xStar (t - s)) (g s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t, (Fintype.card ι : ℝ) * K * (Real.exp (γ * (t - s)) * ‖g s‖) := by
          have hint_r : IntervalIntegrable (fun s ↦ (Fintype.card ι : ℝ) * K *
              (Real.exp (γ * (t - s)) * ‖g s‖)) volume 0 t :=
            ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hcont_r)
          refine intervalIntegral.integral_mono_on ht hint_g.norm hint_r fun s hs ↦ ?_
          calc ‖matVec (fundamentalMatrix A δ xStar (t - s)) (g s)‖
              ≤ (Fintype.card ι : ℝ) * ‖fundamentalMatrix A δ xStar (t - s)‖ * ‖g s‖ :=
                norm_matVec_le _ _
            _ ≤ (Fintype.card ι : ℝ) * (K * Real.exp (γ * (t - s))) * ‖g s‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hY (t - s) (sub_nonneg.mpr hs.2))
                    (Nat.cast_nonneg _))
                  (norm_nonneg _)
            _ = (Fintype.card ι : ℝ) * K * (Real.exp (γ * (t - s)) * ‖g s‖) := by ring
      _ = (Fintype.card ι : ℝ) * K * (∫ s in (0 : ℝ)..t, Real.exp (γ * (t - s)) * ‖g s‖) :=
          intervalIntegral.integral_const_mul _ _
  have hterm_h0 : ‖∫ s in (0 : ℝ)..t,
        matVec (fundamentalMatrix A δ xStar (t - s)) (duhamelInitForcing A δ xStar ϕ s)‖ ≤
      (Fintype.card ι : ℝ) * K * linearOpCoeffBound A xStar * maxDelay δ *
        Real.exp (|γ| * maxDelay δ) * M * Real.exp (γ * t) := by
    let T₀ := min t (maxDelay δ)
    have hT₀0 : 0 ≤ T₀ := le_min ht (maxDelay_nonneg hδ)
    have hT₀t : T₀ ≤ t := min_le_left t (maxDelay δ)
    have hT₀d : T₀ ≤ maxDelay δ := min_le_right t (maxDelay δ)
    have hsub1 : uIcc 0 T₀ ⊆ uIcc 0 t := by
      rw [uIcc_of_le hT₀0, uIcc_of_le ht]; exact Icc_subset_Icc_right hT₀t
    have hsub2 : uIcc T₀ t ⊆ uIcc 0 t := by
      rw [uIcc_of_le hT₀t, uIcc_of_le ht]; exact Icc_subset_Icc_left hT₀0
    have h1 := hint_h0.mono_set hsub1
    have h2 := hint_h0.mono_set hsub2
    have htail0 : ∫ s in T₀..t,
        matVec (fundamentalMatrix A δ xStar (t - s)) (duhamelInitForcing A δ xStar ϕ s) = 0 := by
      rw [intervalIntegral.integral_of_le hT₀t]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hs_d : maxDelay δ ≤ s := by
        by_contra hlt
        push Not at hlt
        have : t ≤ maxDelay δ := by
          by_contra htd
          push Not at htd
          have : T₀ = maxDelay δ := min_eq_right htd.le
          linarith [hs.1]
        have : T₀ = t := min_eq_left this
        linarith [hs.1, hs.2]
      simp [duhamelInitForcing_eq_zero_of_le A δ xStar ϕ hs_d]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, htail0, add_zero]
    have hconst_le : ∀ s ∈ uIoc 0 T₀,
        ‖matVec (fundamentalMatrix A δ xStar (t - s)) (duhamelInitForcing A δ xStar ϕ s)‖ ≤
          (Fintype.card ι : ℝ) * K * linearOpCoeffBound A xStar *
            Real.exp (|γ| * maxDelay δ) * M * Real.exp (γ * t) := by
      intro s hs
      rw [uIoc_of_le hT₀0] at hs
      have hts : 0 ≤ t - s := by linarith [hs.2, hT₀t]
      have hneg_gs : -γ * s ≤ |γ| * maxDelay δ := by
        calc -γ * s ≤ |-γ * s| := le_abs_self _
          _ = |γ| * s := by rw [abs_mul, abs_neg, abs_of_pos hs.1]
          _ ≤ |γ| * maxDelay δ := mul_le_mul_of_nonneg_left (hs.2.trans hT₀d) (abs_nonneg γ)
      have hexp_split : Real.exp (γ * (t - s)) ≤
          Real.exp (|γ| * maxDelay δ) * Real.exp (γ * t) := by
        rw [show γ * (t - s) = -γ * s + γ * t by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hneg_gs) (Real.exp_nonneg _)
      calc ‖matVec (fundamentalMatrix A δ xStar (t - s)) (duhamelInitForcing A δ xStar ϕ s)‖
          ≤ (Fintype.card ι : ℝ) * ‖fundamentalMatrix A δ xStar (t - s)‖ *
              ‖duhamelInitForcing A δ xStar ϕ s‖ := norm_matVec_le _ _
        _ ≤ (Fintype.card ι : ℝ) * (K * Real.exp (γ * (t - s))) *
              (linearOpCoeffBound A xStar * M) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hY (t - s) hts) (Nat.cast_nonneg _))
              (norm_duhamelInitForcing_le A xStar hϕ hs.1.le) (norm_nonneg _) (by positivity)
        _ ≤ (Fintype.card ι : ℝ) * (K * (Real.exp (|γ| * maxDelay δ) * Real.exp (γ * t))) *
              (linearOpCoeffBound A xStar * M) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split hK)
                (Nat.cast_nonneg _))
              (mul_nonneg (linearOpCoeffBound_nonneg A xStar) hM)
        _ = (Fintype.card ι : ℝ) * K * linearOpCoeffBound A xStar *
              Real.exp (|γ| * maxDelay δ) * M * Real.exp (γ * t) := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hconst_le).trans ?_
    rw [sub_zero, abs_of_nonneg hT₀0]
    have hnn : 0 ≤ (Fintype.card ι : ℝ) * K * linearOpCoeffBound A xStar *
        Real.exp (|γ| * maxDelay δ) * M * Real.exp (γ * t) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK)
        (linearOpCoeffBound_nonneg A xStar)) (Real.exp_nonneg _)) hM) (Real.exp_nonneg _)
    calc ((Fintype.card ι : ℝ) * K * linearOpCoeffBound A xStar *
            Real.exp (|γ| * maxDelay δ) * M * Real.exp (γ * t)) * T₀
        ≤ ((Fintype.card ι : ℝ) * K * linearOpCoeffBound A xStar *
            Real.exp (|γ| * maxDelay δ) * M * Real.exp (γ * t)) * maxDelay δ :=
          mul_le_mul_of_nonneg_left hT₀d hnn
      _ = (Fintype.card ι : ℝ) * K * linearOpCoeffBound A xStar * maxDelay δ *
            Real.exp (|γ| * maxDelay δ) * M * Real.exp (γ * t) := by ring
  have hz_eq : duhamelCurve A δ xStar ϕ g t =
      matVec (fundamentalMatrix A δ xStar t) (ϕ 0) +
        ((∫ s in (0 : ℝ)..t, matVec (fundamentalMatrix A δ xStar (t - s)) (g s)) +
          ∫ s in (0 : ℝ)..t,
            matVec (fundamentalMatrix A δ xStar (t - s)) (duhamelInitForcing A δ xStar ϕ s)) := by
    rw [duhamelCurve, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht), hsplit_int]
  rw [hz_eq]
  calc ‖matVec (fundamentalMatrix A δ xStar t) (ϕ 0) +
          ((∫ s in (0 : ℝ)..t, matVec (fundamentalMatrix A δ xStar (t - s)) (g s)) +
            ∫ s in (0 : ℝ)..t, matVec (fundamentalMatrix A δ xStar (t - s))
              (duhamelInitForcing A δ xStar ϕ s))‖
      ≤ ‖matVec (fundamentalMatrix A δ xStar t) (ϕ 0)‖ +
          (‖∫ s in (0 : ℝ)..t, matVec (fundamentalMatrix A δ xStar (t - s)) (g s)‖ +
            ‖∫ s in (0 : ℝ)..t, matVec (fundamentalMatrix A δ xStar (t - s))
              (duhamelInitForcing A δ xStar ϕ s)‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ (Fintype.card ι : ℝ) * K * M * Real.exp (γ * t) +
          ((Fintype.card ι : ℝ) * K * (∫ s in (0 : ℝ)..t, Real.exp (γ * (t - s)) * ‖g s‖) +
            (Fintype.card ι : ℝ) * K * linearOpCoeffBound A xStar * maxDelay δ *
              Real.exp (|γ| * maxDelay δ) * M * Real.exp (γ * t)) :=
        add_le_add hterm1 (add_le_add hterm_g hterm_h0)
    _ = duhamelHomConst ι A δ xStar K γ * M * Real.exp (γ * t) +
          (Fintype.card ι : ℝ) * K * (∫ s in (0 : ℝ)..t, Real.exp (γ * (t - s)) * ‖g s‖) := by
        dsimp [duhamelHomConst]
        ring

end Duhamel

end Papers.arxiv_2606_20685
