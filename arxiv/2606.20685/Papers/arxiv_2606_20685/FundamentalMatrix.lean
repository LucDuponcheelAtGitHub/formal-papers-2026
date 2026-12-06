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

public import Papers.arxiv_2606_20685.Linearization

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fundamental Matrix of the Linearized Delayed GLV System

Constructs the fundamental matrix solution $Y(\tau)$ of the linearized delayed Lotka–Volterra
system $\dot{u}(\tau) = \mathcal{L} u_\tau$ via exponentially weighted Picard iteration, and
proves continuity, measurability, the Volterra integral equation
$Y(\tau) = I + \int_0^\tau (\mathcal{L} Y_\sigma)\,d\sigma$, and the global exponential growth
bound $\|Y(\tau)\| \le 2 e^{\sigma_{\mathrm{pic}} \tau}$.

## Main declarations

* `Papers.arxiv_2606_20685.delayedLVMatrixOp`,
  `Papers.arxiv_2606_20685.idKernel`,
  `Papers.arxiv_2606_20685.linearOpCoeffBound`,
  `Papers.arxiv_2606_20685.picardRate`,
  `Papers.arxiv_2606_20685.fundamentalMatrix`,
  `Papers.arxiv_2606_20685.fundamentalMatrix_of_neg`,
  `Papers.arxiv_2606_20685.fundamentalMatrix_zero`,
  `Papers.arxiv_2606_20685.norm_fundamentalMatrix_le`,
  `Papers.arxiv_2606_20685.norm_fundamentalMatrix_le_of_le`,
  `Papers.arxiv_2606_20685.continuousOn_fundamentalMatrix`,
  `Papers.arxiv_2606_20685.measurable_fundamentalMatrix`,
  `Papers.arxiv_2606_20685.fundamentalMatrix_eq_integral`.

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

/-! ### 1. Matrix Delay Operator and Exponentially Weighted Picard Iteration -/

section FundamentalMatrix

/-- Matrix-valued delayed linear action
$(\mathcal{L} Z(\cdot))_{ij}(s) = x_i^\ast \sum_k a_{ik} Z_{kj}(s - \delta_{ik})$
represented on `ι → ι → ℝ`. -/
@[expose]
def delayedLVMatrixOp {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (xStar : ι → ℝ) (Z : ℝ → ι → ι → ℝ) (s : ℝ) : ι → ι → ℝ :=
  fun i j ↦ xStar i * ∑ k : ι, A i k * Z (s - δ i k) k j

/-- Entrywise evaluation of `delayedLVMatrixOp`. -/
@[simp, grind =]
theorem delayedLVMatrixOp_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (xStar : ι → ℝ) (Z : ℝ → ι → ι → ℝ) (s : ℝ) (i j : ι) :
    delayedLVMatrixOp A δ xStar Z s i j = xStar i * ∑ k : ι, A i k * Z (s - δ i k) k j := rfl

/-- Identity kernel on `ι → ι → ℝ`. -/
@[expose]
def idKernel {ι : Type*} [DecidableEq ι] : ι → ι → ℝ :=
  fun i j ↦ if i = j then 1 else 0

/-- Entrywise evaluation of `idKernel`. -/
@[simp, grind =]
theorem idKernel_apply {ι : Type*} [DecidableEq ι] (i j : ι) :
    idKernel i j = if i = j then (1 : ℝ) else 0 := rfl

/-- Total $L^1$ coefficient bound $C_{\mathcal{L}} = \sum_{i,k} |x_i^\ast| |a_{ik}|$. -/
@[expose]
def linearOpCoeffBound {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (xStar : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ k : ι, |xStar i| * |A i k|

/-- Exponential weight rate $\sigma_{\mathrm{pic}} = 2 C_{\mathcal{L}} + 2 > 0$ ensuring Picard
contraction factor $1/2$ globally on $[0, \infty)$. -/
@[expose]
def picardRate {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (xStar : ι → ℝ) : ℝ :=
  2 * linearOpCoeffBound A xStar + 2

/-- Nonnegativity of `linearOpCoeffBound`. -/
theorem linearOpCoeffBound_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (xStar : ι → ℝ) :
    0 ≤ linearOpCoeffBound A xStar :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Strict positivity of `picardRate`. -/
theorem picardRate_pos {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (xStar : ι → ℝ) :
    0 < picardRate A xStar := by
  have h := linearOpCoeffBound_nonneg A xStar
  dsimp [picardRate]
  linarith

private lemma linearOpCoeffBound_mul_two_le_picardRate {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (xStar : ι → ℝ) :
    2 * linearOpCoeffBound A xStar ≤ picardRate A xStar := by
  dsimp [picardRate]
  linarith

private lemma delayedLVMatrixOp_sub {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (xStar : ι → ℝ) (Z₁ Z₂ : ℝ → ι → ι → ℝ) (s : ℝ) :
    delayedLVMatrixOp A δ xStar Z₁ s - delayedLVMatrixOp A δ xStar Z₂ s =
      delayedLVMatrixOp A δ xStar (fun t ↦ Z₁ t - Z₂ t) s := by
  ext i j
  simp [delayedLVMatrixOp_apply, mul_sub, Finset.sum_sub_distrib]

private lemma norm_entry_le_mat_norm {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (i j : ι) :
    |M i j| ≤ ‖M‖ :=
  (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)

private lemma norm_delayedLVMatrixOp_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) {Z : ℝ → ι → ι → ℝ}
    {M : ℝ} (hM : 0 ≤ M) {s : ℝ} (hZ : ∀ i k j : ι, |Z (s - δ i k) k j| ≤ M) :
    ‖delayedLVMatrixOp A δ xStar Z s‖ ≤ linearOpCoeffBound A xStar * M := by
  have hC := linearOpCoeffBound_nonneg A xStar
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC hM)).mpr fun i ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC hM)).mpr fun j ↦ ?_
  change |xStar i * ∑ k : ι, A i k * Z (s - δ i k) k j| ≤ _
  have hrow : |xStar i * ∑ k : ι, A i k * Z (s - δ i k) k j| ≤
      (∑ k : ι, |xStar i| * |A i k|) * M := by
    rw [abs_mul, Finset.sum_mul]
    calc |xStar i| * |∑ k : ι, A i k * Z (s - δ i k) k j|
        ≤ |xStar i| * ∑ k : ι, |A i k * Z (s - δ i k) k j| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ k : ι, |xStar i| * |A i k| * |Z (s - δ i k) k j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, mul_assoc]
      _ ≤ ∑ k : ι, |xStar i| * |A i k| * M := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hZ i k j) (by positivity)
  have hsum : ∑ k : ι, |xStar i| * |A i k| ≤ linearOpCoeffBound A xStar :=
    Finset.single_le_sum (f := fun i' ↦ ∑ k : ι, |xStar i'| * |A i' k|)
      (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
  exact hrow.trans (mul_le_mul_of_nonneg_right hsum hM)

private lemma intervalIntegrable_piecewise_zero_of_le {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg_neg : ∀ t < (0 : ℝ), g t = 0)
    (hg_cont : ContinuousOn g (Ici 0)) (d : ℝ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ g (s - d)) volume a b := by
  have hshift : ∀ p q : ℝ, d ≤ p → p ≤ q →
      IntervalIntegrable (fun s ↦ g (s - d)) volume p q := by
    intro p q hdp hpq
    have hc : ContinuousOn (fun s ↦ g (s - d)) (uIcc p q) := by
      rw [uIcc_of_le hpq]
      exact hg_cont.comp (continuousOn_id.sub continuousOn_const)
        fun s hs ↦ by simpa only [mem_Ici] using sub_nonneg.mpr (hdp.trans hs.1)
    exact hc.intervalIntegrable
  have hzero : ∀ p q : ℝ, q ≤ d → p ≤ q →
      IntervalIntegrable (fun s ↦ g (s - d)) volume p q := by
    intro p q hqd hpq
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
    refine Integrable.congr (integrableOn_zero (μ := volume) (s := Ioc p q)) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    have hne_ae : ∀ᵐ s ∂volume, s ≠ d := ae_iff.mpr (by simp)
    filter_upwards [hne_ae] with s hne hs
    exact (hg_neg (s - d) (sub_neg.mpr (lt_of_le_of_ne (hs.2.trans hqd) hne))).symm
  rcases le_or_gt b d with hbd | hdb
  · exact hzero a b hbd hab
  · rcases le_or_gt d a with hda | had
    · exact hshift a b hda hab
    · exact (hzero a d le_rfl had.le).trans (hshift d b le_rfl hdb.le)

private lemma intervalIntegrable_of_continuousOn_Ici_neg_zero {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg_neg : ∀ t < (0 : ℝ), g t = 0)
    (hg_cont : ContinuousOn g (Ici 0)) (d a b : ℝ) :
    IntervalIntegrable (fun s ↦ g (s - d)) volume a b := by
  rcases le_total a b with hab | hba
  · exact intervalIntegrable_piecewise_zero_of_le hg_neg hg_cont d hab
  · exact (intervalIntegrable_piecewise_zero_of_le hg_neg hg_cont d hba).symm

private lemma intervalIntegrable_delayedLVMatrixOp {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ) (xStar : ι → ℝ) {Z : ℝ → ι → ι → ℝ}
    (hZ_neg : ∀ t < (0 : ℝ), Z t = 0) (hZ_cont : ContinuousOn Z (Ici 0)) (a b : ℝ) :
    IntervalIntegrable (delayedLVMatrixOp A δ xStar Z) volume a b := by
  classical
  have hZ_coord : ∀ k j : ι, ContinuousOn (fun t ↦ Z t k j) (Ici 0) := fun k j t ht ↦
    (continuous_apply j).continuousAt.comp_continuousWithinAt
      ((continuous_apply k).continuousAt.comp_continuousWithinAt (hZ_cont t ht))
  have hZ_neg_coord : ∀ k j : ι, ∀ t < (0 : ℝ), Z t k j = 0 := fun k j t ht ↦ by
    simp [hZ_neg t ht]
  let e : ι → ι → (ι → ι → ℝ) := fun i j r c ↦ if r = i ∧ c = j then 1 else 0
  have hdecomp : delayedLVMatrixOp A δ xStar Z =
      ∑ i : ι, ∑ j : ι, fun s ↦ delayedLVMatrixOp A δ xStar Z s i j • e i j := by
    ext s r c
    have hinner : ∀ i : ι, ∑ j : ι, (delayedLVMatrixOp A δ xStar Z s i j • e i j) r c =
        if r = i then delayedLVMatrixOp A δ xStar Z s i c else 0 := fun i ↦ by
      by_cases hri : r = i <;> simp [e, hri]
    simp only [Finset.sum_apply, hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hdecomp]
  refine IntervalIntegrable.sum (Finset.univ : Finset ι) fun i _ ↦ ?_
  refine IntervalIntegrable.sum (Finset.univ : Finset ι) fun j _ ↦ ?_
  have hsc : IntervalIntegrable (fun s ↦ delayedLVMatrixOp A δ xStar Z s i j) volume a b := by
    have hsum_fn : (fun s ↦ delayedLVMatrixOp A δ xStar Z s i j) =
        fun s ↦ xStar i * ∑ k : ι, A i k * Z (s - δ i k) k j := rfl
    rw [hsum_fn]
    refine IntervalIntegrable.const_mul ?_ (xStar i)
    have hsum_eq : (fun s ↦ ∑ k : ι, A i k * Z (s - δ i k) k j) =
        ∑ k : ι, fun s ↦ A i k * Z (s - δ i k) k j := by
      ext s
      simp only [Finset.sum_apply]
    rw [hsum_eq]
    refine IntervalIntegrable.sum (Finset.univ : Finset ι) fun k _ ↦ ?_
    exact (intervalIntegrable_of_continuousOn_Ici_neg_zero (hZ_neg_coord k j) (hZ_coord k j)
      (δ i k) a b).const_mul (A i k)
  exact IntervalIntegrable.smul_continuousOn hsc continuousOn_const

private lemma integral_exp_mul {σ t : ℝ} (hσ : 0 < σ) :
    ∫ s in (0 : ℝ)..t, Real.exp (σ * s) = (Real.exp (σ * t) - 1) / σ := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp hσ.ne', mul_zero, integral_exp,
    Real.exp_zero, smul_eq_mul, div_eq_inv_mul]

private lemma summable_half_pow_mul (C : ℝ) :
    Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * C := by
  have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * C) =
      fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * C := by
    ext n
    rw [pow_succ']
  rw [h]
  exact ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 2 : ℝ)).mul_right C

private lemma tsum_half_pow_mul (n : ℕ) (C : ℝ) :
    ∑' m : ℕ, (1 / 2 : ℝ) ^ (n + m + 1) * C = (1 / 2 : ℝ) ^ n * C := by
  have h : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (n + m + 1) * C) =
      fun m : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ m) * C := by
    ext m
    rw [pow_add, pow_add]
    ring
  rw [h, tsum_mul_right, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ']
  ring

private noncomputable def picardIter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ) (xStar : ι → ℝ) : ℕ → ℝ → ι → ι → ℝ
  | 0, t => if t < 0 then 0 else idKernel
  | n + 1, t =>
      if t < 0 then 0
      else idKernel +
        ∫ s in (0 : ℝ)..t, delayedLVMatrixOp A δ xStar (picardIter A δ xStar n) s

private lemma picardIter_of_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (n : ℕ) {t : ℝ} (ht : t < 0) :
    picardIter A δ xStar n t = 0 := by
  cases n <;> simp [picardIter, ht]

private lemma picardIter_of_nonneg_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    picardIter A δ xStar (n + 1) t = idKernel +
      ∫ s in (0 : ℝ)..t, delayedLVMatrixOp A δ xStar (picardIter A δ xStar n) s := by
  simp [picardIter, not_lt.mpr ht]

private lemma picardIter_zero_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (n : ℕ) :
    picardIter A δ xStar n 0 = idKernel := by
  cases n <;> simp [picardIter]

private lemma continuousOn_picardIter {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) :
    ∀ n : ℕ, ContinuousOn (picardIter A δ xStar n) (Ici 0)
  | 0 => (continuousOn_const (c := idKernel)).congr fun t ht ↦ by
      simp [picardIter, not_lt.mpr (mem_Ici.mp ht)]
  | n + 1 => by
      have ih := continuousOn_picardIter A δ xStar n
      intro t ht
      obtain ⟨T, htT, hlt⟩ : ∃ T : ℝ, t ∈ Icc (0 : ℝ) T ∧ t < T :=
        ⟨t + 1, ⟨ht, by linarith⟩, by linarith⟩
      have hT0 : 0 ≤ T := htT.1.trans htT.2
      have hint := intervalIntegrable_delayedLVMatrixOp A δ xStar
        (fun _ hs ↦ picardIter_of_neg A δ xStar n hs) ih 0 T
      have hprim : ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s,
          delayedLVMatrixOp A δ xStar (picardIter A δ xStar n) u) (Icc 0 T) := by
        have h := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
        rw [uIcc_of_le hT0] at h
        exact h
      have hc : ContinuousOn
          (fun s ↦ idKernel +
            ∫ u in (0 : ℝ)..s, delayedLVMatrixOp A δ xStar (picardIter A δ xStar n) u)
          (Icc 0 T) := continuousOn_const.add hprim
      have hc_eq : ContinuousOn (picardIter A δ xStar (n + 1)) (Icc 0 T) :=
        hc.congr fun s hs ↦ picardIter_of_nonneg_succ A δ xStar n hs.1
      have hnhds : Icc (0 : ℝ) T ∈ 𝓝[Ici (0 : ℝ)] t :=
        mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hlt, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩
      exact (hc_eq t htT).mono_of_mem_nhdsWithin hnhds

private lemma norm_picardIter_zero_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) (t : ℝ) :
    ‖picardIter A δ xStar 0 t‖ ≤ 1 := by
  by_cases ht : t < 0
  · simp [picardIter_of_neg A δ xStar 0 ht]
  · simp only [picardIter, ht, ↓reduceIte]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
    simp [idKernel]
    split_ifs <;> norm_num

private lemma norm_picardIter_succ_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) :
    ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      ‖picardIter A δ xStar (n + 1) t - picardIter A δ xStar n t‖ ≤
        (1 / 2 : ℝ) ^ (n + 1) * Real.exp (picardRate A xStar * t) := by
  let σ : ℝ := picardRate A xStar
  have hσ_pos : 0 < σ := picardRate_pos A xStar
  have hC_le : linearOpCoeffBound A xStar ≤ (1 / 2 : ℝ) * σ := by
    linarith [linearOpCoeffBound_mul_two_le_picardRate A xStar]
  intro n
  induction n with
  | zero =>
      intro t ht
      rw [picardIter_of_nonneg_succ A δ xStar 0 ht]
      simp only [picardIter, not_lt.mpr ht, ↓reduceIte, add_sub_cancel_left]
      have hM : ∀ s ∈ Icc (0 : ℝ) t,
          ‖delayedLVMatrixOp A δ xStar (picardIter A δ xStar 0) s‖ ≤
            linearOpCoeffBound A xStar * Real.exp (σ * s) := fun s hs ↦ by
        refine (norm_delayedLVMatrixOp_le A δ xStar (Real.exp_pos _).le fun i k j ↦ ?_).trans
          (mul_le_mul_of_nonneg_left le_rfl (linearOpCoeffBound_nonneg A xStar))
        have hn := (norm_entry_le_mat_norm (picardIter A δ xStar 0 (s - δ i k)) k j).trans
          (norm_picardIter_zero_le A δ xStar (s - δ i k))
        exact hn.trans (Real.one_le_exp (mul_nonneg hσ_pos.le hs.1))
      have hint : IntervalIntegrable (delayedLVMatrixOp A δ xStar (picardIter A δ xStar 0))
          volume 0 t := intervalIntegrable_delayedLVMatrixOp A δ xStar
        (fun _ hs ↦ picardIter_of_neg A δ xStar 0 hs)
        (continuousOn_picardIter A δ xStar 0) 0 t
      have hquot : 0 ≤ (Real.exp (σ * t) - 1) / σ :=
        div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hσ_pos.le ht))) hσ_pos.le
      calc ‖∫ s in (0 : ℝ)..t, delayedLVMatrixOp A δ xStar (picardIter A δ xStar 0) s‖
          ≤ ∫ s in (0 : ℝ)..t, ‖delayedLVMatrixOp A δ xStar (picardIter A δ xStar 0) s‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht
        _ ≤ ∫ s in (0 : ℝ)..t, linearOpCoeffBound A xStar * Real.exp (σ * s) :=
            intervalIntegral.integral_mono_on ht hint.norm
              (Continuous.intervalIntegrable (by fun_prop) 0 t) hM
        _ = linearOpCoeffBound A xStar * ((Real.exp (σ * t) - 1) / σ) := by
            rw [intervalIntegral.integral_const_mul, integral_exp_mul hσ_pos]
        _ ≤ ((1 / 2 : ℝ) * σ) * (Real.exp (σ * t) / σ) := by
            refine mul_le_mul hC_le ?_ hquot (by positivity)
            exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (σ * t)]) hσ_pos.le
        _ = (1 / 2 : ℝ) ^ (0 + 1) * Real.exp (picardRate A xStar * t) := by
            rw [pow_one]
            calc ((1 / 2 : ℝ) * σ) * (Real.exp (σ * t) / σ)
                = (1 / 2 : ℝ) * Real.exp (σ * t) := by field_simp [hσ_pos.ne']
              _ = (1 / 2 : ℝ) * Real.exp (picardRate A xStar * t) := rfl
  | succ n ih =>
      intro t ht
      rw [picardIter_of_nonneg_succ A δ xStar (n + 1) ht,
        picardIter_of_nonneg_succ A δ xStar n ht, add_sub_add_left_eq_sub]
      have hi1 := intervalIntegrable_delayedLVMatrixOp A δ xStar
        (fun _ hs ↦ picardIter_of_neg A δ xStar (n + 1) hs)
        (continuousOn_picardIter A δ xStar (n + 1)) 0 t
      have hi0 := intervalIntegrable_delayedLVMatrixOp A δ xStar
        (fun _ hs ↦ picardIter_of_neg A δ xStar n hs)
        (continuousOn_picardIter A δ xStar n) 0 t
      rw [← intervalIntegral.integral_sub hi1 hi0]
      have hM : ∀ s ∈ Icc (0 : ℝ) t,
          ‖delayedLVMatrixOp A δ xStar (picardIter A δ xStar (n + 1)) s -
            delayedLVMatrixOp A δ xStar (picardIter A δ xStar n) s‖ ≤
            linearOpCoeffBound A xStar * ((1 / 2 : ℝ) ^ (n + 1) * Real.exp (σ * s)) :=
        fun s hs ↦ by
          rw [delayedLVMatrixOp_sub]
          refine norm_delayedLVMatrixOp_le A δ xStar (by positivity) fun i k j ↦ ?_
          by_cases hneg : s - δ i k < 0
          · simp only [Pi.sub_apply, picardIter_of_neg A δ xStar (n + 1) hneg,
              picardIter_of_neg A δ xStar n hneg, sub_self, abs_zero]
            positivity
          · have hge : 0 ≤ s - δ i k := not_lt.mp hneg
            have hnorm := (norm_entry_le_mat_norm
              (picardIter A δ xStar (n + 1) (s - δ i k) - picardIter A δ xStar n (s - δ i k))
              k j).trans (ih (s - δ i k) hge)
            have hexp : Real.exp (σ * (s - δ i k)) ≤ Real.exp (σ * s) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hδ i k]) hσ_pos.le)
            exact hnorm.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      have hquot : 0 ≤ (Real.exp (σ * t) - 1) / σ :=
        div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hσ_pos.le ht))) hσ_pos.le
      calc ‖∫ s in (0 : ℝ)..t,
              (delayedLVMatrixOp A δ xStar (picardIter A δ xStar (n + 1)) s -
                delayedLVMatrixOp A δ xStar (picardIter A δ xStar n) s)‖
          ≤ ∫ s in (0 : ℝ)..t,
              ‖delayedLVMatrixOp A δ xStar (picardIter A δ xStar (n + 1)) s -
                delayedLVMatrixOp A δ xStar (picardIter A δ xStar n) s‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht
        _ ≤ ∫ s in (0 : ℝ)..t,
              linearOpCoeffBound A xStar * ((1 / 2 : ℝ) ^ (n + 1) * Real.exp (σ * s)) :=
            intervalIntegral.integral_mono_on ht (hi1.sub hi0).norm
              (Continuous.intervalIntegrable (by fun_prop) 0 t) hM
        _ = (linearOpCoeffBound A xStar * (1 / 2 : ℝ) ^ (n + 1)) *
              ((Real.exp (σ * t) - 1) / σ) := by
            rw [show (fun s ↦ linearOpCoeffBound A xStar * ((1 / 2 : ℝ) ^ (n + 1) *
                Real.exp (σ * s))) = fun s ↦ (linearOpCoeffBound A xStar *
                (1 / 2 : ℝ) ^ (n + 1)) * Real.exp (σ * s) by ext s; ring,
              intervalIntegral.integral_const_mul, integral_exp_mul hσ_pos]
        _ ≤ ((1 / 2 : ℝ) * σ * (1 / 2 : ℝ) ^ (n + 1)) * (Real.exp (σ * t) / σ) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hC_le (by positivity))
              (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (σ * t)]) hσ_pos.le)
              hquot (by positivity)
        _ = ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) * Real.exp (σ * t) := by
            field_simp [hσ_pos.ne']
        _ = (1 / 2 : ℝ) ^ (n + 2) * Real.exp (picardRate A xStar * t) := by
            rw [← pow_succ']

/-- Fundamental matrix $Y(\tau)$ of the linearized delayed generalized Lotka–Volterra system
$\dot{u}(\tau) = \mathcal{L} u_\tau$, vanishing for $\tau < 0$ and solving
$Y(\tau) = I + \int_0^\tau (\mathcal{L} Y_\sigma)\,d\sigma$ for $\tau \ge 0$. -/
noncomputable def fundamentalMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ) (xStar : ι → ℝ) (t : ℝ) : ι → ι → ℝ :=
  if t < 0 then 0
  else picardIter A δ xStar 0 t +
    ∑' n : ℕ, (picardIter A δ xStar (n + 1) t - picardIter A δ xStar n t)

/-- On $(-\infty, 0)$, the fundamental matrix vanishes identically. -/
@[simp, grind =]
theorem fundamentalMatrix_of_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) {t : ℝ} (ht : t < 0) :
    fundamentalMatrix A δ xStar t = 0 := by
  simp [fundamentalMatrix, ht]

/-- At $\tau = 0$, the fundamental matrix equals the identity kernel `idKernel`. -/
@[simp, grind =]
theorem fundamentalMatrix_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (xStar : ι → ℝ) :
    fundamentalMatrix A δ xStar 0 = idKernel := by
  simp [fundamentalMatrix, picardIter_zero_eval]

private lemma summable_picardDiff {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun n : ℕ ↦ picardIter A δ xStar (n + 1) t - picardIter A δ xStar n t :=
  Summable.of_norm_bounded (summable_half_pow_mul (Real.exp (picardRate A xStar * t))) fun n ↦
    norm_picardIter_succ_sub_le A hδ xStar n t ht

/-- Global exponential bound $\|Y(\tau)\| \le 2 e^{\sigma_{\mathrm{pic}} \tau}$
for all $\tau \ge 0$. -/
theorem norm_fundamentalMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖fundamentalMatrix A δ xStar t‖ ≤ 2 * Real.exp (picardRate A xStar * t) := by
  have h1 : ‖picardIter A δ xStar 0 t‖ ≤ Real.exp (picardRate A xStar * t) :=
    (norm_picardIter_zero_le A δ xStar t).trans
      (Real.one_le_exp (mul_nonneg (picardRate_pos A xStar).le ht))
  have hs : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * Real.exp (picardRate A xStar * t) :=
    summable_half_pow_mul _
  have hsum_val : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * Real.exp (picardRate A xStar * t) =
      Real.exp (picardRate A xStar * t) := by
    simpa only [zero_add, pow_zero, one_mul] using
      tsum_half_pow_mul 0 (Real.exp (picardRate A xStar * t))
  have hsumm := (summable_picardDiff A hδ xStar ht).norm
  have htsum : ‖∑' n : ℕ, (picardIter A δ xStar (n + 1) t - picardIter A δ xStar n t)‖ ≤
      Real.exp (picardRate A xStar * t) := by
    calc ‖∑' n : ℕ, (picardIter A δ xStar (n + 1) t - picardIter A δ xStar n t)‖
        ≤ ∑' n : ℕ, ‖picardIter A δ xStar (n + 1) t - picardIter A δ xStar n t‖ :=
          norm_tsum_le_tsum_norm hsumm
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * Real.exp (picardRate A xStar * t) :=
          Summable.tsum_le_tsum (fun n ↦ norm_picardIter_succ_sub_le A hδ xStar n t ht)
            hsumm hs
      _ = Real.exp (picardRate A xStar * t) := hsum_val
  rw [fundamentalMatrix, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]
  calc ‖picardIter A δ xStar 0 t +
          ∑' n : ℕ, (picardIter A δ xStar (n + 1) t - picardIter A δ xStar n t)‖
      ≤ ‖picardIter A δ xStar 0 t‖ +
          ‖∑' n : ℕ, (picardIter A δ xStar (n + 1) t - picardIter A δ xStar n t)‖ := norm_add_le _ _
    _ ≤ Real.exp (picardRate A xStar * t) + Real.exp (picardRate A xStar * t) :=
        add_le_add h1 htsum
    _ = 2 * Real.exp (picardRate A xStar * t) := by ring

/-- Uniform bound $\|Y(t)\| \le 2 e^{\sigma_{\mathrm{pic}} T}$ for all $t \le T$.
-/
theorem norm_fundamentalMatrix_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {t T : ℝ} (htT : t ≤ T) :
    ‖fundamentalMatrix A δ xStar t‖ ≤ 2 * Real.exp (picardRate A xStar * T) := by
  by_cases ht : t < 0
  · rw [fundamentalMatrix_of_neg A δ xStar ht, norm_zero]
    positivity
  · have ht0 : 0 ≤ t := not_lt.mp ht
    exact (norm_fundamentalMatrix_le A hδ xStar ht0).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left htT (picardRate_pos A xStar).le)) zero_le_two)

/-- Continuity of the fundamental matrix $Y(\tau)$ on $[0, \infty)$. -/
theorem continuousOn_fundamentalMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) :
    ContinuousOn (fundamentalMatrix A δ xStar) (Ici 0) := by
  intro t ht
  obtain ⟨T, htT, hlt⟩ : ∃ T : ℝ, t ∈ Icc (0 : ℝ) T ∧ t < T :=
    ⟨t + 1, ⟨ht, by linarith⟩, by linarith⟩
  have hsum_cont : ContinuousOn
      (fun s ↦ ∑' n : ℕ, (picardIter A δ xStar (n + 1) s - picardIter A δ xStar n s))
      (Icc 0 T) := by
    refine continuousOn_tsum (u := fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) *
        Real.exp (picardRate A xStar * T)) ?_ (summable_half_pow_mul _) ?_
    · intro n
      exact ((continuousOn_picardIter A δ xStar (n + 1)).sub
        (continuousOn_picardIter A δ xStar n)).mono Icc_subset_Ici_self
    · intro n s hs
      have h1 := norm_picardIter_succ_sub_le A hδ xStar n s hs.1
      have hexp : Real.exp (picardRate A xStar * s) ≤ Real.exp (picardRate A xStar * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (picardRate_pos A xStar).le)
      exact h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hc_Icc : ContinuousOn (fundamentalMatrix A δ xStar) (Icc 0 T) := by
    have hc0 : ContinuousOn (fun s ↦ picardIter A δ xStar 0 s +
        ∑' n : ℕ, (picardIter A δ xStar (n + 1) s - picardIter A δ xStar n s)) (Icc 0 T) :=
      ((continuousOn_picardIter A δ xStar 0).mono Icc_subset_Ici_self).add hsum_cont
    exact hc0.congr fun s hs ↦ by simp [fundamentalMatrix, not_lt.mpr hs.1]
  have hnhds : Icc (0 : ℝ) T ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hlt, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hc_Icc t htT).mono_of_mem_nhdsWithin hnhds

/-- Borel measurability of the fundamental matrix
$Y : \mathbb{R} \to (\iota \to \iota \to \mathbb{R})$. -/
theorem measurable_fundamentalMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) :
    Measurable (fundamentalMatrix A δ xStar) := by
  classical
  have hpiece : fundamentalMatrix A δ xStar =
      (Ici (0 : ℝ)).piecewise (fundamentalMatrix A δ xStar) 0 := by
    ext t i j
    dsimp [Set.piecewise]
    split_ifs with ht
    · rfl
    · simp [fundamentalMatrix_of_neg A δ xStar (not_le.mp ht)]
  rw [hpiece]
  exact ContinuousOn.measurable_piecewise (continuousOn_fundamentalMatrix A hδ xStar)
    continuousOn_const measurableSet_Ici

private lemma tendsto_picardIter {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) (t : ℝ) :
    Tendsto (fun n ↦ picardIter A δ xStar n t) atTop (𝓝 (fundamentalMatrix A δ xStar t)) := by
  by_cases ht : t < 0
  · simp only [fundamentalMatrix_of_neg A δ xStar ht]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦
      (picardIter_of_neg A δ xStar n ht).symm)
  · have ht0 : 0 ≤ t := not_lt.mp ht
    have htsum := (summable_picardDiff A hδ xStar ht0).hasSum.tendsto_sum_nat
    have htele : ∀ n : ℕ,
        picardIter A δ xStar 0 t +
          ∑ k ∈ Finset.range n, (picardIter A δ xStar (k + 1) t - picardIter A δ xStar k t) =
        picardIter A δ xStar n t := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, ← add_assoc, ih]
          abel
    have hlim := tendsto_const_nhds (x := picardIter A δ xStar 0 t).add htsum
    simp only [htele] at hlim
    simpa [fundamentalMatrix, ht] using hlim

private lemma norm_picardIter_sub_fundamentalMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) (n : ℕ)
    {u : ℝ} (hu : 0 ≤ u) :
    ‖picardIter A δ xStar n u - fundamentalMatrix A δ xStar u‖ ≤
      (1 / 2 : ℝ) ^ n * Real.exp (picardRate A xStar * u) := by
  have hlim : Tendsto (fun a ↦ picardIter A δ xStar (n + a) u) atTop
      (𝓝 (fundamentalMatrix A δ xStar u)) := by
    simpa only [Function.comp_def, add_comm] using
      (tendsto_picardIter A hδ xStar u).comp (tendsto_add_atTop_nat n)
  have hs_g : Summable fun m : ℕ ↦
      (1 / 2 : ℝ) ^ (n + m + 1) * Real.exp (picardRate A xStar * u) := by
    have hgs := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_left ((1 / 2 : ℝ) ^ (n + 1))
    refine (hgs.mul_right (Real.exp (picardRate A xStar * u))).congr fun m ↦ ?_
    rw [pow_add, pow_add]
    ring
  have hnorm_summ : Summable fun m : ℕ ↦
      ‖picardIter A δ xStar (n + m + 1) u - picardIter A δ xStar (n + m) u‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_picardIter_succ_sub_le A hδ xStar (n + m) u hu) hs_g
  have hts : HasSum (fun m : ℕ ↦ picardIter A δ xStar (n + m + 1) u -
      picardIter A δ xStar (n + m) u)
      (fundamentalMatrix A δ xStar u - picardIter A δ xStar n u) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm_summ]
    have hsum_eq : ∀ N : ℕ, ∑ m ∈ Finset.range N,
        (picardIter A δ xStar (n + m + 1) u - picardIter A δ xStar (n + m) u) =
        picardIter A δ xStar (n + N) u - picardIter A δ xStar n u := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
          rw [Finset.sum_range_succ, ih, add_assoc]
          abel
    simp_rw [hsum_eq]
    exact hlim.sub_const (picardIter A δ xStar n u)
  have htail : picardIter A δ xStar n u - fundamentalMatrix A δ xStar u =
      -(∑' m : ℕ, (picardIter A δ xStar (n + m + 1) u - picardIter A δ xStar (n + m) u)) := by
    rw [hts.tsum_eq]
    abel
  rw [htail, norm_neg]
  calc ‖∑' m : ℕ, (picardIter A δ xStar (n + m + 1) u - picardIter A δ xStar (n + m) u)‖
      ≤ ∑' m : ℕ, ‖picardIter A δ xStar (n + m + 1) u - picardIter A δ xStar (n + m) u‖ :=
        norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ (n + m + 1) * Real.exp (picardRate A xStar * u) :=
        Summable.tsum_le_tsum (fun m ↦ norm_picardIter_succ_sub_le A hδ xStar (n + m) u hu)
          hnorm_summ hs_g
    _ = (1 / 2 : ℝ) ^ n * Real.exp (picardRate A xStar * u) := tsum_half_pow_mul n _

/-- Integral equation $Y(\tau) = I + \int_0^\tau (\mathcal{L} Y_\sigma)\,d\sigma$ for $\tau \ge 0$.
-/
theorem fundamentalMatrix_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (xStar : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fundamentalMatrix A δ xStar t = idKernel +
      ∫ s in (0 : ℝ)..t, delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) s := by
  have hL : Tendsto (fun n ↦ picardIter A δ xStar (n + 1) t) atTop
      (𝓝 (fundamentalMatrix A δ xStar t)) :=
    (tendsto_picardIter A hδ xStar t).comp (tendsto_add_atTop_nat 1)
  have hint_Y := intervalIntegrable_delayedLVMatrixOp A δ xStar
    (fun _ hs ↦ fundamentalMatrix_of_neg A δ xStar hs)
    (continuousOn_fundamentalMatrix A hδ xStar) 0 t
  have hR_int : Tendsto (fun n : ℕ ↦
      ∫ s in (0 : ℝ)..t, delayedLVMatrixOp A δ xStar (picardIter A δ xStar n) s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) s)) := by
    have hb : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) t,
        ‖delayedLVMatrixOp A δ xStar (picardIter A δ xStar n) s -
          delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) s‖ ≤
          linearOpCoeffBound A xStar * ((1 / 2 : ℝ) ^ n * Real.exp (picardRate A xStar * t)) := by
      intro n s hs
      rw [delayedLVMatrixOp_sub]
      refine norm_delayedLVMatrixOp_le A δ xStar (by positivity) fun i k j ↦ ?_
      by_cases hneg : s - δ i k < 0
      · simp only [Pi.sub_apply, picardIter_of_neg A δ xStar n hneg,
          fundamentalMatrix_of_neg A δ xStar hneg, sub_self, abs_zero]
        positivity
      · have hge : 0 ≤ s - δ i k := not_lt.mp hneg
        have hbase := norm_picardIter_sub_fundamentalMatrix_le A hδ xStar n (u := s - δ i k) hge
        have hexp : Real.exp (picardRate A xStar * (s - δ i k)) ≤
            Real.exp (picardRate A xStar * t) :=
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (by linarith [hs.2, hδ i k]) (picardRate_pos A xStar).le)
        have hsum_norm : ‖picardIter A δ xStar n (s - δ i k) -
            fundamentalMatrix A δ xStar (s - δ i k)‖ ≤
            (1 / 2 : ℝ) ^ n * Real.exp (picardRate A xStar * t) :=
          hbase.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
        exact (norm_entry_le_mat_norm _ k j).trans hsum_norm
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto (fun n : ℕ ↦ (linearOpCoeffBound A xStar * ((1 / 2 : ℝ) ^ n *
        Real.exp (picardRate A xStar * t))) * t) atTop (𝓝 0) := by
      have hhalf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using ((tendsto_const_nhds.mul (hhalf.mul tendsto_const_nhds)).mul
        tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hin := intervalIntegrable_delayedLVMatrixOp A δ xStar
      (fun _ hs ↦ picardIter_of_neg A δ xStar n hs)
      (continuousOn_picardIter A δ xStar n) 0 t
    rw [← intervalIntegral.integral_sub hin hint_Y]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      hb n s ⟨(Set.uIoc_of_le ht ▸ hs).1.le, (Set.uIoc_of_le ht ▸ hs).2⟩).trans_eq (by
        rw [sub_zero, abs_of_nonneg ht])
  have hR : Tendsto (fun n ↦ picardIter A δ xStar (n + 1) t) atTop
      (𝓝 (idKernel +
        ∫ s in (0 : ℝ)..t, delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar) s)) :=
    (tendsto_const_nhds.add hR_int).congr fun n ↦ (picardIter_of_nonneg_succ A δ xStar n ht).symm
  exact tendsto_nhds_unique hL hR

/-- Interval integrability of $\mathcal{L} Y_\sigma$ on any finite interval $[a, b]$. -/
theorem intervalIntegrable_delayedLVMatrixOp_fundamentalMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    (xStar : ι → ℝ) (a b : ℝ) :
    IntervalIntegrable (delayedLVMatrixOp A δ xStar (fundamentalMatrix A δ xStar)) volume a b :=
  intervalIntegrable_delayedLVMatrixOp A δ xStar
    (fun _ hs ↦ fundamentalMatrix_of_neg A δ xStar hs)
    (continuousOn_fundamentalMatrix A hδ xStar) a b

end FundamentalMatrix

end Papers.arxiv_2606_20685
