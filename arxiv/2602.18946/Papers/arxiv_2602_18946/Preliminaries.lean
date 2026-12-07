/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sacchit Kale, Piyushi Manupriya, Pierre
   Marion, Francis Bach, Anant Raj, "Exponential Convergence of (Stochastic) Gradient Descent
   for Separable Logistic Regression", arXiv:2602.18946 (v2), https://arxiv.org/abs/2602.18946v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AverageSmoothness
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Logistic Loss Preliminaries, Separability, Smoothness, and Hessian Bounds

Foundational definitions and analytic estimates from Section 3.1
of `arXiv:2602.18946v2`, establishing the empirical logistic loss, linear separability with
margin `γ`, convexity, self-bounded gradients, comparator bounds, Hessian Frobenius and
eigenvalue bounds, `(1/4)`-smoothness of `\mathcal{L}`, and `1`-smoothness of `\ln \mathcal{L}`.

## Main declarations

* `Papers.arxiv_2602_18946.sampleLoss`, `Papers.arxiv_2602_18946.logisticLoss`,
  `Papers.arxiv_2602_18946.expLoss`: per-sample and empirical logistic losses (built on
  `Optimization.logisticLoss` and `Optimization.finAvg`) and the exponential surrogate `F(w)`.
* `Papers.arxiv_2602_18946.IsLinearlySeparableWith`,
  `Papers.arxiv_2602_18946.IsSeparableMargin`: linear separability and normalized feature
  conditions.
* `Papers.arxiv_2602_18946.sampleLossGrad`, `Papers.arxiv_2602_18946.lossGrad`: exact
  gradients, convexity inequalities, and self-bounding bounds.
* `Papers.arxiv_2602_18946.logisticLoss_smul_wStar_le`,
  `Papers.arxiv_2602_18946.logisticLoss_add_smul_wStar_le`: comparator bounds.
* `Papers.arxiv_2602_18946.lossHessian`, `Papers.arxiv_2602_18946.frobeniusNorm`,
  `Papers.arxiv_2602_18946.frobeniusNorm_lossHessian_le`,
  `Papers.arxiv_2602_18946.eigenvalues_lossHessian_le`,
  `Papers.arxiv_2602_18946.hasLipschitzGrad_logisticLoss`: Hessian Frobenius/eigenvalue
  bounds and `(1/4)`-smoothness.
* `Papers.arxiv_2602_18946.logLossHessian`,
  `Papers.arxiv_2602_18946.posSemidef_one_sub_logLossHessian`,
  `Papers.arxiv_2602_18946.log_logisticLoss_smooth_descent`: Loewner bound
  `\nabla^2 \ln \mathcal{L}(w) \preccurlyeq \mathbf{I}` and `1`-smoothness descent bound for
  `\ln \mathcal{L}`.

## Source correspondence

From `main.tex` (`arXiv:2602.18946v2`):
* Eq. (1) (`main.tex:293-296`): `sampleLoss`, `logisticLoss`.
* Assumption 3.1 (`main.tex:302-310`): `IsLinearlySeparableWith`, `IsSeparableMargin`.
* Eq. (2) (`main.tex:313-317`): `frobeniusNorm_lossHessian_le`, `eigenvalues_lossHessian_le`,
  `hasLipschitzGrad_logisticLoss`.
* Eq. (3) (`main.tex:322-324`): `logLossHessian`,
  `posSemidef_inv_smul_lossHessian_sub_logLossHessian`,
  `posSemidef_one_sub_inv_smul_lossHessian`, `posSemidef_one_sub_logLossHessian`,
  `log_logisticLoss_smooth_descent`.
* Eq. (4) (`main.tex:328-331`): `logisticLoss_smul_wStar_le`, `logisticLoss_add_smul_wStar_le`.
* Eq. (5) (`main.tex:333-336`): `norm_sampleLossGrad_le_one`, `norm_sampleLossGrad_le_sampleLoss`,
  `norm_lossGrad_le_one`, `norm_lossGrad_le_logisticLoss`.

## Formalization Notes

* `main.tex` indexes datapoints `i \in [1, n]` and divides by `n`, implicitly assuming `n \ge 1`.
  Results involving non-empty sums or division by `n` carry the explicit hypothesis `hn : 0 < n`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2602_18946

/-! ### Core Loss, Gradient, and Separability Definitions -/

/-- Per-sample logistic loss `\ln(1 + \exp(-y \langle x, w \rangle))`, defined via
`Optimization.logisticLoss`. -/
@[nolint defsWithUnderscore]
def sampleLoss {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Optimization.logisticLoss x y w

/-- Empirical logistic loss
`\frac{1}{n} \sum_{i=1}^n \ln(1 + \exp(-y_i \langle x_i, w \rangle))`, defined via
`Optimization.finAvg`. -/
@[nolint defsWithUnderscore]
def logisticLoss {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Optimization.finAvg fun i : Fin n ↦ sampleLoss (x i) (y i) w

/-- Exponential loss upper bound
`F(w) = \frac{1}{n} \sum_{i=1}^n \exp(-y_i \langle x_i, w \rangle)`, defined via
`Optimization.finAvg`. -/
@[nolint defsWithUnderscore]
def expLoss {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Optimization.finAvg fun i : Fin n ↦ Real.exp (-y i * ⟪x i, w⟫)

/-- Gradient of the per-sample logistic loss: `-y * sigmoid(-y * ⟪x, w⟫) • x`. -/
@[nolint defsWithUnderscore]
def sampleLossGrad {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (-y * Real.sigmoid (-y * ⟪x, w⟫)) • x

/-- Gradient of the empirical logistic loss `\nabla \mathcal{L}(w)`. -/
@[nolint defsWithUnderscore]
def lossGrad {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Optimization.finAvg fun i : Fin n ↦ sampleLossGrad (x i) (y i) w

/-- Hessian matrix of the per-sample logistic loss
`y^2 \mathrm{sigmoid}(z)(1 - \mathrm{sigmoid}(z)) x x^\top` at
`z = -y \langle x, w \rangle`. -/
@[nolint defsWithUnderscore]
def sampleLossHessian {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (y ^ 2 * (Real.sigmoid (-y * ⟪x, w⟫) * (1 - Real.sigmoid (-y * ⟪x, w⟫)))) •
    Matrix.vecMulVec (⇑x) (⇑x)

/-- Hessian matrix `\mathbf{H}(w) = \nabla^2 \mathcal{L}(w)` of the empirical logistic loss. -/
@[nolint defsWithUnderscore]
def lossHessian {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Optimization.finAvg fun i : Fin n ↦ sampleLossHessian (x i) (y i) w

section FrobeniusDef

open scoped Matrix.Norms.Frobenius

/-- Frobenius norm of a real `d × d` matrix. -/
@[nolint defsWithUnderscore]
def frobeniusNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ := ‖A‖

/-- Sum-of-squares formula for `frobeniusNorm`. -/
theorem frobeniusNorm_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) := by
  unfold frobeniusNorm
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  refine congrArg (· ^ ((1 : ℝ) / 2)) ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

end FrobeniusDef

/-- Binary dataset `(x, y)` in `\mathbb{R}^d \times \{-1, 1\}` is linearly separable by unit
vector `wStar` with margin `γ > 0` and feature norm bound `‖x i‖ ≤ 1`. -/
@[nolint defsWithUnderscore]
def IsLinearlySeparableWith {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (wStar : EuclideanSpace ℝ (Fin d)) (γ : ℝ) : Prop :=
  0 < γ ∧ ‖wStar‖ = 1 ∧ (∀ i, y i = 1 ∨ y i = -1) ∧
    (∀ i, γ ≤ y i * ⟪x i, wStar⟫) ∧ (∀ i, ‖x i‖ ≤ 1)

/-- Binary dataset `(x, y)` satisfies Assumption 3.1 (`main.tex:302-310`) with margin `γ > 0`:
there exists a unit separator `wStar` realizing margin `γ` and all features satisfy `‖x i‖ ≤ 1`. -/
@[nolint defsWithUnderscore]
def IsSeparableMargin {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (γ : ℝ) : Prop :=
  ∃ wStar : EuclideanSpace ℝ (Fin d), IsLinearlySeparableWith x y wStar γ

/-! ### Definitional API -/

/-- Identification of `sampleLoss` with `Optimization.logisticLoss`. -/
theorem sampleLoss_eq_optimization {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    sampleLoss x y w = Optimization.logisticLoss x y w := by
  unfold sampleLoss; rfl

/-- Identification of `logisticLoss` as the finite average of `Optimization.logisticLoss`. -/
theorem logisticLoss_eq_finAvg {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    logisticLoss x y w =
      Optimization.finAvg fun i : Fin n ↦ Optimization.logisticLoss (x i) (y i) w := by
  unfold logisticLoss sampleLoss; rfl

/-- Definitional formula for `sampleLoss`. -/
theorem sampleLoss_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    sampleLoss x y w = Real.log (1 + Real.exp (-y * ⟪x, w⟫)) := by
  unfold sampleLoss
  exact Optimization.logisticLoss_def x y w

/-- Definitional formula for `logisticLoss`. -/
theorem logisticLoss_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    logisticLoss x y w = (n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (x i) (y i) w := by
  unfold logisticLoss
  rw [Optimization.finAvg_def, Fintype.card_fin, smul_eq_mul]

/-- Definitional formula for `expLoss`. -/
theorem expLoss_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    expLoss x y w = (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (-y i * ⟪x i, w⟫) := by
  unfold expLoss
  rw [Optimization.finAvg_def, Fintype.card_fin, smul_eq_mul]

/-- Definitional formula for `sampleLossGrad`. -/
theorem sampleLossGrad_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    sampleLossGrad x y w = (-y * Real.sigmoid (-y * ⟪x, w⟫)) • x := by
  unfold sampleLossGrad; rfl

/-- Definitional formula for `lossGrad`. -/
theorem lossGrad_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    lossGrad x y w = (n : ℝ)⁻¹ • ∑ i : Fin n, sampleLossGrad (x i) (y i) w := by
  unfold lossGrad
  rw [Optimization.finAvg_def, Fintype.card_fin]

/-- Definitional formula for `sampleLossHessian`. -/
theorem sampleLossHessian_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    sampleLossHessian x y w =
      (y ^ 2 * (Real.sigmoid (-y * ⟪x, w⟫) * (1 - Real.sigmoid (-y * ⟪x, w⟫)))) •
        Matrix.vecMulVec (⇑x) (⇑x) := by
  unfold sampleLossHessian; rfl

/-- Definitional formula for `lossHessian`. -/
theorem lossHessian_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    lossHessian x y w = (n : ℝ)⁻¹ • ∑ i : Fin n, sampleLossHessian (x i) (y i) w := by
  unfold lossHessian
  rw [Optimization.finAvg_def, Fintype.card_fin]

/-- Characterization of `IsLinearlySeparableWith`. -/
@[simp, grind =]
theorem isLinearlySeparableWith_iff {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (wStar : EuclideanSpace ℝ (Fin d)) (γ : ℝ) :
    IsLinearlySeparableWith x y wStar γ ↔
      0 < γ ∧ ‖wStar‖ = 1 ∧ (∀ i, y i = 1 ∨ y i = -1) ∧
        (∀ i, γ ≤ y i * ⟪x i, wStar⟫) ∧ (∀ i, ‖x i‖ ≤ 1) := by
  unfold IsLinearlySeparableWith; rfl

/-- Characterization of `IsSeparableMargin`. -/
@[simp, grind =]
theorem isSeparableMargin_iff {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (γ : ℝ) :
    IsSeparableMargin x y γ ↔
      ∃ wStar : EuclideanSpace ℝ (Fin d), IsLinearlySeparableWith x y wStar γ := by
  unfold IsSeparableMargin; rfl

/-! ### Elementary Bounds & Separability Consequences -/

/-- Strict positivity of the per-sample logistic loss `sampleLoss x y w`. -/
theorem sampleLoss_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : 0 < sampleLoss x y w := by
  rw [sampleLoss_def]
  exact Real.log_pos (by linarith [Real.exp_pos (-y * ⟪x, w⟫)])

/-- Nonnegativity of the per-sample logistic loss `sampleLoss x y w`. -/
theorem sampleLoss_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ sampleLoss x y w :=
  (sampleLoss_pos x y w).le

/-- Evaluation of `sampleLoss` at the origin `0`. -/
@[simp]
theorem sampleLoss_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    sampleLoss x y 0 = Real.log 2 := by
  simp [sampleLoss_def, one_add_one_eq_two]

/-- Strict positivity of `logisticLoss x y w` when `0 < n`. -/
theorem logisticLoss_pos {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) : 0 < logisticLoss x y w := by
  rw [logisticLoss_def]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine mul_pos (inv_pos.2 (Nat.cast_pos.2 hn)) ?_
  exact Finset.sum_pos (fun i _ ↦ sampleLoss_pos (x i) (y i) w) Finset.univ_nonempty

/-- Nonnegativity of `logisticLoss x y w`. -/
theorem logisticLoss_nonneg {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ logisticLoss x y w := by
  rw [logisticLoss_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ sampleLoss_nonneg (x i) (y i) w)

/-- Evaluation of `logisticLoss` at the origin `0`. -/
@[simp]
theorem logisticLoss_zero {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : logisticLoss x y 0 = Real.log 2 := by
  rw [logisticLoss_def]
  simp only [sampleLoss_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  field_simp [hn0]

/-- Strict positivity of the exponential surrogate `expLoss x y w` when `0 < n`. -/
theorem expLoss_pos {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) : 0 < expLoss x y w := by
  rw [expLoss_def]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine mul_pos (inv_pos.2 (Nat.cast_pos.2 hn)) ?_
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Nonnegativity of the exponential surrogate `expLoss x y w`. -/
theorem expLoss_nonneg {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ expLoss x y w := by
  rw [expLoss_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le)

/-- Evaluation of `expLoss` at the origin `0`. -/
@[simp]
theorem expLoss_zero {n d : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : expLoss x y 0 = 1 := by
  rw [expLoss_def]
  simp only [inner_zero_right, mul_zero, Real.exp_zero, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  field_simp [hn0]

/-- Elementary bound `\ln(1 + e^z) \le e^z` on per-sample logistic loss. -/
theorem sampleLoss_le_exp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    sampleLoss x y w ≤ Real.exp (-y * ⟪x, w⟫) := by
  rw [sampleLoss_def]
  have h : Real.log (1 + Real.exp (-y * ⟪x, w⟫)) ≤ 1 + Real.exp (-y * ⟪x, w⟫) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  linarith

/-- Empirical logistic loss is bounded above by the exponential surrogate `expLoss`. -/
theorem logisticLoss_le_expLoss {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    logisticLoss x y w ≤ expLoss x y w := by
  rw [logisticLoss_def, expLoss_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
  exact Finset.sum_le_sum fun i _ ↦ sampleLoss_le_exp (x i) (y i) w

/-- Linear growth bound `\mathcal{L}_{x, y}(w) \le \ln 2 + \|w\|` for unit-bounded features
and `\{\pm 1\}` labels. -/
theorem sampleLoss_le_log_two_add_norm {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    (hy : y = 1 ∨ y = -1) (hx : ‖x‖ ≤ 1) (w : EuclideanSpace ℝ (Fin d)) :
    sampleLoss x y w ≤ Real.log 2 + ‖w‖ := by
  rw [sampleLoss_def]
  have habs_y : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hinner : -y * ⟪x, w⟫ ≤ ‖w‖ := by
    calc
      -y * ⟪x, w⟫ ≤ |-y * ⟪x, w⟫| := le_abs_self _
      _ = |y| * |⟪x, w⟫| := by rw [abs_mul, abs_neg]
      _ = |⟪x, w⟫| := by rw [habs_y, one_mul]
      _ ≤ ‖x‖ * ‖w‖ := abs_real_inner_le_norm x w
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  have h1 : 1 ≤ Real.exp ‖w‖ := Real.one_le_exp (norm_nonneg w)
  have hsum : 1 + Real.exp (-y * ⟪x, w⟫) ≤ 2 * Real.exp ‖w‖ := by
    have hexp : Real.exp (-y * ⟪x, w⟫) ≤ Real.exp ‖w‖ := Real.exp_le_exp.2 hinner
    linarith
  have hpos : 0 < 1 + Real.exp (-y * ⟪x, w⟫) := by positivity
  calc
    Real.log (1 + Real.exp (-y * ⟪x, w⟫)) ≤ Real.log (2 * Real.exp ‖w‖) :=
      Real.log_le_log hpos hsum
    _ = Real.log 2 + ‖w‖ := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]

/-- Linear growth bound `\mathcal{L}(w) \le \ln 2 + \|w\|` on the empirical logistic loss. -/
theorem logisticLoss_le_log_two_add_norm {n d : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    (w : EuclideanSpace ℝ (Fin d)) :
    logisticLoss x y w ≤ Real.log 2 + ‖w‖ := by
  rw [logisticLoss_def]
  have hsum : ∑ i : Fin n, sampleLoss (x i) (y i) w ≤
      ∑ _i : Fin n, (Real.log 2 + ‖w‖) :=
    Finset.sum_le_sum fun i _ ↦ sampleLoss_le_log_two_add_norm (hy i) (hx i) w
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (x i) (y i) w
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (Real.log 2 + ‖w‖) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg n))
    _ = Real.log 2 + ‖w‖ := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hn0]

/-- Margin positivity from `IsSeparableMargin`. -/
theorem IsSeparableMargin.gamma_pos {n d : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {γ : ℝ} (h : IsSeparableMargin x y γ) : 0 < γ := by
  rw [isSeparableMargin_iff] at h
  obtain ⟨_, hw⟩ := h
  rw [isLinearlySeparableWith_iff] at hw
  exact hw.1

/-- Binary label condition `y_i \in \{\pm 1\}` from `IsSeparableMargin`. -/
theorem IsSeparableMargin.label_pm_one {n d : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {γ : ℝ} (h : IsSeparableMargin x y γ) (i : Fin n) :
    y i = 1 ∨ y i = -1 := by
  rw [isSeparableMargin_iff] at h
  obtain ⟨_, hw⟩ := h
  rw [isLinearlySeparableWith_iff] at hw
  exact hw.2.2.1 i

/-- Squared binary label identity `y_i^2 = 1` from `IsSeparableMargin`. -/
theorem IsSeparableMargin.label_sq_eq_one {n d : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {γ : ℝ} (h : IsSeparableMargin x y γ) (i : Fin n) :
    y i ^ 2 = 1 := by
  rcases h.label_pm_one i with h1 | h1 <;> simp [h1]

/-- Normalized feature norm bound `\|x_i\| \le 1` from `IsSeparableMargin`. -/
theorem IsSeparableMargin.norm_x_le {n d : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {γ : ℝ} (h : IsSeparableMargin x y γ) (i : Fin n) :
    ‖x i‖ ≤ 1 := by
  rw [isSeparableMargin_iff] at h
  obtain ⟨_, hw⟩ := h
  rw [isLinearlySeparableWith_iff] at hw
  exact hw.2.2.2.2 i

/-- Any realizable normalized margin satisfies `\gamma \le 1` when `0 < n`. -/
theorem IsSeparableMargin.gamma_le_one {n d : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {γ : ℝ}
    (h : IsSeparableMargin x y γ) : γ ≤ 1 := by
  rw [isSeparableMargin_iff] at h
  obtain ⟨wStar, hw⟩ := h
  rw [isLinearlySeparableWith_iff] at hw
  obtain ⟨_, hwNorm, hy, hmargin, hx⟩ := hw
  let i0 : Fin n := ⟨0, hn⟩
  have habs_y : |y i0| = 1 := by rcases hy i0 with h1 | h1 <;> simp [h1]
  calc
    γ ≤ y i0 * ⟪x i0, wStar⟫ := hmargin i0
    _ ≤ |y i0 * ⟪x i0, wStar⟫| := le_abs_self _
    _ = |y i0| * |⟪x i0, wStar⟫| := abs_mul _ _
    _ = |⟪x i0, wStar⟫| := by rw [habs_y, one_mul]
    _ ≤ ‖x i0‖ * ‖wStar‖ := abs_real_inner_le_norm (x i0) wStar
    _ ≤ 1 * 1 := by
        rw [hwNorm]
        exact mul_le_mul_of_nonneg_right (hx i0) zero_le_one
    _ = 1 := one_mul 1

/-! ### Continuity, Measurability, Gradients, Convexity, and Self-Bounding Gradients -/

theorem continuous_sampleLoss {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    Continuous (sampleLoss x y) := by
  have heq : sampleLoss x y = fun w ↦ Real.log (1 + Real.exp (-y * ⟪x, w⟫)) :=
    funext fun w ↦ sampleLoss_def x y w
  rw [heq]
  refine Continuous.log ?_ fun w ↦ by positivity
  exact continuous_const.add (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.inner continuous_id)))

/-- Measurability of the per-sample logistic loss `sampleLoss x y`. -/
theorem measurable_sampleLoss {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    Measurable (sampleLoss x y) :=
  (continuous_sampleLoss x y).measurable

private lemma continuous_sum_fin {ι : Type*} {α E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
        ext z; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the empirical logistic loss `logisticLoss x y`. -/
theorem continuous_logisticLoss {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : Continuous (logisticLoss x y) := by
  have heq : logisticLoss x y = fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (x i) (y i) w :=
    funext fun w ↦ logisticLoss_def x y w
  rw [heq]
  exact continuous_const.mul (continuous_sum_fin Finset.univ _ fun i _ ↦
    continuous_sampleLoss (x i) (y i))

/-- Measurability of the empirical logistic loss `logisticLoss x y`. -/
theorem measurable_logisticLoss {n d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    Measurable (logisticLoss x y) :=
  (continuous_logisticLoss x y).measurable

/-- Continuity of the per-sample logistic loss gradient `sampleLossGrad x y`. -/
theorem continuous_sampleLossGrad {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    Continuous (sampleLossGrad x y) := by
  have heq : sampleLossGrad x y = fun w ↦ (-y * Real.sigmoid (-y * ⟪x, w⟫)) • x :=
    funext fun w ↦ sampleLossGrad_def x y w
  rw [heq]
  have hc : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ -y * Real.sigmoid (-y * ⟪x, w⟫)) :=
    continuous_const.mul (continuous_sigmoid.comp
      (continuous_const.mul (continuous_const.inner continuous_id)))
  exact hc.smul continuous_const

/-- Continuity of the empirical logistic loss gradient `lossGrad x y`. -/
theorem continuous_lossGrad {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : Continuous (lossGrad x y) := by
  have heq : lossGrad x y = fun w ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, sampleLossGrad (x i) (y i) w :=
    funext fun w ↦ lossGrad_def x y w
  rw [heq]
  exact (continuous_sum_fin Finset.univ _ fun i _ ↦
    continuous_sampleLossGrad (x i) (y i)).const_smul ((n : ℝ)⁻¹)

/-- Fréchet derivative of the per-sample logistic loss `sampleLoss x y`. -/
theorem hasFDerivAt_sampleLoss {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (sampleLoss x y) (innerSL ℝ (sampleLossGrad x y w)) w := by
  have heq : sampleLoss x y =
      (fun z : ℝ ↦ Real.log (1 + Real.exp z)) ∘ (fun v ↦ -y * ⟪x, v⟫) :=
    funext fun v ↦ sampleLoss_def x y v
  rw [heq]
  have hinner : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ -y * ⟪x, v⟫)
      ((-y) • (innerSL ℝ x)) w :=
    (innerSL ℝ x).hasFDerivAt.const_smul (-y)
  have hcomp : HasFDerivAt
      ((fun z : ℝ ↦ Real.log (1 + Real.exp z)) ∘ (fun v ↦ -y * ⟪x, v⟫))
      ((Real.sigmoid (-y * ⟪x, w⟫)) • ((-y) • (innerSL ℝ x))) w :=
    (Real.hasDerivAt_log_one_add_exp (-y * ⟪x, w⟫)).comp_hasFDerivAt w hinner
  have hmap : innerSL ℝ (sampleLossGrad x y w) =
      (Real.sigmoid (-y * ⟪x, w⟫)) • ((-y) • (innerSL ℝ x)) := by
    ext v
    rw [sampleLossGrad_def, map_smul, smul_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    ring
  simpa only [hmap] using hcomp

/-- Gradient identification for `sampleLoss x y`. -/
theorem hasGradientAt_sampleLoss {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (sampleLoss x y) (sampleLossGrad x y w) w :=
  hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_sampleLoss x y w)

/-- Fréchet derivative of the empirical logistic loss `logisticLoss x y`. -/
theorem hasFDerivAt_logisticLoss {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (logisticLoss x y) (innerSL ℝ (lossGrad x y w)) w := by
  have heq : logisticLoss x y = fun v ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (x i) (y i) v :=
    funext fun v ↦ logisticLoss_def x y v
  rw [heq]
  have hsum : HasFDerivAt (fun v ↦ ∑ i : Fin n, sampleLoss (x i) (y i) v)
      (∑ i : Fin n, innerSL ℝ (sampleLossGrad (x i) (y i) w)) w :=
    HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_sampleLoss (x i) (y i) w
  have hsmul : HasFDerivAt (fun v ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (x i) (y i) v)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (sampleLossGrad (x i) (y i) w)) w :=
    hsum.const_smul ((n : ℝ)⁻¹)
  have hmap : innerSL ℝ (lossGrad x y w) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (sampleLossGrad (x i) (y i) w) := by
    ext v
    rw [lossGrad_def, map_smul, map_sum]
  simpa only [hmap] using hsmul

/-- Gradient identification for `logisticLoss x y`. -/
theorem hasGradientAt_logisticLoss {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (logisticLoss x y) (lossGrad x y w) w :=
  hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_logisticLoss x y w)

private lemma sigmoid_le_log_one_add_exp (z : ℝ) :
    Real.sigmoid z ≤ Real.log (1 + Real.exp z) := by
  have hexp : 0 < Real.exp z := Real.exp_pos z
  have h1 : 0 < 1 + Real.exp z := by positivity
  have hlog : 1 - (1 + Real.exp z)⁻¹ ≤ Real.log (1 + Real.exp z) :=
    Real.one_sub_inv_le_log_of_pos h1
  have hsig : Real.sigmoid z = 1 - (1 + Real.exp z)⁻¹ := by
    rw [Real.sigmoid_def, Real.exp_neg]
    field_simp [hexp.ne', h1.ne']
    ring
  linarith

private lemma sigmoid_mul_one_sub_le_quarter (z : ℝ) :
    Real.sigmoid z * (1 - Real.sigmoid z) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (2 * Real.sigmoid z - 1)]

private lemma sigmoid_mul_one_sub_le_log_one_add_exp (z : ℝ) :
    Real.sigmoid z * (1 - Real.sigmoid z) ≤ Real.log (1 + Real.exp z) := by
  have h0 : 0 ≤ Real.sigmoid z := Real.sigmoid_nonneg z
  have h1 : 1 - Real.sigmoid z ≤ 1 := by linarith
  calc
    Real.sigmoid z * (1 - Real.sigmoid z) ≤ Real.sigmoid z * 1 :=
      mul_le_mul_of_nonneg_left h1 h0
    _ = Real.sigmoid z := mul_one _
    _ ≤ Real.log (1 + Real.exp z) := sigmoid_le_log_one_add_exp z

/-- Uniform unit norm bound `‖\nabla \mathcal{L}_i(w)‖ \le 1`. -/
theorem norm_sampleLossGrad_le_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    (hy : y = 1 ∨ y = -1) (hx : ‖x‖ ≤ 1) (w : EuclideanSpace ℝ (Fin d)) :
    ‖sampleLossGrad x y w‖ ≤ 1 := by
  rw [sampleLossGrad_def, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
  have habs_y : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hsig : |Real.sigmoid (-y * ⟪x, w⟫)| ≤ 1 :=
    abs_le.2 ⟨by linarith [Real.sigmoid_nonneg (-y * ⟪x, w⟫)],
      (Real.sigmoid_lt_one _).le⟩
  rw [habs_y, one_mul]
  calc
    |Real.sigmoid (-y * ⟪x, w⟫)| * ‖x‖ ≤ 1 * ‖x‖ :=
      mul_le_mul_of_nonneg_right hsig (norm_nonneg x)
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hx zero_le_one
    _ = 1 := one_mul 1

/-- Per-sample self-bounded gradient inequality `‖\nabla \mathcal{L}_i(w)‖ \le \mathcal{L}_i(w)`. -/
theorem norm_sampleLossGrad_le_sampleLoss {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    (hy : y = 1 ∨ y = -1) (hx : ‖x‖ ≤ 1) (w : EuclideanSpace ℝ (Fin d)) :
    ‖sampleLossGrad x y w‖ ≤ sampleLoss x y w := by
  rw [sampleLossGrad_def, sampleLoss_def, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
  have habs_y : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hsig0 : 0 ≤ Real.sigmoid (-y * ⟪x, w⟫) := Real.sigmoid_nonneg _
  rw [habs_y, one_mul, abs_of_nonneg hsig0]
  calc
    Real.sigmoid (-y * ⟪x, w⟫) * ‖x‖
      ≤ Real.sigmoid (-y * ⟪x, w⟫) * 1 := mul_le_mul_of_nonneg_left hx hsig0
    _ = Real.sigmoid (-y * ⟪x, w⟫) := mul_one _
    _ ≤ Real.log (1 + Real.exp (-y * ⟪x, w⟫)) := sigmoid_le_log_one_add_exp _

/-- Uniform unit norm bound `‖\nabla \mathcal{L}(w)‖ \le 1`. -/
theorem norm_lossGrad_le_one {n d : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    (w : EuclideanSpace ℝ (Fin d)) : ‖lossGrad x y w‖ ≤ 1 := by
  rw [lossGrad_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  calc
    (n : ℝ)⁻¹ * ‖∑ i : Fin n, sampleLossGrad (x i) (y i) w‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖sampleLossGrad (x i) (y i) w‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg n))
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          norm_sampleLossGrad_le_one (hy i) (hx i) w) (inv_nonneg.2 (Nat.cast_nonneg n))
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        field_simp [hn0]

/-- Empirical self-bounded gradient inequality `‖\nabla \mathcal{L}(w)‖ \le \mathcal{L}(w)`. -/
theorem norm_lossGrad_le_logisticLoss {n d : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    (w : EuclideanSpace ℝ (Fin d)) : ‖lossGrad x y w‖ ≤ logisticLoss x y w := by
  rw [lossGrad_def, logisticLoss_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    norm_sampleLossGrad_le_sampleLoss (hy i) (hx i) w)

private lemma convexOn_softplus : ConvexOn ℝ univ (fun z : ℝ ↦ Real.log (1 + Real.exp z)) := by
  refine Monotone.convexOn_univ_of_deriv ?_ ?_
  · exact Differentiable.log (differentiable_const _ |>.add Real.differentiable_exp)
      fun z ↦ by positivity
  · rw [Real.deriv_log_one_add_exp]
    exact Real.sigmoid_monotone

/-- Convexity of the per-sample logistic loss `sampleLoss x y`. -/
theorem convexOn_sampleLoss {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    ConvexOn ℝ univ (sampleLoss x y) := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (-y) • (innerSL ℝ x).toLinearMap
  have hcomp : sampleLoss x y = (fun z : ℝ ↦ Real.log (1 + Real.exp z)) ∘ L := by
    ext w
    rw [sampleLoss_def]
    simp [L]
  rw [hcomp]
  exact convexOn_softplus.comp_linearMap L

/-- Convexity of the empirical logistic loss `logisticLoss x y`. -/
theorem convexOn_logisticLoss {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : ConvexOn ℝ univ (logisticLoss x y) := by
  have hsum : ∀ (s : Finset (Fin n)),
      ConvexOn ℝ univ (fun w ↦ ∑ i ∈ s, sampleLoss (x i) (y i) w) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simpa using convexOn_const (0 : ℝ) convex_univ
    | insert a s ha ih =>
        have heq : (fun w ↦ ∑ i ∈ insert a s, sampleLoss (x i) (y i) w) =
            (fun w ↦ sampleLoss (x a) (y a) w + ∑ i ∈ s, sampleLoss (x i) (y i) w) := by
          ext w
          exact Finset.sum_insert ha
        rw [heq]
        exact (convexOn_sampleLoss (x a) (y a)).add ih
  have hsmul := (hsum Finset.univ).smul (inv_nonneg.2 (Nat.cast_nonneg n))
  have heq : logisticLoss x y = fun w ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, sampleLoss (x i) (y i) w := by
    ext w
    rw [logisticLoss_def, smul_eq_mul]
  rwa [heq]

/-- First-order convexity lower bound for `sampleLoss x y`. -/
theorem sampleLoss_add_inner_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w u : EuclideanSpace ℝ (Fin d)) :
    sampleLoss x y w + ⟪sampleLossGrad x y w, u - w⟫ ≤ sampleLoss x y u :=
  (convexOn_sampleLoss x y).add_inner_le_of_hasFDerivAt (hasFDerivAt_sampleLoss x y w) u

/-- First-order convexity lower bound for `logisticLoss x y`. -/
theorem logisticLoss_add_inner_le {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w u : EuclideanSpace ℝ (Fin d)) :
    logisticLoss x y w + ⟪lossGrad x y w, u - w⟫ ≤ logisticLoss x y u :=
  (convexOn_logisticLoss x y).add_inner_le_of_hasFDerivAt (hasFDerivAt_logisticLoss x y w) u

/-! ### Comparator Bounds Under Linear Separability -/

/-- Shifted comparator exponential decay bound
`\mathcal{L}(w_s + \beta w^\star) \le F(w_s) \exp(-\beta \gamma)`. -/
theorem logisticLoss_add_smul_wStar_le {n d : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {wStar : EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    (hsep : IsLinearlySeparableWith x y wStar γ) (ws : EuclideanSpace ℝ (Fin d))
    {β : ℝ} (hβ : 0 ≤ β) :
    logisticLoss x y (ws + β • wStar) ≤ expLoss x y ws * Real.exp (-β * γ) := by
  rw [logisticLoss_def, expLoss_def]
  rw [isLinearlySeparableWith_iff] at hsep
  have hsum : ∑ i : Fin n, sampleLoss (x i) (y i) (ws + β • wStar) ≤
      ∑ i : Fin n, Real.exp (-y i * ⟪x i, ws⟫) * Real.exp (-β * γ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := sampleLoss_le_exp (x i) (y i) (ws + β • wStar)
    have hsplit : -y i * ⟪x i, ws + β • wStar⟫ =
        (-y i * ⟪x i, ws⟫) + (-(β * (y i * ⟪x i, wStar⟫))) := by
      rw [inner_add_right, inner_smul_right]
      ring
    have hmarg : β * γ ≤ β * (y i * ⟪x i, wStar⟫) :=
      mul_le_mul_of_nonneg_left (hsep.2.2.2.1 i) hβ
    have hexp : Real.exp (-(β * (y i * ⟪x i, wStar⟫))) ≤ Real.exp (-β * γ) :=
      Real.exp_le_exp.2 (by linarith)
    calc
      sampleLoss (x i) (y i) (ws + β • wStar)
        ≤ Real.exp (-y i * ⟪x i, ws + β • wStar⟫) := h1
      _ = Real.exp (-y i * ⟪x i, ws⟫) * Real.exp (-(β * (y i * ⟪x i, wStar⟫))) := by
          rw [hsplit, Real.exp_add]
      _ ≤ Real.exp (-y i * ⟪x i, ws⟫) * Real.exp (-β * γ) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
  rw [← Finset.sum_mul] at hsum
  have hn0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (x i) (y i) (ws + β • wStar)
      ≤ (n : ℝ)⁻¹ * ((∑ i : Fin n, Real.exp (-y i * ⟪x i, ws⟫)) * Real.exp (-β * γ)) :=
        mul_le_mul_of_nonneg_left hsum hn0
    _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (-y i * ⟪x i, ws⟫)) * Real.exp (-β * γ) := by
        ring

/-- Scaled comparator exponential decay bound
`\mathcal{L}((\beta/\gamma) w^\star) \le \exp(-\beta)`. -/
theorem logisticLoss_smul_wStar_le {n d : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    (hsep : IsLinearlySeparableWith x y wStar γ) {β : ℝ} (hβ : 0 ≤ β) :
    logisticLoss x y ((β / γ) • wStar) ≤ Real.exp (-β) := by
  have hγ : 0 < γ := by rw [isLinearlySeparableWith_iff] at hsep; exact hsep.1
  have hle := logisticLoss_add_smul_wStar_le hsep 0 (div_nonneg hβ hγ.le)
  rw [zero_add, expLoss_zero hn, one_mul] at hle
  have heq : -(β / γ) * γ = -β := by field_simp [hγ.ne']
  rwa [heq] at hle

/-! ### Hessian Bounds and Smoothness of `\mathcal{L}` and `\ln \mathcal{L}` -/

/-- Symmetry (Hermitian property) of the per-sample Hessian `sampleLossHessian x y w`. -/
theorem isHermitian_sampleLossHessian {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : (sampleLossHessian x y w).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, star_trivial, sampleLossHessian_def]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

/-- Symmetry (Hermitian property) of the empirical Hessian `lossHessian x y w`. -/
theorem isHermitian_lossHessian {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) : (lossHessian x y w).IsHermitian := by
  rw [lossHessian_def]
  have hsum : (∑ i : Fin n, sampleLossHessian (x i) (y i) w).IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrFun (congrFun (isHermitian_sampleLossHessian (x i) (y i) w).eq a) b
    simpa [Matrix.conjTranspose_apply, star_trivial] using hi
  exact hsum.smul (IsSelfAdjoint.all _)

/-- Positive semidefiniteness of the per-sample Hessian `sampleLossHessian x y w`. -/
theorem posSemidef_sampleLossHessian {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : (sampleLossHessian x y w).PosSemidef := by
  rw [sampleLossHessian_def]
  have hc : 0 ≤ y ^ 2 * (Real.sigmoid (-y * ⟪x, w⟫) * (1 - Real.sigmoid (-y * ⟪x, w⟫))) :=
    mul_nonneg (sq_nonneg y)
      (mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.2 (Real.sigmoid_lt_one _).le))
  have hvec : (Matrix.vecMulVec (⇑x) (⇑x)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (⇑x)
  exact hvec.smul hc

/-- Positive semidefiniteness of the empirical Hessian `lossHessian x y w`. -/
theorem posSemidef_lossHessian {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) : (lossHessian x y w).PosSemidef := by
  rw [lossHessian_def]
  classical
  have hsum : ∀ (s : Finset (Fin n)), (∑ i ∈ s, sampleLossHessian (x i) (y i) w).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (posSemidef_sampleLossHessian (x a) (y a) w).add ih
  exact (hsum Finset.univ).smul (inv_nonneg.2 (Nat.cast_nonneg n))

private lemma frobeniusNorm_vecMulVec_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    frobeniusNorm (Matrix.vecMulVec (⇑u) (⇑u)) = ‖u‖ ^ 2 := by
  rw [frobeniusNorm_def]
  have hsq : ∑ a : Fin d, ∑ b : Fin d, ((Matrix.vecMulVec (⇑u) (⇑u)) a b) ^ 2 =
      (∑ a : Fin d, (u a) ^ 2) ^ 2 := by
    calc
      ∑ a : Fin d, ∑ b : Fin d, (u a * u b) ^ 2
        = ∑ a : Fin d, ((u a) ^ 2 * ∑ b : Fin d, (u b) ^ 2) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
      _ = (∑ a : Fin d, (u a) ^ 2) * (∑ b : Fin d, (u b) ^ 2) := (Finset.sum_mul ..).symm
      _ = (∑ a : Fin d, (u a) ^ 2) ^ 2 := (sq _).symm
  rw [hsq, Real.sqrt_sq (Finset.sum_nonneg fun a _ ↦ sq_nonneg (u a))]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma frobeniusNorm_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobeniusNorm A := by
  rw [frobeniusNorm_def]
  exact Real.sqrt_nonneg _

section FrobeniusLemmas

open scoped Matrix.Norms.Frobenius

private lemma frobeniusNorm_smul_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix (Fin d) (Fin d) ℝ) : frobeniusNorm (c • A) = c * frobeniusNorm A := by
  have heq : frobeniusNorm (c • A) = ‖c • A‖ := by unfold frobeniusNorm; rfl
  have heqA : frobeniusNorm A = ‖A‖ := by unfold frobeniusNorm; rfl
  rw [heq, heqA, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

private lemma frobeniusNorm_sum_le {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobeniusNorm (f i) := by
  have heq : frobeniusNorm (∑ i ∈ s, f i) = ‖∑ i ∈ s, f i‖ := by unfold frobeniusNorm; rfl
  have heqi : ∀ i, frobeniusNorm (f i) = ‖f i‖ := fun i ↦ by unfold frobeniusNorm; rfl
  simp_rw [heq, heqi]
  exact norm_sum_le s f

end FrobeniusLemmas

/-- Frobenius norm bound `‖\nabla^2 \mathcal{L}_i(w)‖_F \le \min(1/4, \mathcal{L}_i(w))`. -/
theorem frobeniusNorm_sampleLossHessian_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    (hy : y = 1 ∨ y = -1) (hx : ‖x‖ ≤ 1) (w : EuclideanSpace ℝ (Fin d)) :
    frobeniusNorm (sampleLossHessian x y w) ≤ min (1 / 4) (sampleLoss x y w) := by
  rw [sampleLossHessian_def]
  have hy2 : y ^ 2 = 1 := by rcases hy with rfl | rfl <;> norm_num
  rw [hy2, one_mul]
  have hc0 : 0 ≤ Real.sigmoid (-y * ⟪x, w⟫) * (1 - Real.sigmoid (-y * ⟪x, w⟫)) :=
    mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.2 (Real.sigmoid_lt_one _).le)
  rw [frobeniusNorm_smul_nonneg hc0, frobeniusNorm_vecMulVec_self]
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  refine le_min ?_ ?_
  · calc
      Real.sigmoid (-y * ⟪x, w⟫) * (1 - Real.sigmoid (-y * ⟪x, w⟫)) * ‖x‖ ^ 2
        ≤ (1 / 4 : ℝ) * 1 := mul_le_mul (sigmoid_mul_one_sub_le_quarter _) hx2
            (sq_nonneg _) (by norm_num)
      _ = 1 / 4 := mul_one _
  · rw [sampleLoss_def]
    calc
      Real.sigmoid (-y * ⟪x, w⟫) * (1 - Real.sigmoid (-y * ⟪x, w⟫)) * ‖x‖ ^ 2
        ≤ Real.log (1 + Real.exp (-y * ⟪x, w⟫)) * 1 :=
          mul_le_mul (sigmoid_mul_one_sub_le_log_one_add_exp _) hx2
            (sq_nonneg _) (Real.log_nonneg (by linarith [Real.exp_pos (-y * ⟪x, w⟫)]))
      _ = Real.log (1 + Real.exp (-y * ⟪x, w⟫)) := mul_one _

/-- Empirical Hessian Frobenius norm bound `‖\mathbf{H}(w)‖_F \le \min(1/4, \mathcal{L}(w))`. -/
theorem frobeniusNorm_lossHessian_le {n d : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    (w : EuclideanSpace ℝ (Fin d)) :
    frobeniusNorm (lossHessian x y w) ≤ min (1 / 4) (logisticLoss x y w) := by
  rw [lossHessian_def, frobeniusNorm_smul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  have hsum : frobeniusNorm (∑ i : Fin n, sampleLossHessian (x i) (y i) w) ≤
      ∑ i : Fin n, frobeniusNorm (sampleLossHessian (x i) (y i) w) :=
    frobeniusNorm_sum_le Finset.univ _
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hn_pos : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  refine le_min ?_ ?_
  · calc
      (n : ℝ)⁻¹ * frobeniusNorm (∑ i : Fin n, sampleLossHessian (x i) (y i) w)
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, frobeniusNorm (sampleLossHessian (x i) (y i) w) :=
          mul_le_mul_of_nonneg_left hsum hn_pos
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            (frobeniusNorm_sampleLossHessian_le (hy i) (hx i) w).trans (min_le_left _ _)) hn_pos
      _ = 1 / 4 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hn0]
  · rw [logisticLoss_def]
    calc
      (n : ℝ)⁻¹ * frobeniusNorm (∑ i : Fin n, sampleLossHessian (x i) (y i) w)
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, frobeniusNorm (sampleLossHessian (x i) (y i) w) :=
          mul_le_mul_of_nonneg_left hsum hn_pos
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (x i) (y i) w :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            (frobeniusNorm_sampleLossHessian_le (hy i) (hx i) w).trans (min_le_right _ _)) hn_pos

/-- Operator-norm bound `‖A v‖ \le ‖A‖_F ‖v‖` in Euclidean norm. -/
theorem norm_mulVec_le_frobeniusNorm_mul_norm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (A.mulVec ⇑v)‖ ≤ frobeniusNorm A * ‖v‖ := by
  have hfrob2 : frobeniusNorm A ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
    rw [frobeniusNorm_def]
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hsq : ‖WithLp.toLp 2 (A.mulVec ⇑v)‖ ^ 2 ≤ (frobeniusNorm A * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, hfrob2, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v j)
  exact le_of_sq_le_sq hsq (mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg v))

/-- Every eigenvalue of a real symmetric matrix is bounded in magnitude by its Frobenius norm. -/
theorem abs_eigenvalues_le_frobeniusNorm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (j : Fin d) :
    |hA.eigenvalues j| ≤ frobeniusNorm A := by
  let ej : EuclideanSpace ℝ (Fin d) := hA.eigenvectorBasis j
  have hej_norm : ‖ej‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j
  have heig : A.mulVec ⇑ej = (hA.eigenvalues j) • ⇑ej := hA.mulVec_eigenvectorBasis j
  have hle := norm_mulVec_le_frobeniusNorm_mul_norm A ej
  rw [heig, hej_norm, mul_one] at hle
  have hnorm_smul : ‖WithLp.toLp 2 ((hA.eigenvalues j) • ⇑ej)‖ = |hA.eigenvalues j| := by
    have hto : WithLp.toLp 2 ((hA.eigenvalues j) • ⇑ej) = (hA.eigenvalues j) • ej := rfl
    rw [hto, norm_smul, Real.norm_eq_abs, hej_norm, mul_one]
  rwa [hnorm_smul] at hle

/-- Eigenvalue bound `\lambda_j(\mathbf{H}(w)) \le \min(1/4, \mathcal{L}(w))`. -/
theorem eigenvalues_lossHessian_le {n d : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    (w : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (isHermitian_lossHessian x y w).eigenvalues j ≤ min (1 / 4) (logisticLoss x y w) :=
  (le_abs_self _).trans ((abs_eigenvalues_le_frobeniusNorm _ j).trans
    (frobeniusNorm_lossHessian_le hn hy hx w))

/-- Quadratic form bound `v^\top \mathbf{H}(w) v \le \min(1/4, \mathcal{L}(w)) ‖v‖^2`. -/
theorem inner_lossHessian_mulVec_le {n d : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    (w v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, WithLp.toLp 2 ((lossHessian x y w).mulVec ⇑v)⟫ ≤
      min (1 / 4) (logisticLoss x y w) * ‖v‖ ^ 2 := by
  have hcs := abs_real_inner_le_norm v (WithLp.toLp 2 ((lossHessian x y w).mulVec ⇑v))
  have hmul := norm_mulVec_le_frobeniusNorm_mul_norm (lossHessian x y w) v
  have hfrob := frobeniusNorm_lossHessian_le hn hy hx w
  calc
    ⟪v, WithLp.toLp 2 ((lossHessian x y w).mulVec ⇑v)⟫
      ≤ |⟪v, WithLp.toLp 2 ((lossHessian x y w).mulVec ⇑v)⟫| := le_abs_self _
    _ ≤ ‖v‖ * ‖WithLp.toLp 2 ((lossHessian x y w).mulVec ⇑v)‖ := hcs
    _ ≤ ‖v‖ * (frobeniusNorm (lossHessian x y w) * ‖v‖) :=
        mul_le_mul_of_nonneg_left hmul (norm_nonneg v)
    _ = frobeniusNorm (lossHessian x y w) * ‖v‖ ^ 2 := by ring
    _ ≤ min (1 / 4) (logisticLoss x y w) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hfrob (sq_nonneg _)

/-- Directional derivative of `s ↦ ⟪\nabla \mathcal{L}_i(w + s v), u⟫` along a line. -/
theorem hasDerivAt_sampleLossGrad_inner_line {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (w v u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪sampleLossGrad x y (w + s • v), u⟫)
      ⟪u, WithLp.toLp 2 ((sampleLossHessian x y (w + t • v)).mulVec ⇑v)⟫ t := by
  let z : ℝ → ℝ := fun s ↦ -y * ⟪x, w + s • v⟫
  have hz : HasDerivAt z (-y * ⟪x, v⟫) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ ⟪x, w + s • v⟫) ⟪x, v⟫ t := by
      have heq : (fun s : ℝ ↦ ⟪x, w + s • v⟫) = (fun s ↦ ⟪x, w⟫ + s * ⟪x, v⟫) := by
        ext s; rw [inner_add_right, inner_smul_right]
      rw [heq]
      simpa using ((hasDerivAt_id t).mul_const ⟪x, v⟫).const_add ⟪x, w⟫
    simpa [z] using hline.const_mul (-y)
  have hsig : HasDerivAt (fun s ↦ Real.sigmoid (z s))
      (Real.sigmoid (z t) * (1 - Real.sigmoid (z t)) * (-y * ⟪x, v⟫)) t :=
    (Real.hasDerivAt_sigmoid (z t)).comp t hz
  have heq_fn : (fun s : ℝ ↦ ⟪sampleLossGrad x y (w + s • v), u⟫) =
      fun s ↦ (-y * ⟪x, u⟫) * Real.sigmoid (z s) := by
    ext s
    rw [sampleLossGrad_def, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial, z]
    ring
  rw [heq_fn]
  have hderiv := hsig.const_mul (-y * ⟪x, u⟫)
  have htarget : (-y * ⟪x, u⟫) *
      (Real.sigmoid (z t) * (1 - Real.sigmoid (z t)) * (-y * ⟪x, v⟫)) =
      ⟪u, WithLp.toLp 2 ((sampleLossHessian x y (w + t • v)).mulVec ⇑v)⟫ := by
    rw [sampleLossHessian_def]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, z]
    have hsum_eq : ∑ i : Fin d,
        (y ^ 2 * (Real.sigmoid (-y * ∑ j : Fin d, (w + t • v) j * x j) *
          (1 - Real.sigmoid (-y * ∑ j : Fin d, (w + t • v) j * x j))) *
          ∑ j : Fin d, x i * x j * v j) * u i =
        y ^ 2 * (Real.sigmoid (-y * ∑ j : Fin d, (w + t • v) j * x j) *
          (1 - Real.sigmoid (-y * ∑ j : Fin d, (w + t • v) j * x j)) *
          ((∑ i : Fin d, u i * x i) * (∑ j : Fin d, v j * x j))) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin d)) = Finset.univ) fun i _ ↦ ?_
      refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin d)) = Finset.univ) fun j _ ↦ ?_
      ring
    rw [hsum_eq]
    ring
  rwa [htarget] at hderiv

/-- Directional derivative of `s ↦ ⟪\nabla \mathcal{L}(w + s v), u⟫` along a line. -/
theorem hasDerivAt_lossGrad_inner_line {n d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (y : Fin n → ℝ)
    (w v u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪lossGrad x y (w + s • v), u⟫)
      ⟪u, WithLp.toLp 2 ((lossHessian x y (w + t • v)).mulVec ⇑v)⟫ t := by
  have heq : (fun s : ℝ ↦ ⟪lossGrad x y (w + s • v), u⟫) =
      fun s ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪sampleLossGrad (x i) (y i) (w + s • v), u⟫ := by
    ext s
    rw [lossGrad_def, inner_smul_left, starRingEnd_apply, star_trivial, sum_inner]
  rw [heq]
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
    hasDerivAt_sampleLossGrad_inner_line (x i) (y i) w v u t
  have hsmul := hsum.const_mul ((n : ℝ)⁻¹)
  have hrhs : (n : ℝ)⁻¹ * ∑ i : Fin n,
      ⟪u, WithLp.toLp 2 ((sampleLossHessian (x i) (y i) (w + t • v)).mulVec ⇑v)⟫ =
      ⟪u, WithLp.toLp 2 ((lossHessian x y (w + t • v)).mulVec ⇑v)⟫ := by
    rw [lossHessian_def]
    simp only [Matrix.smul_mulVec, Matrix.sum_mulVec]
    have hvec : WithLp.toLp 2 ((n : ℝ)⁻¹ •
        ∑ i : Fin n, (sampleLossHessian (x i) (y i) (w + t • v)).mulVec ⇑v) =
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          WithLp.toLp 2 ((sampleLossHessian (x i) (y i) (w + t • v)).mulVec ⇑v) := by
      ext k
      simp [Finset.sum_apply]
    rw [hvec, inner_smul_right, inner_sum]
  rwa [hrhs] at hsmul

/-- Global `(1/4)`-smoothness of the empirical logistic loss `\mathcal{L}`. -/
theorem hasLipschitzGrad_logisticLoss {n d : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1) :
    TauCeti.HasLipschitzGrad (1 / 4) (logisticLoss x y) (lossGrad x y) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun w ↦ hasFDerivAt_logisticLoss x y w, fun w₁ w₂ ↦ ?_⟩
  rcases eq_or_ne (lossGrad x y w₁ - lossGrad x y w₂) 0 with h0 | hne
  · rw [h0, norm_zero]
    positivity
  let gdiff := lossGrad x y w₁ - lossGrad x y w₂
  let u : EuclideanSpace ℝ (Fin d) := (‖gdiff‖⁻¹) • gdiff
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  have hinner_eq : ‖gdiff‖ = ⟪gdiff, u⟫ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
      mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hne)]
  let φ : ℝ → ℝ := fun t ↦ ⟪lossGrad x y (w₂ + t • (w₁ - w₂)), u⟫
  let φ' : ℝ → ℝ := fun t ↦
    ⟪u, WithLp.toLp 2 ((lossHessian x y (w₂ + t • (w₁ - w₂))).mulVec ⇑(w₁ - w₂))⟫
  have hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t :=
    fun t ↦ hasDerivAt_lossGrad_inner_line y w₂ (w₁ - w₂) u t
  have hcont : ContinuousOn φ (Icc 0 1) :=
    fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t _ ↦ hderiv t
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ φ' (by norm_num) hcont hdiff
  have hφ0 : φ 0 = ⟪lossGrad x y w₂, u⟫ := by simp [φ]
  have hφ1 : φ 1 = ⟪lossGrad x y w₁, u⟫ := by simp [φ]
  have hg_eq : ‖gdiff‖ = φ' c := by
    have hsub : φ 1 - φ 0 = ⟪gdiff, u⟫ := by
      rw [hφ1, hφ0, ← inner_sub_left]
    rw [hsub, ← hinner_eq] at hc
    linarith
  have hcs := abs_real_inner_le_norm u
    (WithLp.toLp 2 ((lossHessian x y (w₂ + c • (w₁ - w₂))).mulVec ⇑(w₁ - w₂)))
  have hmul := norm_mulVec_le_frobeniusNorm_mul_norm (lossHessian x y (w₂ + c • (w₁ - w₂)))
    (w₁ - w₂)
  have hfrob := (frobeniusNorm_lossHessian_le hn hy hx (w₂ + c • (w₁ - w₂))).trans (min_le_left _ _)
  calc
    ‖gdiff‖ ≤ |φ' c| := by rw [hg_eq]; exact le_abs_self _
    _ ≤ ‖u‖ * ‖WithLp.toLp 2 ((lossHessian x y (w₂ + c • (w₁ - w₂))).mulVec ⇑(w₁ - w₂))‖ := hcs
    _ = ‖WithLp.toLp 2 ((lossHessian x y (w₂ + c • (w₁ - w₂))).mulVec ⇑(w₁ - w₂))‖ := by
        rw [hu_norm, one_mul]
    _ ≤ frobeniusNorm (lossHessian x y (w₂ + c • (w₁ - w₂))) * ‖w₁ - w₂‖ := hmul
    _ ≤ (1 / 4 : ℝ) * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right hfrob (norm_nonneg _)

/-- Hessian matrix `\nabla^2 \ln \mathcal{L}(w) = \mathcal{L}(w)^{-2}`
`(\mathcal{L}(w) \mathbf{H}(w) - (\nabla \mathcal{L}(w))^{\otimes 2})` of `\ln \mathcal{L}`. -/
@[nolint defsWithUnderscore]
def logLossHessian {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (logisticLoss x y w ^ 2)⁻¹ •
    (logisticLoss x y w • lossHessian x y w -
      Matrix.vecMulVec (⇑(lossGrad x y w)) (⇑(lossGrad x y w)))

/-- Definitional formula for `logLossHessian`. -/
theorem logLossHessian_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    logLossHessian x y w =
      (logisticLoss x y w ^ 2)⁻¹ •
        (logisticLoss x y w • lossHessian x y w -
          Matrix.vecMulVec (⇑(lossGrad x y w)) (⇑(lossGrad x y w))) := by
  unfold logLossHessian; rfl

/-- Symmetry (Hermitian property) of `logLossHessian x y w`. -/
theorem isHermitian_logLossHessian {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    (logLossHessian x y w).IsHermitian := by
  rw [logLossHessian_def]
  have hvec : (Matrix.vecMulVec (⇑(lossGrad x y w)) (⇑(lossGrad x y w))).IsHermitian := by
    simpa using (Matrix.posSemidef_vecMulVec_self_star (⇑(lossGrad x y w))).isHermitian
  exact (((isHermitian_lossHessian x y w).smul (IsSelfAdjoint.all _)).sub hvec).smul
    (IsSelfAdjoint.all _)

/-- First Loewner inequality in Eq. (3) (`main.tex:322-324`):
`\nabla^2 \ln \mathcal{L}(w) \preccurlyeq \mathcal{L}(w)^{-1} \mathbf{H}(w)`. -/
theorem posSemidef_inv_smul_lossHessian_sub_logLossHessian {n d : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ((logisticLoss x y w)⁻¹ • lossHessian x y w - logLossHessian x y w).PosSemidef := by
  have hL : logisticLoss x y w ≠ 0 := (logisticLoss_pos hn x y w).ne'
  have heq : (logisticLoss x y w)⁻¹ • lossHessian x y w - logLossHessian x y w =
      (logisticLoss x y w ^ 2)⁻¹ • Matrix.vecMulVec (⇑(lossGrad x y w)) (⇑(lossGrad x y w)) := by
    rw [logLossHessian_def, smul_sub, smul_smul]
    have hcoeff : (logisticLoss x y w ^ 2)⁻¹ * logisticLoss x y w = (logisticLoss x y w)⁻¹ := by
      field_simp [hL]
    rw [hcoeff]
    abel
  rw [heq]
  have hvec : (Matrix.vecMulVec (⇑(lossGrad x y w)) (⇑(lossGrad x y w))).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (⇑(lossGrad x y w))
  exact hvec.smul (by positivity)

/-- Second Loewner inequality in Eq. (3) (`main.tex:322-324`):
`\mathcal{L}(w)^{-1} \mathbf{H}(w) \preccurlyeq \mathbf{I}`. -/
theorem posSemidef_one_sub_inv_smul_lossHessian {n d : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    (w : EuclideanSpace ℝ (Fin d)) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) - (logisticLoss x y w)⁻¹ • lossHessian x y w).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub
    ((isHermitian_lossHessian x y w).smul (IsSelfAdjoint.all _)), fun v ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hL : 0 < logisticLoss x y w := logisticLoss_pos hn x y w
  have hquad := (inner_lossHessian_mulVec_le hn hy hx w u).trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hinner_id : star v ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec v = ‖u‖ ^ 2 := by
    rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, u, Real.norm_eq_abs, sq]
  have hinner_H : star v ⬝ᵥ (lossHessian x y w).mulVec v =
      ⟪u, WithLp.toLp 2 ((lossHessian x y w).mulVec ⇑u)⟫ := by
    rw [PiLp.inner_apply]
    simp [dotProduct, u, mul_comm]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hinner_id, hinner_H]
  have hmul : (logisticLoss x y w)⁻¹ * ⟪u, WithLp.toLp 2 ((lossHessian x y w).mulVec ⇑u)⟫ ≤
      ‖u‖ ^ 2 := by
    calc
      (logisticLoss x y w)⁻¹ * ⟪u, WithLp.toLp 2 ((lossHessian x y w).mulVec ⇑u)⟫
        ≤ (logisticLoss x y w)⁻¹ * (logisticLoss x y w * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hquad (inv_nonneg.2 hL.le)
      _ = ‖u‖ ^ 2 := by field_simp [hL.ne']
  linarith

/-- Combined Loewner bound `\nabla^2 \ln \mathcal{L}(w) \preccurlyeq \mathbf{I}`. -/
theorem posSemidef_one_sub_logLossHessian {n d : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    (w : EuclideanSpace ℝ (Fin d)) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) - logLossHessian x y w).PosSemidef := by
  have hsplit : (1 : Matrix (Fin d) (Fin d) ℝ) - logLossHessian x y w =
      ((1 : Matrix (Fin d) (Fin d) ℝ) - (logisticLoss x y w)⁻¹ • lossHessian x y w) +
        ((logisticLoss x y w)⁻¹ • lossHessian x y w - logLossHessian x y w) := by
    abel
  rw [hsplit]
  exact (posSemidef_one_sub_inv_smul_lossHessian hn hy hx w).add
    (posSemidef_inv_smul_lossHessian_sub_logLossHessian hn x y w)

/-- `1`-smoothness quadratic upper bound for `\ln \mathcal{L}`. -/
theorem log_logisticLoss_smooth_descent {n d : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hx : ∀ i, ‖x i‖ ≤ 1)
    (w dir : EuclideanSpace ℝ (Fin d)) :
    Real.log (logisticLoss x y (w + dir)) ≤
      Real.log (logisticLoss x y w) + ⟪lossGrad x y w, dir⟫ / logisticLoss x y w +
        ‖dir‖ ^ 2 / 2 := by
  let L : ℝ → ℝ := fun t ↦ logisticLoss x y (w + t • dir)
  let L' : ℝ → ℝ := fun t ↦ ⟪lossGrad x y (w + t • dir), dir⟫
  let L'' : ℝ → ℝ := fun t ↦
    ⟪dir, WithLp.toLp 2 ((lossHessian x y (w + t • dir)).mulVec ⇑dir)⟫
  let φ : ℝ → ℝ := fun t ↦ Real.log (L t)
  let φ' : ℝ → ℝ := fun t ↦ L' t / L t
  have hL_pos : ∀ t : ℝ, 0 < L t := fun t ↦ logisticLoss_pos hn x y (w + t • dir)
  have hL_deriv : ∀ t : ℝ, HasDerivAt L (L' t) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ w + s • dir) dir t := by
      simpa using ((hasDerivAt_id t).smul_const dir).const_add w
    have hf := (hasFDerivAt_logisticLoss x y (w + t • dir)).comp_hasDerivAt t hline
    simpa [L, L', Function.comp_def] using hf
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
    (hL_deriv t).log (hL_pos t).ne'
  have hL'_deriv : ∀ t : ℝ, HasDerivAt L' (L'' t) t := fun t ↦
    hasDerivAt_lossGrad_inner_line y w dir dir t
  have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ'
      ((L'' t * L t - L' t * L' t) / (L t) ^ 2) t := fun t ↦
    (hL'_deriv t).div (hL_deriv t) (hL_pos t).ne'
  have hφ''_le : ∀ t : ℝ, (L'' t * L t - L' t * L' t) / (L t) ^ 2 ≤ ‖dir‖ ^ 2 := by
    intro t
    have hLt := hL_pos t
    have hhess := (inner_lossHessian_mulVec_le hn hy hx (w + t • dir) dir).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    have hnum : L'' t * L t - L' t * L' t ≤ (L t) ^ 2 * ‖dir‖ ^ 2 := by
      have h1 : L'' t * L t ≤ (L t * ‖dir‖ ^ 2) * L t :=
        mul_le_mul_of_nonneg_right hhess hLt.le
      nlinarith [sq_nonneg (L' t)]
    exact (div_le_iff₀ (sq_pos_of_pos hLt)).2 (by nlinarith)
  let ψ₁ : ℝ → ℝ := fun t ↦ φ' t - φ' 0 - ‖dir‖ ^ 2 * t
  have hψ₁_deriv : ∀ t : ℝ, HasDerivAt ψ₁
      ((L'' t * L t - L' t * L' t) / (L t) ^ 2 - ‖dir‖ ^ 2) t := by
    intro t
    have hc : HasDerivAt (fun _ : ℝ ↦ φ' 0) 0 t := hasDerivAt_const t (φ' 0)
    have hl : HasDerivAt (fun s : ℝ ↦ ‖dir‖ ^ 2 * s) (‖dir‖ ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (‖dir‖ ^ 2)
    simpa [ψ₁] using ((hφ'_deriv t).fun_sub hc).fun_sub hl
  have hψ₁_anti : Antitone ψ₁ :=
    antitone_of_hasDerivAt_nonpos hψ₁_deriv fun t ↦ sub_nonpos.2 (hφ''_le t)
  have hψ₁_nonpos : ∀ t : ℝ, 0 ≤ t → ψ₁ t ≤ 0 := fun t ht ↦ by
    have h0 : ψ₁ 0 = 0 := by simp [ψ₁]
    exact (hψ₁_anti ht).trans_eq h0
  let ψ₀ : ℝ → ℝ := fun t ↦ φ t - φ 0 - φ' 0 * t - (‖dir‖ ^ 2 / 2) * t ^ 2
  have hψ₀_deriv : ∀ t : ℝ, HasDerivAt ψ₀ (ψ₁ t) t := by
    intro t
    have hc : HasDerivAt (fun _ : ℝ ↦ φ 0) 0 t := hasDerivAt_const t (φ 0)
    have hl : HasDerivAt (fun s : ℝ ↦ φ' 0 * s) (φ' 0) t := by
      simpa using (hasDerivAt_id t).const_mul (φ' 0)
    have hq : HasDerivAt (fun s : ℝ ↦ (‖dir‖ ^ 2 / 2) * s ^ 2) (‖dir‖ ^ 2 * t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      convert hsq.const_mul (‖dir‖ ^ 2 / 2) using 1
      ring
    have hsub := (((hφ_deriv t).fun_sub hc).fun_sub hl).fun_sub hq
    have hval : φ' t - 0 - φ' 0 - ‖dir‖ ^ 2 * t = ψ₁ t := by simp [ψ₁]
    rwa [hval] at hsub
  have hψ₀_anti : AntitoneOn ψ₀ (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ ↦ (hψ₀_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψ₀_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hψ₀_deriv t).deriv]
    exact hψ₁_nonpos t ht.le
  have hle1 := hψ₀_anti (mem_Ici.2 le_rfl) (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1)) zero_le_one
  simp only [ψ₀, φ, φ', L, L', zero_smul, add_zero, one_smul, mul_zero, mul_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self] at hle1
  linarith

end Papers.arxiv_2602_18946

end
end
