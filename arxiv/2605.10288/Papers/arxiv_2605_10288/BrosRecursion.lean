module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2605_10288.BilevelSmoothness

import Mathlib.Tactic.Positivity

/-!
# BROS Single-Loop Recursion, Regularity Bridges, Tracking Constants, and Filtered Process

This module formalizes the single-loop coupled bilevel optimization recursion, the continuity,
strong-measurability, and square-integrability (`MemLp · 2 P`) regularity bridges for
`BilevelSmoothModel`, the variance and tracking constants, and the filtered probability-space
process `BrosFilteredProcess` on `(Ω, mΩ, P)` with filtration `ℱ : Filtration ℕ mΩ`, together with
its expected tracking errors and expected Lyapunov stationarity decomposition, from *BROS:
Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop Bilevel Optimization*
(`arXiv:2605.10288v2`).

## Main declarations

* `Papers.arxiv_2605_10288.stepX`, `stepY`, `stepZ`, `stepH`, `IsBrosRecursion`: coupled
  single-loop update operators and trajectory predicate.
* `BilevelSmoothModel.lyapunovV`, `BilevelSmoothModel.norm_hypergrad_sq_le_two_mul_lyapunovV`:
  Lyapunov stationarity quantity $V_k := \|x_+^k - x^k\|^2 + \|h^k - \nabla \Phi(x^k)\|^2$ and
  stationarity dominance $\|\nabla \Phi(x^k)\|^2 \le 2 V_k$.
* `BilevelSmoothModel.continuous_YStar`, `continuous_ZStar`, `continuous_hypergrad`,
  `continuous_bilevelObj`, `continuous_gradGY_joint`, `continuous_fullSpaceDirZ`,
  `continuous_fullSpaceDirX`, `stronglyMeasurable_*`, `memLp_*`, `integrable_bilevelObj`:
  continuity, measurability, and $L^2(P)$ regularity bridges.
* `sigmaYSq`, `lambdaZ`, `BilevelSmoothModel.{lambdaY,BZY,barSigmaS0Sq,CYx,CY0,CY1}`,
  `BilevelSmoothModel.{CZx,CZ0,CZ1,cwZ,sigmaWSq,sigmaHStepSq,Cm}`: variance and tracking
  constants.
* `BrosFilteredProcess`, `BrosFilteredProcess.{errX,errY,errZ,errH,errBias,expLyapunov,expGradSq}`,
  `BrosFilteredProcess.expLyapunov_eq_errX_add_errH`,
  `BrosFilteredProcess.expGradSq_le_two_mul_expLyapunov`: filtered stochastic recursion and
  expected Lyapunov stationarity quantities.

## Source correspondence

* Algorithm 1: `stepX`, `stepY`, `stepZ`, `stepH`, `IsBrosRecursion`,
  `BilevelSmoothModel.lyapunovV`, `BrosFilteredProcess`,
  `BrosFilteredProcess.expLyapunov_eq_errX_add_errH`,
  `BrosFilteredProcess.expGradSq_le_two_mul_expLyapunov`.
* Lemma 1:
  `BilevelSmoothModel.Cm`.
* Lemma 5:
  `sigmaYSq`, `lambdaZ`, `BilevelSmoothModel.{lambdaY,BZY,barSigmaS0Sq,CYx,CY0,CY1,CZx,CZ0,CZ1}`.
* Lemma 7:
  `BilevelSmoothModel.{cwZ,sigmaWSq,sigmaHStepSq}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2605_10288

/-! ### 1. Single-Loop Recursion and Lyapunov Quantity -/

section AlgorithmRecursion

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Upper-level primal update step $x^{k+1} = x^k - \alpha_k h^k$. -/
def stepX (x h : X) (α : ℝ) : X := x - α • h
theorem stepX_def (x h : X) (α : ℝ) : stepX x h α = x - α • h := rfl
@[simp, grind =] theorem stepX_zero (x h : X) : stepX x h 0 = x := by simp [stepX_def]

/-- Lower-level projected-direction update step
$\boldsymbol Y^{k+1} = \boldsymbol Y^k - \beta_k \widehat{\boldsymbol V}^{k+1}$. -/
def stepY (y VHat : Y) (β : ℝ) : Y := y - β • VHat
theorem stepY_def (y VHat : Y) (β : ℝ) : stepY y VHat β = y - β • VHat := rfl
@[simp, grind =] theorem stepY_zero (y VHat : Y) : stepY y VHat 0 = y := by simp [stepY_def]

/-- Auxiliary-level bias-corrected update step
$\boldsymbol Z^{k+1} = \boldsymbol Z^k - \gamma_k \widehat{\boldsymbol S}^{k+1}$. -/
def stepZ (z SHat : Y) (γ : ℝ) : Y := z - γ • SHat
theorem stepZ_def (z SHat : Y) (γ : ℝ) : stepZ z SHat γ = z - γ • SHat := rfl
@[simp, grind =] theorem stepZ_zero (z SHat : Y) : stepZ z SHat 0 = z := by simp [stepZ_def]

/-- Moving-average hypergradient estimator update step
$h^{k+1} = (1 - \theta_k) h^k + \theta_k \widehat W^{k+1}$. -/
def stepH (h WHat : X) (θ : ℝ) : X := (1 - θ) • h + θ • WHat
theorem stepH_def (h WHat : X) (θ : ℝ) : stepH h WHat θ = (1 - θ) • h + θ • WHat := rfl
@[simp, grind =] theorem stepH_zero (h WHat : X) : stepH h WHat 0 = h := by simp [stepH_def]
@[simp, grind =] theorem stepH_one (h WHat : X) : stepH h WHat 1 = WHat := by simp [stepH_def]

/-- The moving-average increment satisfies $h^{k+1} - h^k = \theta_k (\widehat W^{k+1} - h^k)$. -/
theorem stepH_sub_self (h WHat : X) (θ : ℝ) : stepH h WHat θ - h = θ • (WHat - h) := by
  rw [stepH_def, sub_smul, one_smul, smul_sub]; abel

/-- Coupled single-loop trajectory predicate for the four-variable bilevel recursion. -/
structure IsBrosRecursion (x h WHat : ℕ → X) (ySeq zSeq VHat SHat : ℕ → Y)
    (α β γ θ : ℕ → ℝ) : Prop where
  /-- Upper-level update $x^{k+1} = x^k - \alpha_k h^k$. -/
  x_step : ∀ k : ℕ, x (k + 1) = stepX (x k) (h k) (α k)
  /-- Lower-level update
  $\boldsymbol Y^{k+1} = \boldsymbol Y^k - \beta_k \widehat{\boldsymbol V}^{k+1}$. -/
  Y_step : ∀ k : ℕ, ySeq (k + 1) = stepY (ySeq k) (VHat k) (β k)
  /-- Auxiliary-level update
  $\boldsymbol Z^{k+1} = \boldsymbol Z^k - \gamma_k \widehat{\boldsymbol S}^{k+1}$. -/
  Z_step : ∀ k : ℕ, zSeq (k + 1) = stepZ (zSeq k) (SHat k) (γ k)
  /-- Moving-average update $h^{k+1} = (1 - \theta_k) h^k + \theta_k \widehat W^{k+1}$. -/
  h_step : ∀ k : ℕ, h (k + 1) = stepH (h k) (WHat k) (θ k)

namespace BilevelSmoothModel

variable (M : BilevelSmoothModel X Y)

/-- Lyapunov stationarity quantity $V_k := \|x_+^k - x^k\|^2 + \|h^k - \nabla \Phi(x^k)\|^2$. -/
def lyapunovV (x h : ℕ → X) (k : ℕ) : ℝ :=
  ‖xPlus x h k - x k‖ ^ 2 + ‖h k - M.hypergrad (x k)‖ ^ 2
theorem lyapunovV_def (x h : ℕ → X) (k : ℕ) :
    M.lyapunovV x h k = ‖xPlus x h k - x k‖ ^ 2 + ‖h k - M.hypergrad (x k)‖ ^ 2 := rfl
@[simp, grind =] theorem lyapunovV_eq_norm_sq_add (x h : ℕ → X) (k : ℕ) :
    M.lyapunovV x h k = ‖h k‖ ^ 2 + ‖h k - M.hypergrad (x k)‖ ^ 2 := by
  rw [lyapunovV_def, norm_xPlus_sub_self]
/-- Nonnegativity of the Lyapunov quantity $V_k \ge 0$. -/
theorem lyapunovV_nonneg (x h : ℕ → X) (k : ℕ) : 0 ≤ M.lyapunovV x h k := by
  rw [lyapunovV_def]; positivity

/-- Pointwise stationarity dominance
$\|\nabla \Phi(x)\|^2 \le 2 (\|h\|^2 + \|h - \nabla \Phi(x)\|^2)$. -/
theorem norm_hypergrad_sq_le_two_mul_add (x hk : X) :
    ‖M.hypergrad x‖ ^ 2 ≤ 2 * (‖hk‖ ^ 2 + ‖hk - M.hypergrad x‖ ^ 2) := by
  have htri : ‖M.hypergrad x‖ ≤ ‖hk‖ + ‖hk - M.hypergrad x‖ := by
    calc ‖M.hypergrad x‖ = ‖hk - (hk - M.hypergrad x)‖ := congrArg norm (by abel)
      _ ≤ ‖hk‖ + ‖hk - M.hypergrad x‖ := norm_sub_le _ _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖hk‖ - ‖hk - M.hypergrad x‖)]

/-- Trajectory stationarity dominance $\|\nabla \Phi(x^k)\|^2 \le 2 V_k$. -/
theorem norm_hypergrad_sq_le_two_mul_lyapunovV (x h : ℕ → X) (k : ℕ) :
    ‖M.hypergrad (x k)‖ ^ 2 ≤ 2 * M.lyapunovV x h k := by
  rw [lyapunovV_eq_norm_sq_add]; exact M.norm_hypergrad_sq_le_two_mul_add (x k) (h k)

end BilevelSmoothModel

end AlgorithmRecursion

/-! ### 2. Continuity, Measurability, and $L^2$ Regularity Bridges -/

section ContinuityAndMemLp

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma continuous_of_norm_sub_le {A B : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] {f : A → B} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ a₁ a₂ : A, ‖f a₁ - f a₂‖ ≤ L * ‖a₁ - a₂‖) : Continuous f := by
  rw [Metric.continuous_iff]; intro a ε hε
  refine ⟨ε / L, div_pos hε hL, fun a' ha' ↦ ?_⟩
  rw [dist_eq_norm] at ha' ⊢
  exact (hlip a' a).trans_lt ((mul_lt_mul_of_pos_left ha' hL).trans_eq (mul_div_cancel₀ ε hL.ne'))

private lemma continuous_of_prod_l2_lip {A B C : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] [SeminormedAddCommGroup C] {f : A → B → C} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ a₁ a₂ b₁ b₂, ‖f a₁ b₁ - f a₂ b₂‖ ≤ L * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖b₁ - b₂‖ ^ 2)) :
    Continuous (fun p : A × B ↦ f p.1 p.2) := by
  refine continuous_of_norm_sub_le (L := L * Real.sqrt 2) (by positivity) fun p q ↦ ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖) 2
  have hsq : ‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2 ≤ 2 * ‖p - q‖ ^ 2 := by
    change ‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2 ≤ 2 * (max ‖p.1 - q.1‖ ‖p.2 - q.2‖) ^ 2; linarith
  have hrt : Real.sqrt (‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) ≤ Real.sqrt 2 * ‖p - q‖ :=
    (Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg _)])
  exact (hlip p.1 q.1 p.2 q.2).trans ((mul_le_mul_of_nonneg_left hrt hL.le).trans_eq (by ring))

private lemma continuous_clm_eval {A E F : Type*} [SeminormedAddCommGroup A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : A → (E →L[ℝ] F)} (hT : Continuous T) : Continuous (fun p : A × E ↦ T p.1 p.2) := by
  rw [Metric.continuous_iff]; intro ⟨a, v⟩ ε hε
  obtain ⟨δ₁, hδ₁, hTδ⟩ := (Metric.continuous_iff.1 hT) a (ε / (2 * (‖v‖ + 1))) (by positivity)
  let M_op : ℝ := ‖T a‖ + ε / (2 * (‖v‖ + 1)) + 1
  have hM_pos : 0 < M_op := by positivity
  refine ⟨min δ₁ (ε / (2 * M_op)), lt_min hδ₁ (by positivity), fun ⟨a', v'⟩ hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hp
  have hT_lt : ‖T a' - T a‖ < ε / (2 * (‖v‖ + 1)) := by
    simpa [dist_eq_norm] using hTδ a' (hp.1.trans_le (min_le_left _ _))
  have hTa'_le : ‖T a'‖ ≤ M_op := by
    have := norm_sub_norm_le (T a') (T a); dsimp only [M_op]; linarith
  have hv' : ‖v' - v‖ < ε / (2 * M_op) := by
    simpa [dist_eq_norm] using hp.2.trans_le (min_le_right _ _)
  rw [dist_eq_norm, show T a' v' - T a v = T a' (v' - v) + (T a' - T a) v by simp [map_sub]]
  have h1 : ‖T a' (v' - v)‖ < ε / 2 :=
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hTa'_le
      (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left hv' hM_pos).trans_eq (by field_simp [hM_pos.ne']))
  have hv1 : ‖v‖ + 1 ≠ 0 := by positivity
  have h2 : ‖(T a' - T a) v‖ < ε / 2 :=
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (by linarith : ‖v‖ ≤ ‖v‖ + 1) (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_right hT_lt (by positivity)).trans_eq (by field_simp [hv1]))
  linarith [norm_add_le (T a' (v' - v)) ((T a' - T a) v)]

private lemma norm_le_of_prod_l2_lip {A B C : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] [SeminormedAddCommGroup C] {f : A → B → C} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ a₁ a₂ b₁ b₂, ‖f a₁ b₁ - f a₂ b₂‖ ≤ L * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖b₁ - b₂‖ ^ 2))
    (a : A) (b : B) : ‖f a b‖ ≤ ‖f 0 0‖ + L * (‖a‖ + ‖b‖) := by
  have h := hlip a 0 b 0; rw [sub_zero, sub_zero] at h
  have hrt : Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ ‖a‖ + ‖b‖ :=
    (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg a, norm_nonneg b] :
        ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2)).trans_eq
      (Real.sqrt_sq (add_nonneg (norm_nonneg a) (norm_nonneg b)))
  have hmul := mul_le_mul_of_nonneg_left hrt hL
  linarith [norm_le_insert' (f a b) (f 0 0)]

private lemma memLp_of_lip_zero {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedAddCommGroup F] {f : E → F} {L : ℝ}
    (hf : Continuous f) (hlip : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    {x : Ω → E} (hx : MemLp x 2 P) : MemLp (fun ω ↦ f (x ω)) 2 P := by
  refine ((memLp_const ‖f 0‖).add (hx.norm.const_mul L)).mono'
    (hf.comp_aestronglyMeasurable hx.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
  have h := hlip (x ω) 0; rw [sub_zero] at h
  change ‖f (x ω)‖ ≤ ‖f 0‖ + L * ‖x ω‖
  linarith [norm_le_insert' (f (x ω)) (f 0)]

namespace BilevelSmoothModel

variable (M : BilevelSmoothModel X Y)

/-- Global continuity of the lower-level minimizer mapping $Y^* : X \to Y$. -/
theorem continuous_YStar : Continuous M.YStar :=
  continuous_of_norm_sub_le M.LYStar_pos M.norm_YStar_sub_le
/-- Global continuity of the auxiliary minimizer mapping $Z^* : X \to Y$. -/
theorem continuous_ZStar : Continuous M.ZStar :=
  continuous_of_norm_sub_le M.LZStar_pos M.norm_ZStar_sub_le
/-- Global continuity of the hypergradient $\nabla \Phi : X \to X$. -/
theorem continuous_hypergrad : Continuous M.hypergrad :=
  M.hasLipschitzGrad_bilevelObj.continuous_grad
/-- Global continuity of the bilevel objective $\Phi : X \to \mathbb{R}$. -/
theorem continuous_bilevelObj : Continuous M.bilevelObj :=
  M.hasLipschitzGrad_bilevelObj.continuous
/-- Joint continuity of $(x, y) \mapsto \nabla_Y g(x, y)$. -/
theorem continuous_gradGY_joint : Continuous (fun p : X × Y ↦ M.gradGY p.1 p.2) :=
  continuous_of_prod_l2_lip M.L_g1_pos M.norm_gradGY_sub_le

/-- Joint continuity of $(x, y, z) \mapsto D_Z(x, y, z)$. -/
theorem continuous_fullSpaceDirZ :
    Continuous (fun p : X × Y × Y ↦ M.fullSpaceDirZ p.1 p.2.1 p.2.2) := by
  have hxy : Continuous (fun p : X × Y × Y ↦ (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have h1 : Continuous (fun p : X × Y × Y ↦ M.hessGYY p.1 p.2.1 p.2.2) :=
    (continuous_clm_eval (continuous_of_prod_l2_lip M.L_g2_pos M.lipschitz_hessGYY)).comp
      (hxy.prodMk (continuous_snd.comp continuous_snd))
  have h2 : Continuous (fun p : X × Y × Y ↦ M.gradFY p.1 p.2.1) :=
    (continuous_of_prod_l2_lip M.L_f1_pos M.norm_gradFY_sub_le).comp hxy
  exact h1.sub h2

/-- Joint continuity of $(x, y, z) \mapsto D_x(x, y, z)$. -/
theorem continuous_fullSpaceDirX :
    Continuous (fun p : X × Y × Y ↦ M.fullSpaceDirX p.1 p.2.1 p.2.2) := by
  have hxy : Continuous (fun p : X × Y × Y ↦ (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have h1 : Continuous (fun p : X × Y × Y ↦ M.gradFX p.1 p.2.1) :=
    (continuous_of_prod_l2_lip M.L_f1_pos M.norm_gradFX_sub_le).comp hxy
  have h2 : Continuous (fun p : X × Y × Y ↦ M.jacGXY p.1 p.2.1 p.2.2) :=
    (continuous_clm_eval (continuous_of_prod_l2_lip M.L_g2_pos M.lipschitz_jacGXY)).comp
      (hxy.prodMk (continuous_snd.comp continuous_snd))
  exact h1.sub h2

section MeasurableAndMemLp

variable {Ω : Type*} {mΩ m : MeasurableSpace Ω} {P : Measure Ω}

/-- Strong measurability of $Y^*(x)$. -/
theorem stronglyMeasurable_YStar {x : Ω → X} (hx : StronglyMeasurable[m] x) :
    StronglyMeasurable[m] (fun ω ↦ M.YStar (x ω)) :=
  M.continuous_YStar.comp_stronglyMeasurable hx
/-- Strong measurability of $Z^*(x)$. -/
theorem stronglyMeasurable_ZStar {x : Ω → X} (hx : StronglyMeasurable[m] x) :
    StronglyMeasurable[m] (fun ω ↦ M.ZStar (x ω)) :=
  M.continuous_ZStar.comp_stronglyMeasurable hx
/-- Strong measurability of $\nabla \Phi(x)$. -/
theorem stronglyMeasurable_hypergrad {x : Ω → X} (hx : StronglyMeasurable[m] x) :
    StronglyMeasurable[m] (fun ω ↦ M.hypergrad (x ω)) :=
  M.continuous_hypergrad.comp_stronglyMeasurable hx
/-- Strong measurability of $\nabla_Y g(x, y)$. -/
theorem stronglyMeasurable_gradGY {x : Ω → X} {y : Ω → Y}
    (hx : StronglyMeasurable[m] x) (hy : StronglyMeasurable[m] y) :
    StronglyMeasurable[m] (fun ω ↦ M.gradGY (x ω) (y ω)) :=
  M.continuous_gradGY_joint.comp_stronglyMeasurable (hx.prodMk hy)
/-- Strong measurability of $D_Z(x, y, z)$. -/
theorem stronglyMeasurable_fullSpaceDirZ {x : Ω → X} {y z : Ω → Y}
    (hx : StronglyMeasurable[m] x) (hy : StronglyMeasurable[m] y) (hz : StronglyMeasurable[m] z) :
    StronglyMeasurable[m] (fun ω ↦ M.fullSpaceDirZ (x ω) (y ω) (z ω)) :=
  M.continuous_fullSpaceDirZ.comp_stronglyMeasurable (hx.prodMk (hy.prodMk hz))
/-- Strong measurability of $D_x(x, y, z)$. -/
theorem stronglyMeasurable_fullSpaceDirX {x : Ω → X} {y z : Ω → Y}
    (hx : StronglyMeasurable[m] x) (hy : StronglyMeasurable[m] y) (hz : StronglyMeasurable[m] z) :
    StronglyMeasurable[m] (fun ω ↦ M.fullSpaceDirX (x ω) (y ω) (z ω)) :=
  M.continuous_fullSpaceDirX.comp_stronglyMeasurable (hx.prodMk (hy.prodMk hz))

variable [IsFiniteMeasure P]

/-- Square-integrability of $Y^*(x)$ for $x \in L^2(P; X)$. -/
theorem memLp_YStar {x : Ω → X} (hx : MemLp x 2 P) : MemLp (fun ω ↦ M.YStar (x ω)) 2 P :=
  memLp_of_lip_zero M.continuous_YStar M.norm_YStar_sub_le hx

/-- Square-integrability of $Z^*(x)$ for $x \in L^2(P; X)$. -/
theorem memLp_ZStar {x : Ω → X} (hx : MemLp x 2 P) : MemLp (fun ω ↦ M.ZStar (x ω)) 2 P :=
  (memLp_const (M.L_f0 / M.μ_g)).mono'
    (M.continuous_ZStar.comp_aestronglyMeasurable hx.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ M.norm_ZStar_le (x ω))

/-- Square-integrability of $\nabla \Phi(x)$ for $x \in L^2(P; X)$. -/
theorem memLp_hypergrad {x : Ω → X} (hx : MemLp x 2 P) :
    MemLp (fun ω ↦ M.hypergrad (x ω)) 2 P :=
  memLp_of_lip_zero M.continuous_hypergrad M.norm_hypergrad_sub_le hx

/-- Square-integrability of $\nabla_Y g(x, y)$ for $x \in L^2(P; X)$ and $y \in L^2(P; Y)$. -/
theorem memLp_gradGY {x : Ω → X} {y : Ω → Y} (hx : MemLp x 2 P) (hy : MemLp y 2 P) :
    MemLp (fun ω ↦ M.gradGY (x ω) (y ω)) 2 P :=
  ((memLp_const ‖M.gradGY 0 0‖).add ((hx.norm.add hy.norm).const_mul M.L_g1)).mono'
    (M.continuous_gradGY_joint.comp_aestronglyMeasurable
      (hx.aestronglyMeasurable.prodMk hy.aestronglyMeasurable))
    (Eventually.of_forall fun ω ↦
      norm_le_of_prod_l2_lip M.L_g1_pos.le M.norm_gradGY_sub_le (x ω) (y ω))

/-- Square-integrability of $D_Z(x, y, z)$ for $x, y, z \in L^2$. -/
theorem memLp_fullSpaceDirZ {x : Ω → X} {y z : Ω → Y}
    (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hz : MemLp z 2 P) :
    MemLp (fun ω ↦ M.fullSpaceDirZ (x ω) (y ω) (z ω)) 2 P := by
  refine ((hz.norm.const_mul M.L_g1).add
      ((memLp_const ‖M.gradFY 0 0‖).add ((hx.norm.add hy.norm).const_mul M.L_f1))).mono'
    (M.continuous_fullSpaceDirZ.comp_aestronglyMeasurable
      (hx.aestronglyMeasurable.prodMk (hy.aestronglyMeasurable.prodMk hz.aestronglyMeasurable)))
    (Eventually.of_forall fun ω ↦ ?_)
  change ‖M.hessGYY (x ω) (y ω) (z ω) - M.gradFY (x ω) (y ω)‖ ≤
    M.L_g1 * ‖z ω‖ + (‖M.gradFY 0 0‖ + M.L_f1 * (‖x ω‖ + ‖y ω‖))
  have hH : ‖M.hessGYY (x ω) (y ω) (z ω)‖ ≤ M.L_g1 * ‖z ω‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (M.norm_hessGYY_le (x ω) (y ω)) (norm_nonneg _))
  have hF := norm_le_of_prod_l2_lip M.L_f1_pos.le M.norm_gradFY_sub_le (x ω) (y ω)
  linarith [norm_sub_le (M.hessGYY (x ω) (y ω) (z ω)) (M.gradFY (x ω) (y ω))]

/-- Square-integrability of $D_x(x, y, z)$ for $x, y, z \in L^2$. -/
theorem memLp_fullSpaceDirX {x : Ω → X} {y z : Ω → Y}
    (hx : MemLp x 2 P) (hy : MemLp y 2 P) (hz : MemLp z 2 P) :
    MemLp (fun ω ↦ M.fullSpaceDirX (x ω) (y ω) (z ω)) 2 P := by
  refine (((memLp_const ‖M.gradFX 0 0‖).add ((hx.norm.add hy.norm).const_mul M.L_f1)).add
      (hz.norm.const_mul M.L_g1)).mono'
    (M.continuous_fullSpaceDirX.comp_aestronglyMeasurable
      (hx.aestronglyMeasurable.prodMk (hy.aestronglyMeasurable.prodMk hz.aestronglyMeasurable)))
    (Eventually.of_forall fun ω ↦ ?_)
  change ‖M.gradFX (x ω) (y ω) - M.jacGXY (x ω) (y ω) (z ω)‖ ≤
    ‖M.gradFX 0 0‖ + M.L_f1 * (‖x ω‖ + ‖y ω‖) + M.L_g1 * ‖z ω‖
  have hJ : ‖M.jacGXY (x ω) (y ω) (z ω)‖ ≤ M.L_g1 * ‖z ω‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (M.norm_jacGXY_le (x ω) (y ω)) (norm_nonneg _))
  have hF := norm_le_of_prod_l2_lip M.L_f1_pos.le M.norm_gradFX_sub_le (x ω) (y ω)
  linarith [norm_sub_le (M.gradFX (x ω) (y ω)) (M.jacGXY (x ω) (y ω) (z ω))]

/-- Integrability of $\Phi(x)$ for $x \in L^2(P; X)$. -/
theorem integrable_bilevelObj {x : Ω → X} (hx : MemLp x 2 P) :
    Integrable (fun ω ↦ M.bilevelObj (x ω)) P := by
  have hdom : Integrable
      (fun ω ↦ |M.bilevelObj 0| + ‖M.hypergrad 0‖ * ‖x ω‖ + (M.LNablaPhi / 2) * ‖x ω‖ ^ 2) P :=
    ((integrable_const |M.bilevelObj 0|).add
        ((hx.integrable one_le_two).norm.const_mul ‖M.hypergrad 0‖)).add
      ((hx.integrable_norm_pow (by norm_num)).const_mul (M.LNablaPhi / 2))
  refine hdom.mono' (M.continuous_bilevelObj.comp_aestronglyMeasurable hx.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsand := M.hasLipschitzGrad_bilevelObj.abs_sub_sub_inner_le 0 (x ω); rw [sub_zero] at hsand
  have hcs := abs_real_inner_le_norm (M.hypergrad 0) (x ω)
  have h1 : |M.bilevelObj (x ω)| ≤
      |M.bilevelObj (x ω) - M.bilevelObj 0 - ⟪M.hypergrad 0, x ω⟫| +
        |M.bilevelObj 0 + ⟪M.hypergrad 0, x ω⟫| := by
    simpa only [sub_add_add_cancel, sub_add_cancel] using
      abs_add_le (M.bilevelObj (x ω) - M.bilevelObj 0 - ⟪M.hypergrad 0, x ω⟫)
        (M.bilevelObj 0 + ⟪M.hypergrad 0, x ω⟫)
  linarith [abs_add_le (M.bilevelObj 0) ⟪M.hypergrad 0, x ω⟫]

end MeasurableAndMemLp

end BilevelSmoothModel

end ContinuityAndMemLp

/-! ### 3. Variance and Tracking Constants -/

section TrackingConstants

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Lower-level lifted gradient variance baseline $\sigma_Y^2 := \omega_P \tilde\sigma_{g,1}^2$. -/
def sigmaYSq (ω_P σ_g1 : ℝ) : ℝ := ω_P * σ_g1 ^ 2
theorem sigmaYSq_def (ω_P σ_g1 : ℝ) : sigmaYSq ω_P σ_g1 = ω_P * σ_g1 ^ 2 := rfl
@[simp, grind =] theorem sigmaYSq_zero_right (ω_P : ℝ) : sigmaYSq ω_P 0 = 0 := by
  simp [sigmaYSq_def]
/-- Nonnegativity $\sigma_Y^2 \ge 0$ when $\omega_P \ge 0$. -/
theorem sigmaYSq_nonneg {ω_P : ℝ} (hω : 0 ≤ ω_P) (σ_g1 : ℝ) : 0 ≤ sigmaYSq ω_P σ_g1 := by
  rw [sigmaYSq_def]; positivity

/-- Auxiliary-level variance coefficient $\Lambda_Z := 2 \Lambda_S$. -/
def lambdaZ (Λ_S : ℝ) : ℝ := 2 * Λ_S
theorem lambdaZ_def (Λ_S : ℝ) : lambdaZ Λ_S = 2 * Λ_S := rfl
@[simp, grind =] theorem lambdaZ_zero : lambdaZ 0 = 0 := by simp [lambdaZ_def]
/-- Nonnegativity $\Lambda_Z \ge 0$ when $\Lambda_S \ge 0$. -/
theorem lambdaZ_nonneg {Λ_S : ℝ} (hΛ : 0 ≤ Λ_S) : 0 ≤ lambdaZ Λ_S := by
  rw [lambdaZ_def]; positivity

namespace BilevelSmoothModel

variable (M : BilevelSmoothModel X Y)

/-- Lower-level projection-distortion variance coefficient
$\Lambda_Y := (\omega_P - 1) L_{g,1}^2$. -/
def lambdaY (ω_P : ℝ) : ℝ := (ω_P - 1) * M.L_g1 ^ 2
theorem lambdaY_def (ω_P : ℝ) : M.lambdaY ω_P = (ω_P - 1) * M.L_g1 ^ 2 := rfl
@[simp, grind =] theorem lambdaY_one : M.lambdaY 1 = 0 := by simp [lambdaY_def]
/-- Nonnegativity $\Lambda_Y \ge 0$ when $\omega_P \ge 1$. -/
theorem lambdaY_nonneg {ω_P : ℝ} (hω : 1 ≤ ω_P) : 0 ≤ M.lambdaY ω_P := by
  rw [lambdaY_def]; exact mul_nonneg (sub_nonneg.2 hω) (sq_nonneg _)

/-- Auxiliary-level cross-error Lipschitz constant $B_{ZY} := L_{f,1} + L_{g,2} L_{f,0} / \mu_g$. -/
def BZY : ℝ := M.L_f1 + M.L_g2 * M.L_f0 / M.μ_g
theorem BZY_def : M.BZY = M.L_f1 + M.L_g2 * M.L_f0 / M.μ_g := rfl
/-- Strict positivity $B_{ZY} > 0$. -/
theorem BZY_pos : 0 < M.BZY := by
  rw [BZY_def]; have := M.L_f1_pos; have := M.L_g2_pos; have := M.L_f0_pos; have := M.μ_g_pos
  positivity

/-- Shifted auxiliary baseline variance
$\bar\sigma_{S,0}^2 := \sigma_{S,0}^2 + 2 \Lambda_S L_{f,0}^2 / \mu_g^2$. -/
def barSigmaS0Sq (σ_S0 Λ_S : ℝ) : ℝ := σ_S0 ^ 2 + 2 * Λ_S * M.L_f0 ^ 2 / M.μ_g ^ 2
theorem barSigmaS0Sq_def (σ_S0 Λ_S : ℝ) :
    M.barSigmaS0Sq σ_S0 Λ_S = σ_S0 ^ 2 + 2 * Λ_S * M.L_f0 ^ 2 / M.μ_g ^ 2 := rfl
/-- Nonnegativity $\bar\sigma_{S,0}^2 \ge 0$ when $\Lambda_S \ge 0$. -/
theorem barSigmaS0Sq_nonneg (σ_S0 : ℝ) {Λ_S : ℝ} (hΛ : 0 ≤ Λ_S) :
    0 ≤ M.barSigmaS0Sq σ_S0 Λ_S := by rw [barSigmaS0Sq_def]; positivity

/-- Lower-level primal-progress tracking constant $C_{Yx} := \frac{8 L_{Y^*}^2}{c_1^2 \mu_g^2}$. -/
def CYx (c₁ : ℝ) : ℝ := 8 * M.LYStar ^ 2 / (c₁ ^ 2 * M.μ_g ^ 2)
theorem CYx_def (c₁ : ℝ) : M.CYx c₁ = 8 * M.LYStar ^ 2 / (c₁ ^ 2 * M.μ_g ^ 2) := rfl
/-- Strict positivity $C_{Yx} > 0$ when $c_1 > 0$. -/
theorem CYx_pos {c₁ : ℝ} (hc₁ : 0 < c₁) : 0 < M.CYx c₁ := by
  rw [CYx_def]; have := M.LYStar_pos; have := M.μ_g_pos; positivity

/-- Lower-level initialization tracking constant $C_{Y,0} := \frac{4}{c_1 \mu_g} E_{Y,0}$. -/
def CY0 (c₁ errY0 : ℝ) : ℝ := 4 / (c₁ * M.μ_g) * errY0
theorem CY0_def (c₁ errY0 : ℝ) : M.CY0 c₁ errY0 = 4 / (c₁ * M.μ_g) * errY0 := rfl
@[simp, grind =] theorem CY0_zero (c₁ : ℝ) : M.CY0 c₁ 0 = 0 := by simp [CY0_def]

/-- Lower-level variance tracking constant $C_{Y,1} := \frac{8 c_1}{\mu_g} \sigma_Y^2$. -/
def CY1 (c₁ ω_P σ_g1 : ℝ) : ℝ := 8 * c₁ / M.μ_g * sigmaYSq ω_P σ_g1
theorem CY1_def (c₁ ω_P σ_g1 : ℝ) :
    M.CY1 c₁ ω_P σ_g1 = 8 * c₁ / M.μ_g * sigmaYSq ω_P σ_g1 := rfl
@[simp, grind =] theorem CY1_zero_right (c₁ ω_P : ℝ) : M.CY1 c₁ ω_P 0 = 0 := by simp [CY1_def]

/-- Auxiliary-level primal-progress tracking constant $C_{Zx}$. -/
def CZx (c₁ c₂ σ_S2 : ℝ) : ℝ :=
  16 * M.LZStar ^ 2 / (c₂ ^ 2 * M.μ_g ^ 2) + 2 * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 * M.CYx c₁
theorem CZx_def (c₁ c₂ σ_S2 : ℝ) : M.CZx c₁ c₂ σ_S2 =
    16 * M.LZStar ^ 2 / (c₂ ^ 2 * M.μ_g ^ 2) +
      2 * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 * M.CYx c₁ := rfl
/-- Strict positivity $C_{Zx} > 0$ when $c_1, c_2 > 0$. -/
theorem CZx_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (σ_S2 : ℝ) : 0 < M.CZx c₁ c₂ σ_S2 := by
  rw [CZx_def]; have := M.LZStar_pos; have := M.μ_g_pos; have := M.CYx_pos hc₁; positivity

/-- Auxiliary-level initialization tracking constant $C_{Z,0}$. -/
def CZ0 (c₁ c₂ σ_S2 errY0 errZ0 : ℝ) : ℝ :=
  4 / (c₂ * M.μ_g) * errZ0 + 2 * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 * M.CY0 c₁ errY0
theorem CZ0_def (c₁ c₂ σ_S2 errY0 errZ0 : ℝ) : M.CZ0 c₁ c₂ σ_S2 errY0 errZ0 =
    4 / (c₂ * M.μ_g) * errZ0 + 2 * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 * M.CY0 c₁ errY0 := rfl
@[simp, grind =] theorem CZ0_zero (c₁ c₂ σ_S2 : ℝ) : M.CZ0 c₁ c₂ σ_S2 0 0 = 0 := by simp [CZ0_def]

/-- Auxiliary-level variance tracking constant $C_{Z,1}$. -/
def CZ1 (c₁ c₂ ω_P σ_g1 σ_S0 σ_S2 Λ_S : ℝ) : ℝ :=
  8 * c₂ / M.μ_g * M.barSigmaS0Sq σ_S0 Λ_S +
    2 * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 * M.CY1 c₁ ω_P σ_g1
theorem CZ1_def (c₁ c₂ ω_P σ_g1 σ_S0 σ_S2 Λ_S : ℝ) : M.CZ1 c₁ c₂ ω_P σ_g1 σ_S0 σ_S2 Λ_S =
    8 * c₂ / M.μ_g * M.barSigmaS0Sq σ_S0 Λ_S +
      2 * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 * M.CY1 c₁ ω_P σ_g1 := rfl

/-- Hypergradient sample variance coefficient $c_{w Z} := 2 (\tilde\sigma_{g,2}^2 + \Lambda_Y)$. -/
def cwZ (ω_P σ_g2 : ℝ) : ℝ := 2 * (σ_g2 ^ 2 + M.lambdaY ω_P)
theorem cwZ_def (ω_P σ_g2 : ℝ) : M.cwZ ω_P σ_g2 = 2 * (σ_g2 ^ 2 + M.lambdaY ω_P) := rfl
/-- Nonnegativity $c_{w Z} \ge 0$ when $\omega_P \ge 1$. -/
theorem cwZ_nonneg {ω_P : ℝ} (hω : 1 ≤ ω_P) (σ_g2 : ℝ) : 0 ≤ M.cwZ ω_P σ_g2 := by
  rw [cwZ_def]; have := M.lambdaY_nonneg hω; positivity

/-- Hypergradient sample baseline variance
$\sigma_w^2 := \tilde\sigma_{f,1}^2 + c_{w Z} L_{f,0}^2 / \mu_g^2$. -/
def sigmaWSq (ω_P σ_f1 σ_g2 : ℝ) : ℝ := σ_f1 ^ 2 + M.cwZ ω_P σ_g2 * (M.L_f0 ^ 2 / M.μ_g ^ 2)
theorem sigmaWSq_def (ω_P σ_f1 σ_g2 : ℝ) :
    M.sigmaWSq ω_P σ_f1 σ_g2 = σ_f1 ^ 2 + M.cwZ ω_P σ_g2 * (M.L_f0 ^ 2 / M.μ_g ^ 2) := rfl
/-- Nonnegativity $\sigma_w^2 \ge 0$ when $\omega_P \ge 1$. -/
theorem sigmaWSq_nonneg {ω_P : ℝ} (hω : 1 ≤ ω_P) (σ_f1 σ_g2 : ℝ) :
    0 ≤ M.sigmaWSq ω_P σ_f1 σ_g2 := by
  rw [sigmaWSq_def]; have := M.cwZ_nonneg hω σ_g2; positivity

/-- Moving-average step-increment variance upper bound $\sigma_{h,k}^2$. -/
def sigmaHStepSq (ω_P σ_f1 σ_g2 θ ehSq eBiasSq eZSq : ℝ) : ℝ :=
  2 * θ ^ 2 * (ehSq + eBiasSq) + θ ^ 2 * (M.sigmaWSq ω_P σ_f1 σ_g2 + M.cwZ ω_P σ_g2 * eZSq)
theorem sigmaHStepSq_def (ω_P σ_f1 σ_g2 θ ehSq eBiasSq eZSq : ℝ) :
    M.sigmaHStepSq ω_P σ_f1 σ_g2 θ ehSq eBiasSq eZSq =
      2 * θ ^ 2 * (ehSq + eBiasSq) + θ ^ 2 * (M.sigmaWSq ω_P σ_f1 σ_g2 + M.cwZ ω_P σ_g2 * eZSq) :=
  rfl

/-- Combined moment-bound constant $C_m > 0$ bounding the sum of conditional oracle variances. -/
def Cm (ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S : ℝ) : ℝ :=
  max (max (sigmaYSq ω_P σ_g1 + M.barSigmaS0Sq σ_S0 Λ_S + M.sigmaWSq ω_P σ_f1 σ_g2)
    (M.lambdaY ω_P + σ_S2 ^ 2)) (lambdaZ Λ_S + M.cwZ ω_P σ_g2 + 1)
theorem Cm_def (ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S : ℝ) : M.Cm ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S =
    max (max (sigmaYSq ω_P σ_g1 + M.barSigmaS0Sq σ_S0 Λ_S + M.sigmaWSq ω_P σ_f1 σ_g2)
      (M.lambdaY ω_P + σ_S2 ^ 2)) (lambdaZ Λ_S + M.cwZ ω_P σ_g2 + 1) := rfl
/-- Strict positivity $C_m > 0$ when $\omega_P \ge 1$ and $\Lambda_S \ge 0$. -/
theorem Cm_pos {ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S : ℝ} (hω : 1 ≤ ω_P) (hΛ : 0 ≤ Λ_S) :
    0 < M.Cm ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S := by
  have hpos : 0 < lambdaZ Λ_S + M.cwZ ω_P σ_g2 + 1 := by
    have := lambdaZ_nonneg hΛ; have := M.cwZ_nonneg hω σ_g2; positivity
  exact hpos.trans_le (le_max_right _ _)

end BilevelSmoothModel

end TrackingConstants

/-! ### 4. Filtered Probability-Space BROS Process -/

section FilteredProcess

variable {X Y Ω : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Filtered probability-space execution of the single-loop coupled bilevel recursion on
`(Ω, mΩ, P)` with filtration `ℱ : Filtration ℕ mΩ`. -/
structure BrosFilteredProcess (M : BilevelSmoothModel X Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) where
  /-- Upper-level iterate trajectory $x^k : \Omega \to X$. -/
  x : ℕ → Ω → X
  /-- Lower-level iterate trajectory $\boldsymbol Y^k : \Omega \to Y$. -/
  ySeq : ℕ → Ω → Y
  /-- Auxiliary-level iterate trajectory $\boldsymbol Z^k : \Omega \to Y$. -/
  zSeq : ℕ → Ω → Y
  /-- Moving-average hypergradient estimator trajectory $h^k : \Omega \to X$. -/
  h : ℕ → Ω → X
  /-- Lifted lower-level stochastic oracle $\widehat{\boldsymbol V}^{k+1} : \Omega \to Y$. -/
  VHat : ℕ → Ω → Y
  /-- Lifted bias-corrected auxiliary oracle $\widehat{\boldsymbol S}^{k+1} : \Omega \to Y$. -/
  SHat : ℕ → Ω → Y
  /-- Upper-level stochastic hypergradient oracle $\widehat W^{k+1} : \Omega \to X$. -/
  WHat : ℕ → Ω → X
  /-- Upper-level stepsize schedule $\alpha_k$. -/
  α : ℕ → ℝ
  /-- Lower-level stepsize schedule $\beta_k$. -/
  β : ℕ → ℝ
  /-- Auxiliary-level stepsize schedule $\gamma_k$. -/
  γ : ℕ → ℝ
  /-- Moving-average weight schedule $\theta_k$. -/
  θ : ℕ → ℝ
  /-- Subspace second-moment amplification factor $\omega_P \ge 1$. -/
  ω_P : ℝ
  /-- Upper gradient noise parameter $\tilde\sigma_{f,1}$. -/
  σ_f1 : ℝ
  /-- Lower gradient noise parameter $\tilde\sigma_{g,1}$. -/
  σ_g1 : ℝ
  /-- Mixed Jacobian noise parameter $\tilde\sigma_{g,2}$. -/
  σ_g2 : ℝ
  /-- Auxiliary baseline noise parameter $\sigma_{S,0}$. -/
  σ_S0 : ℝ
  /-- Auxiliary lower-error noise parameter $\sigma_{S,2}$. -/
  σ_S2 : ℝ
  /-- Auxiliary quadratic variance coefficient $\Lambda_S \ge 0$. -/
  Λ_S : ℝ
  /-- Lower bound $\omega_P \ge 1$. -/
  hω_P : 1 ≤ ω_P
  /-- Nonnegativity $\Lambda_S \ge 0$. -/
  hΛ_S : 0 ≤ Λ_S
  /-- Pathwise upper-level update $x^{k+1}(\omega) = x^k(\omega) - \alpha_k h^k(\omega)$. -/
  x_step : ∀ (k : ℕ) (ω : Ω), x (k + 1) ω = stepX (x k ω) (h k ω) (α k)
  /-- Pathwise lower-level update
  $\boldsymbol Y^{k+1} = \boldsymbol Y^k - \beta_k \widehat{\boldsymbol V}^{k+1}$. -/
  Y_step : ∀ (k : ℕ) (ω : Ω), ySeq (k + 1) ω = stepY (ySeq k ω) (VHat k ω) (β k)
  /-- Pathwise auxiliary-level update
  $\boldsymbol Z^{k+1} = \boldsymbol Z^k - \gamma_k \widehat{\boldsymbol S}^{k+1}$. -/
  Z_step : ∀ (k : ℕ) (ω : Ω), zSeq (k + 1) ω = stepZ (zSeq k ω) (SHat k ω) (γ k)
  /-- Pathwise moving-average update $h^{k+1} = (1 - \theta_k) h^k + \theta_k \widehat W^{k+1}$. -/
  h_step : ∀ (k : ℕ) (ω : Ω), h (k + 1) ω = stepH (h k ω) (WHat k ω) (θ k)
  /-- Adaptedness of $x^k$ to $\mathcal{F}_k$. -/
  x_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (x k)
  /-- Adaptedness of $\boldsymbol Y^k$ to $\mathcal{F}_k$. -/
  ySeq_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (ySeq k)
  /-- Adaptedness of $\boldsymbol Z^k$ to $\mathcal{F}_k$. -/
  zSeq_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (zSeq k)
  /-- Adaptedness of $h^k$ to $\mathcal{F}_k$. -/
  h_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (h k)
  /-- Square-integrability of $x^k$. -/
  x_memLp : ∀ k : ℕ, MemLp (x k) 2 P
  /-- Square-integrability of $\boldsymbol Y^k$. -/
  ySeq_memLp : ∀ k : ℕ, MemLp (ySeq k) 2 P
  /-- Square-integrability of $\boldsymbol Z^k$. -/
  zSeq_memLp : ∀ k : ℕ, MemLp (zSeq k) 2 P
  /-- Square-integrability of $h^k$. -/
  h_memLp : ∀ k : ℕ, MemLp (h k) 2 P
  /-- Square-integrability of $\widehat{\boldsymbol V}^{k+1}$. -/
  VHat_memLp : ∀ k : ℕ, MemLp (VHat k) 2 P
  /-- Square-integrability of $\widehat{\boldsymbol S}^{k+1}$. -/
  SHat_memLp : ∀ k : ℕ, MemLp (SHat k) 2 P
  /-- Square-integrability of $\widehat W^{k+1}$. -/
  WHat_memLp : ∀ k : ℕ, MemLp (WHat k) 2 P
  /-- Conditional unbiasedness of $\widehat{\boldsymbol V}^{k+1}$ given $\mathcal{F}_k$. -/
  condExp_VHat : ∀ k : ℕ,
    P[fun ω ↦ VHat k ω - M.gradGY (x k ω) (ySeq k ω) | ℱ k] =ᵐ[P] 0
  /-- Conditional unbiasedness of $\widehat{\boldsymbol S}^{k+1}$ given $\mathcal{F}_k$. -/
  condExp_SHat : ∀ k : ℕ,
    P[fun ω ↦ SHat k ω - M.fullSpaceDirZ (x k ω) (ySeq k ω) (zSeq k ω) | ℱ k] =ᵐ[P] 0
  /-- Conditional unbiasedness of $\widehat W^{k+1}$ given $\mathcal{F}_k$. -/
  condExp_WHat : ∀ k : ℕ,
    P[fun ω ↦ WHat k ω - M.fullSpaceDirX (x k ω) (ySeq k ω) (zSeq k ω) | ℱ k] =ᵐ[P] 0
  /-- Conditional second-moment bound on $\widehat{\boldsymbol V}^{k+1} - \nabla_Y g$. -/
  condVar_VHat : ∀ k : ℕ,
    P[fun ω ↦ ‖VHat k ω - M.gradGY (x k ω) (ySeq k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ sigmaYSq ω_P σ_g1 + M.lambdaY ω_P * ‖ySeq k ω - M.YStar (x k ω)‖ ^ 2
  /-- Conditional second-moment bound on $\widehat{\boldsymbol S}^{k+1} - D_Z$. -/
  condVar_SHat : ∀ k : ℕ,
    P[fun ω ↦ ‖SHat k ω - M.fullSpaceDirZ (x k ω) (ySeq k ω) (zSeq k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ σ_S0 ^ 2 + σ_S2 ^ 2 * ‖ySeq k ω - M.YStar (x k ω)‖ ^ 2 + Λ_S * ‖zSeq k ω‖ ^ 2
  /-- Conditional second-moment bound on $\widehat W^{k+1} - D_x$. -/
  condVar_WHat : ∀ k : ℕ,
    P[fun ω ↦ ‖WHat k ω - M.fullSpaceDirX (x k ω) (ySeq k ω) (zSeq k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ σ_f1 ^ 2 + (σ_g2 ^ 2 + M.lambdaY ω_P) * ‖zSeq k ω‖ ^ 2

namespace BrosFilteredProcess

variable {M : BilevelSmoothModel X Y} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} (S : BrosFilteredProcess M P ℱ)

/-- Every sample path of `BrosFilteredProcess` satisfies `IsBrosRecursion`. -/
theorem isBrosRecursion (ω : Ω) :
    IsBrosRecursion (fun k ↦ S.x k ω) (fun k ↦ S.h k ω) (fun k ↦ S.WHat k ω)
      (fun k ↦ S.ySeq k ω) (fun k ↦ S.zSeq k ω) (fun k ↦ S.VHat k ω) (fun k ↦ S.SHat k ω)
      S.α S.β S.γ S.θ :=
  ⟨fun k ↦ S.x_step k ω, fun k ↦ S.Y_step k ω, fun k ↦ S.Z_step k ω, fun k ↦ S.h_step k ω⟩

/-- Expected squared primal target step $\mathbb{E}[\|x_+^k - x^k\|^2]$. -/
def errX (k : ℕ) : ℝ := ∫ ω, ‖xPlus (fun j ↦ S.x j ω) (fun j ↦ S.h j ω) k - S.x k ω‖ ^ 2 ∂P
theorem errX_def (k : ℕ) :
    S.errX k = ∫ ω, ‖xPlus (fun j ↦ S.x j ω) (fun j ↦ S.h j ω) k - S.x k ω‖ ^ 2 ∂P := rfl
@[simp, grind =] theorem errX_eq_integral_norm_h_sq (k : ℕ) : S.errX k = ∫ ω, ‖S.h k ω‖ ^ 2 ∂P := by
  rw [errX_def]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [norm_xPlus_sub_self (fun j ↦ S.x j ω) (fun j ↦ S.h j ω) k])
/-- Nonnegativity $\mathbb{E}[\|x_+^k - x^k\|^2] \ge 0$. -/
theorem errX_nonneg (k : ℕ) : 0 ≤ S.errX k := by
  rw [errX_eq_integral_norm_h_sq]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Expected squared lower-level tracking error $\mathbb{E}[\|\boldsymbol Y^k - Y^*(x^k)\|^2]$. -/
def errY (k : ℕ) : ℝ := ∫ ω, ‖S.ySeq k ω - M.YStar (S.x k ω)‖ ^ 2 ∂P
theorem errY_def (k : ℕ) : S.errY k = ∫ ω, ‖S.ySeq k ω - M.YStar (S.x k ω)‖ ^ 2 ∂P := rfl
/-- Nonnegativity $\mathbb{E}[\|\boldsymbol Y^k - Y^*(x^k)\|^2] \ge 0$. -/
theorem errY_nonneg (k : ℕ) : 0 ≤ S.errY k := integral_nonneg fun _ ↦ sq_nonneg _

/-- Expected squared auxiliary tracking error $\mathbb{E}[\|\boldsymbol Z^k - Z^*(x^k)\|^2]$. -/
def errZ (k : ℕ) : ℝ := ∫ ω, ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2 ∂P
theorem errZ_def (k : ℕ) : S.errZ k = ∫ ω, ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2 ∂P := rfl
/-- Nonnegativity $\mathbb{E}[\|\boldsymbol Z^k - Z^*(x^k)\|^2] \ge 0$. -/
theorem errZ_nonneg (k : ℕ) : 0 ≤ S.errZ k := integral_nonneg fun _ ↦ sq_nonneg _

/-- Expected squared moving-average error $\mathbb{E}[\|h^k - \nabla \Phi(x^k)\|^2]$. -/
def errH (k : ℕ) : ℝ := ∫ ω, ‖S.h k ω - M.hypergrad (S.x k ω)‖ ^ 2 ∂P
theorem errH_def (k : ℕ) : S.errH k = ∫ ω, ‖S.h k ω - M.hypergrad (S.x k ω)‖ ^ 2 ∂P := rfl
/-- Nonnegativity $\mathbb{E}[\|h^k - \nabla \Phi(x^k)\|^2] \ge 0$. -/
theorem errH_nonneg (k : ℕ) : 0 ≤ S.errH k := integral_nonneg fun _ ↦ sq_nonneg _

/-- Expected squared hypergradient bias $\mathbb{E}[\|D_x^k - \nabla \Phi(x^k)\|^2]$. -/
def errBias (k : ℕ) : ℝ :=
  ∫ ω, ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) - M.hypergrad (S.x k ω)‖ ^ 2 ∂P
theorem errBias_def (k : ℕ) : S.errBias k =
    ∫ ω, ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) - M.hypergrad (S.x k ω)‖ ^ 2 ∂P := rfl
/-- Nonnegativity $\mathbb{E}[\|D_x^k - \nabla \Phi(x^k)\|^2] \ge 0$. -/
theorem errBias_nonneg (k : ℕ) : 0 ≤ S.errBias k := integral_nonneg fun _ ↦ sq_nonneg _

/-- Expected Lyapunov stationarity quantity $\mathbb{E}[V_k]$. -/
def expLyapunov (k : ℕ) : ℝ := ∫ ω, M.lyapunovV (fun j ↦ S.x j ω) (fun j ↦ S.h j ω) k ∂P
theorem expLyapunov_def (k : ℕ) :
    S.expLyapunov k = ∫ ω, M.lyapunovV (fun j ↦ S.x j ω) (fun j ↦ S.h j ω) k ∂P := rfl
/-- Nonnegativity $\mathbb{E}[V_k] \ge 0$. -/
theorem expLyapunov_nonneg (k : ℕ) : 0 ≤ S.expLyapunov k :=
  integral_nonneg fun _ ↦ M.lyapunovV_nonneg _ _ k

/-- Expected squared hypergradient norm $\mathbb{E}[\|\nabla \Phi(x^k)\|^2]$. -/
def expGradSq (k : ℕ) : ℝ := ∫ ω, ‖M.hypergrad (S.x k ω)‖ ^ 2 ∂P
theorem expGradSq_def (k : ℕ) : S.expGradSq k = ∫ ω, ‖M.hypergrad (S.x k ω)‖ ^ 2 ∂P := rfl

private lemma int_errH_aux (k : ℕ) : Integrable (fun ω ↦ ‖S.h k ω - M.hypergrad (S.x k ω)‖ ^ 2) P :=
  ((S.h_memLp k).sub (M.memLp_hypergrad (S.x_memLp k))).integrable_norm_pow (by norm_num)

private lemma int_hSq_aux (k : ℕ) : Integrable (fun ω ↦ ‖S.h k ω‖ ^ 2) P :=
  (S.h_memLp k).integrable_norm_pow (by norm_num)

/-- Decomposition $\mathbb{E}[V_k] = \mathbb{E}[\|x_+^k - x^k\|^2] +
\mathbb{E}[\|h^k - \nabla \Phi(x^k)\|^2]$. -/
theorem expLyapunov_eq_errX_add_errH (k : ℕ) : S.expLyapunov k = S.errX k + S.errH k := by
  rw [expLyapunov_def, errX_eq_integral_norm_h_sq, errH_def,
    ← integral_add (S.int_hSq_aux k) (S.int_errH_aux k)]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ M.lyapunovV_eq_norm_sq_add _ _ k)

/-- Expected stationarity dominance $\mathbb{E}[\|\nabla \Phi(x^k)\|^2] \le 2 \mathbb{E}[V_k]$. -/
theorem expGradSq_le_two_mul_expLyapunov (k : ℕ) : S.expGradSq k ≤ 2 * S.expLyapunov k := by
  have h1 := (M.memLp_hypergrad (S.x_memLp k)).integrable_norm_pow (by norm_num)
  have h2 : Integrable (fun ω ↦ M.lyapunovV (fun j ↦ S.x j ω) (fun j ↦ S.h j ω) k) P :=
    ((S.int_hSq_aux k).add (S.int_errH_aux k)).congr
      (Eventually.of_forall fun ω ↦ (M.lyapunovV_eq_norm_sq_add (fun j ↦ S.x j ω)
        (fun j ↦ S.h j ω) k).symm)
  rw [expGradSq_def, expLyapunov_def, ← integral_const_mul]
  exact integral_mono h1 (h2.const_mul 2) fun ω ↦
    M.norm_hypergrad_sq_le_two_mul_lyapunovV (fun j ↦ S.x j ω) (fun j ↦ S.h j ω) k

end BrosFilteredProcess

end FilteredProcess

end Papers.arxiv_2605_10288

end
