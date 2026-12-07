module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_10288.BilevelModel

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity

/-!
# Implicit Hypergradient Smoothness, Contraction Estimates, and Primal Descent

This module formalizes the product-space smoothness consequences and implicit hypergradient
differentiation (Lemma 2), the deterministic lower-level and auxiliary-level contraction estimates
used in Lemma 6, the hypergradient bias bound (Lemma 7), the primal descent summability inequality
(Lemma 10), and a concrete Euclidean witness with non-zero cross-Jacobian hypergradient from
*BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop Bilevel Optimization*
(`arXiv:2605.10288v2`).

## Main declarations

* `Papers.arxiv_2605_10288.BilevelSmoothModel.LYStar`,
  `Papers.arxiv_2605_10288.BilevelSmoothModel.LZStar`,
  `Papers.arxiv_2605_10288.BilevelSmoothModel.LNablaPhi`: Lipschitz constants $L_{Y^*}$,
  $L_{Z^*}$, and $L_{\nabla \Phi}$ for $Y^*$, $Z^*$, and $\nabla \Phi$.
* `BilevelSmoothModel.hasFDerivAt_YStar`, `BilevelSmoothModel.hasFDerivAt_bilevelObj`,
  `BilevelSmoothModel.norm_YStar_sub_le`, `BilevelSmoothModel.LYStar_le_kappa`,
  `BilevelSmoothModel.norm_ZStar_sub_le`,
  `BilevelSmoothModel.LZStar_le_two_mul_sqrt_two_mul_kappa_cube`,
  `BilevelSmoothModel.norm_hypergrad_sub_le`, `BilevelSmoothModel.hasLipschitzGrad_bilevelObj`,
  `BilevelSmoothModel.norm_ZStar_le`: implicit differentiation, Lipschitz continuity, and
  uniform norm bounds for $Y^*$, $Z^*$, and $\Phi$.
* `BilevelSmoothModel.μ_g_le_L_g1_of_ne_zero`, `BilevelSmoothModel.norm_hessGYY_apply_sq_le`,
  `BilevelSmoothModel.norm_sub_smul_hessGYY_sq_le`, `BilevelSmoothModel.norm_gradGY_sub_sq_le`,
  `BilevelSmoothModel.norm_sub_YStar_sub_smul_gradGY_sq_le`: deterministic co-coercivity and
  contraction inequalities for the lower-level gradient and auxiliary Hessian operator.
* `BilevelSmoothModel.CxY`, `BilevelSmoothModel.CxZ`,
  `BilevelSmoothModel.norm_fullSpaceDirX_sub_hypergrad_sq_le`: hypergradient bias constants and
  squared-norm bias bound.
* `xPlus`, `xPlus_sub_self`, `norm_xPlus_sub_self`, `sub_eq_smul_xPlus_sub`,
  `BilevelSmoothModel.one_step_primal_descent_le`,
  `BilevelSmoothModel.sum_range_succ_mul_norm_xPlus_sub_sq_le`,
  `BilevelSmoothModel.sum_range_mul_norm_xPlus_sub_sq_le`: unit-stepsize primal target and
  telescoped primal progress bounds.
* `exists_nontrivial_bilevelSmoothModel_witness`: Euclidean witness whose true hypergradient
  differs strictly from the naive partial upper gradient.

## Source correspondence

* Lemma 2:
  `BilevelSmoothModel.LYStar`, `BilevelSmoothModel.LZStar`, `BilevelSmoothModel.LNablaPhi`,
  `BilevelSmoothModel.hasFDerivAt_YStar`, `BilevelSmoothModel.hasFDerivAt_bilevelObj`,
  `BilevelSmoothModel.norm_YStar_sub_le`, `BilevelSmoothModel.LYStar_le_kappa`,
  `BilevelSmoothModel.norm_ZStar_sub_le`,
  `BilevelSmoothModel.LZStar_le_two_mul_sqrt_two_mul_kappa_cube`,
  `BilevelSmoothModel.norm_hypergrad_sub_le`,
  `BilevelSmoothModel.hasLipschitzGrad_bilevelObj`, `BilevelSmoothModel.norm_ZStar_le`.
* Lemma 6 deterministic contraction inequalities:
  `BilevelSmoothModel.μ_g_le_L_g1_of_ne_zero`, `BilevelSmoothModel.norm_hessGYY_apply_sq_le`,
  `BilevelSmoothModel.norm_sub_smul_hessGYY_sq_le`, `BilevelSmoothModel.norm_gradGY_sub_sq_le`,
  `BilevelSmoothModel.norm_sub_YStar_sub_smul_gradGY_sq_le`.
* Lemma 7:
  `BilevelSmoothModel.CxY`, `BilevelSmoothModel.CxZ`,
  `BilevelSmoothModel.norm_fullSpaceDirX_sub_hypergrad_sq_le`.
* Lemma 10:
  `xPlus`, `xPlus_sub_self`, `norm_xPlus_sub_self`, `sub_eq_smul_xPlus_sub`,
  `BilevelSmoothModel.one_step_primal_descent_le`,
  `BilevelSmoothModel.sum_range_succ_mul_norm_xPlus_sub_sq_le`,
  `BilevelSmoothModel.sum_range_mul_norm_xPlus_sub_sq_le`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_10288

namespace BilevelSmoothModel

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (M : BilevelSmoothModel X Y)

/-! ### 1. Product-Space Smoothness Consequences -/

/-- Lipschitz constant $L_{Y^*} := L_{g,1} / \mu_g$ of the lower-level minimizer mapping $Y^*$. -/
def LYStar : ℝ := M.L_g1 / M.μ_g

/-- Definitional unfolding of `LYStar`. -/
theorem LYStar_def : M.LYStar = M.L_g1 / M.μ_g := rfl

/-- Positivity of $L_{Y^*}$. -/
theorem LYStar_pos : 0 < M.LYStar := div_pos M.L_g1_pos M.μ_g_pos

/-- Upper bound $L_{Y^*} \le \kappa$ in terms of the bilevel condition number. -/
theorem LYStar_le_kappa : M.LYStar ≤ M.kappa :=
  div_le_div_of_nonneg_right M.L_g1_le_LMax M.μ_g_pos.le

/-- Lipschitz constant
$L_{Z^*} := \sqrt{1 + L_{Y^*}^2} \left(\frac{L_{f,1}}{\mu_g} +
\frac{L_{f,0} L_{g,2}}{\mu_g^2}\right)$ of the auxiliary minimizer mapping $Z^*$. -/
def LZStar : ℝ :=
  Real.sqrt (1 + M.LYStar ^ 2) * (M.L_f1 / M.μ_g + M.L_f0 * M.L_g2 / M.μ_g ^ 2)

/-- Definitional unfolding of `LZStar`. -/
theorem LZStar_def :
    M.LZStar = Real.sqrt (1 + M.LYStar ^ 2) * (M.L_f1 / M.μ_g + M.L_f0 * M.L_g2 / M.μ_g ^ 2) :=
  rfl

/-- Positivity of $L_{Z^*}$. -/
theorem LZStar_pos : 0 < M.LZStar := by
  rw [LZStar_def]
  have := M.μ_g_pos; have := M.L_f0_pos; have := M.L_f1_pos; have := M.L_g2_pos; positivity

/-- Lipschitz constant
$L_{\nabla \Phi} := \sqrt{1 + L_{Y^*}^2} \left(L_{f,1} + \frac{L_{f,0} L_{g,2}}{\mu_g} +
\frac{L_{g,1} L_{f,1}}{\mu_g} + \frac{L_{g,1} L_{f,0} L_{g,2}}{\mu_g^2}\right)$
of the hypergradient $\nabla \Phi$. -/
def LNablaPhi : ℝ :=
  Real.sqrt (1 + M.LYStar ^ 2) *
    (M.L_f1 + M.L_f0 * M.L_g2 / M.μ_g + M.L_g1 * M.L_f1 / M.μ_g +
      M.L_g1 * M.L_f0 * M.L_g2 / M.μ_g ^ 2)

/-- Definitional unfolding of `LNablaPhi`. -/
theorem LNablaPhi_def :
    M.LNablaPhi =
      Real.sqrt (1 + M.LYStar ^ 2) *
        (M.L_f1 + M.L_f0 * M.L_g2 / M.μ_g + M.L_g1 * M.L_f1 / M.μ_g +
          M.L_g1 * M.L_f0 * M.L_g2 / M.μ_g ^ 2) := rfl

/-- Positivity of $L_{\nabla \Phi}$. -/
theorem LNablaPhi_pos : 0 < M.LNablaPhi := by
  rw [LNablaPhi_def]
  have := M.μ_g_pos; have := M.L_f0_pos; have := M.L_f1_pos; have := M.L_g1_pos; have := M.L_g2_pos
  positivity

/-- Algebraic decomposition
$L_{\nabla \Phi} = \sqrt{1 + L_{Y^*}^2} \left(L_{f,1} + \frac{L_{f,0} L_{g,2}}{\mu_g}\right) +
L_{g,1} L_{Z^*}$. -/
theorem LNablaPhi_eq_add_mul_LZStar :
    M.LNablaPhi =
      Real.sqrt (1 + M.LYStar ^ 2) * (M.L_f1 + M.L_f0 * M.L_g2 / M.μ_g) +
        M.L_g1 * M.LZStar := by
  rw [LNablaPhi_def, LZStar_def]; ring

/-- Uniform bound $\|Z^*(x)\| \le L_{f,0} / \mu_g$ on the auxiliary solution for all $x \in X$. -/
theorem norm_ZStar_le (x : X) : ‖M.ZStar x‖ ≤ M.L_f0 / M.μ_g := by
  rw [ZStar_def, ← one_div_mul_eq_div]
  refine (M.norm_hessGYYInv_apply_le x (M.YStar x) (M.gradFY x (M.YStar x))).trans ?_
  have hμ : 0 < M.μ_g := M.μ_g_pos
  gcongr
  exact M.norm_gradFY_YStar_le x

/-- Strong monotonicity of $y \mapsto \nabla_Y g(x, y)$:
$\mu_g \|y_1 - y_2\|^2 \le \langle \nabla_Y g(x, y_1) - \nabla_Y g(x, y_2), y_1 - y_2 \rangle$. -/
theorem inner_gradGY_sub_ge (x : X) (y₁ y₂ : Y) :
    M.μ_g * ‖y₁ - y₂‖ ^ 2 ≤ ⟪M.gradGY x y₁ - M.gradGY x y₂, y₁ - y₂⟫ := by
  have h₁ := M.strongConvex_g x y₁ y₂
  have h₂ := M.strongConvex_g x y₂ y₁
  rw [norm_sub_rev y₂ y₁] at h₁
  have hinner : ⟪M.gradGY x y₁ - M.gradGY x y₂, y₁ - y₂⟫ =
      -⟪M.gradGY x y₁, y₂ - y₁⟫ - ⟪M.gradGY x y₂, y₁ - y₂⟫ := by
    rw [inner_sub_left, ← inner_neg_right (M.gradGY x y₁), neg_sub]
  linarith

/-- Lower gradient coercivity:
$\mu_g \|y_1 - y_2\| \le \|\nabla_Y g(x, y_1) - \nabla_Y g(x, y_2)\|$. -/
theorem mul_norm_sub_le_norm_gradGY_sub (x : X) (y₁ y₂ : Y) :
    M.μ_g * ‖y₁ - y₂‖ ≤ ‖M.gradGY x y₁ - M.gradGY x y₂‖ := by
  rcases (norm_nonneg (y₁ - y₂)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have hmono := M.inner_gradGY_sub_ge x y₁ y₂
    have hcs := real_inner_le_norm (M.gradGY x y₁ - M.gradGY x y₂) (y₁ - y₂)
    exact le_of_mul_le_mul_right (by nlinarith) hpos

/-- Lipschitz continuity of the lower-level minimizer mapping $Y^*$:
$\|Y^*(x) - Y^*(x')\| \le L_{Y^*} \|x - x'\|$. -/
theorem norm_YStar_sub_le (x x' : X) : ‖M.YStar x - M.YStar x'‖ ≤ M.LYStar * ‖x - x'‖ := by
  have hμ : 0 < M.μ_g := M.μ_g_pos
  rw [LYStar_def, div_mul_eq_mul_div, le_div_iff₀' hμ]
  calc M.μ_g * ‖M.YStar x - M.YStar x'‖
      = M.μ_g * ‖M.YStar x' - M.YStar x‖ := by rw [norm_sub_rev]
    _ ≤ ‖M.gradGY x (M.YStar x') - M.gradGY x (M.YStar x)‖ :=
        M.mul_norm_sub_le_norm_gradGY_sub x (M.YStar x') (M.YStar x)
    _ = ‖M.gradGY x (M.YStar x') - M.gradGY x' (M.YStar x')‖ := by
        rw [M.gradGY_YStar x, M.gradGY_YStar x']
    _ ≤ M.L_g1 * ‖x - x'‖ := M.norm_gradGY_sub_le_left x x' (M.YStar x')

/-- Graph distance bound along $x \mapsto (x, Y^*(x))$ in the product $L^2$ norm:
$\sqrt{\|x - x'\|^2 + \|Y^*(x) - Y^*(x')\|^2} \le \sqrt{1 + L_{Y^*}^2} \|x - x'\|$. -/
theorem sqrt_norm_sub_sq_add_norm_YStar_sub_sq_le (x x' : X) :
    Real.sqrt (‖x - x'‖ ^ 2 + ‖M.YStar x - M.YStar x'‖ ^ 2) ≤
      Real.sqrt (1 + M.LYStar ^ 2) * ‖x - x'‖ := by
  have hY : ‖M.YStar x - M.YStar x'‖ ^ 2 ≤ (M.LYStar * ‖x - x'‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (M.norm_YStar_sub_le x x') 2
  calc Real.sqrt (‖x - x'‖ ^ 2 + ‖M.YStar x - M.YStar x'‖ ^ 2)
      ≤ Real.sqrt (‖x - x'‖ ^ 2 + (M.LYStar * ‖x - x'‖) ^ 2) := by gcongr
    _ = Real.sqrt ((1 + M.LYStar ^ 2) * ‖x - x'‖ ^ 2) := by congr 1; ring
    _ = Real.sqrt (1 + M.LYStar ^ 2) * ‖x - x'‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

/-- Implicit Fréchet derivative of the lower-level minimizer mapping $Y^*$ at $x$:
$D Y^*(x) = -\mathcal{H}(x, Y^*(x))^{-1} \circ \nabla^2_{Y x} g(x, Y^*(x))$. -/
theorem hasFDerivAt_YStar (x : X) :
    HasFDerivAt M.YStar
      (-(M.hessGYYInv x (M.YStar x)).comp (M.jacGYX x (M.YStar x))) x := by
  rw [hasFDerivAt_iff_isLittleO]
  let φ : X → X × Y := fun x' ↦ (x', M.YStar x')
  have hY_cont : ContinuousAt M.YStar x := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hL : 0 < M.LYStar := M.LYStar_pos
    refine ⟨ε / M.LYStar, div_pos hε hL, fun x' hx' ↦ ?_⟩
    rw [dist_eq_norm] at hx' ⊢
    calc ‖M.YStar x' - M.YStar x‖
        ≤ M.LYStar * ‖x' - x‖ := M.norm_YStar_sub_le x' x
      _ < M.LYStar * (ε / M.LYStar) := mul_lt_mul_of_pos_left hx' hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hφ_tendsto : Tendsto φ (𝓝 x) (𝓝 (x, M.YStar x)) :=
    continuousAt_id.prodMk hY_cont
  have hF := (hasFDerivAt_iff_isLittleO.1
    (M.hasFDerivAt_gradGY_joint x (M.YStar x))).comp_tendsto hφ_tendsto
  have hφ_bigO : (fun x' : X ↦ φ x' - (x, M.YStar x)) =O[𝓝 x] (fun x' : X ↦ x' - x) := by
    refine Asymptotics.IsBigO.of_bound (1 + M.LYStar) (Eventually.of_forall fun x' ↦ ?_)
    have h1 : ‖x' - x‖ ≤ (1 + M.LYStar) * ‖x' - x‖ := by
      have := M.LYStar_pos
      nlinarith [norm_nonneg (x' - x)]
    have h2 : ‖M.YStar x' - M.YStar x‖ ≤ (1 + M.LYStar) * ‖x' - x‖ := by
      have := M.norm_YStar_sub_le x' x
      nlinarith [norm_nonneg (x' - x)]
    exact max_le h1 h2
  have hsmall := ((-(M.hessGYYInv x (M.YStar x))).isBigO_comp _ _).trans_isLittleO
    (hF.trans_isBigO hφ_bigO)
  refine hsmall.congr' (Eventually.of_forall fun x' ↦ ?_) EventuallyEq.rfl
  simp only [Function.comp_apply, φ, M.gradGY_YStar, sub_zero, zero_sub, Prod.mk_sub_mk,
    ContinuousLinearMap.coprod_apply, neg_apply,
    ContinuousLinearMap.comp_apply, map_neg, map_add, M.hessGYYInv_hessGYY]
  abel

/-- The bilevel objective $\Phi(x) = f(x, Y^*(x))$ is Fréchet differentiable at every $x \in X$
with gradient $\nabla \Phi(x) = \nabla_x f(x, Y^*(x)) - \mathcal{J}(x, Y^*(x))[Z^*(x)]$. -/
theorem hasFDerivAt_bilevelObj (x : X) :
    HasFDerivAt M.bilevelObj (innerSL ℝ (M.hypergrad x)) x := by
  have heq : M.bilevelObj = M.f ∘ fun x' : X ↦ (x', M.YStar x') := rfl
  rw [heq]
  have hcomp := (M.hasFDerivAt_f x (M.YStar x)).comp x
    ((hasFDerivAt_id x).prodMk (M.hasFDerivAt_YStar x))
  refine hcomp.congr_fderiv ?_
  ext u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coprod_apply,
    neg_apply, innerSL_apply_apply, inner_neg_right, hypergrad_def, inner_sub_left]
  rw [← M.hessGYYInv_selfAdjoint x (M.YStar x) (M.gradFY x (M.YStar x))
    (M.jacGYX x (M.YStar x) u), ← M.ZStar_def x,
    real_inner_comm (M.jacGYX x (M.YStar x) u) (M.ZStar x),
    M.inner_jacGYX_eq_inner_jacGXY, real_inner_comm (M.jacGXY x (M.YStar x) (M.ZStar x)) u]
  ring

/-- Lipschitz continuity of the auxiliary minimizer mapping $Z^*$:
$\|Z^*(x) - Z^*(x')\| \le L_{Z^*} \|x - x'\|$. -/
theorem norm_ZStar_sub_le (x x' : X) :
    ‖M.ZStar x - M.ZStar x'‖ ≤ M.LZStar * ‖x - x'‖ := by
  have hident : M.ZStar x - M.ZStar x' =
      M.hessGYYInv x (M.YStar x)
        ((M.gradFY x (M.YStar x) - M.gradFY x' (M.YStar x')) +
          (M.hessGYY x' (M.YStar x') - M.hessGYY x (M.YStar x)) (M.ZStar x')) := by
    have h1 : M.ZStar x = M.hessGYYInv x (M.YStar x) (M.gradFY x (M.YStar x)) := rfl
    have h2 : M.ZStar x' =
        M.hessGYYInv x (M.YStar x) (M.hessGYY x (M.YStar x) (M.ZStar x')) := by
      rw [M.hessGYYInv_hessGYY]
    have h3 : M.gradFY x' (M.YStar x') = M.hessGYY x' (M.YStar x') (M.ZStar x') :=
      (M.hessGYY_ZStar x').symm
    simp only [sub_apply, h3, map_add, map_sub, ← h1, ← h2]
    abel
  rw [hident]
  have hμ : 0 < M.μ_g := M.μ_g_pos
  have hdist := M.sqrt_norm_sub_sq_add_norm_YStar_sub_sq_le x x'
  have hb : ‖M.gradFY x (M.YStar x) - M.gradFY x' (M.YStar x')‖ ≤
      M.L_f1 * (Real.sqrt (1 + M.LYStar ^ 2) * ‖x - x'‖) :=
    (M.norm_gradFY_sub_le x x' (M.YStar x) (M.YStar x')).trans
      (mul_le_mul_of_nonneg_left hdist M.L_f1_pos.le)
  have hA : ‖(M.hessGYY x' (M.YStar x') - M.hessGYY x (M.YStar x)) (M.ZStar x')‖ ≤
      M.L_g2 * (Real.sqrt (1 + M.LYStar ^ 2) * ‖x - x'‖) * (M.L_f0 / M.μ_g) := by
    have hL0 : 0 ≤ M.L_f0 / M.μ_g := div_nonneg M.L_f0_pos.le hμ.le
    calc ‖(M.hessGYY x' (M.YStar x') - M.hessGYY x (M.YStar x)) (M.ZStar x')‖
        ≤ ‖M.hessGYY x' (M.YStar x') - M.hessGYY x (M.YStar x)‖ * ‖M.ZStar x'‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖M.hessGYY x (M.YStar x) - M.hessGYY x' (M.YStar x')‖ * ‖M.ZStar x'‖ := by
          rw [norm_sub_rev]
      _ ≤ (M.L_g2 * Real.sqrt (‖x - x'‖ ^ 2 + ‖M.YStar x - M.YStar x'‖ ^ 2)) *
            (M.L_f0 / M.μ_g) :=
          mul_le_mul (M.lipschitz_hessGYY x x' (M.YStar x) (M.YStar x'))
            (M.norm_ZStar_le x') (norm_nonneg _) (by have := M.L_g2_pos; positivity)
      _ ≤ M.L_g2 * (Real.sqrt (1 + M.LYStar ^ 2) * ‖x - x'‖) * (M.L_f0 / M.μ_g) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist M.L_g2_pos.le) hL0
  calc ‖M.hessGYYInv x (M.YStar x)
          ((M.gradFY x (M.YStar x) - M.gradFY x' (M.YStar x')) +
            (M.hessGYY x' (M.YStar x') - M.hessGYY x (M.YStar x)) (M.ZStar x'))‖
      ≤ (1 / M.μ_g) *
          ‖(M.gradFY x (M.YStar x) - M.gradFY x' (M.YStar x')) +
            (M.hessGYY x' (M.YStar x') - M.hessGYY x (M.YStar x)) (M.ZStar x')‖ :=
        M.norm_hessGYYInv_apply_le x (M.YStar x) _
    _ ≤ (1 / M.μ_g) *
          (‖M.gradFY x (M.YStar x) - M.gradFY x' (M.YStar x')‖ +
            ‖(M.hessGYY x' (M.YStar x') - M.hessGYY x (M.YStar x)) (M.ZStar x')‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (1 / M.μ_g) *
          (M.L_f1 * (Real.sqrt (1 + M.LYStar ^ 2) * ‖x - x'‖) +
            M.L_g2 * (Real.sqrt (1 + M.LYStar ^ 2) * ‖x - x'‖) * (M.L_f0 / M.μ_g)) :=
        mul_le_mul_of_nonneg_left (add_le_add hb hA) (by positivity)
    _ = M.LZStar * ‖x - x'‖ := by rw [LZStar_def]; ring

/-- Condition-number upper bound $L_{Z^*} \le 2 \sqrt{2} \, \kappa^3$ whenever $\kappa \ge 1$. -/
theorem LZStar_le_two_mul_sqrt_two_mul_kappa_cube (hκ : 1 ≤ M.kappa) :
    M.LZStar ≤ 2 * Real.sqrt 2 * M.kappa ^ 3 := by
  have hμ : 0 < M.μ_g := M.μ_g_pos
  have hLY : M.LYStar ≤ M.kappa := M.LYStar_le_kappa
  have hLY_pos : 0 < M.LYStar := M.LYStar_pos
  have hκ_pos : 0 < M.kappa := M.kappa_pos
  have hsqrt : Real.sqrt (1 + M.LYStar ^ 2) ≤ Real.sqrt 2 * M.kappa := by
    have h1 : 1 ≤ M.kappa ^ 2 := by nlinarith
    have h2 : M.LYStar ^ 2 ≤ M.kappa ^ 2 := pow_le_pow_left₀ hLY_pos.le hLY 2
    calc Real.sqrt (1 + M.LYStar ^ 2)
        ≤ Real.sqrt (2 * M.kappa ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 2 * M.kappa := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hκ_pos.le]
  have hterm1 : M.L_f1 / M.μ_g ≤ M.kappa ^ 2 := by
    have hle : M.L_f1 / M.μ_g ≤ M.kappa := div_le_div_of_nonneg_right M.L_f1_le_LMax hμ.le
    nlinarith
  have hterm2 : M.L_f0 * M.L_g2 / M.μ_g ^ 2 ≤ M.kappa ^ 2 := by
    have hmul : M.L_f0 * M.L_g2 ≤ M.LMax ^ 2 := by
      rw [sq]; exact mul_le_mul M.L_f0_le_LMax M.L_g2_le_LMax M.L_g2_pos.le M.LMax_pos.le
    calc M.L_f0 * M.L_g2 / M.μ_g ^ 2
        ≤ M.LMax ^ 2 / M.μ_g ^ 2 := div_le_div_of_nonneg_right hmul (sq_nonneg _)
      _ = M.kappa ^ 2 := by rw [kappa_def, div_pow]
  have hsum : 0 ≤ M.L_f1 / M.μ_g + M.L_f0 * M.L_g2 / M.μ_g ^ 2 := by
    have := M.L_f1_pos; have := M.L_f0_pos; have := M.L_g2_pos; positivity
  calc M.LZStar
      = Real.sqrt (1 + M.LYStar ^ 2) * (M.L_f1 / M.μ_g + M.L_f0 * M.L_g2 / M.μ_g ^ 2) :=
        M.LZStar_def
    _ ≤ (Real.sqrt 2 * M.kappa) * (M.kappa ^ 2 + M.kappa ^ 2) :=
        mul_le_mul hsqrt (add_le_add hterm1 hterm2) hsum (by positivity)
    _ = 2 * Real.sqrt 2 * M.kappa ^ 3 := by ring

/-- Lipschitz continuity of the hypergradient $\nabla \Phi$:
$\|\nabla \Phi(x) - \nabla \Phi(x')\| \le L_{\nabla \Phi} \|x - x'\|$. -/
theorem norm_hypergrad_sub_le (x x' : X) :
    ‖M.hypergrad x - M.hypergrad x'‖ ≤ M.LNablaPhi * ‖x - x'‖ := by
  have hdecomp : M.hypergrad x - M.hypergrad x' =
      (M.gradFX x (M.YStar x) - M.gradFX x' (M.YStar x')) -
        ((M.jacGXY x (M.YStar x) - M.jacGXY x' (M.YStar x')) (M.ZStar x) +
          M.jacGXY x' (M.YStar x') (M.ZStar x - M.ZStar x')) := by
    simp only [hypergrad_def, sub_apply, map_sub]; abel
  rw [hdecomp]
  have hdist := M.sqrt_norm_sub_sq_add_norm_YStar_sub_sq_le x x'
  have h1 : ‖M.gradFX x (M.YStar x) - M.gradFX x' (M.YStar x')‖ ≤
      M.L_f1 * (Real.sqrt (1 + M.LYStar ^ 2) * ‖x - x'‖) :=
    (M.norm_gradFX_sub_le x x' (M.YStar x) (M.YStar x')).trans
      (mul_le_mul_of_nonneg_left hdist M.L_f1_pos.le)
  have h2 : ‖(M.jacGXY x (M.YStar x) - M.jacGXY x' (M.YStar x')) (M.ZStar x)‖ ≤
      M.L_g2 * (Real.sqrt (1 + M.LYStar ^ 2) * ‖x - x'‖) * (M.L_f0 / M.μ_g) := by
    have hL0 : 0 ≤ M.L_f0 / M.μ_g := div_nonneg M.L_f0_pos.le M.μ_g_pos.le
    calc ‖(M.jacGXY x (M.YStar x) - M.jacGXY x' (M.YStar x')) (M.ZStar x)‖
        ≤ ‖M.jacGXY x (M.YStar x) - M.jacGXY x' (M.YStar x')‖ * ‖M.ZStar x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M.L_g2 * Real.sqrt (‖x - x'‖ ^ 2 + ‖M.YStar x - M.YStar x'‖ ^ 2)) *
            (M.L_f0 / M.μ_g) :=
          mul_le_mul (M.lipschitz_jacGXY x x' (M.YStar x) (M.YStar x'))
            (M.norm_ZStar_le x) (norm_nonneg _) (by have := M.L_g2_pos; positivity)
      _ ≤ M.L_g2 * (Real.sqrt (1 + M.LYStar ^ 2) * ‖x - x'‖) * (M.L_f0 / M.μ_g) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist M.L_g2_pos.le) hL0
  have h3 : ‖M.jacGXY x' (M.YStar x') (M.ZStar x - M.ZStar x')‖ ≤
      M.L_g1 * (M.LZStar * ‖x - x'‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (M.norm_jacGXY_le x' (M.YStar x'))
        (M.norm_ZStar_sub_le x x') (norm_nonneg _) M.L_g1_pos.le)
  calc ‖(M.gradFX x (M.YStar x) - M.gradFX x' (M.YStar x')) -
          ((M.jacGXY x (M.YStar x) - M.jacGXY x' (M.YStar x')) (M.ZStar x) +
            M.jacGXY x' (M.YStar x') (M.ZStar x - M.ZStar x'))‖
      ≤ ‖M.gradFX x (M.YStar x) - M.gradFX x' (M.YStar x')‖ +
          (‖(M.jacGXY x (M.YStar x) - M.jacGXY x' (M.YStar x')) (M.ZStar x)‖ +
            ‖M.jacGXY x' (M.YStar x') (M.ZStar x - M.ZStar x')‖) :=
        (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ M.L_f1 * (Real.sqrt (1 + M.LYStar ^ 2) * ‖x - x'‖) +
          (M.L_g2 * (Real.sqrt (1 + M.LYStar ^ 2) * ‖x - x'‖) * (M.L_f0 / M.μ_g) +
            M.L_g1 * (M.LZStar * ‖x - x'‖)) :=
        add_le_add h1 (add_le_add h2 h3)
    _ = M.LNablaPhi * ‖x - x'‖ := by rw [M.LNablaPhi_eq_add_mul_LZStar]; ring

/-- The bilevel objective $\Phi$ has $L_{\nabla \Phi}$-Lipschitz gradient $\nabla \Phi$. -/
theorem hasLipschitzGrad_bilevelObj :
    TauCeti.HasLipschitzGrad M.LNablaPhi M.bilevelObj M.hypergrad :=
  ⟨M.LNablaPhi_pos.le, M.hasFDerivAt_bilevelObj, M.norm_hypergrad_sub_le⟩

/-! ### 2. Deterministic Lower-Level and Auxiliary Contraction Inequalities

Source: Lemma 6. -/

private lemma le_mul_of_forall_quad_le {A D I : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 2 * t * A - D * t ^ 2 * A ≤ I) : A ≤ D * I := by
  rcases hD.eq_or_lt with rfl | hDpos
  · rcases hA.eq_or_lt with rfl | hApos
    · simp
    · have ht := h ((I + 1) / (2 * A))
      have hsimp : 2 * ((I + 1) / (2 * A)) * A = I + 1 := by
        have : A ≠ 0 := hApos.ne'; field_simp
      linarith
  · have ht := h (1 / D)
    have hmul := mul_le_mul_of_nonneg_left ht hDpos.le
    have hsimp : D * (2 * (1 / D) * A - D * (1 / D) ^ 2 * A) = A := by
      have : D ≠ 0 := hDpos.ne'; field_simp; ring
    linarith

private lemma norm_sub_smul_sq_le_of_cocoercive {μ L τ : ℝ} {u v : Y}
    (hτ₀ : 0 ≤ τ) (hτ : τ ≤ 2 / (μ + L)) (hμL : 0 < μ + L)
    (hcoerc : μ * ‖u‖ ^ 2 ≤ ⟪u, v⟫)
    (hcocoerc : ‖v‖ ^ 2 ≤ (μ + L) * ⟪u, v⟫ - μ * L * ‖u‖ ^ 2) :
    ‖u - τ • v‖ ^ 2 ≤ (1 - τ * μ) ^ 2 * ‖u‖ ^ 2 := by
  have hexp : ‖u - τ • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * τ * ⟪u, v⟫ + τ ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hτ₀, mul_pow]
    ring
  have h1 : τ ^ 2 * ‖v‖ ^ 2 ≤ τ ^ 2 * ((μ + L) * ⟪u, v⟫ - μ * L * ‖u‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hcocoerc (sq_nonneg τ)
  have hτ_sub : 0 ≤ 2 - τ * (μ + L) := by
    have := (le_div_iff₀ hμL).1 hτ; linarith
  have h2 : τ * (2 - τ * (μ + L)) * (μ * ‖u‖ ^ 2) ≤ τ * (2 - τ * (μ + L)) * ⟪u, v⟫ :=
    mul_le_mul_of_nonneg_left hcoerc (mul_nonneg hτ₀ hτ_sub)
  linarith

/-- Whenever $Y$ contains a nonzero vector $w \ne 0$, the strong convexity modulus satisfies
$\mu_g \le L_{g,1}$. -/
theorem μ_g_le_L_g1_of_ne_zero {w : Y} (hw : w ≠ 0) (x : X) (y : Y) : M.μ_g ≤ M.L_g1 := by
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw)
  have hlow := M.hessGYY_coercive x y w
  have hupp : ⟪w, M.hessGYY x y w⟫ ≤ M.L_g1 * ‖w‖ ^ 2 := by
    calc ⟪w, M.hessGYY x y w⟫
        ≤ ‖w‖ * ‖M.hessGYY x y w‖ := real_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖M.hessGYY x y‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖w‖ * (M.L_g1 * ‖w‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (M.norm_hessGYY_le x y) (norm_nonneg _)) (norm_nonneg _)
      _ = M.L_g1 * ‖w‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right (hlow.trans hupp) hw_pos

/-- Co-coercivity of the self-adjoint lower Hessian $\mathcal{H}(x, y)$:
$\|\mathcal{H}(x, y)[e]\|^2 \le (\mu_g + L_{g,1}) \langle e, \mathcal{H}(x, y)[e] \rangle -
\mu_g L_{g,1} \|e\|^2$. -/
theorem norm_hessGYY_apply_sq_le (x : X) (y e : Y) :
    ‖M.hessGYY x y e‖ ^ 2 ≤
      (M.μ_g + M.L_g1) * ⟪e, M.hessGYY x y e⟫ - M.μ_g * M.L_g1 * ‖e‖ ^ 2 := by
  by_cases he : e = 0
  · simp [he]
  · have hμL : M.μ_g ≤ M.L_g1 := M.μ_g_le_L_g1_of_ne_zero he x y
    set H := M.hessGYY x y
    set a := H e - M.μ_g • e
    have ha_quad : ∀ t : ℝ,
        2 * t * ‖a‖ ^ 2 - (M.L_g1 - M.μ_g) * t ^ 2 * ‖a‖ ^ 2 ≤
          ⟪e, H e⟫ - M.μ_g * ‖e‖ ^ 2 := fun t ↦ by
      have hcoerc := M.hessGYY_coercive x y (e - t • a)
      have hsym : ⟪a, H e⟫ = ⟪e, H a⟫ := by
        rw [← M.hessGYY_selfAdjoint x y a e, real_inner_comm]
      have ha_self : ⟪a, H e⟫ - M.μ_g * ⟪a, e⟫ = ‖a‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq a]
        conv_rhs => rw [show a = H e - M.μ_g • e from rfl]
        rw [inner_sub_right, real_inner_smul_right]
      have hta : t * (⟪e, H a⟫ - M.μ_g * ⟪e, a⟫) = t * ‖a‖ ^ 2 := by
        rw [← hsym, real_inner_comm a e, ha_self]
      have hexp : ⟪e - t • a, H (e - t • a)⟫ - M.μ_g * ‖e - t • a‖ ^ 2 =
          (⟪e, H e⟫ - M.μ_g * ‖e‖ ^ 2) - 2 * t * ‖a‖ ^ 2 +
            t ^ 2 * (⟪a, H a⟫ - M.μ_g * ‖a‖ ^ 2) := by
        rw [norm_sub_sq_real, map_sub, map_smul, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs, hsym]
        linarith [hta]
      have hHa : ⟪a, H a⟫ ≤ M.L_g1 * ‖a‖ ^ 2 := by
        calc ⟪a, H a⟫
            ≤ ‖a‖ * ‖H a‖ := real_inner_le_norm _ _
          _ ≤ ‖a‖ * (‖H‖ * ‖a‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ‖a‖ * (M.L_g1 * ‖a‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (M.norm_hessGYY_le x y) (norm_nonneg _))
                (norm_nonneg _)
          _ = M.L_g1 * ‖a‖ ^ 2 := by ring
      have ht2 : t ^ 2 * (⟪a, H a⟫ - M.μ_g * ‖a‖ ^ 2) ≤
          (M.L_g1 - M.μ_g) * t ^ 2 * ‖a‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left (by linarith : ⟪a, H a⟫ - M.μ_g * ‖a‖ ^ 2 ≤
          (M.L_g1 - M.μ_g) * ‖a‖ ^ 2) (sq_nonneg t)
        linarith
      linarith
    have ha_le := le_mul_of_forall_quad_le (sub_nonneg.2 hμL) (sq_nonneg ‖a‖) ha_quad
    have ha_norm : ‖a‖ ^ 2 = ‖H e‖ ^ 2 - 2 * M.μ_g * ⟪e, H e⟫ + M.μ_g ^ 2 * ‖e‖ ^ 2 := by
      simp only [a, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg M.μ_g_pos.le, mul_pow, real_inner_comm (H e) e]
      ring
    linarith

/-- Auxiliary operator contraction: for any $0 \le \gamma \le 1 / L_{g,1}$,
$\|(I - \gamma \mathcal{H}(x, y))[e]\|^2 \le (1 - \gamma \mu_g)^2 \|e\|^2$. -/
theorem norm_sub_smul_hessGYY_sq_le (x : X) (y e : Y) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ : γ ≤ 1 / M.L_g1) :
    ‖e - γ • M.hessGYY x y e‖ ^ 2 ≤ (1 - γ * M.μ_g) ^ 2 * ‖e‖ ^ 2 := by
  by_cases he : e = 0
  · simp [he]
  · have hμL : M.μ_g ≤ M.L_g1 := M.μ_g_le_L_g1_of_ne_zero he x y
    have hL : 0 < M.L_g1 := M.L_g1_pos
    have hμ : 0 < M.μ_g := M.μ_g_pos
    have hγ' : γ ≤ 2 / (M.μ_g + M.L_g1) := by
      refine hγ.trans ?_; rw [div_le_div_iff₀ hL (by linarith)]; linarith
    exact norm_sub_smul_sq_le_of_cocoercive hγ₀ hγ' (by linarith)
      (M.hessGYY_coercive x y e) (M.norm_hessGYY_apply_sq_le x y e)

/-- Co-coercivity of the lower-level gradient $\nabla_Y g(x, \cdot)$:
$\|\nabla_Y g(x, y_1) - \nabla_Y g(x, y_2)\|^2 \le
(\mu_g + L_{g,1}) \langle \nabla_Y g(x, y_1) - \nabla_Y g(x, y_2), y_1 - y_2 \rangle -
\mu_g L_{g,1} \|y_1 - y_2\|^2$. -/
theorem norm_gradGY_sub_sq_le (x : X) (y₁ y₂ : Y) :
    ‖M.gradGY x y₁ - M.gradGY x y₂‖ ^ 2 ≤
      (M.μ_g + M.L_g1) * ⟪M.gradGY x y₁ - M.gradGY x y₂, y₁ - y₂⟫ -
        M.μ_g * M.L_g1 * ‖y₁ - y₂‖ ^ 2 := by
  by_cases hy : y₁ - y₂ = 0
  · rw [sub_eq_zero.1 hy]; simp
  · have hμL : M.μ_g ≤ M.L_g1 := M.μ_g_le_L_g1_of_ne_zero hy x y₁
    set a := M.gradGY x y₁ - M.gradGY x y₂ - M.μ_g • (y₁ - y₂)
    have ha_quad : ∀ t : ℝ,
        2 * t * ‖a‖ ^ 2 - (M.L_g1 - M.μ_g) * t ^ 2 * ‖a‖ ^ 2 ≤
          ⟪M.gradGY x y₁ - M.gradGY x y₂, y₁ - y₂⟫ - M.μ_g * ‖y₁ - y₂‖ ^ 2 := fun t ↦ by
      have hsc₁ := M.strongConvex_g x y₂ (y₁ - t • a)
      have hsm₁ := (M.hasLipschitzGrad_g_snd x).apply_le_add_inner_add_div_norm_sq y₁ (y₁ - t • a)
      have hsc₂ := M.strongConvex_g x y₁ (y₂ + t • a)
      have hsm₂ := (M.hasLipschitzGrad_g_snd x).apply_le_add_inner_add_div_norm_sq y₂ (y₂ + t • a)
      have hsub₁ : y₁ - t • a - y₁ = -(t • a) := sub_right_comm y₁ (t • a) y₁ ▸ by simp
      have hsub₂ : y₂ + t • a - y₂ = t • a := add_sub_cancel_left y₂ (t • a)
      have hsub₁₂ : y₁ - t • a - y₂ = (y₁ - y₂) - t • a := sub_right_comm y₁ (t • a) y₂
      have hsub₂₁ : y₂ + t • a - y₁ = -(y₁ - y₂) + t • a := by abel
      rw [hsub₁, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs] at hsm₁
      rw [hsub₂, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs] at hsm₂
      rw [hsub₁₂, inner_sub_right, real_inner_smul_right, norm_sub_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsc₁
      have hnorm₂₁ : ‖-(y₁ - y₂) + t • a‖ ^ 2 =
          ‖y₁ - y₂‖ ^ 2 - 2 * t * ⟪y₁ - y₂, a⟫ + t ^ 2 * ‖a‖ ^ 2 := by
        rw [show -(y₁ - y₂) + t • a = -((y₁ - y₂) - t • a) by abel, norm_neg,
          norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [hsub₂₁, inner_add_right, inner_neg_right, real_inner_smul_right, hnorm₂₁] at hsc₂
      have ha_self : ⟪M.gradGY x y₁, a⟫ - ⟪M.gradGY x y₂, a⟫ - M.μ_g * ⟪y₁ - y₂, a⟫ =
          ‖a‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq a]
        simp only [a, inner_sub_left, real_inner_smul_left]
      have hta := congrArg (t * ·) ha_self
      have hinner_sub : ⟪M.gradGY x y₁ - M.gradGY x y₂, y₁ - y₂⟫ =
          ⟪M.gradGY x y₁, y₁ - y₂⟫ - ⟪M.gradGY x y₂, y₁ - y₂⟫ :=
        inner_sub_left _ _ _
      linarith
    have ha_le := le_mul_of_forall_quad_le (sub_nonneg.2 hμL) (sq_nonneg ‖a‖) ha_quad
    have ha_norm : ‖a‖ ^ 2 =
        ‖M.gradGY x y₁ - M.gradGY x y₂‖ ^ 2 -
          2 * M.μ_g * ⟪M.gradGY x y₁ - M.gradGY x y₂, y₁ - y₂⟫ +
          M.μ_g ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
      simp only [a, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg M.μ_g_pos.le, mul_pow]
      ring
    linarith

/-- Lower-level gradient descent contraction: for any $0 \le \beta \le 2 / (\mu_g + L_{g,1})$,
$\|y - Y^*(x) - \beta \nabla_Y g(x, y)\|^2 \le (1 - \beta \mu_g)^2 \|y - Y^*(x)\|^2$. -/
theorem norm_sub_YStar_sub_smul_gradGY_sq_le (x : X) (y : Y) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : β ≤ 2 / (M.μ_g + M.L_g1)) :
    ‖y - M.YStar x - β • M.gradGY x y‖ ^ 2 ≤ (1 - β * M.μ_g) ^ 2 * ‖y - M.YStar x‖ ^ 2 := by
  have hcoerc : M.μ_g * ‖y - M.YStar x‖ ^ 2 ≤ ⟪y - M.YStar x, M.gradGY x y⟫ := by
    have h := M.inner_gradGY_sub_ge x y (M.YStar x)
    rw [M.gradGY_YStar x, sub_zero, real_inner_comm] at h; exact h
  have hcocoerc : ‖M.gradGY x y‖ ^ 2 ≤
      (M.μ_g + M.L_g1) * ⟪y - M.YStar x, M.gradGY x y⟫ -
        M.μ_g * M.L_g1 * ‖y - M.YStar x‖ ^ 2 := by
    have h := M.norm_gradGY_sub_sq_le x y (M.YStar x)
    rw [M.gradGY_YStar x, sub_zero, real_inner_comm] at h; exact h
  exact norm_sub_smul_sq_le_of_cocoercive hβ₀ hβ (add_pos M.μ_g_pos M.L_g1_pos) hcoerc hcocoerc

/-! ### 3. Hypergradient Bias Bound -/

/-- Lower-level tracking error coefficient
$C_{x Y} := 3 \left(L_{f,1}^2 + \frac{L_{f,0}^2 L_{g,2}^2}{\mu_g^2}\right)$
in the hypergradient bias bound. -/
def CxY : ℝ := 3 * (M.L_f1 ^ 2 + M.L_f0 ^ 2 * M.L_g2 ^ 2 / M.μ_g ^ 2)

/-- Definitional unfolding of `CxY`. -/
theorem CxY_def : M.CxY = 3 * (M.L_f1 ^ 2 + M.L_f0 ^ 2 * M.L_g2 ^ 2 / M.μ_g ^ 2) := rfl

/-- Positivity of $C_{x Y}$. -/
theorem CxY_pos : 0 < M.CxY := by
  rw [CxY_def]
  have := M.L_f1_pos; have := M.L_f0_pos; have := M.L_g2_pos; have := M.μ_g_pos; positivity

/-- Auxiliary-level tracking error coefficient $C_{x Z} := 3 L_{g,1}^2$ in the hypergradient
bias bound. -/
def CxZ : ℝ := 3 * M.L_g1 ^ 2

/-- Definitional unfolding of `CxZ`. -/
theorem CxZ_def : M.CxZ = 3 * M.L_g1 ^ 2 := rfl

/-- Positivity of $C_{x Z}$. -/
theorem CxZ_pos : 0 < M.CxZ := by
  rw [CxZ_def]; have := M.L_g1_pos; positivity

/-- Hypergradient bias bound: for any $x \in X$ and $y, z \in Y$,
$\|D_x(x, y, z) - \nabla \Phi(x)\|^2 \le
C_{x Y} \|y - Y^*(x)\|^2 + C_{x Z} \|z - Z^*(x)\|^2$. -/
theorem norm_fullSpaceDirX_sub_hypergrad_sq_le (x : X) (y z : Y) :
    ‖M.fullSpaceDirX x y z - M.hypergrad x‖ ^ 2 ≤
      M.CxY * ‖y - M.YStar x‖ ^ 2 + M.CxZ * ‖z - M.ZStar x‖ ^ 2 := by
  have hdecomp : M.fullSpaceDirX x y z - M.hypergrad x =
      (M.gradFX x y - M.gradFX x (M.YStar x)) -
        (M.jacGXY x y (z - M.ZStar x) +
          (M.jacGXY x y - M.jacGXY x (M.YStar x)) (M.ZStar x)) := by
    simp only [fullSpaceDirX_def, hypergrad_def, sub_apply, map_sub]; abel
  have htri : ‖M.fullSpaceDirX x y z - M.hypergrad x‖ ≤
      ‖M.gradFX x y - M.gradFX x (M.YStar x)‖ +
        ‖M.jacGXY x y (z - M.ZStar x)‖ +
        ‖(M.jacGXY x y - M.jacGXY x (M.YStar x)) (M.ZStar x)‖ := by
    rw [hdecomp]
    calc ‖(M.gradFX x y - M.gradFX x (M.YStar x)) -
            (M.jacGXY x y (z - M.ZStar x) +
              (M.jacGXY x y - M.jacGXY x (M.YStar x)) (M.ZStar x))‖
        ≤ ‖M.gradFX x y - M.gradFX x (M.YStar x)‖ +
            ‖M.jacGXY x y (z - M.ZStar x) +
              (M.jacGXY x y - M.jacGXY x (M.YStar x)) (M.ZStar x)‖ := norm_sub_le _ _
      _ ≤ ‖M.gradFX x y - M.gradFX x (M.YStar x)‖ +
            (‖M.jacGXY x y (z - M.ZStar x)‖ +
              ‖(M.jacGXY x y - M.jacGXY x (M.YStar x)) (M.ZStar x)‖) :=
          add_le_add_right (norm_add_le _ _) _
      _ = _ := by ring
  have h1 : ‖M.gradFX x y - M.gradFX x (M.YStar x)‖ ^ 2 ≤
      M.L_f1 ^ 2 * ‖y - M.YStar x‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (M.norm_gradFX_sub_le_right x y (M.YStar x)) 2
    linarith [show (M.L_f1 * ‖y - M.YStar x‖) ^ 2 = M.L_f1 ^ 2 * ‖y - M.YStar x‖ ^ 2 by ring]
  have h2 : ‖M.jacGXY x y (z - M.ZStar x)‖ ^ 2 ≤ M.L_g1 ^ 2 * ‖z - M.ZStar x‖ ^ 2 := by
    have hle : ‖M.jacGXY x y (z - M.ZStar x)‖ ≤ M.L_g1 * ‖z - M.ZStar x‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (M.norm_jacGXY_le x y) (norm_nonneg _))
    have := pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith [show (M.L_g1 * ‖z - M.ZStar x‖) ^ 2 = M.L_g1 ^ 2 * ‖z - M.ZStar x‖ ^ 2 by ring]
  have h3 : ‖(M.jacGXY x y - M.jacGXY x (M.YStar x)) (M.ZStar x)‖ ^ 2 ≤
      (M.L_f0 ^ 2 * M.L_g2 ^ 2 / M.μ_g ^ 2) * ‖y - M.YStar x‖ ^ 2 := by
    have hJ : ‖M.jacGXY x y - M.jacGXY x (M.YStar x)‖ ≤ M.L_g2 * ‖y - M.YStar x‖ := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using M.lipschitz_jacGXY x x y (M.YStar x)
    have hle : ‖(M.jacGXY x y - M.jacGXY x (M.YStar x)) (M.ZStar x)‖ ≤
        (M.L_g2 * ‖y - M.YStar x‖) * (M.L_f0 / M.μ_g) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hJ (M.norm_ZStar_le x) (norm_nonneg _) (by have := M.L_g2_pos; positivity))
    have := pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith [show ((M.L_g2 * ‖y - M.YStar x‖) * (M.L_f0 / M.μ_g)) ^ 2 =
      (M.L_f0 ^ 2 * M.L_g2 ^ 2 / M.μ_g ^ 2) * ‖y - M.YStar x‖ ^ 2 by ring]
  have hsq3 : ‖M.fullSpaceDirX x y z - M.hypergrad x‖ ^ 2 ≤
      3 * (‖M.gradFX x y - M.gradFX x (M.YStar x)‖ ^ 2 +
        ‖M.jacGXY x y (z - M.ZStar x)‖ ^ 2 +
        ‖(M.jacGXY x y - M.jacGXY x (M.YStar x)) (M.ZStar x)‖ ^ 2) := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
    set a := ‖M.gradFX x y - M.gradFX x (M.YStar x)‖
    set b := ‖M.jacGXY x y (z - M.ZStar x)‖
    set c := ‖(M.jacGXY x y - M.jacGXY x (M.YStar x)) (M.ZStar x)‖
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  rw [CxY_def, CxZ_def]
  linarith

end BilevelSmoothModel

/-! ### 4. Primal Progress and Summability of $\|h^k\|^2$ -/

section PrimalDescent

variable {X : Type*} [NormedAddCommGroup X]

/-- Auxiliary unit-stepsize primal target $x_+^k := x^k - h^k$. -/
def xPlus (x h : ℕ → X) (k : ℕ) : X := x k - h k

/-- Definitional unfolding of `xPlus`. -/
theorem xPlus_def (x h : ℕ → X) (k : ℕ) : xPlus x h k = x k - h k := rfl

/-- $x_+^k - x^k = -h^k$. -/
@[simp, grind =]
theorem xPlus_sub_self (x h : ℕ → X) (k : ℕ) : xPlus x h k - x k = -h k := by
  simp [xPlus_def]

/-- $\|x_+^k - x^k\| = \|h^k\|$. -/
@[grind =]
theorem norm_xPlus_sub_self (x h : ℕ → X) (k : ℕ) : ‖xPlus x h k - x k‖ = ‖h k‖ := by
  rw [xPlus_sub_self, norm_neg]

/-- Under the primal recursion $x^{k+1} = x^k - \alpha_k h^k$, the step increment satisfies
$x^{k+1} - x^k = \alpha_k (x_+^k - x^k)$. -/
theorem sub_eq_smul_xPlus_sub [NormedSpace ℝ X] {x h : ℕ → X} {α : ℕ → ℝ}
    (hx : ∀ k : ℕ, x (k + 1) = x k - α k • h k) (k : ℕ) :
    x (k + 1) - x k = α k • (xPlus x h k - x k) := by
  rw [hx k, xPlus_sub_self, smul_neg, sub_sub_cancel_left]

namespace BilevelSmoothModel

variable {Y : Type*} [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (M : BilevelSmoothModel X Y)

/-- One-step primal progress inequality for $x^{k+1} = x^k - \alpha_k h^k$ under
$0 \le \alpha_k \le 1 / (2 L_{\nabla \Phi})$:
$\frac{\alpha_k}{4} \|h^k\|^2 \le \Phi(x^k) - \Phi(x^{k+1}) +
\frac{\alpha_k}{2} \|h^k - \nabla \Phi(x^k)\|^2$. -/
theorem one_step_primal_descent_le {x h : ℕ → X} {α : ℕ → ℝ}
    (hx : ∀ k : ℕ, x (k + 1) = x k - α k • h k) (k : ℕ)
    (hα₀ : 0 ≤ α k) (hα : α k ≤ 1 / (2 * M.LNablaPhi)) :
    (α k / 4) * ‖h k‖ ^ 2 ≤
      (M.bilevelObj (x k) - M.bilevelObj (x (k + 1))) +
        (α k / 2) * ‖h k - M.hypergrad (x k)‖ ^ 2 := by
  have hsmooth := M.hasLipschitzGrad_bilevelObj.apply_le_add_inner_add_div_norm_sq
    (x k) (x (k + 1))
  have hstep : x (k + 1) - x k = -(α k • h k) := by rw [hx k, sub_sub_cancel_left]
  rw [hstep, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hα₀, mul_pow] at hsmooth
  have hpolar : ‖h k - M.hypergrad (x k)‖ ^ 2 =
      ‖h k‖ ^ 2 - 2 * ⟪M.hypergrad (x k), h k⟫ + ‖M.hypergrad (x k)‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hinner : (1 / 2 : ℝ) * ‖h k‖ ^ 2 - (1 / 2 : ℝ) * ‖h k - M.hypergrad (x k)‖ ^ 2 ≤
      ⟪M.hypergrad (x k), h k⟫ := by linarith [sq_nonneg ‖M.hypergrad (x k)‖]
  have hα_inner := mul_le_mul_of_nonneg_left hinner hα₀
  have hL : M.LNablaPhi * α k ≤ 1 / 2 := by
    have := (le_div_iff₀' (mul_pos two_pos M.LNablaPhi_pos)).1 hα; linarith
  have hquad : (M.LNablaPhi / 2) * (α k ^ 2 * ‖h k‖ ^ 2) ≤ (α k / 4) * ‖h k‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hL (mul_nonneg hα₀ (sq_nonneg ‖h k‖)); linarith
  linarith

/-- Summed primal progress inequality over $k = 0, \dots, K$:
$\sum_{k=0}^{K} \alpha_k \|x_+^k - x^k\|^2 \le
4 (\Phi(x^0) - \Phi^*) + 2 \sum_{k=0}^{K} \alpha_k \|h^k - \nabla \Phi(x^k)\|^2$. -/
theorem sum_range_succ_mul_norm_xPlus_sub_sq_le {x h : ℕ → X} {α : ℕ → ℝ} {Φ_star : ℝ}
    (hx : ∀ k : ℕ, x (k + 1) = x k - α k • h k)
    (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
    (hα₀ : ∀ k : ℕ, 0 ≤ α k) (hα : ∀ k : ℕ, α k ≤ 1 / (2 * M.LNablaPhi)) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), α k * ‖xPlus x h k - x k‖ ^ 2 ≤
      4 * (M.bilevelObj (x 0) - Φ_star) +
        2 * ∑ k ∈ Finset.range (K + 1), α k * ‖h k - M.hypergrad (x k)‖ ^ 2 := by
  have hsum : ∑ k ∈ Finset.range (K + 1),
      (4 * (M.bilevelObj (x k) - M.bilevelObj (x (k + 1))) +
        2 * (α k * ‖h k - M.hypergrad (x k)‖ ^ 2)) =
      4 * (M.bilevelObj (x 0) - M.bilevelObj (x (K + 1))) +
        2 * ∑ k ∈ Finset.range (K + 1), α k * ‖h k - M.hypergrad (x k)‖ ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_range_sub' (fun k ↦ M.bilevelObj (x k)) (K + 1)]
  calc ∑ k ∈ Finset.range (K + 1), α k * ‖xPlus x h k - x k‖ ^ 2
      ≤ ∑ k ∈ Finset.range (K + 1),
          (4 * (M.bilevelObj (x k) - M.bilevelObj (x (k + 1))) +
            2 * (α k * ‖h k - M.hypergrad (x k)‖ ^ 2)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_xPlus_sub_self]
        linarith [M.one_step_primal_descent_le hx k (hα₀ k) (hα k)]
    _ = 4 * (M.bilevelObj (x 0) - M.bilevelObj (x (K + 1))) +
          2 * ∑ k ∈ Finset.range (K + 1), α k * ‖h k - M.hypergrad (x k)‖ ^ 2 := hsum
    _ ≤ 4 * (M.bilevelObj (x 0) - Φ_star) +
          2 * ∑ k ∈ Finset.range (K + 1), α k * ‖h k - M.hypergrad (x k)‖ ^ 2 := by
        linarith [hΦ (x (K + 1))]

/-- Summed primal progress inequality over $k = 0, \dots, K - 1$:
$\sum_{k=0}^{K-1} \alpha_k \|x_+^k - x^k\|^2 \le
4 (\Phi(x^0) - \Phi^*) + 2 \sum_{k=0}^{K-1} \alpha_k \|h^k - \nabla \Phi(x^k)\|^2$. -/
theorem sum_range_mul_norm_xPlus_sub_sq_le {x h : ℕ → X} {α : ℕ → ℝ} {Φ_star : ℝ}
    (hx : ∀ k : ℕ, x (k + 1) = x k - α k • h k)
    (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
    (hα₀ : ∀ k : ℕ, 0 ≤ α k) (hα : ∀ k : ℕ, α k ≤ 1 / (2 * M.LNablaPhi)) (K : ℕ) :
    ∑ k ∈ Finset.range K, α k * ‖xPlus x h k - x k‖ ^ 2 ≤
      4 * (M.bilevelObj (x 0) - Φ_star) +
        2 * ∑ k ∈ Finset.range K, α k * ‖h k - M.hypergrad (x k)‖ ^ 2 := by
  rcases K with _ | K
  · simp [sub_nonneg.2 (hΦ (x 0))]
  · exact M.sum_range_succ_mul_norm_xPlus_sub_sq_le hx hΦ hα₀ hα K

end BilevelSmoothModel

end PrimalDescent

/-! ### 5. Non-Degenerate Intended-Domain Witness -/

section ConcreteWitness

/-- On `EuclideanSpace ℝ (Fin 2)`, `quadraticCoupledBilevelModel` provides a non-degenerate
bilevel model whose true hypergradient $\nabla \Phi(0) = c \ne 0$ differs strictly from the naive
partial gradient $\nabla_x f(0, Y^*(0)) = 0$. -/
theorem exists_nontrivial_bilevelSmoothModel_witness :
    ∃ (M : BilevelSmoothModel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      M.hypergrad 0 ≠ M.gradFX 0 (M.YStar 0) ∧ 1 ≤ M.kappa ∧
      M.LZStar ≤ 2 * Real.sqrt 2 * M.kappa ^ 3 := by
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hc : c ≠ 0 := fun h ↦ by
    have : (c : Fin 2 → ℝ) 0 = 0 := by simp [h]
    simp [c] at this
  have hκ : 1 ≤ (quadraticCoupledBilevelModel c).kappa := by
    rw [BilevelSmoothModel.kappa_def]
    have hL : (1 : ℝ) ≤ (quadraticCoupledBilevelModel c).LMax :=
      (quadraticCoupledBilevelModel c).L_f1_le_LMax
    have hμ : (quadraticCoupledBilevelModel c).μ_g = 1 := rfl
    rw [hμ, div_one]
    exact hL
  refine ⟨quadraticCoupledBilevelModel c, ?_, hκ,
    (quadraticCoupledBilevelModel c).LZStar_le_two_mul_sqrt_two_mul_kappa_cube hκ⟩
  rw [quadraticCoupledBilevelModel_hypergrad, zero_add]; exact hc

end ConcreteWitness

end Papers.arxiv_2605_10288

end
