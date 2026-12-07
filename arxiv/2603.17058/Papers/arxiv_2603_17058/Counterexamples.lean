module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdis Rabbani, Navid Mojahed, Shima
   Nazari, "Asymmetric Nash Seeking via Best Response Maps: Global Linear Convergence and
   Robustness to Inexact Reaction Models", arXiv:2603.17058 (v1),
   https://arxiv.org/abs/2603.17058v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17058.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IsLUB

/-!
# Boundary Examples and Hypothesis Sharpness for Asymmetric Nash Seeking

This module formalizes three concrete two-player constrained games on $\mathbb{R}$ verifying
boundary regimes of the contraction factor and equilibrium uniqueness in `arXiv:2603.17058v1`:

1. **Zero contraction factor on $[-1, 1]^2$**: With $J_1(x_1, x_2) = \frac{1}{2} x_1^2 + x_1 x_2$
   and $\mathrm{br}_2(x_1) = 0$, all regularity, dominance, and stepsize hypotheses hold for
   $\mu = L_1 = L_{12} = 1$, $L_2 = 0$, and $\alpha = 1 \in (0, 2)$, while $q(1) = 0$ and
   $\rho(1) = 0 \notin (0, 1)$, showing the sharp range of $\rho(\alpha)$ is $[0, 1)$.
2. **Negative contraction radicand on $\{0\}^2$**: With $J_1(x_1, x_2) = \frac{1}{2} x_1^2$ and
   $\mathrm{br}_2(x_1) = 0$, parameters $\mu = 2$, $L_1 = 1$, $L_{12} = L_2 = 0$, and
   $\alpha = 1 \in (0, 4)$ satisfy all pointwise conditions on $\{0\}$ with $m = 2 > 1 = L_G$ and
   $q(1) = -2 < 0$.
3. **Sharpness of $\mu > L_{12} L_2$ for uniqueness**: On $[-1, 1]^2$ with
   $J_1(x_1, x_2) = \frac{1}{2} x_1^2 - x_1 x_2$ and $\mathrm{br}_2(x_1) = x_1$, all regularity
   hypotheses hold at $\mu = L_{12} L_2 = 1$, and every $(c, c)$ with $c \in [-1, 1]$ is a Nash
   equilibrium.

## Main declarations

- `Papers.arxiv_2603_17058.unitBox`, `Papers.arxiv_2603_17058.zeroFactorCost`,
  `Papers.arxiv_2603_17058.zeroReaction`,
  `Papers.arxiv_2603_17058.contractionFactor_zeroFactorExample_notMem_Ioo`,
  `Papers.arxiv_2603_17058.exists_nondegenerate_game_contractionFactor_eq_zero`.
- `Papers.arxiv_2603_17058.zeroSingleton`, `Papers.arxiv_2603_17058.singletonQuadCost`,
  `Papers.arxiv_2603_17058.contractionSq_singletonQuadExample`,
  `Papers.arxiv_2603_17058.exists_singleton_game_contractionSq_neg`.
- `Papers.arxiv_2603_17058.boundaryNonuniqueCost`, `Papers.arxiv_2603_17058.idReaction`,
  `Papers.arxiv_2603_17058.isNashEquilibrium_boundaryNonuniqueCost_diag`,
  `Papers.arxiv_2603_17058.not_existsUnique_isNashEquilibrium_boundaryNonuniqueCost`.

## Source correspondence

Anchored to `root.tex` (`arXiv:2603.17058v1`) and
`README.md#formalization-notes`:

- Theorem 3 (`root.tex:666, 738`), Theorem 4 (`root.tex:962`):
  `contractionSq_zeroFactorExample`, `contractionFactor_zeroFactorExample_notMem_Ioo`,
  `exists_nondegenerate_game_contractionFactor_eq_zero`, `contractionSq_singletonQuadExample`,
  `exists_singleton_game_contractionSq_neg`.
- Theorem 2 (`root.tex:471`): `isNashEquilibrium_boundaryNonuniqueCost_diag`,
  `not_existsUnique_isNashEquilibrium_boundaryNonuniqueCost`.
-/

public section

namespace Papers.arxiv_2603_17058

private lemma hasDerivAt_half_sq_add_mul (b x₁ : ℝ) :
    HasDerivAt (fun y₁ : ℝ ↦ (1 / 2 : ℝ) * y₁ ^ 2 + y₁ * b) (x₁ + b) x₁ := by
  convert (((hasDerivAt_id' x₁).pow 2).const_mul (1 / 2 : ℝ)).add
    ((hasDerivAt_id' x₁).mul_const b) using 1
  push_cast; ring

private lemma strongConvexOn_half_sq_add_mul {X₁ : Set ℝ} (hconv : Convex ℝ X₁) (b : ℝ) :
    StrongConvexOn X₁ 1 (fun x₁ : ℝ ↦ (1 / 2 : ℝ) * x₁ ^ 2 + x₁ * b) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨hconv, fun u _ v _ p q _ _ _ ↦ ?_⟩
  have hnorm : ∀ z : ℝ, (1 / 2 : ℝ) * z ^ 2 + z * b - 1 / (2 : ℝ) * ‖z‖ ^ 2 = z * b := fun z ↦ by
    rw [Real.norm_eq_abs, sq_abs]; ring
  simp only [smul_eq_mul, hnorm]
  linarith [show (p * u + q * v) * b = p * (u * b) + q * (v * b) by ring]

/-! ### Non-degenerate compact interval game with zero contraction factor -/

/-- Closed symmetric unit interval $[-1, 1] \subseteq \mathbb{R}$. -/
def unitBox : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- Definitional unfolding of `unitBox`. -/
lemma unitBox_def : unitBox = Set.Icc (-1 : ℝ) 1 := by rfl

@[simp, grind =]
lemma mem_unitBox_iff {x : ℝ} : x ∈ unitBox ↔ -1 ≤ x ∧ x ≤ 1 := by exact Set.mem_Icc

/-- Quadratic-bilinear cost $J_1(x_1, x_2) = \frac{1}{2} x_1^2 + x_1 x_2$ on $\mathbb{R}^2$. -/
noncomputable def zeroFactorCost (x₁ x₂ : ℝ) : ℝ := (1 / 2 : ℝ) * x₁ ^ 2 + x₁ * x₂

/-- Definitional unfolding of `zeroFactorCost`. -/
lemma zeroFactorCost_def : zeroFactorCost = fun x₁ x₂ ↦ (1 / 2 : ℝ) * x₁ ^ 2 + x₁ * x₂ := by rfl

@[simp, grind =]
lemma zeroFactorCost_apply (x₁ x₂ : ℝ) :
    zeroFactorCost x₁ x₂ = (1 / 2 : ℝ) * x₁ ^ 2 + x₁ * x₂ := by rfl

/-- Constant zero reaction map $\mathrm{br}_2(x_1) = 0$ on $\mathbb{R}$. -/
def zeroReaction (_x₁ : ℝ) : ℝ := 0

/-- Definitional unfolding of `zeroReaction`. -/
lemma zeroReaction_def : zeroReaction = fun _ ↦ 0 := by rfl

@[simp, grind =]
lemma zeroReaction_apply (x₁ : ℝ) : zeroReaction x₁ = 0 := by rfl

/-- The interval `unitBox` is nonempty, convex, and compact. -/
theorem isCompactConvexFeasible_unitBox : IsCompactConvexFeasible unitBox := by
  rw [isCompactConvexFeasible_iff, unitBox_def]
  exact ⟨⟨0, by norm_num⟩, convex_Icc (-1 : ℝ) 1, isCompact_Icc⟩

/-- The interval `unitBox` contains at least two distinct points. -/
theorem nontrivial_unitBox : unitBox.Nontrivial := by
  refine ⟨-1, ?_, 1, ?_, by norm_num⟩ <;> simp [mem_unitBox_iff]

/-- Partial gradient of `zeroFactorCost`: $\nabla_{x_1} J_1(x_1, x_2) = x_1 + x_2$. -/
lemma partialGrad₁_zeroFactorCost (x₁ x₂ : ℝ) :
    partialGrad₁ zeroFactorCost x₁ x₂ = x₁ + x₂ := by
  rw [partialGrad₁_def]; exact (hasDerivAt_half_sq_add_mul x₂ x₁).hasGradientAt'.gradient

/-- On `unitBox × unitBox`, `zeroFactorCost` is jointly continuous, slicewise differentiable, and
$1$-strongly convex in $x_1$. -/
theorem isStronglyConvexDiffCostOn_zeroFactorCost :
    IsStronglyConvexDiffCostOn unitBox unitBox 1 zeroFactorCost := by
  rw [isStronglyConvexDiffCostOn_iff]
  refine ⟨?_, zero_lt_one, fun x₂ _ x₁ _ ↦ (hasDerivAt_half_sq_add_mul x₂ x₁).differentiableAt,
    fun x₂ _ ↦ ?_⟩
  · rw [zeroFactorCost_def]
    exact ((continuous_const.mul (continuous_fst.pow 2)).add
      (continuous_fst.mul continuous_snd)).continuousOn
  · rw [unitBox_def]; exact strongConvexOn_half_sq_add_mul (convex_Icc (-1 : ℝ) 1) x₂

/-- The partial gradient of `zeroFactorCost` is $1$-Lipschitz in $x_2$ on `unitBox`. -/
theorem isCrossGradLipschitzOn_zeroFactorCost :
    IsCrossGradLipschitzOn unitBox unitBox 1 zeroFactorCost := by
  rw [isCrossGradLipschitzOn_iff]; refine ⟨zero_le_one, fun x₁ _ x₂ _ y₂ _ ↦ ?_⟩
  rw [partialGrad₁_zeroFactorCost, partialGrad₁_zeroFactorCost, one_mul]
  exact le_of_eq (congrArg norm (by ring))

/-- The constant map `zeroReaction` maps `unitBox` into `unitBox` and is $0$-Lipschitz. -/
theorem isLipschitzBestResponseMapOn_zeroReaction :
    IsLipschitzBestResponseMapOn unitBox unitBox 0 zeroReaction := by
  rw [isLipschitzBestResponseMapOn_iff]
  exact ⟨fun _ _ ↦ by simp [mem_unitBox_iff], le_rfl, fun _ _ _ _ ↦ by simp⟩

/-- The partial gradient of `zeroFactorCost` is $1$-Lipschitz in $x_1$ on `unitBox`. -/
theorem isOwnGradLipschitzOn_zeroFactorCost :
    IsOwnGradLipschitzOn unitBox unitBox 1 zeroFactorCost := by
  rw [isOwnGradLipschitzOn_iff]; intro x₂ _ x₁ _ y₁ _
  rw [partialGrad₁_zeroFactorCost, partialGrad₁_zeroFactorCost, one_mul]
  exact le_of_eq (congrArg norm (by ring))

/-- At $(\mu, L_1, L_{12}, L_2) = (1, 1, 1, 0)$, $m = 1 \le 1 = L_G$. -/
lemma monotonicityMargin_le_effectiveLipschitzConst_zeroFactorExample :
    monotonicityMargin 1 1 0 ≤ effectiveLipschitzConst 1 1 0 := by
  rw [monotonicityMargin_def, effectiveLipschitzConst_def]; norm_num

/-- At $(\mu, L_1, L_{12}, L_2) = (1, 1, 1, 0)$, the stepsize threshold equals $2$. -/
lemma maxStepsize_zeroFactorExample : maxStepsize 1 1 1 0 = 2 := by
  rw [maxStepsize_def, monotonicityMargin_def, effectiveLipschitzConst_def]; norm_num

/-- At $(\mu, L_1, L_{12}, L_2) = (1, 1, 1, 0)$, $\alpha = 1 \in (0, \alpha_{\max})$. -/
lemma one_mem_stepsize_Ioo_zeroFactorExample :
    (1 : ℝ) ∈ Set.Ioo 0 (maxStepsize 1 1 1 0) := by
  rw [maxStepsize_zeroFactorExample]; norm_num

/-- At $(\mu, L_1, L_{12}, L_2, \alpha) = (1, 1, 1, 0, 1)$, $q(1) = 0$. -/
theorem contractionSq_zeroFactorExample : contractionSq 1 1 1 0 1 = 0 := by
  rw [contractionSq_def, monotonicityMargin_def, effectiveLipschitzConst_def]; norm_num

/-- At $(\mu, L_1, L_{12}, L_2, \alpha) = (1, 1, 1, 0, 1)$, $\rho(1) = 0 \notin (0, 1)$. -/
theorem contractionFactor_zeroFactorExample_notMem_Ioo :
    contractionFactor 1 1 1 0 1 = 0 ∧ contractionFactor 1 1 1 0 1 ∉ Set.Ioo 0 1 := by
  rw [contractionFactor_def, contractionSq_zeroFactorExample, Real.sqrt_zero]; simp

/-- Non-degenerate game on $[-1, 1]^2$ satisfying all standing regularity, strict dominance,
stepsize admissibility, and uniform reaction-approximation hypotheses with $\mu, L_1, L_{12} > 0$,
while attaining $\rho(\alpha) = 0 \notin (0, 1)$. -/
theorem exists_nondegenerate_game_contractionFactor_eq_zero :
    ∃ (X₁ X₂ : Set ℝ) (J₁ : ℝ → ℝ → ℝ) (br₂ : ℝ → ℝ) (μ L₁ L₁₂ L₂ α : ℝ),
      X₁ = Set.Icc (-1 : ℝ) 1 ∧ X₂ = Set.Icc (-1 : ℝ) 1 ∧ X₁.Nontrivial ∧ X₂.Nontrivial ∧
      IsCompactConvexFeasible X₁ ∧ IsCompactConvexFeasible X₂ ∧ 0 < μ ∧ 0 < L₁ ∧ 0 < L₁₂ ∧
      IsStronglyConvexDiffCostOn X₁ X₂ μ J₁ ∧ IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁ ∧
      IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂ ∧ IsOwnGradLipschitzOn X₁ X₂ L₁ J₁ ∧
      (∀ ε : ℝ, 0 < ε → IsUniformApproxBestResponseOn X₁ X₂ ε br₂ br₂) ∧ L₁₂ * L₂ < μ ∧
      monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂ ∧
      α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂) ∧
      contractionFactor μ L₁ L₁₂ L₂ α = 0 ∧ contractionFactor μ L₁ L₁₂ L₂ α ∉ Set.Ioo 0 1 := by
  refine ⟨unitBox, unitBox, zeroFactorCost, zeroReaction, 1, 1, 1, 0, 1, unitBox_def, unitBox_def,
    nontrivial_unitBox, nontrivial_unitBox, isCompactConvexFeasible_unitBox,
    isCompactConvexFeasible_unitBox, zero_lt_one, zero_lt_one, zero_lt_one,
    isStronglyConvexDiffCostOn_zeroFactorCost, isCrossGradLipschitzOn_zeroFactorCost,
    isLipschitzBestResponseMapOn_zeroReaction, isOwnGradLipschitzOn_zeroFactorCost,
    fun ε hε ↦ isUniformApproxBestResponseOn_iff.mpr
      ⟨(isLipschitzBestResponseMapOn_iff.mp isLipschitzBestResponseMapOn_zeroReaction).1,
        fun _ _ ↦ by simp [hε.le]⟩,
    by norm_num, monotonicityMargin_le_effectiveLipschitzConst_zeroFactorExample,
    one_mem_stepsize_Ioo_zeroFactorExample, contractionFactor_zeroFactorExample_notMem_Ioo.1,
    contractionFactor_zeroFactorExample_notMem_Ioo.2⟩

/-! ### Singleton feasible set with negative squared contraction radicand -/

/-- Degenerate singleton feasible set $\{0\} \subseteq \mathbb{R}$. -/
def zeroSingleton : Set ℝ := {0}

/-- Definitional unfolding of `zeroSingleton`. -/
lemma zeroSingleton_def : zeroSingleton = {0} := by rfl

@[simp, grind =]
lemma mem_zeroSingleton_iff {x : ℝ} : x ∈ zeroSingleton ↔ x = 0 := by exact Set.mem_singleton_iff

/-- Decoupled quadratic cost $J_1(x_1, x_2) = \frac{1}{2} x_1^2$ on $\mathbb{R}^2$. -/
noncomputable def singletonQuadCost (x₁ _x₂ : ℝ) : ℝ := (1 / 2 : ℝ) * x₁ ^ 2

/-- Definitional unfolding of `singletonQuadCost`. -/
lemma singletonQuadCost_def : singletonQuadCost = fun x₁ _ ↦ (1 / 2 : ℝ) * x₁ ^ 2 := by rfl

@[simp, grind =]
lemma singletonQuadCost_apply (x₁ x₂ : ℝ) :
    singletonQuadCost x₁ x₂ = (1 / 2 : ℝ) * x₁ ^ 2 := by rfl

private lemma hasDerivAt_singletonQuadCost (x₁ x₂ : ℝ) :
    HasDerivAt (fun y₁ : ℝ ↦ singletonQuadCost y₁ x₂) x₁ x₁ := by
  simpa [singletonQuadCost_apply] using hasDerivAt_half_sq_add_mul 0 x₁

/-- Partial gradient of `singletonQuadCost`: $\nabla_{x_1} J_1(x_1, x_2) = x_1$. -/
lemma partialGrad₁_singletonQuadCost (x₁ x₂ : ℝ) :
    partialGrad₁ singletonQuadCost x₁ x₂ = x₁ := by
  rw [partialGrad₁_def]; exact (hasDerivAt_singletonQuadCost x₁ x₂).hasGradientAt'.gradient

/-- The singleton `{0}` is nonempty, convex, and compact. -/
theorem isCompactConvexFeasible_zeroSingleton : IsCompactConvexFeasible zeroSingleton := by
  rw [isCompactConvexFeasible_iff, zeroSingleton_def]
  exact ⟨Set.singleton_nonempty 0, convex_singleton 0, isCompact_singleton⟩

/-- On `zeroSingleton × zeroSingleton`, `singletonQuadCost` satisfies `IsStronglyConvexDiffCostOn`
with modulus $\mu = 2$. -/
theorem isStronglyConvexDiffCostOn_singletonQuadCost :
    IsStronglyConvexDiffCostOn zeroSingleton zeroSingleton 2 singletonQuadCost := by
  rw [isStronglyConvexDiffCostOn_iff]
  refine ⟨?_, by norm_num, fun x₂ _ x₁ _ ↦ (hasDerivAt_singletonQuadCost x₁ x₂).differentiableAt,
    fun x₂ _ ↦ ?_⟩
  · rw [singletonQuadCost_def]; exact (continuous_const.mul (continuous_fst.pow 2)).continuousOn
  · rw [strongConvexOn_iff_convex, zeroSingleton_def]
    refine ⟨convex_singleton 0, fun u hu v hv _ _ _ _ _ ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv]; simp

/-- On `zeroSingleton`, `singletonQuadCost` has cross-gradient Lipschitz constant $L_{12} = 0$. -/
theorem isCrossGradLipschitzOn_singletonQuadCost :
    IsCrossGradLipschitzOn zeroSingleton zeroSingleton 0 singletonQuadCost := by
  rw [isCrossGradLipschitzOn_iff]; refine ⟨le_rfl, fun x₁ _ x₂ _ y₂ _ ↦ ?_⟩
  rw [partialGrad₁_singletonQuadCost, partialGrad₁_singletonQuadCost]; simp

/-- On `zeroSingleton`, `zeroReaction` maps `{0}` into `{0}` and is $0$-Lipschitz. -/
theorem isLipschitzBestResponseMapOn_zeroSingleton_zeroReaction :
    IsLipschitzBestResponseMapOn zeroSingleton zeroSingleton 0 zeroReaction := by
  rw [isLipschitzBestResponseMapOn_iff]
  exact ⟨fun _ _ ↦ by simp, le_rfl, fun _ _ _ _ ↦ by simp⟩

/-- On `zeroSingleton`, `singletonQuadCost` is own-gradient Lipschitz with $L_1 = 1$. -/
theorem isOwnGradLipschitzOn_singletonQuadCost :
    IsOwnGradLipschitzOn zeroSingleton zeroSingleton 1 singletonQuadCost := by
  rw [isOwnGradLipschitzOn_iff]; intro x₂ _ x₁ _ y₁ _
  rw [partialGrad₁_singletonQuadCost, partialGrad₁_singletonQuadCost, one_mul]

/-- At $(\mu, L_1, L_{12}, L_2) = (2, 1, 0, 0)$, the stepsize threshold equals $4$. -/
lemma maxStepsize_singletonQuadExample : maxStepsize 2 1 0 0 = 4 := by
  rw [maxStepsize_def, monotonicityMargin_def, effectiveLipschitzConst_def]; norm_num

/-- At $(\mu, L_1, L_{12}, L_2) = (2, 1, 0, 0)$, $\alpha = 1 \in (0, \alpha_{\max})$. -/
lemma one_mem_stepsize_Ioo_singletonQuadExample :
    (1 : ℝ) ∈ Set.Ioo 0 (maxStepsize 2 1 0 0) := by
  rw [maxStepsize_singletonQuadExample]; norm_num

/-- At $(\mu, L_1, L_{12}, L_2, \alpha) = (2, 1, 0, 0, 1)$, $q(1) = -2$. -/
theorem contractionSq_singletonQuadExample : contractionSq 2 1 0 0 1 = -2 := by
  rw [contractionSq_def, monotonicityMargin_def, effectiveLipschitzConst_def]; norm_num

/-- Singleton-domain game satisfying all pointwise regularity and stepsize bounds with
$m = 2 > 1 = L_G$, for which $q(\alpha) < 0$. -/
theorem exists_singleton_game_contractionSq_neg :
    ∃ (X₁ X₂ : Set ℝ) (J₁ : ℝ → ℝ → ℝ) (br₂ : ℝ → ℝ) (μ L₁ L₁₂ L₂ α : ℝ),
      X₁ = {0} ∧ X₂ = {0} ∧ IsCompactConvexFeasible X₁ ∧ IsCompactConvexFeasible X₂ ∧
      IsStronglyConvexDiffCostOn X₁ X₂ μ J₁ ∧ IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁ ∧
      IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂ ∧ IsOwnGradLipschitzOn X₁ X₂ L₁ J₁ ∧
      L₁₂ * L₂ < μ ∧ effectiveLipschitzConst L₁ L₁₂ L₂ < monotonicityMargin μ L₁₂ L₂ ∧
      α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂) ∧ contractionSq μ L₁ L₁₂ L₂ α < 0 := by
  refine ⟨zeroSingleton, zeroSingleton, singletonQuadCost, zeroReaction, 2, 1, 0, 0, 1,
    zeroSingleton_def, zeroSingleton_def, isCompactConvexFeasible_zeroSingleton,
    isCompactConvexFeasible_zeroSingleton, isStronglyConvexDiffCostOn_singletonQuadCost,
    isCrossGradLipschitzOn_singletonQuadCost,
    isLipschitzBestResponseMapOn_zeroSingleton_zeroReaction,
    isOwnGradLipschitzOn_singletonQuadCost, by norm_num, ?_,
    one_mem_stepsize_Ioo_singletonQuadExample, ?_⟩
  · rw [effectiveLipschitzConst_def, monotonicityMargin_def]; norm_num
  · rw [contractionSq_singletonQuadExample]; norm_num

/-! ### Sharpness of strict dominance $\mu > L_{12} L_2$ for Nash equilibrium uniqueness -/

/-- Quadratic-bilinear cost $J_1(x_1, x_2) = \frac{1}{2} x_1^2 - x_1 x_2$ on $\mathbb{R}^2$. -/
noncomputable def boundaryNonuniqueCost (x₁ x₂ : ℝ) : ℝ := (1 / 2 : ℝ) * x₁ ^ 2 - x₁ * x₂

/-- Definitional unfolding of `boundaryNonuniqueCost`. -/
lemma boundaryNonuniqueCost_def :
    boundaryNonuniqueCost = fun x₁ x₂ ↦ (1 / 2 : ℝ) * x₁ ^ 2 - x₁ * x₂ := by rfl

@[simp, grind =]
lemma boundaryNonuniqueCost_apply (x₁ x₂ : ℝ) :
    boundaryNonuniqueCost x₁ x₂ = (1 / 2 : ℝ) * x₁ ^ 2 - x₁ * x₂ := by rfl

/-- Identity reaction map $\mathrm{br}_2(x_1) = x_1$ on $\mathbb{R}$. -/
def idReaction (x₁ : ℝ) : ℝ := x₁

/-- Definitional unfolding of `idReaction`. -/
lemma idReaction_def : idReaction = fun x₁ ↦ x₁ := by rfl

@[simp, grind =]
lemma idReaction_apply (x₁ : ℝ) : idReaction x₁ = x₁ := by rfl

private lemma hasDerivAt_boundaryNonuniqueCost (x₁ x₂ : ℝ) :
    HasDerivAt (fun y₁ : ℝ ↦ boundaryNonuniqueCost y₁ x₂) (x₁ - x₂) x₁ := by
  have hfun : (fun y₁ : ℝ ↦ boundaryNonuniqueCost y₁ x₂) =
      fun y₁ : ℝ ↦ (1 / 2 : ℝ) * y₁ ^ 2 + y₁ * (-x₂) := by
    ext y₁; rw [boundaryNonuniqueCost_apply]; ring
  rw [hfun]; exact hasDerivAt_half_sq_add_mul (-x₂) x₁

/-- Partial gradient of `boundaryNonuniqueCost`: $\nabla_{x_1} J_1(x_1, x_2) = x_1 - x_2$. -/
lemma partialGrad₁_boundaryNonuniqueCost (x₁ x₂ : ℝ) :
    partialGrad₁ boundaryNonuniqueCost x₁ x₂ = x₁ - x₂ := by
  rw [partialGrad₁_def]; exact (hasDerivAt_boundaryNonuniqueCost x₁ x₂).hasGradientAt'.gradient

/-- On `unitBox × unitBox`, `boundaryNonuniqueCost` is jointly continuous, slice-differentiable,
and $1$-strongly convex in $x_1$. -/
theorem isStronglyConvexDiffCostOn_boundaryNonuniqueCost :
    IsStronglyConvexDiffCostOn unitBox unitBox 1 boundaryNonuniqueCost := by
  rw [isStronglyConvexDiffCostOn_iff]
  refine ⟨?_, zero_lt_one,
    fun x₂ _ x₁ _ ↦ (hasDerivAt_boundaryNonuniqueCost x₁ x₂).differentiableAt, fun x₂ _ ↦ ?_⟩
  · rw [boundaryNonuniqueCost_def]
    exact ((continuous_const.mul (continuous_fst.pow 2)).sub
      (continuous_fst.mul continuous_snd)).continuousOn
  · rw [unitBox_def]
    have hfun : (fun x₁ : ℝ ↦ boundaryNonuniqueCost x₁ x₂) =
        fun x₁ : ℝ ↦ (1 / 2 : ℝ) * x₁ ^ 2 + x₁ * (-x₂) := by
      ext x₁; rw [boundaryNonuniqueCost_apply]; ring
    rw [hfun]; exact strongConvexOn_half_sq_add_mul (convex_Icc (-1 : ℝ) 1) (-x₂)

/-- The partial gradient of `boundaryNonuniqueCost` is $1$-Lipschitz in $x_2$ on `unitBox`. -/
theorem isCrossGradLipschitzOn_boundaryNonuniqueCost :
    IsCrossGradLipschitzOn unitBox unitBox 1 boundaryNonuniqueCost := by
  rw [isCrossGradLipschitzOn_iff]; refine ⟨zero_le_one, fun x₁ _ x₂ _ y₂ _ ↦ ?_⟩
  rw [partialGrad₁_boundaryNonuniqueCost, partialGrad₁_boundaryNonuniqueCost, one_mul,
    show x₁ - x₂ - (x₁ - y₂) = -(x₂ - y₂) by ring, norm_neg]

/-- The identity map `idReaction` maps `unitBox` into `unitBox` and is $1$-Lipschitz. -/
theorem isLipschitzBestResponseMapOn_idReaction :
    IsLipschitzBestResponseMapOn unitBox unitBox 1 idReaction := by
  rw [isLipschitzBestResponseMapOn_iff]
  exact ⟨fun _ hx ↦ hx, zero_le_one, fun _ _ _ _ ↦ by simp⟩

/-- The partial gradient of `boundaryNonuniqueCost` is $1$-Lipschitz in $x_1$ on `unitBox`. -/
theorem isOwnGradLipschitzOn_boundaryNonuniqueCost :
    IsOwnGradLipschitzOn unitBox unitBox 1 boundaryNonuniqueCost := by
  rw [isOwnGradLipschitzOn_iff]; intro x₂ _ x₁ _ y₁ _
  rw [partialGrad₁_boundaryNonuniqueCost, partialGrad₁_boundaryNonuniqueCost, one_mul]
  exact le_of_eq (congrArg norm (by ring))

/-- Every diagonal pair $(c, c)$ with $c \in [-1, 1]$ is a Nash equilibrium of the boundary game
(`boundaryNonuniqueCost`, `singletonCorrespondence idReaction`) on `unitBox × unitBox`. -/
theorem isNashEquilibrium_boundaryNonuniqueCost_diag {c : ℝ} (hc : c ∈ unitBox) :
    IsNashEquilibrium unitBox unitBox boundaryNonuniqueCost
      (singletonCorrespondence idReaction) (c, c) := by
  rw [isNashEquilibrium_iff, singletonCorrespondence_apply, idReaction_apply]
  refine ⟨hc, hc, fun x₁ _ ↦ ?_, rfl⟩
  rw [boundaryNonuniqueCost_apply, boundaryNonuniqueCost_apply]
  have hsq : 0 ≤ (1 / 2 : ℝ) * (x₁ - c) ^ 2 := by positivity
  linarith [show (1 / 2 : ℝ) * x₁ ^ 2 - x₁ * c - ((1 / 2 : ℝ) * c ^ 2 - c * c) =
    (1 / 2 : ℝ) * (x₁ - c) ^ 2 by ring]

/-- At the boundary $\mu = L_{12} L_2 = 1$, Nash equilibrium uniqueness fails on `unitBox` even
though all feasible-set, strong-convexity, Lipschitz-gradient, and single-valued Lipschitz
best-response assumptions hold. -/
theorem not_existsUnique_isNashEquilibrium_boundaryNonuniqueCost :
    ¬ ∃! p, IsNashEquilibrium unitBox unitBox boundaryNonuniqueCost
      (singletonCorrespondence idReaction) p := by
  rintro ⟨p, _, hp_uniq⟩
  have hneg := isNashEquilibrium_boundaryNonuniqueCost_diag (c := -1) (by simp [mem_unitBox_iff])
  have hpos := isNashEquilibrium_boundaryNonuniqueCost_diag (c := 1) (by simp [mem_unitBox_iff])
  have h1 : (-1 : ℝ) = 1 := (Prod.ext_iff.mp ((hp_uniq _ hneg).trans (hp_uniq _ hpos).symm)).1
  norm_num at h1

end Papers.arxiv_2603_17058
