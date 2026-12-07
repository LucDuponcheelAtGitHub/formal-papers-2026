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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Projected Gradient--Best Response Contraction and Global Linear Convergence

This module formalizes the operator-theoretic contraction analysis and global linear convergence
guarantees for the asymmetric projected gradient--best response algorithm in `arXiv:2603.17058v1`
under standard Lean axioms:

- Structural parameter ordering and contraction-factor bounds
  (`le_ownGradLipschitz_of_nontrivial`, `monotonicityMargin_pos`,
  `monotonicityMargin_le_effectiveLipschitzConst`, `effectiveLipschitzConst_pos`,
  `maxStepsize_pos`, `contractionSq_nonneg`, `contractionSq_pos_of_lt`,
  `contractionSq_lt_one_iff`, `contractionFactor_nonneg`, `contractionFactor_mem_Ico`,
  `contractionFactor_mem_Ioo_of_lt`).
- Lipschitz continuity with modulus $L_G = L_1 + L_{12} L_2$ (`norm_effectiveGradOp_sub_le`) and
  strong monotonicity with margin $m = \mu - L_{12} L_2$ (`inner_effectiveGradOp_sub_ge`,
  `isStronglyMonotoneOperatorOn_effectiveGradOp`) of the effective stop-gradient operator
  $G(x_1) = \nabla_{x_1} J_1(x_1, \mathrm{br}_2(x_1))$.
- Contraction of the projected step map $T$ (`norm_pgBrStep_sub_sq_le`, `norm_pgBrStep_sub_le`),
  equivalence between fixed points of $T$ and Nash equilibria
  (`pgBrStep_eq_self_iff_isNashEquilibrium`), and Banach fixed-point existence and uniqueness on
  complete convex feasible sets (`existsUnique_fixedPoint_pgBrStep`,
  `existsUnique_isNashEquilibrium_of_isComplete`).
- Global geometric iterate bounds and convergence to the unique Nash equilibrium
  (`norm_pgBrIter₁_sub_le`, `norm_pgBrIter₂_sub_le`, `linear_convergence_of_margin_le`,
  `linear_convergence`, `existsUnique_nash_and_linear_convergence`).

## Main declarations

- `Papers.arxiv_2603_17058.norm_effectiveGradOp_sub_le`,
  `Papers.arxiv_2603_17058.isStronglyMonotoneOperatorOn_effectiveGradOp`: Lipschitz and strong
  monotonicity properties of `effectiveGradOp`.
- `Papers.arxiv_2603_17058.norm_pgBrStep_sub_sq_le`,
  `Papers.arxiv_2603_17058.norm_pgBrStep_sub_le`,
  `Papers.arxiv_2603_17058.pgBrStep_eq_self_iff_isNashEquilibrium`,
  `Papers.arxiv_2603_17058.existsUnique_fixedPoint_pgBrStep`,
  `Papers.arxiv_2603_17058.existsUnique_isNashEquilibrium_of_isComplete`: contraction and
  fixed-point characterization of `pgBrStep`.
- `Papers.arxiv_2603_17058.linear_convergence_of_margin_le`,
  `Papers.arxiv_2603_17058.linear_convergence`,
  `Papers.arxiv_2603_17058.existsUnique_nash_and_linear_convergence`: global linear convergence
  of the projected gradient--best response iterates.

## Source correspondence

Anchored to `root.tex` (`arXiv:2603.17058v1`):

- Section IV and Theorem 3 (`root.tex:611–668`):
  `le_ownGradLipschitz_of_nontrivial`, `monotonicityMargin_pos`,
  `monotonicityMargin_le_effectiveLipschitzConst`, `effectiveLipschitzConst_pos`,
  `maxStepsize_pos`, `contractionSq_nonneg`, `contractionSq_pos_of_lt`,
  `contractionSq_lt_one_iff`, `contractionFactor_nonneg`, `contractionFactor_mem_Ico`,
  `contractionFactor_mem_Ioo_of_lt`, `linear_convergence_of_margin_le`, `linear_convergence`,
  `existsUnique_nash_and_linear_convergence`.
- Eq. (11) (`root.tex:696`): `norm_effectiveGradOp_sub_le`.
- Eq. (12) (`root.tex:719`): `inner_effectiveGradOp_sub_ge`,
  `isStronglyMonotoneOperatorOn_effectiveGradOp`.
- Eq. (10) (`root.tex:674`) and Eq. (14) (`root.tex:740`):
  `norm_pgBrStep_sub_sq_le`, `norm_pgBrStep_sub_le`, `existsUnique_fixedPoint_pgBrStep`,
  `pgBrStep_eq_self_iff_isNashEquilibrium`, `existsUnique_isNashEquilibrium_of_isComplete`,
  `norm_pgBrIter₁_sub_le`, `norm_pgBrIter₂_sub_le`.

## Formalization Notes

When $m = L_G$ and $\alpha = m / L_G^2$, the contraction factor $\rho(\alpha)$ equals $0$, so the
sharp general range under $0 < m \le L_G$ and $0 < \alpha < 2m / L_G^2$ is $[0, 1)$
(`contractionFactor_mem_Ico`), refining to $(0, 1)$ whenever $m < L_G$
(`contractionFactor_mem_Ioo_of_lt`). On singleton feasible sets $X_1 = \{x_1^\star\}$, $\mu > L_1$
can occur vacuously; nontriviality of $X_1$ implies $\mu \le L_1$ and $m \le L_G$ automatically
(`le_ownGradLipschitz_of_nontrivial`). See `README.md#formalization-notes`.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2603_17058

/-! ### Feasible-set projections and contraction rate bounds -/

section ParameterBounds

/-- On any nontrivial feasible set $X_1$ (containing at least two distinct points) and nonempty
opponent feasible set $X_2$, the strong convexity modulus $\mu$ of $J_1(\cdot, x_2)$ cannot exceed
its own-gradient Lipschitz modulus $L_1$. -/
theorem le_ownGradLipschitz_of_nontrivial {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [TopologicalSpace E₂]
    {X₁ : Set E₁} {X₂ : Set E₂} {μ L₁ : ℝ} {J₁ : E₁ → E₂ → ℝ}
    (hX₁ : X₁.Nontrivial) (hX₂ : X₂.Nonempty)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁) (hL₁ : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁) :
    μ ≤ L₁ := by
  obtain ⟨x₁, hx₁, y₁, hy₁, hne⟩ := hX₁
  obtain ⟨x₂, hx₂⟩ := hX₂
  have hnorm_pos : 0 < ‖x₁ - y₁‖ := norm_sub_pos_iff.mpr hne
  have hsq_pos : 0 < ‖x₁ - y₁‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hmono := inner_partialGrad₁_sub_ge hJ₁ hx₁ hy₁ hx₂
  have hcs := real_inner_le_norm (partialGrad₁ J₁ x₁ x₂ - partialGrad₁ J₁ y₁ x₂) (x₁ - y₁)
  have hlip := isOwnGradLipschitzOn_iff.mp hL₁ x₂ hx₂ x₁ hx₁ y₁ hy₁
  have hprod : ‖partialGrad₁ J₁ x₁ x₂ - partialGrad₁ J₁ y₁ x₂‖ * ‖x₁ - y₁‖ ≤
      L₁ * ‖x₁ - y₁‖ ^ 2 := by nlinarith [hnorm_pos.le]
  nlinarith

/-- Under the coupling dominance condition $L_{12} L_2 < \mu$, the monotonicity margin
$m = \mu - L_{12} L_2$ is strictly positive. -/
theorem monotonicityMargin_pos {μ L₁₂ L₂ : ℝ} (hdom : L₁₂ * L₂ < μ) :
    0 < monotonicityMargin μ L₁₂ L₂ := by
  rw [monotonicityMargin_def]; linarith

/-- When $\mu \le L_1$, $L_{12} \ge 0$, and $L_2 \ge 0$, the monotonicity margin
$m = \mu - L_{12} L_2$ is bounded above by the effective Lipschitz constant
$L_G = L_1 + L_{12} L_2$. -/
theorem monotonicityMargin_le_effectiveLipschitzConst {μ L₁ L₁₂ L₂ : ℝ} (hμL₁ : μ ≤ L₁)
    (hL₁₂ : 0 ≤ L₁₂) (hL₂ : 0 ≤ L₂) :
    monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂ := by
  rw [monotonicityMargin_def, effectiveLipschitzConst_def]; nlinarith

/-- Positivity of `monotonicityMargin` along with `monotonicityMargin ≤ effectiveLipschitzConst`
implies strict positivity of `effectiveLipschitzConst`, guarding denominators in `maxStepsize`. -/
theorem effectiveLipschitzConst_pos {μ L₁ L₁₂ L₂ : ℝ}
    (hm : 0 < monotonicityMargin μ L₁₂ L₂)
    (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂) :
    0 < effectiveLipschitzConst L₁ L₁₂ L₂ := by
  exact lt_of_lt_of_le hm hmLG

/-- Under $L_{12} L_2 < \mu$ and $m \le L_G$, the stepsize upper threshold
$\alpha_{\max} = 2m / L_G^2$ is strictly positive. -/
theorem maxStepsize_pos {μ L₁ L₁₂ L₂ : ℝ} (hdom : L₁₂ * L₂ < μ)
    (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂) :
    0 < maxStepsize μ L₁ L₁₂ L₂ := by
  have hm : 0 < monotonicityMargin μ L₁₂ L₂ := monotonicityMargin_pos hdom
  have hLG : 0 < effectiveLipschitzConst L₁ L₁₂ L₂ := effectiveLipschitzConst_pos hm hmLG
  rw [maxStepsize_def]
  positivity

/-- Completing the square shows that $q(\alpha) = 1 - 2 \alpha m + \alpha^2 L_G^2 \ge 0$ for every
$\alpha \in \mathbb{R}$ whenever $0 < m \le L_G$, guarding `Real.sqrt` in `contractionFactor`. -/
theorem contractionSq_nonneg {μ L₁ L₁₂ L₂ : ℝ}
    (hm : 0 < monotonicityMargin μ L₁₂ L₂)
    (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂) (α : ℝ) :
    0 ≤ contractionSq μ L₁ L₁₂ L₂ α := by
  set m := monotonicityMargin μ L₁₂ L₂
  set LG := effectiveLipschitzConst L₁ L₁₂ L₂
  have hLG : 0 < LG := lt_of_lt_of_le hm hmLG
  have hLG_sq : 0 < LG ^ 2 := sq_pos_of_pos hLG
  have hm_sq : m ^ 2 ≤ LG ^ 2 := by nlinarith
  rw [contractionSq_def]
  have hid : LG ^ 2 * (1 - 2 * α * m + α ^ 2 * LG ^ 2) =
      (α * LG ^ 2 - m) ^ 2 + (LG ^ 2 - m ^ 2) := by
    ring
  nlinarith [sq_nonneg (α * LG ^ 2 - m)]

/-- When the strict inequality $0 \le m < L_G$ holds, the squared contraction factor $q(\alpha)$
is strictly positive for every $\alpha \in \mathbb{R}$. -/
theorem contractionSq_pos_of_lt {μ L₁ L₁₂ L₂ : ℝ}
    (hm : 0 ≤ monotonicityMargin μ L₁₂ L₂)
    (hmLG : monotonicityMargin μ L₁₂ L₂ < effectiveLipschitzConst L₁ L₁₂ L₂) (α : ℝ) :
    0 < contractionSq μ L₁ L₁₂ L₂ α := by
  set m := monotonicityMargin μ L₁₂ L₂
  set LG := effectiveLipschitzConst L₁ L₁₂ L₂
  have hLG : 0 < LG := lt_of_le_of_lt hm hmLG
  have hLG_sq : 0 < LG ^ 2 := sq_pos_of_pos hLG
  have hm_sq : m ^ 2 < LG ^ 2 := by nlinarith
  rw [contractionSq_def]
  have hid : LG ^ 2 * (1 - 2 * α * m + α ^ 2 * LG ^ 2) =
      (α * LG ^ 2 - m) ^ 2 + (LG ^ 2 - m ^ 2) := by
    ring
  nlinarith [sq_nonneg (α * LG ^ 2 - m)]

/-- For $m \ge 0$ and $L_G > 0$, the squared contraction factor satisfies $q(\alpha) < 1$ if and
only if the stepsize lies in the open interval $(0, 2m / L_G^2)$. -/
theorem contractionSq_lt_one_iff {μ L₁ L₁₂ L₂ α : ℝ}
    (hm : 0 ≤ monotonicityMargin μ L₁₂ L₂)
    (hLG : 0 < effectiveLipschitzConst L₁ L₁₂ L₂) :
    contractionSq μ L₁ L₁₂ L₂ α < 1 ↔ 0 < α ∧ α < maxStepsize μ L₁ L₁₂ L₂ := by
  set m := monotonicityMargin μ L₁₂ L₂
  set LG := effectiveLipschitzConst L₁ L₁₂ L₂
  have hLG_sq : 0 < LG ^ 2 := sq_pos_of_pos hLG
  rw [contractionSq_def, maxStepsize_def, lt_div_iff₀ hLG_sq]
  constructor
  · intro hlt
    have hprod : α * (α * LG ^ 2 - 2 * m) < 0 := by linarith
    have hα_pos : 0 < α := by
      by_contra hle
      push Not at hle
      have hfac : α * LG ^ 2 - 2 * m ≤ 0 := by nlinarith
      have hnonneg : 0 ≤ α * (α * LG ^ 2 - 2 * m) := mul_nonneg_of_nonpos_of_nonpos hle hfac
      linarith
    refine ⟨hα_pos, ?_⟩
    nlinarith
  · rintro ⟨hα_pos, hα_lt⟩
    nlinarith

/-- The contraction factor $\rho(\alpha) = \sqrt{q(\alpha)}$ is nonnegative for all real
parameters. -/
theorem contractionFactor_nonneg (μ L₁ L₁₂ L₂ α : ℝ) :
    0 ≤ contractionFactor μ L₁ L₁₂ L₂ α := by
  rw [contractionFactor_def]
  exact Real.sqrt_nonneg _

/-- Under $L_{12} L_2 < \mu$, $m \le L_G$, and $\alpha \in (0, \alpha_{\max})$, the contraction
factor $\rho(\alpha) = \sqrt{q(\alpha)}$ lies in $[0, 1)$. -/
theorem contractionFactor_mem_Ico {μ L₁ L₁₂ L₂ α : ℝ} (hdom : L₁₂ * L₂ < μ)
    (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂)) :
    contractionFactor μ L₁ L₁₂ L₂ α ∈ Set.Ico 0 1 := by
  have hm : 0 < monotonicityMargin μ L₁₂ L₂ := monotonicityMargin_pos hdom
  have hLG : 0 < effectiveLipschitzConst L₁ L₁₂ L₂ := effectiveLipschitzConst_pos hm hmLG
  have hq_nn : 0 ≤ contractionSq μ L₁ L₁₂ L₂ α := contractionSq_nonneg hm hmLG α
  have hq_lt : contractionSq μ L₁ L₁₂ L₂ α < 1 := (contractionSq_lt_one_iff hm.le hLG).mpr hα
  rw [contractionFactor_def, Set.mem_Ico]
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  calc Real.sqrt (contractionSq μ L₁ L₁₂ L₂ α)
      < Real.sqrt 1 := Real.sqrt_lt_sqrt hq_nn hq_lt
    _ = 1 := Real.sqrt_one

/-- Under $L_{12} L_2 < \mu$, strict margin inequality $m < L_G$, and
$\alpha \in (0, \alpha_{\max})$, the contraction factor $\rho(\alpha)$ lies in $(0, 1)$. -/
theorem contractionFactor_mem_Ioo_of_lt {μ L₁ L₁₂ L₂ α : ℝ} (hdom : L₁₂ * L₂ < μ)
    (hmLG : monotonicityMargin μ L₁₂ L₂ < effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂)) :
    contractionFactor μ L₁ L₁₂ L₂ α ∈ Set.Ioo 0 1 := by
  have hm : 0 < monotonicityMargin μ L₁₂ L₂ := monotonicityMargin_pos hdom
  have hq_pos : 0 < contractionSq μ L₁ L₁₂ L₂ α := contractionSq_pos_of_lt hm.le hmLG α
  have hIco := contractionFactor_mem_Ico hdom hmLG.le hα
  rw [Set.mem_Ioo]
  refine ⟨?_, hIco.2⟩
  rw [contractionFactor_def]
  exact Real.sqrt_pos.mpr hq_pos

end ParameterBounds

/-! ### Lipschitz continuity and strong monotonicity of the effective gradient operator -/

section EffectiveOperator

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [SeminormedAddCommGroup E₂]

/-- Lipschitz continuity of the effective stop-gradient operator
$G(x_1) = \nabla_{x_1} J_1(x_1, \mathrm{br}_2(x_1))$ on $X_1$ with constant
$L_G = L_1 + L_{12} L_2$, proved by adding and subtracting
$\nabla_{x_1} J_1(y_1, \mathrm{br}_2(x_1))$. -/
theorem norm_effectiveGradOp_sub_le {X₁ : Set E₁} {X₂ : Set E₂} {L₁ L₁₂ L₂ : ℝ}
    {J₁ : E₁ → E₂ → ℝ} {br₂ : E₁ → E₂}
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    {x₁ y₁ : E₁} (hx₁ : x₁ ∈ X₁) (hy₁ : y₁ ∈ X₁) :
    ‖effectiveGradOp J₁ br₂ x₁ - effectiveGradOp J₁ br₂ y₁‖ ≤
      effectiveLipschitzConst L₁ L₁₂ L₂ * ‖x₁ - y₁‖ := by
  obtain ⟨hmaps, _, hbr₂_lip⟩ := isLipschitzBestResponseMapOn_iff.mp hbr₂
  obtain ⟨hL₁₂_nn, hcross⟩ := isCrossGradLipschitzOn_iff.mp hJ₁_cross
  have hown := isOwnGradLipschitzOn_iff.mp hJ₁_own
  rw [effectiveGradOp_apply, effectiveGradOp_apply, effectiveLipschitzConst_def]
  calc ‖partialGrad₁ J₁ x₁ (br₂ x₁) - partialGrad₁ J₁ y₁ (br₂ y₁)‖
      ≤ ‖partialGrad₁ J₁ x₁ (br₂ x₁) - partialGrad₁ J₁ y₁ (br₂ x₁)‖ +
          ‖partialGrad₁ J₁ y₁ (br₂ x₁) - partialGrad₁ J₁ y₁ (br₂ y₁)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L₁ * ‖x₁ - y₁‖ + L₁₂ * ‖br₂ x₁ - br₂ y₁‖ :=
        add_le_add (hown (br₂ x₁) (hmaps hx₁) x₁ hx₁ y₁ hy₁)
          (hcross y₁ hy₁ (br₂ x₁) (hmaps hx₁) (br₂ y₁) (hmaps hy₁))
    _ ≤ L₁ * ‖x₁ - y₁‖ + L₁₂ * (L₂ * ‖x₁ - y₁‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hbr₂_lip x₁ hx₁ y₁ hy₁) hL₁₂_nn)
    _ = (L₁ + L₁₂ * L₂) * ‖x₁ - y₁‖ := by ring

/-- Pointwise strong monotonicity bound for the effective stop-gradient operator $G$ on $X_1$ with
margin $m = \mu - L_{12} L_2$, combining own-variable $\mu$-strong convexity with Cauchy--Schwarz
and cross-gradient/best-response Lipschitz bounds. -/
theorem inner_effectiveGradOp_sub_ge {X₁ : Set E₁} {X₂ : Set E₂} {μ L₁₂ L₂ : ℝ}
    {J₁ : E₁ → E₂ → ℝ} {br₂ : E₁ → E₂}
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    {x₁ y₁ : E₁} (hx₁ : x₁ ∈ X₁) (hy₁ : y₁ ∈ X₁) :
    monotonicityMargin μ L₁₂ L₂ * ‖x₁ - y₁‖ ^ 2 ≤
      inner ℝ (effectiveGradOp J₁ br₂ x₁ - effectiveGradOp J₁ br₂ y₁) (x₁ - y₁) := by
  obtain ⟨hmaps, _, hbr₂_lip⟩ := isLipschitzBestResponseMapOn_iff.mp hbr₂
  obtain ⟨hL₁₂_nn, hcross⟩ := isCrossGradLipschitzOn_iff.mp hJ₁_cross
  rw [effectiveGradOp_apply, effectiveGradOp_apply, monotonicityMargin_def]
  have hsplit : partialGrad₁ J₁ x₁ (br₂ x₁) - partialGrad₁ J₁ y₁ (br₂ y₁) =
      (partialGrad₁ J₁ x₁ (br₂ x₁) - partialGrad₁ J₁ y₁ (br₂ x₁)) +
        (partialGrad₁ J₁ y₁ (br₂ x₁) - partialGrad₁ J₁ y₁ (br₂ y₁)) := by
    abel
  rw [hsplit, inner_add_left]
  have hterm₁ : μ * ‖x₁ - y₁‖ ^ 2 ≤
      inner ℝ (partialGrad₁ J₁ x₁ (br₂ x₁) - partialGrad₁ J₁ y₁ (br₂ x₁)) (x₁ - y₁) :=
    inner_partialGrad₁_sub_ge hJ₁ hx₁ hy₁ (hmaps hx₁)
  set Δ := partialGrad₁ J₁ y₁ (br₂ x₁) - partialGrad₁ J₁ y₁ (br₂ y₁)
  have hΔ_norm : ‖Δ‖ ≤ L₁₂ * L₂ * ‖x₁ - y₁‖ := by
    calc ‖Δ‖
        ≤ L₁₂ * ‖br₂ x₁ - br₂ y₁‖ := hcross y₁ hy₁ (br₂ x₁) (hmaps hx₁) (br₂ y₁) (hmaps hy₁)
      _ ≤ L₁₂ * (L₂ * ‖x₁ - y₁‖) := mul_le_mul_of_nonneg_left (hbr₂_lip x₁ hx₁ y₁ hy₁) hL₁₂_nn
      _ = L₁₂ * L₂ * ‖x₁ - y₁‖ := by ring
  have hcs_neg : -inner ℝ Δ (x₁ - y₁) ≤ ‖Δ‖ * ‖x₁ - y₁‖ := by
    rw [← inner_neg_left]
    exact (real_inner_le_norm (-Δ) (x₁ - y₁)).trans_eq (by rw [norm_neg])
  have hterm₂ : -(L₁₂ * L₂ * ‖x₁ - y₁‖ ^ 2) ≤ inner ℝ Δ (x₁ - y₁) := by
    have hmul : ‖Δ‖ * ‖x₁ - y₁‖ ≤ L₁₂ * L₂ * ‖x₁ - y₁‖ ^ 2 := by
      nlinarith [norm_nonneg (x₁ - y₁)]
    linarith
  linarith

/-- Strong monotonicity of `effectiveGradOp J₁ br₂` on $X_1$ with modulus
`monotonicityMargin μ L₁₂ L₂`, expressed on the shared `GameTheory.IsStronglyMonotoneOperatorOn`
predicate. -/
theorem isStronglyMonotoneOperatorOn_effectiveGradOp {X₁ : Set E₁} {X₂ : Set E₂} {μ L₁₂ L₂ : ℝ}
    {J₁ : E₁ → E₂ → ℝ} {br₂ : E₁ → E₂}
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) :
    GameTheory.IsStronglyMonotoneOperatorOn X₁ (monotonicityMargin μ L₁₂ L₂)
      (effectiveGradOp J₁ br₂) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x₁ hx₁ y₁ hy₁
  exact inner_effectiveGradOp_sub_ge hJ₁ hJ₁_cross hbr₂ hx₁ hy₁

end EffectiveOperator

/-! ### Contraction of the projected step operator and fixed-point characterization -/

section StepContractionAndFixedPoint

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

/-- Squared contraction estimate for the projected gradient--best response map $T$: for
$\alpha \ge 0$ and $x_1, y_1 \in X_1$, nonexpansiveness of the Hilbert projection together with
the Lipschitz and strong monotonicity bounds on $G$ yields
$\|T(x_1) - T(y_1)\|^2 \le q(\alpha) \|x_1 - y_1\|^2$. -/
theorem norm_pgBrStep_sub_sq_le [SeminormedAddCommGroup E₂] {X₁ : Set E₁} {X₂ : Set E₂}
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    {μ L₁ L₁₂ L₂ α : ℝ} {J₁ : E₁ → E₂ → ℝ} {br₂ : E₁ → E₂}
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hα : 0 ≤ α) {x₁ y₁ : E₁} (hx₁ : x₁ ∈ X₁) (hy₁ : y₁ ∈ X₁) :
    ‖pgBrStep X₁ hne hcomp hconv J₁ br₂ α x₁ - pgBrStep X₁ hne hcomp hconv J₁ br₂ α y₁‖ ^ 2 ≤
      contractionSq μ L₁ L₁₂ L₂ α * ‖x₁ - y₁‖ ^ 2 := by
  rw [pgBrStep_def, pgBrStep_def]
  set G := effectiveGradOp J₁ br₂
  have hproj : ‖GameTheory.hilbertProjection X₁ hne hcomp hconv (x₁ - α • G x₁) -
        GameTheory.hilbertProjection X₁ hne hcomp hconv (y₁ - α • G y₁)‖ ≤
      ‖(x₁ - y₁) - α • (G x₁ - G y₁)‖ := by
    have h1 := (GameTheory.lipschitzWith_one_hilbertProjection X₁ hne hcomp hconv).dist_le_mul
      (x₁ - α • G x₁) (y₁ - α • G y₁)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
    have hrew : (x₁ - α • G x₁) - (y₁ - α • G y₁) = (x₁ - y₁) - α • (G x₁ - G y₁) := by
      rw [smul_sub]
      abel
    rwa [hrew] at h1
  have hsq_proj : ‖GameTheory.hilbertProjection X₁ hne hcomp hconv (x₁ - α • G x₁) -
        GameTheory.hilbertProjection X₁ hne hcomp hconv (y₁ - α • G y₁)‖ ^ 2 ≤
      ‖(x₁ - y₁) - α • (G x₁ - G y₁)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hproj 2
  have hexp : ‖(x₁ - y₁) - α • (G x₁ - G y₁)‖ ^ 2 =
      ‖x₁ - y₁‖ ^ 2 - 2 * α * inner ℝ (G x₁ - G y₁) (x₁ - y₁) + α ^ 2 * ‖G x₁ - G y₁‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x₁ - y₁), norm_smul,
      Real.norm_of_nonneg hα, mul_pow]
    ring
  have hG_lip : ‖G x₁ - G y₁‖ ≤ effectiveLipschitzConst L₁ L₁₂ L₂ * ‖x₁ - y₁‖ :=
    norm_effectiveGradOp_sub_le hJ₁_own hJ₁_cross hbr₂ hx₁ hy₁
  have hG_sq : ‖G x₁ - G y₁‖ ^ 2 ≤ effectiveLipschitzConst L₁ L₁₂ L₂ ^ 2 * ‖x₁ - y₁‖ ^ 2 := by
    calc ‖G x₁ - G y₁‖ ^ 2
        ≤ (effectiveLipschitzConst L₁ L₁₂ L₂ * ‖x₁ - y₁‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hG_lip 2
      _ = effectiveLipschitzConst L₁ L₁₂ L₂ ^ 2 * ‖x₁ - y₁‖ ^ 2 := mul_pow _ _ 2
  have hG_mono : monotonicityMargin μ L₁₂ L₂ * ‖x₁ - y₁‖ ^ 2 ≤ inner ℝ (G x₁ - G y₁) (x₁ - y₁) :=
    inner_effectiveGradOp_sub_ge hJ₁ hJ₁_cross hbr₂ hx₁ hy₁
  rw [contractionSq_def]
  nlinarith [sq_nonneg α]

/-- Norm contraction estimate for `pgBrStep`: when $\alpha \ge 0$ and $q(\alpha) \ge 0$, the step
map $T$ is Lipschitz on $X_1$ with modulus $\rho(\alpha) = \sqrt{q(\alpha)}$. -/
theorem norm_pgBrStep_sub_le [SeminormedAddCommGroup E₂] {X₁ : Set E₁} {X₂ : Set E₂}
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    {μ L₁ L₁₂ L₂ α : ℝ} {J₁ : E₁ → E₂ → ℝ} {br₂ : E₁ → E₂}
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hα : 0 ≤ α) (hq : 0 ≤ contractionSq μ L₁ L₁₂ L₂ α)
    {x₁ y₁ : E₁} (hx₁ : x₁ ∈ X₁) (hy₁ : y₁ ∈ X₁) :
    ‖pgBrStep X₁ hne hcomp hconv J₁ br₂ α x₁ - pgBrStep X₁ hne hcomp hconv J₁ br₂ α y₁‖ ≤
      contractionFactor μ L₁ L₁₂ L₂ α * ‖x₁ - y₁‖ := by
  have hsq := norm_pgBrStep_sub_sq_le hne hcomp hconv hJ₁ hJ₁_cross hbr₂ hJ₁_own hα hx₁ hy₁
  rw [contractionFactor_def]
  have hrhs_nn : 0 ≤ Real.sqrt (contractionSq μ L₁ L₁₂ L₂ α) * ‖x₁ - y₁‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hrhs_sq : (Real.sqrt (contractionSq μ L₁ L₁₂ L₂ α) * ‖x₁ - y₁‖) ^ 2 =
      contractionSq μ L₁ L₁₂ L₂ α * ‖x₁ - y₁‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq]
  nlinarith [norm_nonneg (pgBrStep X₁ hne hcomp hconv J₁ br₂ α x₁ -
    pgBrStep X₁ hne hcomp hconv J₁ br₂ α y₁)]

/-- Fixed-point characterization of Nash equilibria: for $\alpha > 0$, a point $x_1^\star \in E_1$
is a fixed point of $T = \text{`pgBrStep`}$ if and only if $(x_1^\star, \mathrm{br}_2(x_1^\star))$
is a Nash equilibrium of the game $(X_1, X_2, J_1, x_1 \mapsto \{\mathrm{br}_2(x_1)\})$. -/
theorem pgBrStep_eq_self_iff_isNashEquilibrium [TopologicalSpace E₂] {X₁ : Set E₁} {X₂ : Set E₂}
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    {μ α : ℝ} {J₁ : E₁ → E₂ → ℝ} {br₂ : E₁ → E₂}
    (hα : 0 < α) (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hmaps : Set.MapsTo br₂ X₁ X₂) {x₁Star : E₁} :
    pgBrStep X₁ hne hcomp hconv J₁ br₂ α x₁Star = x₁Star ↔
      IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) (x₁Star, br₂ x₁Star) := by
  obtain ⟨_, hμ_pos, hdiff, hsc⟩ := isStronglyConvexDiffCostOn_iff.mp hJ₁
  rw [pgBrStep_def, eq_comm, GameTheory.eq_hilbertProjection_iff hne hcomp hconv,
    isNashEquilibrium_singletonCorrespondence_iff hmaps]
  constructor
  · rintro ⟨hx₁, hproj⟩
    have hx₂ : br₂ x₁Star ∈ X₂ := hmaps hx₁
    have hconv_slice : ConvexOn ℝ X₁ (fun y₁ ↦ J₁ y₁ (br₂ x₁Star)) :=
      strongConvexOn_zero.mp ((hsc (br₂ x₁Star) hx₂).mono hμ_pos.le)
    have hfoc : ∀ y₁ ∈ X₁, 0 ≤ inner ℝ (partialGrad₁ J₁ x₁Star (br₂ x₁Star)) (y₁ - x₁Star) := by
      intro y₁ hy₁
      have hle := hproj y₁ hy₁
      have hsub : x₁Star - α • effectiveGradOp J₁ br₂ x₁Star - x₁Star =
          -(α • partialGrad₁ J₁ x₁Star (br₂ x₁Star)) := by
        rw [effectiveGradOp_apply]
        abel
      rw [hsub, inner_neg_left, real_inner_smul_left] at hle
      have hmul : 0 ≤ α * inner ℝ (partialGrad₁ J₁ x₁Star (br₂ x₁Star)) (y₁ - x₁Star) := by
        linarith
      exact nonneg_of_mul_nonneg_right hmul hα
    have hbr₁ : x₁Star ∈ player1BestResponse X₁ J₁ (br₂ x₁Star) :=
      (mem_player1BestResponse_iff_inner_nonneg hconv_slice hx₁
        (hdiff (br₂ x₁Star) hx₂ x₁Star hx₁)).mpr hfoc
    exact ⟨hx₁, rfl, (mem_player1BestResponse_iff.mp hbr₁).2⟩
  · rintro ⟨hx₁, -, hmin⟩
    have hx₂ : br₂ x₁Star ∈ X₂ := hmaps hx₁
    have hconv_slice : ConvexOn ℝ X₁ (fun y₁ ↦ J₁ y₁ (br₂ x₁Star)) :=
      strongConvexOn_zero.mp ((hsc (br₂ x₁Star) hx₂).mono hμ_pos.le)
    have hbr₁ : x₁Star ∈ player1BestResponse X₁ J₁ (br₂ x₁Star) :=
      mem_player1BestResponse_iff.mpr ⟨hx₁, hmin⟩
    have hfoc := (mem_player1BestResponse_iff_inner_nonneg hconv_slice hx₁
      (hdiff (br₂ x₁Star) hx₂ x₁Star hx₁)).mp hbr₁
    refine ⟨hx₁, fun y₁ hy₁ ↦ ?_⟩
    have hsub : x₁Star - α • effectiveGradOp J₁ br₂ x₁Star - x₁Star =
        -(α • partialGrad₁ J₁ x₁Star (br₂ x₁Star)) := by
      rw [effectiveGradOp_apply]
      abel
    rw [hsub, inner_neg_left, real_inner_smul_left]
    have hnn : 0 ≤ α * inner ℝ (partialGrad₁ J₁ x₁Star (br₂ x₁Star)) (y₁ - x₁Star) :=
      mul_nonneg hα.le (hfoc y₁ hy₁)
    linarith

/-- If $p^\star = (x_1^\star, x_2^\star)$ is a Nash equilibrium for the single-valued reaction map
$\mathrm{br}_2$, then $x_1^\star$ is a fixed point of `pgBrStep` for every $\alpha > 0$. -/
theorem pgBrStep_fst_eq_of_isNashEquilibrium [TopologicalSpace E₂] {X₁ : Set E₁} {X₂ : Set E₂}
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    {μ α : ℝ} {J₁ : E₁ → E₂ → ℝ} {br₂ : E₁ → E₂} {pStar : E₁ × E₂}
    (hα : 0 < α) (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hmaps : Set.MapsTo br₂ X₁ X₂)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    pgBrStep X₁ hne hcomp hconv J₁ br₂ α pStar.1 = pStar.1 := by
  obtain ⟨hx₁, hp₂, hmin⟩ := (isNashEquilibrium_singletonCorrespondence_iff hmaps).mp hpStar
  have hpStar' : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂)
      (pStar.1, br₂ pStar.1) :=
    (isNashEquilibrium_singletonCorrespondence_iff hmaps).mpr ⟨hx₁, rfl, hmin⟩
  exact (pgBrStep_eq_self_iff_isNashEquilibrium hne hcomp hconv hα hJ₁ hmaps).mpr hpStar'

/-- Banach fixed-point theorem for `pgBrStep` on a nonempty complete convex feasible set $X_1$:
for every admissible stepsize $\alpha \in (0, \alpha_{\max})$, `pgBrStep` admits a unique fixed
point in $X_1$. -/
theorem existsUnique_fixedPoint_pgBrStep [SeminormedAddCommGroup E₂] {X₁ : Set E₁} {X₂ : Set E₂}
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    {μ L₁ L₁₂ L₂ α : ℝ} {J₁ : E₁ → E₂ → ℝ} {br₂ : E₁ → E₂}
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ)
    (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂)) :
    ∃! x₁Star, x₁Star ∈ X₁ ∧ pgBrStep X₁ hne hcomp hconv J₁ br₂ α x₁Star = x₁Star := by
  let T := pgBrStep X₁ hne hcomp hconv J₁ br₂ α
  have hsf : Set.MapsTo T X₁ X₁ := fun x₁ _ ↦ pgBrStep_mem hne hcomp hconv J₁ br₂ α x₁
  let c : NNReal := ⟨contractionFactor μ L₁ L₁₂ L₂ α, contractionFactor_nonneg μ L₁ L₁₂ L₂ α⟩
  have hρ := contractionFactor_mem_Ico hdom hmLG hα
  have hq : 0 ≤ contractionSq μ L₁ L₁₂ L₂ α :=
    contractionSq_nonneg (monotonicityMargin_pos hdom) hmLG α
  have hlip_T : LipschitzWith c (hsf.restrict T X₁ X₁) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      Set.MapsTo.val_restrict_apply, Set.MapsTo.val_restrict_apply]
    exact norm_pgBrStep_sub_le hne hcomp hconv hJ₁ hJ₁_cross hbr₂ hJ₁_own hα.1.le hq u.2 v.2
  have hc_lt : c < 1 := hρ.2
  have hcontract : ContractingWith c (hsf.restrict T X₁ X₁) := ⟨hc_lt, hlip_T⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨x₁Star, hx₁Star, hfix, -, -⟩ :=
    hcontract.exists_fixedPoint' hcomp hsf hx₀ (edist_ne_top x₀ (T x₀))
  refine ⟨x₁Star, ⟨hx₁Star, hfix⟩, ?_⟩
  rintro y ⟨hy, hy_fix⟩
  have hsub_eq : (⟨y, hy⟩ : X₁) = ⟨x₁Star, hx₁Star⟩ :=
    hcontract.fixedPoint_unique' (Subtype.ext hy_fix) (Subtype.ext hfix)
  exact congrArg Subtype.val hsub_eq

/-- Existence and uniqueness of a Nash equilibrium on any nonempty complete convex feasible set
$X_1$ via Banach's fixed-point theorem applied to `pgBrStep` at $\alpha = \alpha_{\max} / 2$. -/
theorem existsUnique_isNashEquilibrium_of_isComplete [SeminormedAddCommGroup E₂]
    {X₁ : Set E₁} {X₂ : Set E₂} (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    {μ L₁ L₁₂ L₂ : ℝ} {J₁ : E₁ → E₂ → ℝ} {br₂ : E₁ → E₂}
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ)
    (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂) :
    ∃! pStar, IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar := by
  have hmax : 0 < maxStepsize μ L₁ L₁₂ L₂ := maxStepsize_pos hdom hmLG
  let α := maxStepsize μ L₁ L₁₂ L₂ / 2
  have hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂) := ⟨half_pos hmax, half_lt_self hmax⟩
  have hmaps : Set.MapsTo br₂ X₁ X₂ := (isLipschitzBestResponseMapOn_iff.mp hbr₂).1
  obtain ⟨x₁Star, ⟨_, hfix⟩, huniq⟩ :=
    existsUnique_fixedPoint_pgBrStep hne hcomp hconv hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom hmLG hα
  have hnash : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂)
      (x₁Star, br₂ x₁Star) :=
    (pgBrStep_eq_self_iff_isNashEquilibrium hne hcomp hconv hα.1 hJ₁ hmaps).mp hfix
  refine ⟨(x₁Star, br₂ x₁Star), hnash, ?_⟩
  intro p hp
  obtain ⟨hp₁_mem, hp₂_eq, _⟩ := (isNashEquilibrium_singletonCorrespondence_iff hmaps).mp hp
  have hp_fix : pgBrStep X₁ hne hcomp hconv J₁ br₂ α p.1 = p.1 :=
    pgBrStep_fst_eq_of_isNashEquilibrium hne hcomp hconv hα.1 hJ₁ hmaps hp
  have hp₁_eq : p.1 = x₁Star := huniq p.1 ⟨hp₁_mem, hp_fix⟩
  exact Prod.ext hp₁_eq (hp₂_eq.trans (congrArg br₂ hp₁_eq))

end StepContractionAndFixedPoint

/-! ### Global linear convergence of the projected gradient--best response algorithm -/

section GlobalLinearConvergence

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [SeminormedAddCommGroup E₂]

/-- Global geometric error bound for Player 1's iterates on a nonempty complete convex set $X_1$:
$\|x_1^k - x_1^\star\| \le \rho(\alpha)^k \|x_1^0 - x_1^\star\|$ for all $k \in \mathbb{N}$. -/
theorem norm_pgBrIter₁_sub_le {X₁ : Set E₁} {X₂ : Set E₂}
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    {μ L₁ L₁₂ L₂ α : ℝ} {J₁ : E₁ → E₂ → ℝ} {br₂ : E₁ → E₂} {x₁₀ : E₁} {pStar : E₁ × E₂}
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ)
    (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (hx₁₀ : x₁₀ ∈ X₁)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) (k : ℕ) :
    ‖pgBrIter₁ X₁ hne hcomp hconv J₁ br₂ α x₁₀ k - pStar.1‖ ≤
      contractionFactor μ L₁ L₁₂ L₂ α ^ k * ‖x₁₀ - pStar.1‖ := by
  have hmaps : Set.MapsTo br₂ X₁ X₂ := (isLipschitzBestResponseMapOn_iff.mp hbr₂).1
  have hp₁_mem : pStar.1 ∈ X₁ := (isNashEquilibrium_iff.mp hpStar).1
  have hfix : pgBrStep X₁ hne hcomp hconv J₁ br₂ α pStar.1 = pStar.1 :=
    pgBrStep_fst_eq_of_isNashEquilibrium hne hcomp hconv hα.1 hJ₁ hmaps hpStar
  have hq : 0 ≤ contractionSq μ L₁ L₁₂ L₂ α :=
    contractionSq_nonneg (monotonicityMargin_pos hdom) hmLG α
  have hρ_nn : 0 ≤ contractionFactor μ L₁ L₁₂ L₂ α := contractionFactor_nonneg μ L₁ L₁₂ L₂ α
  induction k with
  | zero =>
      simp only [pgBrIter₁_zero, pow_zero, one_mul, le_refl]
  | succ k ih =>
      rw [pgBrIter₁_succ]
      have hiter_mem : pgBrIter₁ X₁ hne hcomp hconv J₁ br₂ α x₁₀ k ∈ X₁ :=
        pgBrIter₁_mem hne hcomp hconv J₁ br₂ α hx₁₀ k
      have hstep := norm_pgBrStep_sub_le hne hcomp hconv hJ₁ hJ₁_cross hbr₂ hJ₁_own hα.1.le hq
        hiter_mem hp₁_mem
      rw [hfix] at hstep
      calc ‖pgBrStep X₁ hne hcomp hconv J₁ br₂ α
              (pgBrIter₁ X₁ hne hcomp hconv J₁ br₂ α x₁₀ k) - pStar.1‖
          ≤ contractionFactor μ L₁ L₁₂ L₂ α *
              ‖pgBrIter₁ X₁ hne hcomp hconv J₁ br₂ α x₁₀ k - pStar.1‖ := hstep
        _ ≤ contractionFactor μ L₁ L₁₂ L₂ α *
              (contractionFactor μ L₁ L₁₂ L₂ α ^ k * ‖x₁₀ - pStar.1‖) :=
            mul_le_mul_of_nonneg_left ih hρ_nn
        _ = contractionFactor μ L₁ L₁₂ L₂ α ^ (k + 1) * ‖x₁₀ - pStar.1‖ := by
            rw [pow_succ', mul_assoc]

/-- Global geometric error bound for Player 2's reaction sequence $x_2^k = \mathrm{br}_2(x_1^k)$:
$\|x_2^k - x_2^\star\| \le L_2 \rho(\alpha)^k \|x_1^0 - x_1^\star\|$ for every $k \in \mathbb{N}$.
-/
theorem norm_pgBrIter₂_sub_le {X₁ : Set E₁} {X₂ : Set E₂}
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    {μ L₁ L₁₂ L₂ α : ℝ} {J₁ : E₁ → E₂ → ℝ} {br₂ : E₁ → E₂} {x₁₀ : E₁} {pStar : E₁ × E₂}
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ)
    (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (hx₁₀ : x₁₀ ∈ X₁)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) (k : ℕ) :
    ‖pgBrIter₂ br₂ (pgBrIter₁ X₁ hne hcomp hconv J₁ br₂ α x₁₀) k - pStar.2‖ ≤
      L₂ * contractionFactor μ L₁ L₁₂ L₂ α ^ k * ‖x₁₀ - pStar.1‖ := by
  obtain ⟨hmaps, hL₂_nn, hbr₂_lip⟩ := isLipschitzBestResponseMapOn_iff.mp hbr₂
  obtain ⟨hp₁_mem, hp₂_eq, _⟩ := (isNashEquilibrium_singletonCorrespondence_iff hmaps).mp hpStar
  have hiter_mem : pgBrIter₁ X₁ hne hcomp hconv J₁ br₂ α x₁₀ k ∈ X₁ :=
    pgBrIter₁_mem hne hcomp hconv J₁ br₂ α hx₁₀ k
  have hiter₁ := norm_pgBrIter₁_sub_le hne hcomp hconv hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom hmLG hα
    hx₁₀ hpStar k
  rw [pgBrIter₂_apply, hp₂_eq]
  calc ‖br₂ (pgBrIter₁ X₁ hne hcomp hconv J₁ br₂ α x₁₀ k) - br₂ pStar.1‖
      ≤ L₂ * ‖pgBrIter₁ X₁ hne hcomp hconv J₁ br₂ α x₁₀ k - pStar.1‖ :=
        hbr₂_lip _ hiter_mem _ hp₁_mem
    _ ≤ L₂ * (contractionFactor μ L₁ L₁₂ L₂ α ^ k * ‖x₁₀ - pStar.1‖) :=
        mul_le_mul_of_nonneg_left hiter₁ hL₂_nn
    _ = L₂ * contractionFactor μ L₁ L₁₂ L₂ α ^ k * ‖x₁₀ - pStar.1‖ := by ring

/-- Global linear convergence of the asymmetric projected gradient--best response algorithm under
the explicit margin bound $m \le L_G$: for every stepsize $\alpha \in (0, \alpha_{\max})$ and
initial point $x_1^0 \in X_1$, the contraction factor lies in $[0, 1)$ and both player iterate
sequences converge geometrically to the Nash equilibrium $p^\star = (x_1^\star, x_2^\star)$. -/
theorem linear_convergence_of_margin_le {X₁ : Set E₁} {X₂ : Set E₂}
    {μ L₁ L₁₂ L₂ α : ℝ} {J₁ : E₁ → E₂ → ℝ} {br₂ : E₁ → E₂} {x₁₀ : E₁} {pStar : E₁ × E₂}
    (hX₁ : IsCompactConvexFeasible X₁)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ)
    (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (hx₁₀ : x₁₀ ∈ X₁)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    contractionFactor μ L₁ L₁₂ L₂ α ∈ Set.Ico 0 1 ∧
      (∀ k, ‖pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
          (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
          (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ br₂ α x₁₀ k - pStar.1‖ ≤
        contractionFactor μ L₁ L₁₂ L₂ α ^ k * ‖x₁₀ - pStar.1‖) ∧
      (∀ k, ‖pgBrIter₂ br₂ (pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
          (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
          (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ br₂ α x₁₀) k - pStar.2‖ ≤
        L₂ * contractionFactor μ L₁ L₁₂ L₂ α ^ k * ‖x₁₀ - pStar.1‖) ∧
      Tendsto (pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
        (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
        (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ br₂ α x₁₀) atTop (𝓝 pStar.1) ∧
      Tendsto (pgBrIter₂ br₂ (pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
        (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
        (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ br₂ α x₁₀)) atTop (𝓝 pStar.2) := by
  have hne := (isCompactConvexFeasible_iff.mp hX₁).1
  have hcomp := (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
  have hconv := (isCompactConvexFeasible_iff.mp hX₁).2.1
  have hρ := contractionFactor_mem_Ico hdom hmLG hα
  have hiter₁ := norm_pgBrIter₁_sub_le hne hcomp hconv hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom hmLG hα
    hx₁₀ hpStar
  have hiter₂ := norm_pgBrIter₂_sub_le hne hcomp hconv hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom hmLG hα
    hx₁₀ hpStar
  have hpow_zero : Tendsto (fun k : ℕ ↦ contractionFactor μ L₁ L₁₂ L₂ α ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2
  have htend₁ : Tendsto (pgBrIter₁ X₁ hne hcomp hconv J₁ br₂ α x₁₀) atTop (𝓝 pStar.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto
        (fun k : ℕ ↦ contractionFactor μ L₁ L₁₂ L₂ α ^ k * ‖x₁₀ - pStar.1‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hpow_zero.mul_const ‖x₁₀ - pStar.1‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hiter₁ hupper
  have htend₂ : Tendsto (pgBrIter₂ br₂ (pgBrIter₁ X₁ hne hcomp hconv J₁ br₂ α x₁₀)) atTop
      (𝓝 pStar.2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto
        (fun k : ℕ ↦ L₂ * contractionFactor μ L₁ L₁₂ L₂ α ^ k * ‖x₁₀ - pStar.1‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hpow_zero.const_mul L₂).mul_const ‖x₁₀ - pStar.1‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hiter₂ hupper
  exact ⟨hρ, hiter₁, hiter₂, htend₁, htend₂⟩

/-- **Global linear convergence** of the asymmetric projected gradient--best response algorithm on
a nontrivial compact convex feasible set $X_1$: under strong convexity ($\mu > 0$), cross-gradient
Lipschitzness ($L_{12} \ge 0$), single-valued Lipschitz best responses ($L_2 \ge 0$), own-gradient
$L_1$-smoothness, coupling dominance $L_{12} L_2 < \mu$, and $\alpha \in (0, \alpha_{\max})$, the
margin bound $m \le L_G$ holds automatically and $(x_1^k, x_2^k)$ converges linearly to the Nash
equilibrium $p^\star$. -/
theorem linear_convergence [SMul ℝ E₂] {X₁ : Set E₁} {X₂ : Set E₂}
    {μ L₁ L₁₂ L₂ α : ℝ} {J₁ : E₁ → E₂ → ℝ} {br₂ : E₁ → E₂} {x₁₀ : E₁} {pStar : E₁ × E₂}
    (hX₁ : IsCompactConvexFeasible X₁) (hX₁_nt : X₁.Nontrivial)
    (hX₂ : IsCompactConvexFeasible X₂)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (hx₁₀ : x₁₀ ∈ X₁)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    contractionFactor μ L₁ L₁₂ L₂ α ∈ Set.Ico 0 1 ∧
      (∀ k, ‖pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
          (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
          (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ br₂ α x₁₀ k - pStar.1‖ ≤
        contractionFactor μ L₁ L₁₂ L₂ α ^ k * ‖x₁₀ - pStar.1‖) ∧
      (∀ k, ‖pgBrIter₂ br₂ (pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
          (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
          (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ br₂ α x₁₀) k - pStar.2‖ ≤
        L₂ * contractionFactor μ L₁ L₁₂ L₂ α ^ k * ‖x₁₀ - pStar.1‖) ∧
      Tendsto (pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
        (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
        (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ br₂ α x₁₀) atTop (𝓝 pStar.1) ∧
      Tendsto (pgBrIter₂ br₂ (pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
        (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
        (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ br₂ α x₁₀)) atTop (𝓝 pStar.2) := by
  have hμL₁ : μ ≤ L₁ :=
    le_ownGradLipschitz_of_nontrivial hX₁_nt (isCompactConvexFeasible_iff.mp hX₂).1 hJ₁ hJ₁_own
  have hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂ :=
    monotonicityMargin_le_effectiveLipschitzConst hμL₁ (isCrossGradLipschitzOn_iff.mp hJ₁_cross).1
      (isLipschitzBestResponseMapOn_iff.mp hbr₂).2.1
  exact linear_convergence_of_margin_le hX₁ hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom hmLG hα hx₁₀ hpStar

/-- Combined existence, uniqueness, and global linear convergence on a nontrivial compact convex
feasible set $X_1$: the game admits a unique Nash equilibrium $p^\star = (x_1^\star, x_2^\star)$
to which the projected gradient--best response iterates converge linearly from every
$x_1^0 \in X_1$. -/
theorem existsUnique_nash_and_linear_convergence [SMul ℝ E₂] {X₁ : Set E₁} {X₂ : Set E₂}
    {μ L₁ L₁₂ L₂ α : ℝ} {J₁ : E₁ → E₂ → ℝ} {br₂ : E₁ → E₂}
    (hX₁ : IsCompactConvexFeasible X₁) (hX₁_nt : X₁.Nontrivial)
    (hX₂ : IsCompactConvexFeasible X₂)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂)) :
    contractionFactor μ L₁ L₁₂ L₂ α ∈ Set.Ico 0 1 ∧
      ∃! pStar, IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar ∧
        ∀ x₁₀ ∈ X₁,
          (∀ k, ‖pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
              (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
              (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ br₂ α x₁₀ k - pStar.1‖ ≤
            contractionFactor μ L₁ L₁₂ L₂ α ^ k * ‖x₁₀ - pStar.1‖) ∧
          (∀ k, ‖pgBrIter₂ br₂ (pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
              (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
              (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ br₂ α x₁₀) k - pStar.2‖ ≤
            L₂ * contractionFactor μ L₁ L₁₂ L₂ α ^ k * ‖x₁₀ - pStar.1‖) ∧
          Tendsto (pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
            (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
            (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ br₂ α x₁₀) atTop (𝓝 pStar.1) ∧
          Tendsto (pgBrIter₂ br₂ (pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
            (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
            (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ br₂ α x₁₀)) atTop (𝓝 pStar.2) := by
  have hμL₁ : μ ≤ L₁ :=
    le_ownGradLipschitz_of_nontrivial hX₁_nt (isCompactConvexFeasible_iff.mp hX₂).1 hJ₁ hJ₁_own
  have hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂ :=
    monotonicityMargin_le_effectiveLipschitzConst hμL₁ (isCrossGradLipschitzOn_iff.mp hJ₁_cross).1
      (isLipschitzBestResponseMapOn_iff.mp hbr₂).2.1
  have hρ := contractionFactor_mem_Ico hdom hmLG hα
  obtain ⟨pStar, hpStar, huniq⟩ := existsUnique_isNashEquilibrium_of_isComplete
    (isCompactConvexFeasible_iff.mp hX₁).1 (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
    (isCompactConvexFeasible_iff.mp hX₁).2.1 hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom hmLG
  refine ⟨hρ, pStar, ⟨hpStar, ?_⟩, ?_⟩
  · intro x₁₀ hx₁₀
    exact (linear_convergence hX₁ hX₁_nt hX₂ hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom hα hx₁₀ hpStar).2
  · rintro q ⟨hq, _⟩
    exact huniq q hq

end GlobalLinearConvergence

end Papers.arxiv_2603_17058
end
