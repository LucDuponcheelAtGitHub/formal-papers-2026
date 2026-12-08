module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinzenz Thoma, Zebang Shen, Niao He, "On
   the Connectedness of Sublevel Sets in Invex Optimization", arXiv:2604.12045v1,
   https://arxiv.org/abs/2604.12045. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.TopologicalMountainPass
public import Papers.arxiv_2604_12045.Prerequisites.Optimization.VariationalAnalysis.AlphaPLGrowth
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Papers.arxiv_2604_12045.BestResponse
public import Papers.arxiv_2604_12045.MinimaxGames
public import Papers.arxiv_2604_12045.Sublevel

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Connectedness under Local Inner Hölder Continuity and Local $\alpha$-PL Growth

Formalization of Appendix B (`\label{app:Holder}`, `chapters/appendix.tex:417-462, 600-750`,
`chapters/games.tex:142-144`) and the worked nonconcave local-PL minimax example
`\label{ex:localPLconnected}` / `\label{fig:3d_plot_e}` (`chapters/appendix.tex:170-246, 733-749`)
of `arXiv:2604.12045v1` on canonical `EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)`
carriers under standard Lean axioms.

## Main declarations & source correspondence

- `jointGrad`, `exists_lipschitzOnWith_jointGrad_iff_fderiv`: joint gradient and local Lipschitz
  equivalence with `fderiv ℝ f`.
- `\label{def:localholder}`, `\label{thm:Holderconnected}` (`appendix.tex:605-666`,
  `games.tex:142-144`): `IsLocallyInnerHolderAt`,
  `hasFDerivAt_primalObj_of_isLocallyInnerHolderAt`, `gradient_primalObj_eq_gradX`,
  `gradX_eq_of_isLocallyInnerHolderAt`, `hasFDerivAt_dualObj_of_isLocallyInnerHolderAt`,
  `gradient_dualObj_eq_gradY`, `eq_and_isConnected_of_isLocallyInnerHolderAt`.
- `\label{def:osc}`, `\label{lem:isc}` (`appendix.tex:381-462`):
  `InvexIncaveMinimax.upperHemicontinuous_bestResponseY`,
  `InvexIncaveMinimax.upperHemicontinuous_bestResponseX`,
  `lowerHemicontinuousAt_bestResponseY_of_localPL`,
  `lowerHemicontinuousAt_bestResponseX_of_localPL`.
- `\label{def:localgrowth}`, `\label{prop:localPLconnected}`
  (`appendix.tex:672-731`): `HasGrowthCondition`, `LocalPLAndGrowthMinimax`,
  `isLocallyInnerHolderAt_bestResponseY_of_localPL`,
  `isLocallyInnerHolderAt_bestResponseX_of_localPL`,
  `eq_and_isConnected_of_localPLAndGrowthMinimax`.
- `\label{ex:localPLconnected}`, `\label{fig:3d_plot_e}` (`appendix.tex:170-246, 733-749`):
  `expLocalPLFn`, `invexIncaveMinimax_expLocalPLFn`, `localPLAndGrowthMinimax_expLocalPLFn`,
  `expLocalPLFn_proof_factor_two_discrepancy`, `exists_not_concaveOn_y_expLocalPLFn`,
  `not_exists_satisfiesTwoSidedPL_expLocalPLFn`, `saddleSet_expLocalPLFn_eq`,
  `eq_and_isConnected_expLocalPLFn`.

## Formalization Notes

1. In `\label{lem:isc}` (`appendix.tex:435-438`), local growth in `\label{assum:localPL}` holds on
   `B_δ(BR_y(x_δ))`; preconnectedness of `{y | f(x_δ, ȳ) ≤ f(x_δ, y)}` yields a point at distance
   `min(ε_1, δ) / 2 < δ`, closing the proof with zero added hypotheses.
2. In `\label{sec:proof:ex:localPLconnected}` (`appendix.tex:195, 207`), `μ_y = 4 / e` satisfies
   `\label{assum:localPL}` directly without a factor `2`, whereas `2 μ_y` written on line 207 fails
   at `(2, 2)` (`expLocalPLFn_proof_factor_two_discrepancy`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_12045

open Filter Set Topology
open scoped Gradient NNReal RealInnerProductSpace

/-! ### Joint gradient and local Lipschitz equivalence with the total Fréchet derivative -/

section JointGradient

variable {nx ny : ℕ}

/-- Joint gradient $\nabla f(x, y) = (\nabla_x f(x, y), \nabla_y f(x, y))$ of a minimax objective
`f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ`. -/
def jointGrad (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ)
    (p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)) :
    EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) :=
  (gradX f p.1 p.2, gradY f p.1 p.2)

/-- Definitional equality for `jointGrad`. -/
theorem jointGrad_def (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ)
    (p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)) :
    jointGrad f p = (gradX f p.1 p.2, gradY f p.1 p.2) := by rfl
@[simp] theorem jointGrad_apply (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ)
    (p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)) :
    jointGrad f p = (gradX f p.1 p.2, gradY f p.1 p.2) := by rfl

private lemma dist_jointGrad_le_dist_fderiv
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ}
    {p q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)}
    (hp : DifferentiableAt ℝ f p) (hq : DifferentiableAt ℝ f q) :
    dist (jointGrad f p) (jointGrad f q) ≤ dist (fderiv ℝ f p) (fderiv ℝ f q) := by
  rw [dist_eq_norm, dist_eq_norm, jointGrad_apply, jointGrad_apply]
  refine max_le ?_ ?_
  · set u : EuclideanSpace ℝ (Fin nx) := gradX f p.1 p.2 - gradX f q.1 q.2
    change ‖u‖ ≤ ‖fderiv ℝ f p - fderiv ℝ f q‖
    rcases eq_or_ne u 0 with hu | hu
    · rw [hu, norm_zero]; exact norm_nonneg _
    · have happ : (fderiv ℝ f p - fderiv ℝ f q) (u, 0) = ‖u‖ ^ 2 := by
        simp only [sub_apply, fderiv_prod_eq_inner_grad hp, fderiv_prod_eq_inner_grad hq,
          inner_zero_right, add_zero, ← inner_sub_left]
        exact real_inner_self_eq_norm_sq u
      have hbound := (fderiv ℝ f p - fderiv ℝ f q).le_opNorm (u, (0 : EuclideanSpace ℝ (Fin ny)))
      have hnorm_pair : ‖(u, (0 : EuclideanSpace ℝ (Fin ny)))‖ = ‖u‖ := by simp [Prod.norm_def]
      rw [happ, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hnorm_pair] at hbound
      nlinarith [norm_pos_iff.mpr hu]
  · set v : EuclideanSpace ℝ (Fin ny) := gradY f p.1 p.2 - gradY f q.1 q.2
    change ‖v‖ ≤ ‖fderiv ℝ f p - fderiv ℝ f q‖
    rcases eq_or_ne v 0 with hv | hv
    · rw [hv, norm_zero]; exact norm_nonneg _
    · have happ : (fderiv ℝ f p - fderiv ℝ f q) (0, v) = ‖v‖ ^ 2 := by
        simp only [sub_apply, fderiv_prod_eq_inner_grad hp, fderiv_prod_eq_inner_grad hq,
          inner_zero_right, zero_add, ← inner_sub_left]
        exact real_inner_self_eq_norm_sq v
      have hbound := (fderiv ℝ f p - fderiv ℝ f q).le_opNorm ((0 : EuclideanSpace ℝ (Fin nx)), v)
      have hnorm_pair : ‖((0 : EuclideanSpace ℝ (Fin nx)), v)‖ = ‖v‖ := by simp [Prod.norm_def]
      rw [happ, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hnorm_pair] at hbound
      nlinarith [norm_pos_iff.mpr hv]

private lemma dist_fderiv_le_two_mul_dist_jointGrad
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ}
    {p q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)}
    (hp : DifferentiableAt ℝ f p) (hq : DifferentiableAt ℝ f q) :
    dist (fderiv ℝ f p) (fderiv ℝ f q) ≤ 2 * dist (jointGrad f p) (jointGrad f q) := by
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨u, v⟩ ↦ ?_
  simp only [sub_apply, fderiv_prod_eq_inner_grad hp, fderiv_prod_eq_inner_grad hq]
  have hrew : inner ℝ (gradX f p.1 p.2) u + inner ℝ (gradY f p.1 p.2) v -
      (inner ℝ (gradX f q.1 q.2) u + inner ℝ (gradY f q.1 q.2) v) =
      inner ℝ (gradX f p.1 p.2 - gradX f q.1 q.2) u +
        inner ℝ (gradY f p.1 p.2 - gradY f q.1 q.2) v := by
    rw [inner_sub_left, inner_sub_left]; ring
  rw [hrew, Real.norm_eq_abs]
  have hgx : ‖gradX f p.1 p.2 - gradX f q.1 q.2‖ ≤ ‖jointGrad f p - jointGrad f q‖ :=
    le_max_left _ _
  have hgy : ‖gradY f p.1 p.2 - gradY f q.1 q.2‖ ≤ ‖jointGrad f p - jointGrad f q‖ :=
    le_max_right _ _
  calc
    |inner ℝ (gradX f p.1 p.2 - gradX f q.1 q.2) u +
        inner ℝ (gradY f p.1 p.2 - gradY f q.1 q.2) v|
      ≤ ‖gradX f p.1 p.2 - gradX f q.1 q.2‖ * ‖u‖ +
          ‖gradY f p.1 p.2 - gradY f q.1 q.2‖ * ‖v‖ :=
        (abs_add_le _ _).trans
          (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
    _ ≤ ‖jointGrad f p - jointGrad f q‖ * ‖(u, v)‖ +
          ‖jointGrad f p - jointGrad f q‖ * ‖(u, v)‖ :=
        add_le_add (mul_le_mul hgx (le_max_left _ _) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hgy (le_max_right _ _) (norm_nonneg _) (norm_nonneg _))
    _ = 2 * ‖jointGrad f p - jointGrad f q‖ * ‖(u, v)‖ := by ring

/-- For a differentiable function `f`, local Lipschitz continuity of `jointGrad f` at `p` is
equivalent to local Lipschitz continuity of the total Fréchet derivative `fderiv ℝ f` at `p`. -/
theorem exists_lipschitzOnWith_jointGrad_iff_fderiv
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : Differentiable ℝ f)
    (p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)) :
    (∃ S : ℝ≥0, ∃ N ∈ 𝓝 p, LipschitzOnWith S (jointGrad f) N) ↔
      ∃ L : ℝ≥0, ∃ N ∈ 𝓝 p, LipschitzOnWith L (fderiv ℝ f) N := by
  refine ⟨fun ⟨S, N, hN, hlip⟩ ↦ ⟨2 * S, N, hN, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
    (dist_fderiv_le_two_mul_dist_jointGrad (hf x) (hf y)).trans
      ((mul_le_mul_of_nonneg_left (hlip.dist_le_mul x hx y hy) zero_le_two).trans_eq
        (by push_cast; ring))⟩,
    fun ⟨L, N, hN, hlip⟩ ↦ ⟨L, N, hN, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
      (dist_jointGrad_le_dist_fderiv (hf x) (hf y)).trans (hlip.dist_le_mul x hx y hy)⟩⟩

end JointGradient

/-! ### Duality helpers via coordinate swap and negation -/

section SwapNegHelpers

private def swapNegH {E₁ E₂ : Type*} (f : E₁ × E₂ → ℝ) (p : E₂ × E₁) : ℝ := -f p.swap
private lemma bestResponseY_swapNegH {E₁ E₂ : Type*} (f : E₁ × E₂ → ℝ) :
    bestResponseY (swapNegH f) = bestResponseX f := by
  ext y x; simp only [mem_bestResponseY_iff, mem_bestResponseX_iff, swapNegH, Prod.swap_prod_mk,
    isMaxOn_iff, isMinOn_iff, neg_le_neg_iff]
private lemma bestResponseX_swapNegH {E₁ E₂ : Type*} (f : E₁ × E₂ → ℝ) :
    bestResponseX (swapNegH f) = bestResponseY f := by
  ext x y; simp only [mem_bestResponseX_iff, mem_bestResponseY_iff, swapNegH, Prod.swap_prod_mk,
    isMinOn_iff, isMaxOn_iff, neg_le_neg_iff]
private lemma primalObj_swapNegH {E₁ E₂ : Type*} (f : E₁ × E₂ → ℝ) (y : E₂) :
    primalObj (swapNegH f) y = -dualObj f y := by
  rw [primalObj_apply, dualObj_apply, ← Real.sSup_neg]; congr 1; ext r
  simp only [Set.mem_range, swapNegH, Prod.swap_prod_mk, Set.mem_neg, neg_eq_iff_eq_neg]
private lemma dualObj_swapNegH {E₁ E₂ : Type*} (f : E₁ × E₂ → ℝ) (x : E₁) :
    dualObj (swapNegH f) x = -primalObj f x := by
  have h1 := primalObj_swapNegH (swapNegH f) x
  have h2 : swapNegH (swapNegH f) = f := by ext ⟨u, v⟩; simp [swapNegH]
  rw [h2] at h1; linarith
private lemma primalOptSet_swapNegH {E₁ E₂ : Type*} (f : E₁ × E₂ → ℝ) :
    primalOptSet (swapNegH f) = dualOptSet f := by
  ext y; simp only [mem_primalOptSet_iff, mem_dualOptSet_iff, isMinOn_iff, isMaxOn_iff,
    primalObj_swapNegH, neg_le_neg_iff]
private lemma dualOptSet_swapNegH {E₁ E₂ : Type*} (f : E₁ × E₂ → ℝ) :
    dualOptSet (swapNegH f) = primalOptSet f := by
  ext x; simp only [mem_dualOptSet_iff, mem_primalOptSet_iff, isMaxOn_iff, isMinOn_iff,
    dualObj_swapNegH, neg_le_neg_iff]
private lemma mem_minimaxSet_swapNegH_iff {E₁ E₂ : Type*} {f : E₁ × E₂ → ℝ} {y : E₂} {x : E₁} :
    (y, x) ∈ minimaxSet (swapNegH f) ↔ (x, y) ∈ maximinSet f := by
  simp only [mem_minimaxSet_iff, isMinimaxPoint_iff, bestResponseY_swapNegH, primalOptSet_swapNegH,
    mem_maximinSet_iff, isMaximinPoint_iff]
private lemma mem_maximinSet_swapNegH_iff {E₁ E₂ : Type*} {f : E₁ × E₂ → ℝ} {y : E₂} {x : E₁} :
    (y, x) ∈ maximinSet (swapNegH f) ↔ (x, y) ∈ minimaxSet f := by
  simp only [mem_maximinSet_iff, isMaximinPoint_iff, bestResponseX_swapNegH, dualOptSet_swapNegH,
    mem_minimaxSet_iff, isMinimaxPoint_iff]
private lemma mem_saddleSet_swapNegH_iff {E₁ E₂ : Type*} {f : E₁ × E₂ → ℝ} {y : E₂} {x : E₁} :
    (y, x) ∈ saddleSet (swapNegH f) ↔ (x, y) ∈ saddleSet f := by
  rw [mem_saddleSet_iff_le, mem_saddleSet_iff_le]
  refine ⟨fun h x' y' ↦ ?_, fun h y' x' ↦ ?_⟩
  · have h1 := h y' x'
    simp only [swapNegH, Prod.swap_prod_mk] at h1; exact ⟨by linarith, by linarith⟩
  · have h1 := h x' y'
    simp only [swapNegH, Prod.swap_prod_mk]; exact ⟨by linarith, by linarith⟩
private lemma dx_swapNegH {nx ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ)
    (y : EuclideanSpace ℝ (Fin ny)) (x : EuclideanSpace ℝ (Fin nx)) :
    dx (swapNegH f) y x = -dy f x y := by
  rw [dx_def, dy_def]; exact (fderiv_neg : fderiv ℝ (-(fun y' ↦ f (x, y'))) y = _)
private lemma dy_swapNegH {nx ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ)
    (y : EuclideanSpace ℝ (Fin ny)) (x : EuclideanSpace ℝ (Fin nx)) :
    dy (swapNegH f) y x = -dx f x y := by
  rw [dy_def, dx_def]; exact (fderiv_neg : fderiv ℝ (-(fun x' ↦ f (x', y))) x = _)
private lemma gradX_swapNegH {nx ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ)
    (y : EuclideanSpace ℝ (Fin ny)) (x : EuclideanSpace ℝ (Fin nx)) :
    gradX (swapNegH f) y x = -gradY f x y := by
  rw [gradX_def, gradY_def, gradient, gradient, ← dx_def, ← dy_def, dx_swapNegH, map_neg]
private lemma gradY_swapNegH {nx ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ)
    (y : EuclideanSpace ℝ (Fin ny)) (x : EuclideanSpace ℝ (Fin nx)) :
    gradY (swapNegH f) y x = -gradX f x y := by
  rw [gradY_def, gradX_def, gradient, gradient, ← dy_def, ← dx_def, dy_swapNegH, map_neg]
private lemma jointGrad_swapNegH {nx ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ)
    (y : EuclideanSpace ℝ (Fin ny)) (x : EuclideanSpace ℝ (Fin nx)) :
    jointGrad (swapNegH f) (y, x) = -(jointGrad f (x, y)).swap := by
  rw [jointGrad_apply, jointGrad_apply, gradX_swapNegH, gradY_swapNegH]; rfl
private lemma lipschitzOnWith_jointGrad_swapNegH {nx ny : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin nx)} {yBar : EuclideanSpace ℝ (Fin ny)}
    (hlip : ∃ S : ℝ≥0, ∃ N ∈ 𝓝 (xBar, yBar), LipschitzOnWith S (jointGrad f) N) :
    ∃ S : ℝ≥0, ∃ N ∈ 𝓝 (yBar, xBar), LipschitzOnWith S (jointGrad (swapNegH f)) N := by
  obtain ⟨S, N, hN, hSN⟩ := hlip
  have hswap : ∀ u v : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny),
      dist u.swap v.swap = dist u v := fun ⟨a, b⟩ ⟨c, d⟩ ↦ by simp [Prod.dist_eq, max_comm]
  refine ⟨S, Prod.swap ⁻¹' N, continuous_swap.continuousAt.preimage_mem_nhds hN,
    LipschitzOnWith.of_dist_le_mul fun ⟨y₁, x₁⟩ h₁ ⟨y₂, x₂⟩ h₂ ↦ ?_⟩
  rw [jointGrad_swapNegH, jointGrad_swapNegH, dist_neg_neg, hswap]
  exact (hSN.dist_le_mul (x₁, y₁) h₁ (x₂, y₂) h₂).trans_eq (by simp [Prod.dist_eq, max_comm])

private lemma invexIncaveMinimax_swapNegH {nx ny : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ}
    (hf : InvexIncaveMinimax f) : InvexIncaveMinimax (swapNegH f) := by
  rw [invexIncaveMinimax_iff]
  refine ⟨(hf.contDiff.comp (contDiff_snd.prodMk contDiff_fst)).neg, fun y ↦ ⟨?_, ?_⟩,
    fun x ↦ ⟨VariationalAnalysis.isDiffIncave_iff_isDiffInvex_neg.mp (hf.isDiffIncave_y x),
      VariationalAnalysis.decreasingAtInfinity_iff_increasingAtInfinity_neg.mp
        (hf.decreasingAtInfinity_y x)⟩⟩
  · have hfn : (-fun x' ↦ swapNegH f (y, x')) = fun x' ↦ f (x', y) := by ext; simp [swapNegH]
    rw [VariationalAnalysis.isDiffIncave_iff_isDiffInvex_neg, hfn]; exact hf.isDiffInvex_x y
  · have hfn : (-fun x' ↦ swapNegH f (y, x')) = fun x' ↦ f (x', y) := by ext; simp [swapNegH]
    rw [VariationalAnalysis.decreasingAtInfinity_iff_increasingAtInfinity_neg, hfn]
    exact hf.increasingAtInfinity_x y

end SwapNegHelpers

/-! ### Envelope differentiability and connectedness under local inner Hölder continuity -/

section HolderConnectedness

variable {nx ny : ℕ}

/-- **Primal envelope differentiability under local inner Hölder continuity**: if `f` is $C^1$,
`1 / 2 < αx`, `bestResponseY f` is locally inner `αx`-Hölder continuous at `(xBar, yBar)`, and
`jointGrad f` is locally Lipschitz at `(xBar, yBar)`, then `primalObj f` has Fréchet derivative
`dx f xBar yBar` at `xBar`. -/
theorem hasFDerivAt_primalObj_of_isLocallyInnerHolderAt
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : ContDiff ℝ 1 f)
    {αx : ℝ} (hαx : 1 / 2 < αx)
    {xBar : EuclideanSpace ℝ (Fin nx)} {yBar : EuclideanSpace ℝ (Fin ny)}
    (hhold : IsLocallyInnerHolderAt (bestResponseY f) αx xBar yBar)
    (hlip : ∃ S : ℝ≥0, ∃ N ∈ 𝓝 (xBar, yBar), LipschitzOnWith S (jointGrad f) N) :
    HasFDerivAt (primalObj f) (dx f xBar yBar) xBar := by
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  obtain ⟨hyBar, κ, _, N₁, hN₁, hbound⟩ := isLocallyInnerHolderAt_iff.mp hhold
  obtain ⟨L, N₂, hN₂, hlipF⟩ :=
    (exists_lipschitzOnWith_jointGrad_iff_fderiv hf_diff (xBar, yBar)).mp hlip
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp hN₁
  obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp hN₂
  have hα_pos : 0 < αx := by linarith
  have hexp_pos : 0 < 2 * αx - 1 := by linarith
  have hdy0 : dy f xBar yBar = 0 :=
    dy_eq_zero_iff_gradY_eq_zero.mpr (gradY_eq_zero_of_mem_bestResponseY hyBar)
  have hFxBar : primalObj f xBar = f (xBar, yBar) := primalObj_eq_of_mem_bestResponseY hyBar
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc_pos
  have hκ1_pos : 0 < κ + 1 := by linarith
  have hL1_pos : 0 < (L : ℝ) + 1 := by positivity
  let η₁ : ℝ := (r₂ / (κ + 1)) ^ (1 / αx)
  let c' : ℝ := c / (2 * ((L : ℝ) + 1))
  have hc'_pos : 0 < c' := div_pos hc_pos (by positivity)
  let η₂ : ℝ := (c' / (κ + 1) ^ 2) ^ (1 / (2 * αx - 1))
  let δ : ℝ := min (min r₁ r₂) (min η₁ (min c' η₂))
  have hδ_pos : 0 < δ := lt_min (lt_min hr₁_pos hr₂_pos)
    (lt_min (Real.rpow_pos_of_pos (div_pos hr₂_pos hκ1_pos) _)
      (lt_min hc'_pos (Real.rpow_pos_of_pos (div_pos hc'_pos (sq_pos_of_pos hκ1_pos)) _)))
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin nx)) hδ_pos] with h hh_ball
  rw [Metric.mem_ball, dist_zero_right] at hh_ball
  rcases eq_or_ne h 0 with rfl | hh_ne
  · simp
  · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
    have hd_xh : dist (xBar + h) xBar = ‖h‖ := by simp [dist_eq_norm]
    have hh_r₁ : dist (xBar + h) xBar < r₁ :=
      hd_xh ▸ hh_ball.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hh_r₂ : ‖h‖ < r₂ := hh_ball.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hh_η₁ : ‖h‖ < η₁ := hh_ball.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hh_c' : ‖h‖ < c' :=
      hh_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hh_η₂ : ‖h‖ < η₂ :=
      hh_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨hxne, hinf⟩ := hbound (xBar + h) (hr₁_ball hh_r₁)
    rw [hd_xh] at hinf
    obtain ⟨yh, hyh_br, hyh_dist⟩ := (Metric.infDist_lt_iff hxne).mp
      (hinf.trans_lt (mul_lt_mul_of_pos_right (lt_add_one κ) (Real.rpow_pos_of_pos hh_pos αx)))
    have hyh_norm : ‖yh - yBar‖ < (κ + 1) * ‖h‖ ^ αx := by rwa [dist_comm, dist_eq_norm] at hyh_dist
    have hyh_r₂ : ‖yh - yBar‖ < r₂ := by
      have hlt := Real.rpow_lt_rpow hh_pos.le hh_η₁ hα_pos
      dsimp only [η₁] at hlt
      rw [one_div, Real.rpow_inv_rpow (div_pos hr₂_pos hκ1_pos).le hα_pos.ne'] at hlt
      exact hyh_norm.trans ((mul_lt_mul_of_pos_left hlt hκ1_pos).trans_eq
        (mul_div_cancel₀ r₂ hκ1_pos.ne'))
    let q₀ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) := (xBar, yBar)
    let q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) := (xBar + h, yh)
    have hq_sub : q - q₀ = (h, yh - yBar) := by simp [q, q₀]
    have hseg_ball : segment ℝ q₀ q ⊆ Metric.ball q₀ r₂ :=
      (convex_ball q₀ r₂).segment_subset (Metric.mem_ball_self hr₂_pos)
        (by rw [Metric.mem_ball, dist_eq_norm, hq_sub]; exact max_lt hh_r₂ hyh_r₂)
    have hseg_cball : segment ℝ q₀ q ⊆ Metric.closedBall q₀ ‖q - q₀‖ :=
      (convex_closedBall q₀ ‖q - q₀‖).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
        (by rw [Metric.mem_closedBall, dist_eq_norm])
    have hmvt := (convex_segment q₀ q).norm_image_sub_le_of_norm_fderiv_le'
      (𝕜 := ℝ) (f := f) (φ := fderiv ℝ f q₀) (C := (L : ℝ) * ‖q - q₀‖) (fun z _ ↦ hf_diff z)
      (fun z hz ↦ by
        rw [← dist_eq_norm]
        exact (hlipF.dist_le_mul z (hr₂_ball (hseg_ball hz)) q₀
          (hr₂_ball (Metric.mem_ball_self hr₂_pos))).trans
          (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp (hseg_cball hz))
            (NNReal.coe_nonneg L)))
      (left_mem_segment ℝ q₀ q) (right_mem_segment ℝ q₀ q)
    have hfderiv_apply : fderiv ℝ f q₀ (q - q₀) = dx f xBar yBar h := by
      rw [hq_sub, fderiv_prod_apply (hf_diff q₀) h (yh - yBar), hdy0]; simp
    rw [primalObj_eq_of_mem_bestResponseY hyh_br, hFxBar, ← hfderiv_apply]
    have hnorm_sq : ‖q - q₀‖ ^ 2 ≤ ‖h‖ ^ 2 + (κ + 1) ^ 2 * (‖h‖ ^ αx) ^ 2 := by
      rw [hq_sub]
      have hle : ‖(h, yh - yBar)‖ ≤ max ‖h‖ ((κ + 1) * ‖h‖ ^ αx) :=
        max_le (le_max_left _ _) (hyh_norm.le.trans (le_max_right _ _))
      have hmax_sq : (max ‖h‖ ((κ + 1) * ‖h‖ ^ αx)) ^ 2 ≤ ‖h‖ ^ 2 + ((κ + 1) * ‖h‖ ^ αx) ^ 2 := by
        rcases le_total ‖h‖ ((κ + 1) * ‖h‖ ^ αx) with h1 | h1
        · rw [max_eq_right h1]; linarith [sq_nonneg ‖h‖]
        · rw [max_eq_left h1]; linarith [sq_nonneg ((κ + 1) * ‖h‖ ^ αx)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (hmax_sq.trans_eq (by ring))
    have hrpow_factor : (‖h‖ ^ αx) ^ 2 = ‖h‖ * ‖h‖ ^ (2 * αx - 1) := by
      calc
        (‖h‖ ^ αx) ^ 2 = ‖h‖ ^ (2 * αx) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hh_pos.le]; congr 1; ring
        _ = ‖h‖ ^ (1 + (2 * αx - 1)) := by congr 1; ring
        _ = ‖h‖ * ‖h‖ ^ (2 * αx - 1) := by rw [Real.rpow_add hh_pos, Real.rpow_one]
    have hrpow_c' : (κ + 1) ^ 2 * ‖h‖ ^ (2 * αx - 1) < c' := by
      have hlt := Real.rpow_lt_rpow hh_pos.le hh_η₂ hexp_pos
      dsimp only [η₂] at hlt
      rw [one_div, Real.rpow_inv_rpow
        (div_pos hc'_pos (sq_pos_of_pos hκ1_pos)).le hexp_pos.ne'] at hlt
      exact (mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hκ1_pos)).trans_eq
        (mul_div_cancel₀ c' (sq_pos_of_pos hκ1_pos).ne')
    calc
      ‖f q - f q₀ - fderiv ℝ f q₀ (q - q₀)‖ ≤ (L : ℝ) * ‖q - q₀‖ * ‖q - q₀‖ := hmvt
      _ = (L : ℝ) * ‖q - q₀‖ ^ 2 := by ring
      _ ≤ (L : ℝ) * (‖h‖ ^ 2 + (κ + 1) ^ 2 * (‖h‖ ^ αx) ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_sq (NNReal.coe_nonneg L)
      _ = (L : ℝ) * (‖h‖ + (κ + 1) ^ 2 * ‖h‖ ^ (2 * αx - 1)) * ‖h‖ := by rw [hrpow_factor]; ring
      _ ≤ ((L : ℝ) + 1) * (c' + c') * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) (by linarith) (by positivity) hL1_pos.le) hh_pos.le
      _ = c * ‖h‖ := by dsimp only [c']; field_simp; ring

/-- **Primal envelope gradient formula**: under the hypotheses of
`hasFDerivAt_primalObj_of_isLocallyInnerHolderAt`, `∇ (primalObj f) xBar = gradX f xBar yBar`. -/
theorem gradient_primalObj_eq_gradX
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : ContDiff ℝ 1 f)
    {αx : ℝ} (hαx : 1 / 2 < αx)
    {xBar : EuclideanSpace ℝ (Fin nx)} {yBar : EuclideanSpace ℝ (Fin ny)}
    (hhold : IsLocallyInnerHolderAt (bestResponseY f) αx xBar yBar)
    (hlip : ∃ S : ℝ≥0, ∃ N ∈ 𝓝 (xBar, yBar), LipschitzOnWith S (jointGrad f) N) :
    gradient (primalObj f) xBar = gradX f xBar yBar := by
  have hfd := hasFDerivAt_primalObj_of_isLocallyInnerHolderAt hf hαx hhold hlip
  rw [gradient, hfd.fderiv, dx_def, gradX_def, gradient]

/-- **Invariance of `gradX f xBar ·` across Hölder-stable best responses**: if `bestResponseY f`
is locally inner Hölder continuous (`> 1 / 2`) at both `(xBar, y₁)` and `(xBar, y₂)` with locally
Lipschitz `jointGrad f`, then `gradX f xBar y₁ = gradX f xBar y₂`. -/
theorem gradX_eq_of_isLocallyInnerHolderAt
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : ContDiff ℝ 1 f)
    {α₁ α₂ : ℝ} (hα₁ : 1 / 2 < α₁) (hα₂ : 1 / 2 < α₂)
    {xBar : EuclideanSpace ℝ (Fin nx)} {y₁ y₂ : EuclideanSpace ℝ (Fin ny)}
    (hhold₁ : IsLocallyInnerHolderAt (bestResponseY f) α₁ xBar y₁)
    (hhold₂ : IsLocallyInnerHolderAt (bestResponseY f) α₂ xBar y₂)
    (hlip₁ : ∃ S : ℝ≥0, ∃ N ∈ 𝓝 (xBar, y₁), LipschitzOnWith S (jointGrad f) N)
    (hlip₂ : ∃ S : ℝ≥0, ∃ N ∈ 𝓝 (xBar, y₂), LipschitzOnWith S (jointGrad f) N) :
    gradX f xBar y₁ = gradX f xBar y₂ :=
  (gradient_primalObj_eq_gradX hf hα₁ hhold₁ hlip₁).symm.trans
    (gradient_primalObj_eq_gradX hf hα₂ hhold₂ hlip₂)

/-- **Dual envelope differentiability under local inner Hölder continuity**: if `f` is $C^1$,
`1 / 2 < αy`, `bestResponseX f` is locally inner `αy`-Hölder continuous at `(yBar, xBar)`, and
`jointGrad f` is locally Lipschitz at `(xBar, yBar)`, then `dualObj f` has Fréchet derivative
`dy f xBar yBar` at `yBar`. -/
theorem hasFDerivAt_dualObj_of_isLocallyInnerHolderAt
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : ContDiff ℝ 1 f)
    {αy : ℝ} (hαy : 1 / 2 < αy)
    {xBar : EuclideanSpace ℝ (Fin nx)} {yBar : EuclideanSpace ℝ (Fin ny)}
    (hhold : IsLocallyInnerHolderAt (bestResponseX f) αy yBar xBar)
    (hlip : ∃ S : ℝ≥0, ∃ N ∈ 𝓝 (xBar, yBar), LipschitzOnWith S (jointGrad f) N) :
    HasFDerivAt (dualObj f) (dy f xBar yBar) yBar := by
  have hcd_swap : ContDiff ℝ 1 (swapNegH f) := (hf.comp (contDiff_snd.prodMk contDiff_fst)).neg
  have hfd := (hasFDerivAt_primalObj_of_isLocallyInnerHolderAt hcd_swap hαy
    ((bestResponseY_swapNegH f).symm ▸ hhold) (lipschitzOnWith_jointGrad_swapNegH hlip)).neg
  rw [dx_swapNegH, neg_neg] at hfd
  have hdual_eq : dualObj f = -primalObj (swapNegH f) := by
    ext y; rw [Pi.neg_apply, primalObj_swapNegH, neg_neg]
  rwa [hdual_eq]

/-- **Dual envelope gradient formula**: under the hypotheses of
`hasFDerivAt_dualObj_of_isLocallyInnerHolderAt`, `∇ (dualObj f) yBar = gradY f xBar yBar`. -/
theorem gradient_dualObj_eq_gradY
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : ContDiff ℝ 1 f)
    {αy : ℝ} (hαy : 1 / 2 < αy)
    {xBar : EuclideanSpace ℝ (Fin nx)} {yBar : EuclideanSpace ℝ (Fin ny)}
    (hhold : IsLocallyInnerHolderAt (bestResponseX f) αy yBar xBar)
    (hlip : ∃ S : ℝ≥0, ∃ N ∈ 𝓝 (xBar, yBar), LipschitzOnWith S (jointGrad f) N) :
    gradient (dualObj f) yBar = gradY f xBar yBar := by
  have hfd := hasFDerivAt_dualObj_of_isLocallyInnerHolderAt hf hαy hhold hlip
  rw [gradient, hfd.fderiv, dy_def, gradY_def, gradient]

private lemma minimaxSet_subset_saddleSet_of_isLocallyInnerHolderAt
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : InvexIncaveMinimax f)
    {αx : ℝ} (hαx : 1 / 2 < αx)
    (hlip : ∀ p ∈ minimaxSet f, ∃ S : ℝ≥0, ∃ N ∈ 𝓝 p, LipschitzOnWith S (jointGrad f) N)
    (hholdY : ∀ p ∈ minimaxSet f,
      IsLocallyInnerHolderAt (bestResponseY f) αx p.1 p.2) :
    minimaxSet f ⊆ saddleSet f := by
  rintro ⟨xBar, yBar⟩ hp
  obtain ⟨hyBar, hxBar⟩ := isMinimaxPoint_iff.mp (mem_minimaxSet_iff.mp hp)
  have hfd := hasFDerivAt_primalObj_of_isLocallyInnerHolderAt hf.contDiff hαx
    (hholdY (xBar, yBar) hp) (hlip (xBar, yBar) hp)
  have hmin : IsLocalMin (primalObj f) xBar :=
    Eventually.of_forall fun x' ↦ mem_primalOptSet_iff.mp hxBar (Set.mem_univ x')
  exact hf.mem_saddleSet_iff_gradient_eq_zero.mpr
    ⟨dx_eq_zero_iff_gradX_eq_zero.mp (hfd.fderiv.symm.trans hmin.fderiv_eq_zero),
      gradY_eq_zero_of_mem_bestResponseY hyBar⟩

private lemma maximinSet_subset_saddleSet_of_isLocallyInnerHolderAt
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : InvexIncaveMinimax f)
    {αy : ℝ} (hαy : 1 / 2 < αy)
    (hlip : ∀ p ∈ maximinSet f, ∃ S : ℝ≥0, ∃ N ∈ 𝓝 p, LipschitzOnWith S (jointGrad f) N)
    (hholdX : ∀ p ∈ maximinSet f,
      IsLocallyInnerHolderAt (bestResponseX f) αy p.2 p.1) :
    maximinSet f ⊆ saddleSet f := by
  have hsub : minimaxSet (swapNegH f) ⊆ saddleSet (swapNegH f) :=
    minimaxSet_subset_saddleSet_of_isLocallyInnerHolderAt (invexIncaveMinimax_swapNegH hf) hαy
      (fun ⟨y, x⟩ hyx ↦
        lipschitzOnWith_jointGrad_swapNegH (hlip (x, y) (mem_minimaxSet_swapNegH_iff.mp hyx)))
      (fun ⟨y, x⟩ hyx ↦ by
        have hx := mem_minimaxSet_swapNegH_iff.mp hyx
        simpa only [bestResponseY_swapNegH] using hholdX (x, y) hx)
  exact fun ⟨x, y⟩ hxy ↦ mem_saddleSet_swapNegH_iff.mp (hsub (mem_minimaxSet_swapNegH_iff.mpr hxy))

/-- **Connectedness under local inner Hölder continuity**: under `InvexIncaveMinimax f`, if
`jointGrad f` is locally Lipschitz on `minimaxSet f ∪ maximinSet f`, `1 / 2 < αx`, `1 / 2 < αy`,
`bestResponseY f` is locally inner `αx`-Hölder continuous at every `p ∈ minimaxSet f`, and
`bestResponseX f` is locally inner `αy`-Hölder continuous at every `p ∈ maximinSet f`, then
`saddleSet f = minimaxSet f`, `saddleSet f = maximinSet f`, and `saddleSet f` is connected. -/
theorem eq_and_isConnected_of_isLocallyInnerHolderAt
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : InvexIncaveMinimax f)
    (hlip : ∀ p ∈ minimaxSet f ∪ maximinSet f,
      ∃ S : ℝ≥0, ∃ N ∈ 𝓝 p, LipschitzOnWith S (jointGrad f) N)
    {αx αy : ℝ} (hαx : 1 / 2 < αx) (hαy : 1 / 2 < αy)
    (hholdY : ∀ p ∈ minimaxSet f,
      IsLocallyInnerHolderAt (bestResponseY f) αx p.1 p.2)
    (hholdX : ∀ p ∈ maximinSet f,
      IsLocallyInnerHolderAt (bestResponseX f) αy p.2 p.1) :
    saddleSet f = minimaxSet f ∧ saddleSet f = maximinSet f ∧ IsConnected (saddleSet f) := by
  have hsub_min := minimaxSet_subset_saddleSet_of_isLocallyInnerHolderAt hf hαx
    (fun p hp ↦ hlip p (Or.inl hp)) hholdY
  have hsub_max := maximinSet_subset_saddleSet_of_isLocallyInnerHolderAt hf hαy
    (fun p hp ↦ hlip p (Or.inr hp)) hholdX
  have heq_min : saddleSet f = minimaxSet f :=
    Subset.antisymm (hf.saddleSet_eq_inter.subset.trans Set.inter_subset_left) hsub_min
  have heq_max : saddleSet f = maximinSet f :=
    Subset.antisymm (hf.saddleSet_eq_inter.subset.trans Set.inter_subset_right) hsub_max
  have hunion_eq : minimaxSet f ∪ maximinSet f = saddleSet f := by
    rw [← heq_min, ← heq_max, Set.union_self]
  exact ⟨heq_min, heq_max, hunion_eq ▸
    isConnected_minimaxSet_union_maximinSet hf (hf.minimaxSet_nonempty.mono hsub_min)⟩

end HolderConnectedness

/-! ### Semicontinuity, local $\alpha$-PL and growth assumption, and connectedness -/

section LocalPLConnectedness

variable {nx ny : ℕ}

/-- Under `InvexIncaveMinimax f`, `bestResponseY f` is upper hemicontinuous. -/
theorem InvexIncaveMinimax.upperHemicontinuous_bestResponseY
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : InvexIncaveMinimax f) :
    UpperHemicontinuous (bestResponseY f) := by
  rw [upperHemicontinuous_iff]; intro xBar
  let K : Set (EuclideanSpace ℝ (Fin ny)) := bestResponseY f xBar
  have hK_comp : IsCompact K := hf.isCompact_bestResponseY xBar
  obtain ⟨yBar, hyBar⟩ := hf.bestResponseY_nonempty xBar
  rw [upperHemicontinuousAt_iff_thickening hK_comp]
  intro ε hε
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε
  have hr_lt : r < ε := half_lt_self hε
  let S : Set (EuclideanSpace ℝ (Fin ny)) := {y | Metric.infDist y K = r}
  have hS_comp : IsCompact S := by
    obtain ⟨R, hKR⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin ny))
    refine (isCompact_closedBall 0 (R + ε)).of_isClosed_subset
      (isClosed_singleton.preimage (Metric.continuous_infDist_pt K)) fun y hy ↦ ?_
    obtain ⟨z, hzK, hyz⟩ := (Metric.infDist_lt_iff ⟨yBar, hyBar⟩).mp (hy.symm ▸ hr_lt)
    have hzR : dist z 0 ≤ R := by simpa [Metric.mem_closedBall] using hKR hzK
    rw [Metric.mem_closedBall]; exact (dist_triangle y z 0).trans (by linarith)
  obtain ⟨c₁, hc₁, hS_bound⟩ : ∃ c₁ > 0, ∀ y ∈ S, f (xBar, y) ≤ f (xBar, yBar) - c₁ := by
    rcases Set.eq_empty_or_nonempty S with hS_emp | hS_ne
    · exact ⟨1, zero_lt_one, fun y hy ↦ (hS_emp ▸ hy).elim⟩
    · obtain ⟨s₀, hs₀S, hs₀_max⟩ :=
        hS_comp.exists_isMaxOn hS_ne (hf.contDiff_y xBar).continuous.continuousOn
      have hs₀_notK : s₀ ∉ K := fun hs₀K ↦ by
        linarith [Metric.infDist_zero_of_mem hs₀K, show Metric.infDist s₀ K = r from hs₀S]
      have hlt : f (xBar, s₀) < f (xBar, yBar) := lt_of_not_ge fun hle ↦ hs₀_notK
        (mem_bestResponseY_iff.mpr fun z _ ↦ (mem_bestResponseY_iff.mp hyBar trivial).trans hle)
      exact ⟨f (xBar, yBar) - f (xBar, s₀), sub_pos.mpr hlt,
        fun y hyS ↦ by linarith [show f (xBar, y) ≤ f (xBar, s₀) from hs₀_max hyS]⟩
  have hf_uncurry : Continuous (Function.uncurry (fun x y ↦ f (x, y))) :=
    hf.contDiff.continuous.comp (continuous_fst.prodMk continuous_snd)
  obtain ⟨δ, hδ, hunif⟩ := uniformCont_compact_slice hf_uncurry
    (hS_comp.union (isCompact_singleton (x := yBar))) xBar (div_pos hc₁ (by norm_num : (0 : ℝ) < 3))
  refine ⟨δ, hδ, fun x hx y hy ↦ ?_⟩
  rw [Metric.mem_thickening_iff_infDist_lt ⟨yBar, hyBar⟩]
  by_contra! hy_ge
  let L : Set (EuclideanSpace ℝ (Fin ny)) := {z | f (x, yBar) ≤ f (x, z)}
  have himg_pre : IsPreconnected ((fun z ↦ Metric.infDist z K) '' L) :=
    (isPreconnected_superlevel_of_isDiffIncave (hf.contDiff_y x)
      (hf.isDiffIncave_y x) (hf.decreasingAtInfinity_y x) (f (x, yBar))).image _
      (Metric.continuous_infDist_pt K).continuousOn
  obtain ⟨z, hzL, hz_eq⟩ := himg_pre.Icc_subset
    ⟨yBar, show f (x, yBar) ≤ f (x, yBar) from le_rfl, Metric.infDist_zero_of_mem hyBar⟩
    ⟨y, mem_bestResponseY_iff.mp hy (Set.mem_univ yBar), rfl⟩ ⟨hr_pos.le, hr_lt.le.trans hy_ge⟩
  dsimp only at hz_eq
  have h1 := (abs_lt.mp (hunif z (Or.inl hz_eq) x hx)).2
  have h2 := (abs_lt.mp (hunif yBar (Or.inr rfl) x hx)).1
  linarith [hS_bound z hz_eq, show f (x, yBar) ≤ f (x, z) from hzL]

/-- Under `InvexIncaveMinimax f`, `bestResponseX f` is upper hemicontinuous. -/
theorem InvexIncaveMinimax.upperHemicontinuous_bestResponseX
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : InvexIncaveMinimax f) :
    UpperHemicontinuous (bestResponseX f) :=
  bestResponseY_swapNegH f ▸ (invexIncaveMinimax_swapNegH hf).upperHemicontinuous_bestResponseY

/-- Euclidean `α`-growth condition: a $C^1$ function `g : EuclideanSpace ℝ (Fin n) → ℝ` satisfies
`HasGrowthCondition g α η` if it satisfies `Optimization.HasAlphaGrowth g α η`. -/
def HasGrowthCondition {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (α η : ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ Optimization.HasAlphaGrowth g α η

/-- Definitional equality for `HasGrowthCondition`. -/
theorem hasGrowthCondition_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (α η : ℝ) :
    HasGrowthCondition g α η = (ContDiff ℝ 1 g ∧ Optimization.HasAlphaGrowth g α η) := by rfl

@[simp] theorem hasGrowthCondition_iff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {α η : ℝ} :
    HasGrowthCondition g α η ↔ ContDiff ℝ 1 g ∧ Optimization.HasAlphaGrowth g α η := by rfl

/-- Explicit distance-to-minimizers expansion of `HasGrowthCondition`. -/
theorem hasGrowthCondition_iff_infDist {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {α η : ℝ} :
    HasGrowthCondition g α η ↔
      ContDiff ℝ 1 g ∧ 0 < α ∧ 0 < η ∧ (∃ xMin, IsMinOn g Set.univ xMin) ∧
        ∀ x, η * Metric.infDist x {z | IsMinOn g Set.univ z} ^ α ≤ g x - sInf (Set.range g) := by
  rw [hasGrowthCondition_iff, Optimization.hasAlphaGrowth_iff]

/-- **Local $\alpha$-PL and $\frac{\alpha}{\alpha - 1}$-growth minimax assumption**: `f` is $C^1$,
`jointGrad f` is locally Lipschitz on `minimaxSet f ∪ maximinSet f`, `3 / 2 < αx`, `0 < ηx`,
`0 < μx`, `3 / 2 < αy`, `0 < ηy`, `0 < μy`, and local `(α / (α - 1))`-growth and `α`-PL hold
uniformly on thickenings of `bestResponseY f x'` around `primalOptSet f` and of
`bestResponseX f y'` around `dualOptSet f`. -/
def LocalPLAndGrowthMinimax (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ)
    (αx ηx μx αy ηy μy : ℝ) : Prop :=
  ContDiff ℝ 1 f ∧
    (∀ p ∈ minimaxSet f ∪ maximinSet f,
      ∃ S : ℝ≥0, ∃ N ∈ 𝓝 p, LipschitzOnWith S (jointGrad f) N) ∧
    3 / 2 < αx ∧ 0 < ηx ∧ 0 < μx ∧
    (∀ xBar ∈ primalOptSet f, ∃ Nx ∈ 𝓝 xBar, ∃ δx > 0,
      ∀ x' ∈ Nx, ∀ y' ∈ Metric.thickening δx (bestResponseY f x'),
        ηx * Metric.infDist y' (bestResponseY f x') ^ (αx / (αx - 1)) ≤
          primalObj f x' - f (x', y') ∧
        μx * (primalObj f x' - f (x', y')) ≤ ‖gradY f x' y'‖ ^ αx) ∧
    3 / 2 < αy ∧ 0 < ηy ∧ 0 < μy ∧
    (∀ yBar ∈ dualOptSet f, ∃ Ny ∈ 𝓝 yBar, ∃ δy > 0,
      ∀ y' ∈ Ny, ∀ x' ∈ Metric.thickening δy (bestResponseX f y'),
        ηy * Metric.infDist x' (bestResponseX f y') ^ (αy / (αy - 1)) ≤
          f (x', y') - dualObj f y' ∧
        μy * (f (x', y') - dualObj f y') ≤ ‖gradX f x' y'‖ ^ αy)

/-- Definitional equality for `LocalPLAndGrowthMinimax`. -/
theorem localPLAndGrowthMinimax_def
    (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ) (αx ηx μx αy ηy μy : ℝ) :
    LocalPLAndGrowthMinimax f αx ηx μx αy ηy μy =
      (ContDiff ℝ 1 f ∧
        (∀ p ∈ minimaxSet f ∪ maximinSet f,
          ∃ S : ℝ≥0, ∃ N ∈ 𝓝 p, LipschitzOnWith S (jointGrad f) N) ∧
        3 / 2 < αx ∧ 0 < ηx ∧ 0 < μx ∧
        (∀ xBar ∈ primalOptSet f, ∃ Nx ∈ 𝓝 xBar, ∃ δx > 0,
          ∀ x' ∈ Nx, ∀ y' ∈ Metric.thickening δx (bestResponseY f x'),
            ηx * Metric.infDist y' (bestResponseY f x') ^ (αx / (αx - 1)) ≤
              primalObj f x' - f (x', y') ∧
            μx * (primalObj f x' - f (x', y')) ≤ ‖gradY f x' y'‖ ^ αx) ∧
        3 / 2 < αy ∧ 0 < ηy ∧ 0 < μy ∧
        (∀ yBar ∈ dualOptSet f, ∃ Ny ∈ 𝓝 yBar, ∃ δy > 0,
          ∀ y' ∈ Ny, ∀ x' ∈ Metric.thickening δy (bestResponseX f y'),
            ηy * Metric.infDist x' (bestResponseX f y') ^ (αy / (αy - 1)) ≤
              f (x', y') - dualObj f y' ∧
            μy * (f (x', y') - dualObj f y') ≤ ‖gradX f x' y'‖ ^ αy)) := by rfl

@[simp] theorem localPLAndGrowthMinimax_iff
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} {αx ηx μx αy ηy μy : ℝ} :
    LocalPLAndGrowthMinimax f αx ηx μx αy ηy μy ↔
      ContDiff ℝ 1 f ∧
        (∀ p ∈ minimaxSet f ∪ maximinSet f,
          ∃ S : ℝ≥0, ∃ N ∈ 𝓝 p, LipschitzOnWith S (jointGrad f) N) ∧
        3 / 2 < αx ∧ 0 < ηx ∧ 0 < μx ∧
        (∀ xBar ∈ primalOptSet f, ∃ Nx ∈ 𝓝 xBar, ∃ δx > 0,
          ∀ x' ∈ Nx, ∀ y' ∈ Metric.thickening δx (bestResponseY f x'),
            ηx * Metric.infDist y' (bestResponseY f x') ^ (αx / (αx - 1)) ≤
              primalObj f x' - f (x', y') ∧
            μx * (primalObj f x' - f (x', y')) ≤ ‖gradY f x' y'‖ ^ αx) ∧
        3 / 2 < αy ∧ 0 < ηy ∧ 0 < μy ∧
        (∀ yBar ∈ dualOptSet f, ∃ Ny ∈ 𝓝 yBar, ∃ δy > 0,
          ∀ y' ∈ Ny, ∀ x' ∈ Metric.thickening δy (bestResponseX f y'),
            ηy * Metric.infDist x' (bestResponseX f y') ^ (αy / (αy - 1)) ≤
              f (x', y') - dualObj f y' ∧
            μy * (f (x', y') - dualObj f y') ≤ ‖gradX f x' y'‖ ^ αy) := by rfl

private lemma localPLAndGrowthMinimax_swapNegH
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} {αx ηx μx αy ηy μy : ℝ}
    (hlocal : LocalPLAndGrowthMinimax f αx ηx μx αy ηy μy) :
    LocalPLAndGrowthMinimax (swapNegH f) αy ηy μy αx ηx μx := by
  obtain ⟨hcd, hlip, hαx, hηx, hμx, hxCond, hαy, hηy, hμy, hyCond⟩ :=
    localPLAndGrowthMinimax_iff.mp hlocal
  rw [localPLAndGrowthMinimax_iff]
  refine ⟨(hcd.comp (contDiff_snd.prodMk contDiff_fst)).neg, fun ⟨y, x⟩ hp ↦ ?_,
    hαy, hηy, hμy, fun yBar hyBar ↦ ?_, hαx, hηx, hμx, fun xBar hxBar ↦ ?_⟩
  · exact lipschitzOnWith_jointGrad_swapNegH (hlip (x, y) (hp.elim
      (fun h ↦ Or.inr (mem_minimaxSet_swapNegH_iff.mp h))
      (fun h ↦ Or.inl (mem_maximinSet_swapNegH_iff.mp h))))
  · obtain ⟨Ny, hNy, δy, hδy, hbound⟩ := hyCond yBar (primalOptSet_swapNegH f ▸ hyBar)
    refine ⟨Ny, hNy, δy, hδy, fun y' hy' x' hx' ↦ ?_⟩
    rw [bestResponseY_swapNegH] at hx' ⊢
    obtain ⟨hg, hpl⟩ := hbound y' hy' x' hx'
    rw [primalObj_swapNegH, gradY_swapNegH, norm_neg]
    simp only [swapNegH, Prod.swap_prod_mk]; exact ⟨by linarith, by linarith⟩
  · obtain ⟨Nx, hNx, δx, hδx, hbound⟩ := hxCond xBar (dualOptSet_swapNegH f ▸ hxBar)
    refine ⟨Nx, hNx, δx, hδx, fun x' hx' y' hy' ↦ ?_⟩
    rw [bestResponseX_swapNegH] at hy' ⊢
    obtain ⟨hg, hpl⟩ := hbound x' hx' y' hy'
    rw [dualObj_swapNegH, gradX_swapNegH, norm_neg]
    simp only [swapNegH, Prod.swap_prod_mk]; exact ⟨by linarith, by linarith⟩

/-- **Lower hemicontinuity (inner semicontinuity) of `bestResponseY f` at `primalOptSet f`**:
under `InvexIncaveMinimax f` and `LocalPLAndGrowthMinimax f`, `bestResponseY f` is lower
hemicontinuous at every `xBar ∈ primalOptSet f`. -/
theorem lowerHemicontinuousAt_bestResponseY_of_localPL
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : InvexIncaveMinimax f)
    {αx ηx μx αy ηy μy : ℝ} (hlocal : LocalPLAndGrowthMinimax f αx ηx μx αy ηy μy)
    {xBar : EuclideanSpace ℝ (Fin nx)} (hxBar : xBar ∈ primalOptSet f) :
    LowerHemicontinuousAt (bestResponseY f) xBar := by
  obtain ⟨_, _, _, hηx, _, hxCond, _, _, _, _⟩ := localPLAndGrowthMinimax_iff.mp hlocal
  obtain ⟨Nx, hNx, δx, hδx, hbound⟩ := hxCond xBar hxBar
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.nhds_basis_ball.mem_iff.mp hNx
  have hK₀_comp : IsCompact (bestResponseY f xBar) := hf.isCompact_bestResponseY xBar
  have hK₀_ne : (bestResponseY f xBar).Nonempty := hf.bestResponseY_nonempty xBar
  obtain ⟨R, hKR⟩ := hK₀_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin ny))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := (upperHemicontinuousAt_iff_thickening hK₀_comp).mp
    (upperHemicontinuous_iff.mp hf.upperHemicontinuous_bestResponseY xBar) 1 zero_lt_one
  let K : Set (EuclideanSpace ℝ (Fin ny)) := Metric.closedBall 0 (R + 1)
  have hthick_K : Metric.thickening 1 (bestResponseY f xBar) ⊆ K := fun y hy ↦ by
    obtain ⟨z, hz, hyz⟩ := (Metric.infDist_lt_iff hK₀_ne).mp
      ((Metric.mem_thickening_iff_infDist_lt hK₀_ne).mp hy)
    have hzR : dist z 0 ≤ R := by simpa [Metric.mem_closedBall] using hKR hz
    rw [Metric.mem_closedBall]; exact (dist_triangle y z 0).trans (by linarith)
  have hf_uncurry : Continuous (Function.uncurry (fun x y ↦ f (x, y))) :=
    hf.contDiff.continuous.comp (continuous_fst.prodMk continuous_snd)
  rw [lowerHemicontinuousAt_iff_ball]
  intro yBar hyBar ε₁ hε₁
  let r : ℝ := min ε₁ δx
  have hr_pos : 0 < r := lt_min hε₁ hδx
  let k : ℝ := ηx * (r / 2) ^ (αx / (αx - 1))
  have hk_pos : 0 < k := mul_pos hηx (Real.rpow_pos_of_pos (half_pos hr_pos) _)
  obtain ⟨δ₃, hδ₃, hunif⟩ := uniformCont_compact_slice hf_uncurry
    (isCompact_closedBall 0 (R + 1)) xBar (div_pos hk_pos (by norm_num : (0 : ℝ) < 3))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun x hx ↦ ?_⟩
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hx_Nx : x ∈ Nx :=
    hball₁ (Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _)))
  have hx_δ₂ : x ∈ Metric.ball xBar δ₂ :=
    Metric.mem_ball.mpr
      ((Metric.mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hx_δ₃ : x ∈ Metric.ball xBar δ₃ :=
    Metric.mem_ball.mpr
      ((Metric.mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hinf_ge : ε₁ ≤ Metric.infDist yBar (bestResponseY f x) := by
    rw [Metric.le_infDist (hf.bestResponseY_nonempty x)]
    intro y hy; by_contra! hlt
    have hmem : y ∈ bestResponseY f x ∩ Metric.ball yBar ε₁ :=
      ⟨hy, Metric.mem_ball.mpr (by rwa [dist_comm])⟩
    rw [hdisj] at hmem; exact hmem
  let L : Set (EuclideanSpace ℝ (Fin ny)) := {y | f (x, yBar) ≤ f (x, y)}
  obtain ⟨yx, hyx⟩ := hf.bestResponseY_nonempty x
  have himg_pre : IsPreconnected ((fun y ↦ Metric.infDist y (bestResponseY f x)) '' L) :=
    (isPreconnected_superlevel_of_isDiffIncave (hf.contDiff_y x)
      (hf.isDiffIncave_y x) (hf.decreasingAtInfinity_y x) (f (x, yBar))).image _
      (Metric.continuous_infDist_pt _).continuousOn
  obtain ⟨y', hy'L, hy'_dist⟩ := himg_pre.Icc_subset
    ⟨yx, mem_bestResponseY_iff.mp hyx (Set.mem_univ yBar), Metric.infDist_zero_of_mem hyx⟩
    ⟨yBar, show f (x, yBar) ≤ f (x, yBar) from le_rfl, rfl⟩
    ⟨(half_pos hr_pos).le, (half_le_self hr_pos.le).trans ((min_le_left _ _).trans hinf_ge)⟩
  dsimp only at hy'_dist
  have hy'_thick : y' ∈ Metric.thickening δx (bestResponseY f x) := by
    rw [Metric.mem_thickening_iff_infDist_lt (hf.bestResponseY_nonempty x), hy'_dist]
    exact (half_lt_self hr_pos).trans_le (min_le_right _ _)
  have hgrowth := (hbound x hx_Nx y' hy'_thick).1
  rw [hy'_dist] at hgrowth
  have hk_le : k ≤ primalObj f x - f (x, yBar) := by
    have hy'L' : f (x, yBar) ≤ f (x, y') := hy'L
    dsimp only [k]; linarith
  have hyBar_K : yBar ∈ K := hthick_K (Metric.self_subset_thickening zero_lt_one _ hyBar)
  have h1 := (abs_lt.mp (hunif yx (hthick_K (hball₂ x hx_δ₂ hyx)) x hx_δ₃)).2
  have h2 := (abs_lt.mp (hunif yBar hyBar_K x hx_δ₃)).1
  have h3 : f (xBar, yx) ≤ f (xBar, yBar) := mem_bestResponseY_iff.mp hyBar (Set.mem_univ yx)
  rw [primalObj_eq_of_mem_bestResponseY hyx] at hk_le
  linarith

/-- **Lower hemicontinuity (inner semicontinuity) of `bestResponseX f` at `dualOptSet f`**:
under `InvexIncaveMinimax f` and `LocalPLAndGrowthMinimax f`, `bestResponseX f` is lower
hemicontinuous at every `yBar ∈ dualOptSet f`. -/
theorem lowerHemicontinuousAt_bestResponseX_of_localPL
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : InvexIncaveMinimax f)
    {αx ηx μx αy ηy μy : ℝ} (hlocal : LocalPLAndGrowthMinimax f αx ηx μx αy ηy μy)
    {yBar : EuclideanSpace ℝ (Fin ny)} (hyBar : yBar ∈ dualOptSet f) :
    LowerHemicontinuousAt (bestResponseX f) yBar :=
  bestResponseY_swapNegH f ▸ lowerHemicontinuousAt_bestResponseY_of_localPL
    (invexIncaveMinimax_swapNegH hf) (localPLAndGrowthMinimax_swapNegH hlocal)
    ((primalOptSet_swapNegH f).symm ▸ hyBar)

/-- **Local inner `(αx - 1)`-Hölder continuity of `bestResponseY f` on `minimaxSet f`** under
`InvexIncaveMinimax f` and `LocalPLAndGrowthMinimax f`. -/
theorem isLocallyInnerHolderAt_bestResponseY_of_localPL
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : InvexIncaveMinimax f)
    {αx ηx μx αy ηy μy : ℝ} (hlocal : LocalPLAndGrowthMinimax f αx ηx μx αy ηy μy)
    {p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)} (hp : p ∈ minimaxSet f) :
    IsLocallyInnerHolderAt (bestResponseY f) (αx - 1) p.1 p.2 := by
  rcases p with ⟨xBar, yBar⟩
  obtain ⟨hyBar, hxBar⟩ := isMinimaxPoint_iff.mp (mem_minimaxSet_iff.mp hp)
  obtain ⟨_, hlip, hαx, hηx, hμx, hxCond, _, _, _, _⟩ := localPLAndGrowthMinimax_iff.mp hlocal
  obtain ⟨S, NL, hNL, hlipNL⟩ := hlip (xBar, yBar) (Or.inl hp)
  obtain ⟨Nx, hNx, δx, hδx, hbound⟩ := hxCond xBar hxBar
  have hne_ev : ∀ᶠ x in 𝓝 xBar, (bestResponseY f x).Nonempty :=
    Eventually.of_forall hf.bestResponseY_nonempty
  obtain ⟨δ₀, hδ₀, hball₀⟩ := (lowerHemicontinuousAt_iff_infDist hne_ev).mp
    (lowerHemicontinuousAt_bestResponseY_of_localPL hf hlocal hxBar) yBar hyBar δx hδx
  have hNL_x : (fun x ↦ (x, yBar)) ⁻¹' NL ∈ 𝓝 xBar :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hNL
  have hα_pos : 0 < αx := by linarith
  have hα1_pos : 0 < αx - 1 := by linarith
  let q : ℝ := (αx - 1) / αx
  have hq_pos : 0 < q := div_pos hα1_pos hα_pos
  have hημ_pos : 0 < ηx * μx := mul_pos hηx hμx
  let κ : ℝ := (S : ℝ) ^ (αx - 1) / (ηx * μx) ^ q; rw [isLocallyInnerHolderAt_iff]
  refine ⟨hyBar, κ, div_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg S) _)
    (Real.rpow_pos_of_pos hημ_pos q).le,
    ((fun x ↦ (x, yBar)) ⁻¹' NL) ∩ (Nx ∩ Metric.ball xBar δ₀),
    Filter.inter_mem hNL_x (Filter.inter_mem hNx (Metric.ball_mem_nhds xBar hδ₀)),
    fun x ⟨hxNL, hxNx, hxδ₀⟩ ↦ ⟨hf.bestResponseY_nonempty x, ?_⟩⟩
  have hyBar_thick : yBar ∈ Metric.thickening δx (bestResponseY f x) :=
    (Metric.mem_thickening_iff_infDist_lt (hf.bestResponseY_nonempty x)).mpr (hball₀ x hxδ₀).2
  obtain ⟨hgrowth, hpl⟩ := hbound x hxNx yBar hyBar_thick
  have hgrad_lip : ‖gradY f x yBar‖ ≤ (S : ℝ) * dist x xBar := by
    have h1 : ‖gradY f x yBar‖ = dist (gradY f x yBar) (gradY f xBar yBar) := by
      rw [gradY_eq_zero_of_mem_bestResponseY hyBar, dist_zero_right]
    have h3 := hlipNL.dist_le_mul (x, yBar) hxNL (xBar, yBar) (mem_of_mem_nhds hNL)
    have h4 : dist (x, yBar) (xBar, yBar) = dist x xBar := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact h1.trans_le ((le_max_right _ _).trans (h3.trans_eq (by rw [h4])))
  set d : ℝ := Metric.infDist yBar (bestResponseY f x)
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  have hchain : ηx * μx * d ^ (αx / (αx - 1)) ≤ ((S : ℝ) * dist x xBar) ^ αx :=
    (by ring : ηx * μx * d ^ (αx / (αx - 1)) = μx * (ηx * d ^ (αx / (αx - 1)))).trans_le
      ((mul_le_mul_of_nonneg_left hgrowth hμx.le).trans
        (hpl.trans (Real.rpow_le_rpow (norm_nonneg _) hgrad_lip hα_pos.le)))
  have hdiv : d ^ (αx / (αx - 1)) ≤ ((S : ℝ) * dist x xBar) ^ αx / (ηx * μx) := by
    rw [le_div_iff₀ hημ_pos, mul_comm]; exact hchain
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hd_nn _) hdiv hq_pos.le
  have hlhs : (d ^ (αx / (αx - 1))) ^ q = d := by
    rw [← Real.rpow_mul hd_nn, show αx / (αx - 1) * q = 1 by dsimp only [q]; field_simp,
      Real.rpow_one]
  have hrhs : (((S : ℝ) * dist x xBar) ^ αx / (ηx * μx)) ^ q = κ * dist x xBar ^ (αx - 1) := by
    have hprod_nn : 0 ≤ (S : ℝ) * dist x xBar := mul_nonneg (NNReal.coe_nonneg S) dist_nonneg
    rw [Real.div_rpow (Real.rpow_nonneg hprod_nn _) hημ_pos.le, ← Real.rpow_mul hprod_nn,
      show αx * q = αx - 1 by dsimp only [q]; field_simp,
      Real.mul_rpow (NNReal.coe_nonneg S) dist_nonneg]
    dsimp only [κ]; ring
  rwa [hlhs, hrhs] at hrpow

/-- **Local inner `(αy - 1)`-Hölder continuity of `bestResponseX f` on `maximinSet f`** under
`InvexIncaveMinimax f` and `LocalPLAndGrowthMinimax f`. -/
theorem isLocallyInnerHolderAt_bestResponseX_of_localPL
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : InvexIncaveMinimax f)
    {αx ηx μx αy ηy μy : ℝ} (hlocal : LocalPLAndGrowthMinimax f αx ηx μx αy ηy μy)
    {p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)} (hp : p ∈ maximinSet f) :
    IsLocallyInnerHolderAt (bestResponseX f) (αy - 1) p.2 p.1 := by
  rcases p with ⟨xBar, yBar⟩
  simpa only [bestResponseY_swapNegH] using
    isLocallyInnerHolderAt_bestResponseY_of_localPL (invexIncaveMinimax_swapNegH hf)
      (localPLAndGrowthMinimax_swapNegH hlocal) (mem_minimaxSet_swapNegH_iff.mpr hp)

/-- **Connectedness under local $\alpha$-PL and growth**: under `InvexIncaveMinimax f` and
`LocalPLAndGrowthMinimax f`, `bestResponseY f` is locally inner `(αx - 1)`-Hölder continuous on
`minimaxSet f`, `bestResponseX f` is locally inner `(αy - 1)`-Hölder continuous on `maximinSet f`,
and `saddleSet f = minimaxSet f = maximinSet f` is connected. -/
theorem eq_and_isConnected_of_localPLAndGrowthMinimax
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : InvexIncaveMinimax f)
    {αx ηx μx αy ηy μy : ℝ} (hlocal : LocalPLAndGrowthMinimax f αx ηx μx αy ηy μy) :
    (∀ p ∈ minimaxSet f, IsLocallyInnerHolderAt (bestResponseY f) (αx - 1) p.1 p.2) ∧
      (∀ p ∈ maximinSet f,
        IsLocallyInnerHolderAt (bestResponseX f) (αy - 1) p.2 p.1) ∧
      saddleSet f = minimaxSet f ∧ saddleSet f = maximinSet f ∧ IsConnected (saddleSet f) := by
  obtain ⟨_, hlip, hαx, _, _, _, hαy, _, _, _⟩ := localPLAndGrowthMinimax_iff.mp hlocal
  have hholdY : ∀ p ∈ minimaxSet f,
      IsLocallyInnerHolderAt (bestResponseY f) (αx - 1) p.1 p.2 :=
    fun _ hp ↦ isLocallyInnerHolderAt_bestResponseY_of_localPL hf hlocal hp
  have hholdX : ∀ p ∈ maximinSet f,
      IsLocallyInnerHolderAt (bestResponseX f) (αy - 1) p.2 p.1 :=
    fun _ hp ↦ isLocallyInnerHolderAt_bestResponseX_of_localPL hf hlocal hp
  exact ⟨hholdY, hholdX, eq_and_isConnected_of_isLocallyInnerHolderAt hf hlip
    (by linarith) (by linarith) hholdY hholdX⟩

end LocalPLConnectedness

/-! ### Worked nonconcave local-PL example -/

section ExpLocalPLExample

private def e1Fin1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private lemma norm_e1Fin1_apply (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
private lemma dist_e1Fin1_apply (z w : EuclideanSpace ℝ (Fin 1)) : dist z w = |z 0 - w 0| := by
  rw [dist_eq_norm, norm_e1Fin1_apply]; rfl
private lemma norm_e1Fin1_unit : ‖e1Fin1‖ = 1 := by rw [norm_e1Fin1_apply]; simp [e1Fin1]

private lemma hasGradientAt_fin1 {g : ℝ → ℝ} {g' : ℝ} {z : EuclideanSpace ℝ (Fin 1)}
    (hg : HasDerivAt g g' (z 0)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w 0)) (g' • e1Fin1) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  refine (hg.hasFDerivAt.comp z p0.hasFDerivAt).congr_fderiv ?_
  ext u; rw [InnerProductSpace.toDual_apply_apply, inner_smul_left, PiLp.inner_apply]
  simp [e1Fin1, p0, mul_comm]

private lemma max_abs_sub_one_sq_eq_flatWitness (t : ℝ) :
    max (|t| - 1) 0 ^ 2 = Optimization.flatMinimaTwoPLWitness t := by
  rw [Optimization.flatMinimaTwoPLWitness_apply]
  rcases le_total t 0 with htn | htp
  · rw [abs_of_nonpos htn, max_eq_right (show t - 1 ≤ 0 by linarith)]; ring
  · rw [abs_of_nonneg htp, max_eq_right (show -t - 1 ≤ 0 by linarith)]; ring

private def hingeDeriv (t : ℝ) : ℝ := 2 * max (t - 1) 0 - 2 * max (-t - 1) 0

private lemma hasDerivAt_posPartSqH (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]; exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hx] with t ht; simp [ht.le])
  · simp only [max_self, mul_zero]; rw [hasDerivAt_iff_tendsto_slope_zero]
    refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ⟨ε, hε, fun t ht0 ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    rw [Real.dist_eq, sub_zero, zero_add, smul_eq_mul, max_self, zero_pow two_ne_zero, sub_zero]
    rcases lt_or_gt_of_ne ht0 with htn | htp
    · simp [htn.le, hε]
    · rw [max_eq_left htp.le, sq, inv_mul_cancel_left₀ htp.ne', abs_of_pos htp]
      exact abs_of_pos htp ▸ ht
  · rw [max_eq_left hx.le]; simpa using (hasDerivAt_pow 2 x).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx] with t ht; simp [ht.le])

private lemma hasDerivAt_hingeSq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max (|t| - 1) 0 ^ 2) (hingeDeriv x) x := by
  rw [show (fun t : ℝ ↦ max (|t| - 1) 0 ^ 2) = Optimization.flatMinimaTwoPLWitness from
    funext max_abs_sub_one_sq_eq_flatWitness, hingeDeriv]
  have h1 : HasDerivAt (fun t : ℝ ↦ (max (t - 1) 0) ^ 2) (2 * max (x - 1) 0) x := by
    simpa [Function.comp_def] using HasDerivAt.comp (h := fun t : ℝ ↦ t - 1) x
      (hasDerivAt_posPartSqH (x - 1)) ((hasDerivAt_id x).sub_const 1)
  have h2 : HasDerivAt (fun t : ℝ ↦ (max (-t - 1) 0) ^ 2) (-(2 * max (-x - 1) 0)) x := by
    simpa [Function.comp_def, mul_neg] using HasDerivAt.comp (h := fun t : ℝ ↦ -t - 1) x
      (hasDerivAt_posPartSqH (-x - 1)) ((hasDerivAt_id x).neg.sub_const 1)
  exact (h1.add h2).congr_deriv (by ring)

private lemma abs_hingeDeriv (t : ℝ) : |hingeDeriv t| = 2 * max (|t| - 1) 0 := by
  dsimp only [hingeDeriv]
  rcases le_total t 0 with htn | htp
  · rw [abs_of_nonpos htn, max_eq_right (show t - 1 ≤ 0 by linarith), mul_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]
  · rw [abs_of_nonneg htp, max_eq_right (show -t - 1 ≤ 0 by linarith), mul_zero, sub_zero,
      abs_of_nonneg (by positivity)]
private lemma abs_max_zero_sub_le (u v : ℝ) : |max u 0 - max v 0| ≤ |u - v| :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left v 0, le_abs_self (u - v)])
        (by linarith [le_max_right v 0, abs_nonneg (u - v)])),
      sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left u 0, neg_abs_le (u - v)])
        (by linarith [le_max_right u 0, abs_nonneg (u - v)]))⟩
private lemma abs_hingeDeriv_sub_le (s t : ℝ) : |hingeDeriv s - hingeDeriv t| ≤ 4 * |s - t| := by
  have h1 := abs_max_zero_sub_le (s - 1) (t - 1)
  have h2 := abs_max_zero_sub_le (-s - 1) (-t - 1)
  rw [show s - 1 - (t - 1) = s - t by ring] at h1
  rw [show -s - 1 - (-t - 1) = -(s - t) by ring, abs_neg] at h2
  rw [show hingeDeriv s - hingeDeriv t =
    2 * (max (s - 1) 0 - max (t - 1) 0) - 2 * (max (-s - 1) 0 - max (-t - 1) 0) by
    dsimp only [hingeDeriv]; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos two_pos]; linarith

private lemma infDist_unitIntervalFin1 (z : EuclideanSpace ℝ (Fin 1)) :
    Metric.infDist z {w : EuclideanSpace ℝ (Fin 1) | w 0 ∈ Set.Icc (-1 : ℝ) 1} =
      max (|z 0| - 1) 0 := by
  let I : Set (EuclideanSpace ℝ (Fin 1)) := {w | w 0 ∈ Set.Icc (-1 : ℝ) 1}
  have hI_ne : I.Nonempty := ⟨0, by simp [I]⟩
  rcases lt_or_ge (z 0) (-1) with hlt | hge
  · rw [abs_of_neg (by linarith), max_eq_left (by linarith)]
    refine le_antisymm ?_ (Metric.le_infDist hI_ne |>.mpr fun w hw ↦ ?_)
    · have hm : (-1 : ℝ) • e1Fin1 ∈ I := by simp [I, e1Fin1]
      have hle := Metric.infDist_le_dist_of_mem (x := z) hm
      rw [dist_e1Fin1_apply, show ((-1 : ℝ) • e1Fin1) 0 = -1 by simp [e1Fin1],
        abs_of_neg (by linarith)] at hle
      linarith
    · rw [dist_e1Fin1_apply, abs_of_neg (by linarith [hw.1])]; linarith [hw.1]
  · rcases le_or_gt (z 0) 1 with hle | hgt
    · rw [Metric.infDist_zero_of_mem (⟨hge, hle⟩ : z ∈ I),
        max_eq_right (by linarith [abs_le.mpr ⟨hge, hle⟩])]
    · rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
      refine le_antisymm ?_ (Metric.le_infDist hI_ne |>.mpr fun w hw ↦ ?_)
      · have hm : (1 : ℝ) • e1Fin1 ∈ I := by simp [I, e1Fin1]
        have hle := Metric.infDist_le_dist_of_mem (x := z) hm
        rwa [dist_e1Fin1_apply, show ((1 : ℝ) • e1Fin1) 0 = 1 by simp [e1Fin1],
          abs_of_pos (by linarith)] at hle
      · rw [dist_e1Fin1_apply, abs_of_nonneg (by linarith [hw.2])]; linarith [hw.2]

/-- Worked nonconcave local-PL minimax function:
`f(x, y) = max(|x_0| - 1, 0)^2 * exp(-max(|y_0| - 1, 0)^2) - max(|y_0| - 1, 0)^2`. -/
def expLocalPLFn (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  max (|p.1 0| - 1) 0 ^ 2 * Real.exp (-max (|p.2 0| - 1) 0 ^ 2) - max (|p.2 0| - 1) 0 ^ 2

/-- Definitional equality for `expLocalPLFn`. -/
theorem expLocalPLFn_def (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    expLocalPLFn p =
      max (|p.1 0| - 1) 0 ^ 2 * Real.exp (-max (|p.2 0| - 1) 0 ^ 2) - max (|p.2 0| - 1) 0 ^ 2 := by
  rfl
@[simp] theorem expLocalPLFn_apply (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    expLocalPLFn p =
      max (|p.1 0| - 1) 0 ^ 2 * Real.exp (-max (|p.2 0| - 1) 0 ^ 2) - max (|p.2 0| - 1) 0 ^ 2 := by
  rfl

/-- `expLocalPLFn` is continuously differentiable ($C^1$). -/
theorem contDiff_expLocalPLFn : ContDiff ℝ 1 expLocalPLFn := by
  let P := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hx : ContDiff ℝ 1 (fun p : P ↦ Optimization.flatMinimaTwoPLWitness (p.1 0)) :=
    Optimization.contDiff_flatMinimaTwoPLWitness.comp (p0.contDiff.comp contDiff_fst)
  have hy : ContDiff ℝ 1 (fun p : P ↦ Optimization.flatMinimaTwoPLWitness (p.2 0)) :=
    Optimization.contDiff_flatMinimaTwoPLWitness.comp (p0.contDiff.comp contDiff_snd)
  have heq : expLocalPLFn = fun p : P ↦
      Optimization.flatMinimaTwoPLWitness (p.1 0) *
        Real.exp (-Optimization.flatMinimaTwoPLWitness (p.2 0)) -
      Optimization.flatMinimaTwoPLWitness (p.2 0) := by
    ext p; simp [expLocalPLFn_apply, max_abs_sub_one_sq_eq_flatWitness]
  exact heq ▸ ((hx.mul (Real.contDiff_exp.comp hy.neg)).sub hy)

private lemma gradX_expLocalPLFn (x y : EuclideanSpace ℝ (Fin 1)) :
    gradX expLocalPLFn x y =
      (hingeDeriv (x 0) * Real.exp (-max (|y 0| - 1) 0 ^ 2)) • e1Fin1 := by
  let b : ℝ := max (|y 0| - 1) 0
  have hd := ((hasDerivAt_hingeSq (x 0)).mul_const (Real.exp (-b ^ 2))).sub_const (b ^ 2)
  rw [gradX_apply]; exact (hasGradientAt_fin1 hd).gradient

private lemma gradY_expLocalPLFn (x y : EuclideanSpace ℝ (Fin 1)) :
    gradY expLocalPLFn x y =
      (-hingeDeriv (y 0) *
        (max (|x 0| - 1) 0 ^ 2 * Real.exp (-max (|y 0| - 1) 0 ^ 2) + 1)) • e1Fin1 := by
  let a2 : ℝ := max (|x 0| - 1) 0 ^ 2
  have hd0 := (((hasDerivAt_hingeSq (y 0)).neg.exp).const_mul a2).sub (hasDerivAt_hingeSq (y 0))
  have hderiv_eq :
      a2 * (Real.exp ((-fun t ↦ max (|t| - 1) 0 ^ 2) (y 0)) * -hingeDeriv (y 0)) -
        hingeDeriv (y 0) =
      -hingeDeriv (y 0) * (a2 * Real.exp (-max (|y 0| - 1) 0 ^ 2) + 1) := by
    rw [Pi.neg_apply]; ring
  rw [gradY_apply]; exact (hasGradientAt_fin1 (hd0.congr_deriv hderiv_eq)).gradient

private lemma norm_gradX_sq_expLocalPLFn (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖gradX expLocalPLFn x y‖ ^ 2 =
      4 * max (|x 0| - 1) 0 ^ 2 * Real.exp (-2 * max (|y 0| - 1) 0 ^ 2) := by
  rw [gradX_expLocalPLFn, norm_smul, norm_e1Fin1_unit, mul_one, Real.norm_eq_abs, abs_mul,
    abs_hingeDeriv, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-max (|y 0| - 1) 0 ^ 2) ^ 2 = Real.exp (-2 * max (|y 0| - 1) 0 ^ 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc
    (2 * max (|x 0| - 1) 0 * Real.exp (-max (|y 0| - 1) 0 ^ 2)) ^ 2
      = 4 * max (|x 0| - 1) 0 ^ 2 * Real.exp (-max (|y 0| - 1) 0 ^ 2) ^ 2 := by ring
    _ = 4 * max (|x 0| - 1) 0 ^ 2 * Real.exp (-2 * max (|y 0| - 1) 0 ^ 2) := by rw [hexp]

private lemma norm_gradY_sq_expLocalPLFn (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖gradY expLocalPLFn x y‖ ^ 2 =
      4 * max (|y 0| - 1) 0 ^ 2 *
        (max (|x 0| - 1) 0 ^ 2 * Real.exp (-max (|y 0| - 1) 0 ^ 2) + 1) ^ 2 := by
  have hpos : 0 < max (|x 0| - 1) 0 ^ 2 * Real.exp (-max (|y 0| - 1) 0 ^ 2) + 1 := by positivity
  rw [gradY_expLocalPLFn, norm_smul, norm_e1Fin1_unit, mul_one, Real.norm_eq_abs, abs_mul,
    abs_neg, abs_hingeDeriv, abs_of_pos hpos]; ring

private lemma hingeSq_nonpos_iff {t : ℝ} : max (|t| - 1) 0 ^ 2 ≤ 0 ↔ |t| ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [max_eq_right (by linarith), zero_pow two_ne_zero]⟩
  have h0 := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
  linarith [le_max_left (|t| - 1) 0]

private lemma mem_bestResponseX_expLocalPLFn_iff {x y : EuclideanSpace ℝ (Fin 1)} :
    x ∈ bestResponseX expLocalPLFn y ↔ |x 0| ≤ 1 := by
  rw [mem_bestResponseX_iff, ← hingeSq_nonpos_iff]
  have hexp : 0 < Real.exp (-max (|y 0| - 1) 0 ^ 2) := Real.exp_pos _
  refine ⟨fun hx ↦ ?_, fun hx z _ ↦ ?_⟩
  · have hle := hx (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1)))
    simp only [Set.mem_ofPred_eq, expLocalPLFn_apply, PiLp.zero_apply, abs_zero, zero_sub,
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), zero_pow two_ne_zero, zero_mul] at hle
    exact nonpos_of_mul_nonpos_left (by linarith) hexp
  · simp only [Set.mem_ofPred_eq, expLocalPLFn_apply]
    nlinarith [sq_nonneg (max (|z 0| - 1) 0), sq_nonneg (max (|x 0| - 1) 0)]

private lemma bestResponseX_expLocalPLFn (y : EuclideanSpace ℝ (Fin 1)) :
    bestResponseX expLocalPLFn y = {x | x 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  ext x; rw [mem_bestResponseX_expLocalPLFn_iff, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]

private lemma mem_bestResponseY_expLocalPLFn_iff {x y : EuclideanSpace ℝ (Fin 1)} :
    y ∈ bestResponseY expLocalPLFn x ↔ |y 0| ≤ 1 := by
  rw [mem_bestResponseY_iff, ← hingeSq_nonpos_iff]
  have hm : ∀ t : ℝ, max (|x 0| - 1) 0 ^ 2 * Real.exp (-t ^ 2) ≤ max (|x 0| - 1) 0 ^ 2 :=
    fun t ↦ mul_le_of_le_one_right (sq_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t)))
  refine ⟨fun hy ↦ ?_, fun hy z _ ↦ ?_⟩
  · have hle := hy (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1)))
    simp only [Set.mem_ofPred_eq, expLocalPLFn_apply, PiLp.zero_apply, abs_zero, zero_sub,
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), zero_pow two_ne_zero, neg_zero, Real.exp_zero,
      mul_one, sub_zero] at hle
    linarith [hm (max (|y 0| - 1) 0)]
  · have hy0 : max (|y 0| - 1) 0 ^ 2 = 0 := le_antisymm hy (sq_nonneg _)
    simp only [Set.mem_ofPred_eq, expLocalPLFn_apply, hy0, neg_zero, Real.exp_zero, mul_one,
      sub_zero]
    linarith [hm (max (|z 0| - 1) 0), sq_nonneg (max (|z 0| - 1) 0)]

private lemma bestResponseY_expLocalPLFn (x : EuclideanSpace ℝ (Fin 1)) :
    bestResponseY expLocalPLFn x = {y | y 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  ext y; rw [mem_bestResponseY_expLocalPLFn_iff, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]

private lemma primalObj_expLocalPLFn (x : EuclideanSpace ℝ (Fin 1)) :
    primalObj expLocalPLFn x = max (|x 0| - 1) 0 ^ 2 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ bestResponseY expLocalPLFn x := by
    rw [mem_bestResponseY_expLocalPLFn_iff]; simp
  rw [primalObj_eq_of_mem_bestResponseY h0, expLocalPLFn_apply]; simp

private lemma dualObj_expLocalPLFn (y : EuclideanSpace ℝ (Fin 1)) :
    dualObj expLocalPLFn y = -max (|y 0| - 1) 0 ^ 2 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ bestResponseX expLocalPLFn y := by
    rw [mem_bestResponseX_expLocalPLFn_iff]; simp
  rw [dualObj_eq_of_mem_bestResponseX h0, expLocalPLFn_apply]; simp

private lemma mem_primalOptSet_expLocalPLFn_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ primalOptSet expLocalPLFn ↔ |x 0| ≤ 1 := by
  rw [mem_primalOptSet_iff, ← hingeSq_nonpos_iff]
  refine ⟨fun hx ↦ ?_, fun hx z _ ↦ ?_⟩
  · have hle := hx (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1)))
    rw [Set.mem_ofPred_eq, primalObj_expLocalPLFn, primalObj_expLocalPLFn] at hle
    simpa using hle
  · simp only [Set.mem_ofPred_eq, primalObj_expLocalPLFn]; linarith [sq_nonneg (max (|z 0| - 1) 0)]

private lemma primalOptSet_expLocalPLFn :
    primalOptSet expLocalPLFn = {x | x 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  ext x; rw [mem_primalOptSet_expLocalPLFn_iff, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]

private lemma mem_dualOptSet_expLocalPLFn_iff {y : EuclideanSpace ℝ (Fin 1)} :
    y ∈ dualOptSet expLocalPLFn ↔ |y 0| ≤ 1 := by
  rw [mem_dualOptSet_iff, ← hingeSq_nonpos_iff]
  refine ⟨fun hy ↦ ?_, fun hy z _ ↦ ?_⟩
  · have hle := hy (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1)))
    simp only [Set.mem_ofPred_eq, dualObj_expLocalPLFn, PiLp.zero_apply, abs_zero, zero_sub,
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), zero_pow two_ne_zero, neg_zero] at hle
    linarith
  · simp only [Set.mem_ofPred_eq, dualObj_expLocalPLFn]; linarith [sq_nonneg (max (|z 0| - 1) 0)]

private lemma dualOptSet_expLocalPLFn :
    dualOptSet expLocalPLFn = {y | y 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  ext y; rw [mem_dualOptSet_expLocalPLFn_iff, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]

/-- `expLocalPLFn` satisfies the standing `InvexIncaveMinimax` assumption. -/
theorem invexIncaveMinimax_expLocalPLFn : InvexIncaveMinimax expLocalPLFn := by
  rw [invexIncaveMinimax_iff]
  refine ⟨contDiff_expLocalPLFn, fun x ↦ ⟨?_, ?_⟩, fun y ↦ ⟨?_, ?_⟩⟩
  · have hdiff : Differentiable ℝ (fun y ↦ expLocalPLFn (x, y)) :=
      (contDiff_expLocalPLFn.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
    rw [VariationalAnalysis.isDiffIncave_iff_forall_fderiv_eq_zero_isMaxOn hdiff]
    intro y hy
    rw [← dy_def, dy_eq_zero_iff_gradY_eq_zero] at hy
    have hgy : ‖gradY expLocalPLFn x y‖ ^ 2 = 0 := by rw [hy, norm_zero, zero_pow two_ne_zero]
    rw [norm_gradY_sq_expLocalPLFn] at hgy
    have hpos : 0 < (max (|x 0| - 1) 0 ^ 2 * Real.exp (-max (|y 0| - 1) 0 ^ 2) + 1) ^ 2 :=
      by positivity
    have hb0 : max (|y 0| - 1) 0 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (max (|y 0| - 1) 0)])
    exact mem_bestResponseY_iff.mp (mem_bestResponseY_expLocalPLFn_iff.mpr
      (by linarith [le_max_left (|y 0| - 1) 0]))
  · rw [VariationalAnalysis.decreasingAtInfinity_iff]
    intro y
    let C : ℝ := max (|x 0| - 1) 0 ^ 2 + |expLocalPLFn (x, y)| + 1
    have hC_pos : 1 ≤ C := by
      dsimp only [C]; linarith [sq_nonneg (max (|x 0| - 1) 0), abs_nonneg (expLocalPLFn (x, y))]
    refine ⟨Metric.closedBall 0 (C + 2), isCompact_closedBall _ _, fun z hz ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, norm_e1Fin1_apply, not_le] at hz
    have hb_gt : C < max (|z 0| - 1) 0 := by linarith [le_max_left (|z 0| - 1) 0]
    have hb2_gt : C < max (|z 0| - 1) 0 ^ 2 := by nlinarith
    have hexp_le : max (|x 0| - 1) 0 ^ 2 * Real.exp (-max (|z 0| - 1) 0 ^ 2) ≤
        max (|x 0| - 1) 0 ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
    rw [expLocalPLFn_apply (x, z)]; dsimp only [C] at hb2_gt
    linarith [neg_abs_le (expLocalPLFn (x, y))]
  · have hdiff : Differentiable ℝ (fun x ↦ expLocalPLFn (x, y)) :=
      (contDiff_expLocalPLFn.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
    rw [VariationalAnalysis.isDiffInvex_iff_forall_fderiv_eq_zero_isMinOn hdiff]
    intro x hx
    rw [← dx_def, dx_eq_zero_iff_gradX_eq_zero] at hx
    have hgx : ‖gradX expLocalPLFn x y‖ ^ 2 = 0 := by rw [hx, norm_zero, zero_pow two_ne_zero]
    rw [norm_gradX_sq_expLocalPLFn] at hgx
    have hexp_pos : 0 < Real.exp (-2 * max (|y 0| - 1) 0 ^ 2) := Real.exp_pos _
    have ha0 : max (|x 0| - 1) 0 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (max (|x 0| - 1) 0)])
    exact mem_bestResponseX_iff.mp (mem_bestResponseX_expLocalPLFn_iff.mpr
      (by linarith [le_max_left (|x 0| - 1) 0]))
  · rw [VariationalAnalysis.increasingAtInfinity_iff]
    intro x
    let c : ℝ := Real.exp (-max (|y 0| - 1) 0 ^ 2)
    have hc_pos : 0 < c := Real.exp_pos _
    let C : ℝ := (|expLocalPLFn (x, y)| + max (|y 0| - 1) 0 ^ 2 + 1) / c + 1
    have hC_ge1 : 1 ≤ C := by
      have : 0 ≤ (|expLocalPLFn (x, y)| + max (|y 0| - 1) 0 ^ 2 + 1) / c := by positivity
      linarith
    refine ⟨Metric.closedBall 0 (C + 2), isCompact_closedBall _ _, fun z hz ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, norm_e1Fin1_apply, not_le] at hz
    have ha_gt : C < max (|z 0| - 1) 0 := by linarith [le_max_left (|z 0| - 1) 0]
    have ha2_gt : C < max (|z 0| - 1) 0 ^ 2 := by nlinarith
    have hmul_gt : |expLocalPLFn (x, y)| + max (|y 0| - 1) 0 ^ 2 + 1 <
        max (|z 0| - 1) 0 ^ 2 * c :=
      (div_lt_iff₀ hc_pos).mp (by dsimp only [C] at ha2_gt; linarith)
    rw [expLocalPLFn_apply (z, y)]; dsimp only [c] at hmul_gt
    linarith [le_abs_self (expLocalPLFn (x, y))]

private lemma abs_exp_neg_hingeSq_sub_le (s t : ℝ) :
    |Real.exp (-max (|s| - 1) 0 ^ 2) - Real.exp (-max (|t| - 1) 0 ^ 2)| ≤ 2 * |s - t| := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-max (|u| - 1) 0 ^ 2)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g u * (-hingeDeriv u)) u :=
    fun u ↦ (hasDerivAt_hingeSq u).neg.exp
  have hnorm_deriv : ∀ u : ℝ, ‖deriv g u‖ ≤ 2 := fun u ↦ by
    rw [(hg_deriv u).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_hingeDeriv,
      abs_of_pos (Real.exp_pos _)]
    set b : ℝ := max (|u| - 1) 0
    have hexp_ge : 1 + b ^ 2 ≤ Real.exp (b ^ 2) := by linarith [Real.add_one_le_exp (b ^ 2)]
    have h2b_le : 2 * b ≤ 2 * (1 + b ^ 2) := by nlinarith [sq_nonneg (b - 1)]
    have hmul_exp : Real.exp (-b ^ 2) * Real.exp (b ^ 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hprod_le : Real.exp (-b ^ 2) * (2 * b) ≤ Real.exp (-b ^ 2) * (2 * (1 + b ^ 2)) :=
      mul_le_mul_of_nonneg_left h2b_le (Real.exp_pos _).le
    have hprod_le2 : Real.exp (-b ^ 2) * (1 + b ^ 2) ≤ 1 := by nlinarith [Real.exp_pos (-b ^ 2)]
    change g u * (2 * b) ≤ 2; dsimp only [g, b] at *; linarith
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ (hg_deriv u).differentiableAt) (fun u _ ↦ hnorm_deriv u)
    (Set.mem_univ t) (Set.mem_univ s)

private lemma abs_mul_sub_mul_le (a₁ a₂ b₁ b₂ : ℝ) {M₁ M₂ : ℝ} (ha : |a₁| ≤ M₁) (hb : |b₂| ≤ M₂)
    (hM₁ : 0 ≤ M₁) : |a₁ * b₁ - a₂ * b₂| ≤ M₁ * |b₁ - b₂| + |a₁ - a₂| * M₂ := by
  rw [show a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha le_rfl (abs_nonneg _) hM₁)
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

private lemma lipschitzOnWith_jointGrad_expLocalPLFn_box :
    LipschitzOnWith 24 (jointGrad expLocalPLFn) {q | |q.1 0| ≤ 2 ∧ |q.2 0| ≤ 2} := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  have ha_p : max (|p.1 0| - 1) 0 ≤ 1 := max_le (by linarith [hp.1]) zero_le_one
  have ha_q : max (|q.1 0| - 1) 0 ≤ 1 := max_le (by linarith [hq.1]) zero_le_one
  have hb_p : max (|p.2 0| - 1) 0 ≤ 1 := max_le (by linarith [hp.2]) zero_le_one
  have hhd_px : |hingeDeriv (p.1 0)| ≤ 2 := by rw [abs_hingeDeriv]; linarith
  have hhd_py : |-hingeDeriv (p.2 0)| ≤ 2 := by rw [abs_neg, abs_hingeDeriv]; linarith
  have hexp_q : |Real.exp (-max (|q.2 0| - 1) 0 ^ 2)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hd_p : |p.1 0 - q.1 0| ≤ dist p q :=
    (dist_e1Fin1_apply p.1 q.1).symm.trans_le (le_max_left _ _)
  have hd_q : |p.2 0 - q.2 0| ≤ dist p q :=
    (dist_e1Fin1_apply p.2 q.2).symm.trans_le (le_max_right _ _)
  have ha2_sub : |max (|p.1 0| - 1) 0 ^ 2 - max (|q.1 0| - 1) 0 ^ 2| ≤ 2 * dist p q := by
    have h1 : |max (|p.1 0| - 1) 0 - max (|q.1 0| - 1) 0| ≤ |p.1 0 - q.1 0| :=
      (abs_max_zero_sub_le (|p.1 0| - 1) (|q.1 0| - 1)).trans
        (by rw [show |p.1 0| - 1 - (|q.1 0| - 1) = |p.1 0| - |q.1 0| by ring]
            exact abs_abs_sub_abs_le_abs_sub (p.1 0) (q.1 0))
    have hsum : max (|p.1 0| - 1) 0 + max (|q.1 0| - 1) 0 ≤ 2 := by linarith
    have hsum_nn : 0 ≤ max (|p.1 0| - 1) 0 + max (|q.1 0| - 1) 0 := by positivity
    rw [show max (|p.1 0| - 1) 0 ^ 2 - max (|q.1 0| - 1) 0 ^ 2 =
      (max (|p.1 0| - 1) 0 + max (|q.1 0| - 1) 0) *
        (max (|p.1 0| - 1) 0 - max (|q.1 0| - 1) 0) by ring, abs_mul, abs_of_nonneg hsum_nn]
    exact (mul_le_mul hsum h1 (abs_nonneg _) zero_le_two).trans (by linarith)
  have hdx_lip : dist (gradX expLocalPLFn p.1 p.2) (gradX expLocalPLFn q.1 q.2) ≤
      8 * dist p q := by
    rw [gradX_expLocalPLFn, gradX_expLocalPLFn, dist_eq_norm, ← sub_smul, norm_smul,
      norm_e1Fin1_unit, mul_one, Real.norm_eq_abs]
    have hm := abs_mul_sub_mul_le (hingeDeriv (p.1 0)) (hingeDeriv (q.1 0))
      (Real.exp (-max (|p.2 0| - 1) 0 ^ 2)) (Real.exp (-max (|q.2 0| - 1) 0 ^ 2))
      hhd_px hexp_q zero_le_two
    linarith [abs_exp_neg_hingeSq_sub_le (p.2 0) (q.2 0), abs_hingeDeriv_sub_le (p.1 0) (q.1 0)]
  have hdy_lip : dist (gradY expLocalPLFn p.1 p.2) (gradY expLocalPLFn q.1 q.2) ≤
      24 * dist p q := by
    rw [gradY_expLocalPLFn, gradY_expLocalPLFn, dist_eq_norm, ← sub_smul, norm_smul,
      norm_e1Fin1_unit, mul_one, Real.norm_eq_abs]
    have hap_abs : |max (|p.1 0| - 1) 0 ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [le_max_right (|p.1 0| - 1) 0]
    have haq_abs : |max (|q.1 0| - 1) 0 ^ 2 * Real.exp (-max (|q.2 0| - 1) 0 ^ 2) + 1| ≤ 2 := by
      have haq_le1 : max (|q.1 0| - 1) 0 ^ 2 ≤ 1 := by nlinarith [le_max_right (|q.1 0| - 1) 0]
      have hexp_le1 : Real.exp (-max (|q.2 0| - 1) 0 ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      have hnn : 0 ≤ max (|q.1 0| - 1) 0 ^ 2 * Real.exp (-max (|q.2 0| - 1) 0 ^ 2) + 1 :=
        by positivity
      rw [abs_of_nonneg hnn]; nlinarith [Real.exp_pos (-max (|q.2 0| - 1) 0 ^ 2)]
    have hinner : |(max (|p.1 0| - 1) 0 ^ 2 * Real.exp (-max (|p.2 0| - 1) 0 ^ 2) + 1) -
        (max (|q.1 0| - 1) 0 ^ 2 * Real.exp (-max (|q.2 0| - 1) 0 ^ 2) + 1)| ≤ 4 * dist p q := by
      rw [add_sub_add_right_eq_sub]
      have hm1 := abs_mul_sub_mul_le (max (|p.1 0| - 1) 0 ^ 2) (max (|q.1 0| - 1) 0 ^ 2)
        (Real.exp (-max (|p.2 0| - 1) 0 ^ 2)) (Real.exp (-max (|q.2 0| - 1) 0 ^ 2))
        hap_abs hexp_q zero_le_one
      linarith [abs_exp_neg_hingeSq_sub_le (p.2 0) (q.2 0)]
    have hm2 := abs_mul_sub_mul_le (-hingeDeriv (p.2 0)) (-hingeDeriv (q.2 0))
      (max (|p.1 0| - 1) 0 ^ 2 * Real.exp (-max (|p.2 0| - 1) 0 ^ 2) + 1)
      (max (|q.1 0| - 1) 0 ^ 2 * Real.exp (-max (|q.2 0| - 1) 0 ^ 2) + 1)
      hhd_py haq_abs zero_le_two
    have hhd_neg : |-hingeDeriv (p.2 0) - -hingeDeriv (q.2 0)| ≤ 4 * dist p q := by
      rw [show -hingeDeriv (p.2 0) - -hingeDeriv (q.2 0) =
        -(hingeDeriv (p.2 0) - hingeDeriv (q.2 0)) by ring, abs_neg]
      exact (abs_hingeDeriv_sub_le (p.2 0) (q.2 0)).trans (by linarith)
    linarith [dist_nonneg (x := p) (y := q)]
  rw [Prod.dist_eq, NNReal.coe_ofNat]
  exact max_le (hdx_lip.trans (by linarith [dist_nonneg (x := p) (y := q)])) hdy_lip

/-- `expLocalPLFn` satisfies `LocalPLAndGrowthMinimax` with constants
`αx = 2, ηx = 1, μx = 1, αy = 2, ηy = exp(-1), μy = 4 * exp(-1)`. -/
theorem localPLAndGrowthMinimax_expLocalPLFn :
    LocalPLAndGrowthMinimax expLocalPLFn 2 1 1 2 (Real.exp (-1)) (4 * Real.exp (-1)) := by
  rw [localPLAndGrowthMinimax_iff]
  have hexp2 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hopen2 : IsOpen {z : EuclideanSpace ℝ (Fin 1) | |z 0| < 2} :=
    isOpen_lt (continuous_abs.comp p0.continuous) continuous_const
  refine ⟨contDiff_expLocalPLFn, fun p hp ↦ ?_, by norm_num, zero_lt_one, zero_lt_one,
    fun xBar hxBar ↦ ?_, by norm_num, Real.exp_pos _, by positivity, fun yBar hyBar ↦ ?_⟩
  · have hp_box : |p.1 0| ≤ 1 ∧ |p.2 0| ≤ 1 := by
      rcases hp with hmin | hmax
      · rw [mem_minimaxSet_iff, isMinimaxPoint_iff] at hmin
        exact ⟨mem_primalOptSet_expLocalPLFn_iff.mp hmin.2,
          mem_bestResponseY_expLocalPLFn_iff.mp hmin.1⟩
      · rw [mem_maximinSet_iff, isMaximinPoint_iff] at hmax
        exact ⟨mem_bestResponseX_expLocalPLFn_iff.mp hmax.1,
          mem_dualOptSet_expLocalPLFn_iff.mp hmax.2⟩
    have hU_open : IsOpen {q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
        |q.1 0| < 2 ∧ |q.2 0| < 2} :=
      (hopen2.preimage continuous_fst).inter (hopen2.preimage continuous_snd)
    exact ⟨24, {q | |q.1 0| ≤ 2 ∧ |q.2 0| ≤ 2}, Filter.mem_of_superset
      (hU_open.mem_nhds ⟨hp_box.1.trans_lt one_lt_two, hp_box.2.trans_lt one_lt_two⟩)
      (fun _ hq ↦ ⟨hq.1.le, hq.2.le⟩), lipschitzOnWith_jointGrad_expLocalPLFn_box⟩
  · refine ⟨{x' | |x' 0| < 2},
      hopen2.mem_nhds ((mem_primalOptSet_expLocalPLFn_iff.mp hxBar).trans_lt one_lt_two),
      1, zero_lt_one, fun x' hx' y' _ ↦ ?_⟩
    rw [hexp2, Real.rpow_two, Real.rpow_two, bestResponseY_expLocalPLFn, infDist_unitIntervalFin1,
      primalObj_expLocalPLFn, expLocalPLFn_apply, norm_gradY_sq_expLocalPLFn]
    set a : ℝ := max (|x' 0| - 1) 0
    set b : ℝ := max (|y' 0| - 1) 0
    have ha_le1 : a ≤ 1 := max_le (by linarith [show |x' 0| < 2 from hx']) zero_le_one
    have ha2_le1 : a ^ 2 ≤ 1 := by nlinarith [le_max_right (|x' 0| - 1) 0]
    have hexp_le1 : Real.exp (-b ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg b))
    have hexp_lb : 1 - b ^ 2 ≤ Real.exp (-b ^ 2) := by linarith [Real.add_one_le_exp (-b ^ 2)]
    have h1_sub : a ^ 2 * (1 - Real.exp (-b ^ 2)) ≤ b ^ 2 := by nlinarith
    have hsq_ge1 : 1 ≤ (a ^ 2 * Real.exp (-b ^ 2) + 1) ^ 2 := by
      have : 0 ≤ a ^ 2 * Real.exp (-b ^ 2) := by positivity
      nlinarith
    refine ⟨by nlinarith [sq_nonneg a], ?_⟩
    calc
      1 * (a ^ 2 - (a ^ 2 * Real.exp (-b ^ 2) - b ^ 2))
        = a ^ 2 * (1 - Real.exp (-b ^ 2)) + b ^ 2 := by ring
      _ ≤ 4 * b ^ 2 * 1 := by nlinarith [sq_nonneg b]
      _ ≤ 4 * b ^ 2 * (a ^ 2 * Real.exp (-b ^ 2) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge1 (by positivity)
  · refine ⟨{y' | |y' 0| < 2},
      hopen2.mem_nhds ((mem_dualOptSet_expLocalPLFn_iff.mp hyBar).trans_lt one_lt_two),
      1, zero_lt_one, fun y' hy' x' _ ↦ ?_⟩
    rw [hexp2, Real.rpow_two, Real.rpow_two, bestResponseX_expLocalPLFn, infDist_unitIntervalFin1,
      dualObj_expLocalPLFn, expLocalPLFn_apply, norm_gradX_sq_expLocalPLFn]
    set a : ℝ := max (|x' 0| - 1) 0
    set b : ℝ := max (|y' 0| - 1) 0
    have hb_le1 : b ≤ 1 := max_le (by linarith [show |y' 0| < 2 from hy']) zero_le_one
    have hb2_le1 : b ^ 2 ≤ 1 := by nlinarith [le_max_right (|y' 0| - 1) 0]
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-b ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have hexp_split : Real.exp (-2 * b ^ 2) = Real.exp (-b ^ 2) * Real.exp (-b ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    refine ⟨(mul_le_mul_of_nonneg_right hexp_ge (sq_nonneg a)).trans_eq (by ring), ?_⟩
    rw [hexp_split]
    calc
      4 * Real.exp (-1) * (a ^ 2 * Real.exp (-b ^ 2) - b ^ 2 - -b ^ 2)
        = 4 * a ^ 2 * Real.exp (-b ^ 2) * Real.exp (-1) := by ring
      _ ≤ 4 * a ^ 2 * Real.exp (-b ^ 2) * Real.exp (-b ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = 4 * a ^ 2 * (Real.exp (-b ^ 2) * Real.exp (-b ^ 2)) := by ring

/-- Concrete witness for the spurious factor `2` in the proof calculation at `(2, 2) ∈ [-2, 2]^2`:
`‖gradX expLocalPLFn x y‖^2 = 4 exp(-2) < 2 * (4 * exp(-1)) * (expLocalPLFn (x, y) - dualObj y)`. -/
theorem expLocalPLFn_proof_factor_two_discrepancy :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
    |x 0| ≤ 2 ∧ |y 0| ≤ 2 ∧
      ‖gradX expLocalPLFn x y‖ ^ 2 <
        2 * (4 * Real.exp (-1)) * (expLocalPLFn (x, y) - dualObj expLocalPLFn y) := by
  intro x y
  have hx0 : x 0 = 2 := rfl
  refine ⟨by rw [hx0]; norm_num, by rw [hx0]; norm_num, ?_⟩
  rw [norm_gradX_sq_expLocalPLFn, expLocalPLFn_apply, dualObj_expLocalPLFn]
  change 4 * max (|x 0| - 1) 0 ^ 2 * Real.exp (-2 * max (|y 0| - 1) 0 ^ 2) <
    2 * (4 * Real.exp (-1)) *
      (max (|x 0| - 1) 0 ^ 2 * Real.exp (-max (|y 0| - 1) 0 ^ 2) -
        max (|y 0| - 1) 0 ^ 2 - -max (|y 0| - 1) 0 ^ 2)
  rw [hx0, show max (|(2 : ℝ)| - 1) 0 = 1 by norm_num]
  have hexp : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have h1 : (-2 : ℝ) * 1 ^ 2 = -2 := by norm_num
  have h2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have h3 : (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [h1, h3]
  nlinarith [Real.exp_pos (-2)]

/-- `expLocalPLFn` is nonconcave in `y`. -/
theorem exists_not_concaveOn_y_expLocalPLFn :
    ∃ x : EuclideanSpace ℝ (Fin 1),
      ¬ ConcaveOn ℝ Set.univ (fun y ↦ expLocalPLFn (x, y)) := by
  let x : EuclideanSpace ℝ (Fin 1) := (11 : ℝ) • e1Fin1
  refine ⟨x, fun hconc ↦ ?_⟩
  have heval : ∀ c : ℝ, 1 ≤ c →
      expLocalPLFn (x, c • e1Fin1) = 100 * Real.exp (-(c - 1) ^ 2) - (c - 1) ^ 2 := fun c hc ↦ by
    rw [expLocalPLFn_apply]
    have hx0 : x 0 = 11 := by simp [x, e1Fin1]
    have hy0 : (c • e1Fin1) 0 = c := by simp [e1Fin1]
    rw [hx0, hy0, show max (|(11 : ℝ)| - 1) 0 ^ 2 = 100 by norm_num,
      abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  have hymid : (1 / 2 : ℝ) • ((2 : ℝ) • e1Fin1) + (1 / 2 : ℝ) • ((4 : ℝ) • e1Fin1) =
      (3 : ℝ) • e1Fin1 := by ext i; fin_cases i; simp [e1Fin1]; norm_num
  have hmid := hconc.2 (Set.mem_univ ((2 : ℝ) • e1Fin1)) (Set.mem_univ ((4 : ℝ) • e1Fin1))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hymid, smul_eq_mul, smul_eq_mul] at hmid
  change (1 / 2 : ℝ) * expLocalPLFn (x, (2 : ℝ) • e1Fin1) +
    (1 / 2 : ℝ) * expLocalPLFn (x, (4 : ℝ) • e1Fin1) ≤ expLocalPLFn (x, (3 : ℝ) • e1Fin1) at hmid
  rw [heval 2 (by norm_num), heval 4 (by norm_num), heval 3 (by norm_num)] at hmid
  norm_num at hmid
  have he_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
  have he_m1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / 2) he_half 2
    have hmul : Real.exp (-1 / 2) ^ 2 = Real.exp (-1) := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    linarith
  have he4 : (16 : ℝ) ≤ Real.exp 4 := by
    have hpow := pow_le_pow_left₀ zero_le_two
      (by linarith [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1) 4
    have hmul : Real.exp 1 ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    linarith
  have he_m4 : Real.exp (-4) ≤ 1 / 16 := by
    have hprod : Real.exp (-4) * Real.exp 4 = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-4)]
  nlinarith [Real.exp_pos (-9)]

/-- `expLocalPLFn` does not satisfy the global two-sided PL condition for any `(μ₁, μ₂)`. -/
theorem not_exists_satisfiesTwoSidedPL_expLocalPLFn :
    ¬ ∃ μ₁ μ₂ : ℝ, SatisfiesTwoSidedPL expLocalPLFn μ₁ μ₂ := by
  rintro ⟨μ₁, μ₂, hpl⟩
  obtain ⟨_, hμ₁, _, hxCond, _⟩ := satisfiesTwoSidedPL_iff_grad.mp hpl
  let B : ℝ := 2 / μ₁ + 1
  have hB_pos : 1 < B := by dsimp only [B]; linarith [div_pos two_pos hμ₁]
  let x : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e1Fin1
  let y : EuclideanSpace ℝ (Fin 1) := (B + 1) • e1Fin1
  have hineq := (hxCond y).2 x
  have hx0 : x 0 = 2 := by simp [x, e1Fin1]
  have hy0 : y 0 = B + 1 := by simp [y, e1Fin1]
  rw [norm_gradX_sq_expLocalPLFn, expLocalPLFn_apply, dualObj_expLocalPLFn, hx0, hy0,
    show max (|(2 : ℝ)| - 1) 0 = 1 by norm_num,
    show max (|B + 1| - 1) 0 = B by rw [abs_of_pos (by linarith), max_eq_left (by linarith)]; ring,
    show Real.exp (-2 * B ^ 2) = Real.exp (-B ^ 2) * Real.exp (-B ^ 2) by
      rw [← Real.exp_add]; congr 1; ring] at hineq
  have hexp_pos : 0 < Real.exp (-B ^ 2) := Real.exp_pos _
  have hle_exp : 2 * μ₁ ≤ 4 * Real.exp (-B ^ 2) := by nlinarith
  have hB2_gt : 2 / μ₁ < B ^ 2 := by dsimp only [B] at *; nlinarith
  have hexp_pos_B2 : 1 + B ^ 2 ≤ Real.exp (B ^ 2) := by linarith [Real.add_one_le_exp (B ^ 2)]
  have hprod1 : Real.exp (-B ^ 2) * Real.exp (B ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul : 4 < 2 * μ₁ * (1 + B ^ 2) := by
    have : 2 * μ₁ * (2 / μ₁) = 4 := by field_simp; ring
    nlinarith
  nlinarith

/-- Explicit coordinate description of the saddle set: `saddleSet expLocalPLFn = [-1, 1]^2`. -/
theorem saddleSet_expLocalPLFn_eq :
    saddleSet expLocalPLFn =
      {p | p.1 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  have h0_saddle : ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) ∈
      saddleSet expLocalPLFn := by
    rw [invexIncaveMinimax_expLocalPLFn.mem_saddleSet_iff_gradient_eq_zero,
      gradX_expLocalPLFn, gradY_expLocalPLFn]
    have hh0 : hingeDeriv 0 = 0 := by simp [hingeDeriv]
    simp [hh0]
  rw [invexIncaveMinimax_expLocalPLFn.saddleSet_eq_prod ⟨(0, 0), h0_saddle⟩,
    primalOptSet_expLocalPLFn, dualOptSet_expLocalPLFn]
  rfl

/-- Instantiation of `eq_and_isConnected_of_localPLAndGrowthMinimax` on `expLocalPLFn`,
establishing local inner `1`-Hölder stability, `saddleSet = minimaxSet = maximinSet = [-1, 1]^2`,
and connectedness. -/
theorem eq_and_isConnected_expLocalPLFn :
    (∀ p ∈ minimaxSet expLocalPLFn,
        IsLocallyInnerHolderAt (bestResponseY expLocalPLFn) 1 p.1 p.2) ∧
      (∀ p ∈ maximinSet expLocalPLFn,
        IsLocallyInnerHolderAt (bestResponseX expLocalPLFn) 1 p.2 p.1) ∧
      saddleSet expLocalPLFn = minimaxSet expLocalPLFn ∧
      saddleSet expLocalPLFn = maximinSet expLocalPLFn ∧
      saddleSet expLocalPLFn = {p | p.1 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 0 ∈ Set.Icc (-1 : ℝ) 1} ∧
      IsConnected (saddleSet expLocalPLFn) := by
  obtain ⟨hY, hX, heq1, heq2, hconn⟩ :=
    eq_and_isConnected_of_localPLAndGrowthMinimax invexIncaveMinimax_expLocalPLFn
      localPLAndGrowthMinimax_expLocalPLFn
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hY hX
  exact ⟨hY, hX, heq1, heq2, saddleSet_expLocalPLFn_eq, hconn⟩

end ExpLocalPLExample

end Papers.arxiv_2604_12045
