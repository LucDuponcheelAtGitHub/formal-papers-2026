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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_17058.ExistenceUniqueness
public import Papers.arxiv_2603_17058.LinearConvergence
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Calculus.Gradient

/-!
# Finite-Horizon Tug-of-War Cart Dynamic Game and Analytical Regularity

This module formalizes the finite-horizon one-dimensional tug-of-war point-mass cart dynamic game
from `arXiv:2603.17058v1` under standard Lean axioms:

- Discrete-time position-velocity rollout `cartState` on `EuclideanSpace ℝ (Fin N)`, linear
  impulse-response representation `cartImpulseState` (`cartImpulseStateLM`, `cartImpulseStateCLM`)
  in `u - v`, stacked quadratic-bilinear cost `tugOfWarCost`, box and $\ell_\infty$-ball control
  sets (`boxControlSet`, `linfBallSet`), stagewise saturating reaction map (`tugOfWarStageBR`,
  `tugOfWarBR₂`), and first-order Taylor approximation (`tugOfWarStageTaylor`,
  `tugOfWarApproxBR₂`).
- Analytical regularity for general horizon $N$: boundedness and $1$-Lipschitzness of `Real.tanh`,
  compactness, convexity, and nontriviality of `boxControlSet` and `linfBallSet`, Lipschitz
  regularity of `tugOfWarBR₂`, the $\sqrt{N}\,\varepsilon_{\mathrm{stage}}$ Taylor error bound,
  and partial-gradient, strong convexity, own-gradient smoothness, and cross-gradient Lipschitz
  guarantees for `tugOfWarCost` via the state-penalty Hessian `tugOfWarStateHessian`.

## Main declarations

- `Papers.arxiv_2603_17058.cartState`, `Papers.arxiv_2603_17058.cartImpulseState`,
  `Papers.arxiv_2603_17058.cartImpulseStateCLM`, `Papers.arxiv_2603_17058.tugOfWarCost`,
  `Papers.arxiv_2603_17058.boxControlSet`, `Papers.arxiv_2603_17058.linfBallSet`,
  `Papers.arxiv_2603_17058.tugOfWarStageBR`, `Papers.arxiv_2603_17058.tugOfWarBR₂`,
  `Papers.arxiv_2603_17058.tugOfWarStageTaylor`, `Papers.arxiv_2603_17058.tugOfWarApproxBR₂`.
- `Papers.arxiv_2603_17058.isLipschitzBestResponseMapOn_tugOfWarBR₂`,
  `Papers.arxiv_2603_17058.norm_tugOfWarApproxBR₂_sub_le`,
  `Papers.arxiv_2603_17058.tugOfWarStateHessian`,
  `Papers.arxiv_2603_17058.norm_tugOfWarStateHessian_le_trace`,
  `Papers.arxiv_2603_17058.partialGrad₁_tugOfWarCost`,
  `Papers.arxiv_2603_17058.isStronglyConvexDiffCostOn_boxControlSet_tugOfWarCost`,
  `Papers.arxiv_2603_17058.isOwnGradLipschitzOn_tugOfWarCost`,
  `Papers.arxiv_2603_17058.isCrossGradLipschitzOn_tugOfWarCost`.

## Source correspondence

Anchored to `root.tex` (`arXiv:2603.17058v1`, Section VI, `root.tex:1255–1369`).

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2603_17058

/-! ### Discrete-time tug-of-war cart rollout, cost, feasible sets, and reaction maps -/

section ModelDefinitions

/-- Discrete-time position-velocity rollout $z_t = (p_t, \dot{p}_t) \in \mathbb{R}^2$ of a
point-mass cart with sampling period `dt`, mass `mCart`, and viscous drag `bDrag` driven over an
$N$-step horizon by opposing forces $u, v \in \mathbb{R}^N$ from $z_0 = (0, 0)$. -/
noncomputable def cartState {N : ℕ} (dt mCart bDrag : ℝ) (u v : EuclideanSpace ℝ (Fin N)) :
    ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | t + 1 =>
    let z := cartState dt mCart bDrag u v t
    if h : t < N then
      (z.1 + dt * z.2,
        (1 - dt * (bDrag / mCart)) * z.2 + (dt / mCart) * (u ⟨t, h⟩ - v ⟨t, h⟩))
    else z

@[simp]
lemma cartState_zero {N : ℕ} (dt mCart bDrag : ℝ) (u v : EuclideanSpace ℝ (Fin N)) :
    cartState dt mCart bDrag u v 0 = (0, 0) := by rfl

lemma cartState_succ {N : ℕ} (dt mCart bDrag : ℝ) (u v : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    cartState dt mCart bDrag u v (t + 1) =
      let z := cartState dt mCart bDrag u v t
      if h : t < N then
        (z.1 + dt * z.2,
          (1 - dt * (bDrag / mCart)) * z.2 + (dt / mCart) * (u ⟨t, h⟩ - v ⟨t, h⟩))
      else z := by rfl

@[simp]
lemma cartState_succ_of_lt {N : ℕ} (dt mCart bDrag : ℝ) (u v : EuclideanSpace ℝ (Fin N))
    {t : ℕ} (h : t < N) :
    cartState dt mCart bDrag u v (t + 1) =
      ((cartState dt mCart bDrag u v t).1 + dt * (cartState dt mCart bDrag u v t).2,
        (1 - dt * (bDrag / mCart)) * (cartState dt mCart bDrag u v t).2 +
          (dt / mCart) * (u ⟨t, h⟩ - v ⟨t, h⟩)) := by
  simp [cartState_succ, h]

@[simp]
lemma cartState_succ_of_ge {N : ℕ} (dt mCart bDrag : ℝ) (u v : EuclideanSpace ℝ (Fin N))
    {t : ℕ} (h : N ≤ t) :
    cartState dt mCart bDrag u v (t + 1) = cartState dt mCart bDrag u v t := by
  simp [cartState_succ, not_lt.mpr h]

/-- Single-input linear cart rollout driven by net longitudinal force $w \in \mathbb{R}^N$. -/
noncomputable def cartImpulseState {N : ℕ} (dt mCart bDrag : ℝ)
    (w : EuclideanSpace ℝ (Fin N)) : ℕ → ℝ × ℝ :=
  cartState dt mCart bDrag w 0

/-- Definitional unfolding of `cartImpulseState`. -/
lemma cartImpulseState_def {N : ℕ} (dt mCart bDrag : ℝ) (w : EuclideanSpace ℝ (Fin N)) :
    cartImpulseState dt mCart bDrag w = cartState dt mCart bDrag w 0 := by rfl

@[simp]
lemma cartImpulseState_apply {N : ℕ} (dt mCart bDrag : ℝ) (w : EuclideanSpace ℝ (Fin N))
    (t : ℕ) :
    cartImpulseState dt mCart bDrag w t = cartState dt mCart bDrag w 0 t := by rfl

/-- At every step $t \in \mathbb{N}$, `cartState` depends on $(u, v)$ only through $u - v$. -/
theorem cartState_eq_cartImpulseState_sub {N : ℕ} (dt mCart bDrag : ℝ)
    (u v : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    cartState dt mCart bDrag u v t = cartImpulseState dt mCart bDrag (u - v) t := by
  rw [cartImpulseState_apply]
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : t < N
    · simp only [cartState_succ_of_lt _ _ _ _ _ h, ih, PiLp.sub_apply, PiLp.zero_apply, sub_zero]
    · simp only [cartState_succ, h, ↓reduceDIte, ih]

/-- Additivity of `cartImpulseState` in the net force vector $w$. -/
theorem cartImpulseState_add {N : ℕ} (dt mCart bDrag : ℝ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    cartImpulseState dt mCart bDrag (w₁ + w₂) t =
      cartImpulseState dt mCart bDrag w₁ t + cartImpulseState dt mCart bDrag w₂ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : t < N
    · simp only [cartImpulseState_apply, cartState_succ_of_lt _ _ _ _ _ h] at ih ⊢
      rw [ih]; ext <;> simp <;> ring
    · simp only [cartImpulseState_apply, cartState_succ_of_ge _ _ _ _ _ (not_lt.mp h)] at ih ⊢
      exact ih

/-- Scalar homogeneity of `cartImpulseState` in the net force vector $w$. -/
theorem cartImpulseState_smul {N : ℕ} (dt mCart bDrag : ℝ) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    cartImpulseState dt mCart bDrag (c • w) t = c • cartImpulseState dt mCart bDrag w t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : t < N
    · simp only [cartImpulseState_apply, cartState_succ_of_lt _ _ _ _ _ h] at ih ⊢
      rw [ih]; ext <;> simp <;> ring
    · simp only [cartImpulseState_apply, cartState_succ_of_ge _ _ _ _ _ (not_lt.mp h)] at ih ⊢
      exact ih

/-- Linear map sending a net force sequence $w \in \mathbb{R}^N$ to the cart state at step $t$. -/
noncomputable def cartImpulseStateLM (N : ℕ) (dt mCart bDrag : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ × ℝ where
  toFun w := cartImpulseState dt mCart bDrag w t
  map_add' w₁ w₂ := cartImpulseState_add dt mCart bDrag w₁ w₂ t
  map_smul' c w := cartImpulseState_smul dt mCart bDrag c w t

@[simp]
lemma cartImpulseStateLM_apply (N : ℕ) (dt mCart bDrag : ℝ) (t : ℕ)
    (w : EuclideanSpace ℝ (Fin N)) :
    cartImpulseStateLM N dt mCart bDrag t w = cartImpulseState dt mCart bDrag w t := by rfl

/-- Continuous linear map sending $w \in \mathbb{R}^N$ to the cart state at step $t$. -/
noncomputable def cartImpulseStateCLM (N : ℕ) (dt mCart bDrag : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ × ℝ :=
  (cartImpulseStateLM N dt mCart bDrag t).toContinuousLinearMap

@[simp]
lemma cartImpulseStateCLM_apply (N : ℕ) (dt mCart bDrag : ℝ) (t : ℕ)
    (w : EuclideanSpace ℝ (Fin N)) :
    cartImpulseStateCLM N dt mCart bDrag t w = cartImpulseState dt mCart bDrag w t := by rfl

/-- Player 1's finite-horizon quadratic-bilinear tug-of-war objective. -/
noncomputable def tugOfWarCost {N : ℕ} (dt mCart bDrag qU qPos qVel rPull γ : ℝ)
    (u v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  qU / 2 * ‖u‖ ^ 2 +
    (1 / 2) * ∑ s : Fin N,
      (qPos * (cartState dt mCart bDrag u v (s.1 + 1)).1 ^ 2 +
        qVel * (cartState dt mCart bDrag u v (s.1 + 1)).2 ^ 2) -
    rPull * (∑ s : Fin N, (cartState dt mCart bDrag u v (s.1 + 1)).1) +
    γ * inner ℝ u v

/-- Definitional unfolding of `tugOfWarCost`. -/
lemma tugOfWarCost_def {N : ℕ} (dt mCart bDrag qU qPos qVel rPull γ : ℝ)
    (u v : EuclideanSpace ℝ (Fin N)) :
    tugOfWarCost dt mCart bDrag qU qPos qVel rPull γ u v =
      qU / 2 * ‖u‖ ^ 2 +
        (1 / 2) * ∑ s : Fin N,
          (qPos * (cartState dt mCart bDrag u v (s.1 + 1)).1 ^ 2 +
            qVel * (cartState dt mCart bDrag u v (s.1 + 1)).2 ^ 2) -
        rPull * (∑ s : Fin N, (cartState dt mCart bDrag u v (s.1 + 1)).1) +
        γ * inner ℝ u v := by rfl

/-- Componentwise box feasible set $\{u \in \mathbb{R}^N \mid \forall i,\, u_{\min} \le u_i \le
u_{\max}\}$. -/
def boxControlSet (N : ℕ) (uMin uMax : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {u | ∀ i : Fin N, u i ∈ Set.Icc uMin uMax}

/-- Definitional unfolding of `boxControlSet`. -/
lemma boxControlSet_def (N : ℕ) (uMin uMax : ℝ) :
    boxControlSet N uMin uMax = {u | ∀ i : Fin N, u i ∈ Set.Icc uMin uMax} := by rfl

@[simp, grind =]
lemma mem_boxControlSet_iff {N : ℕ} {uMin uMax : ℝ} {u : EuclideanSpace ℝ (Fin N)} :
    u ∈ boxControlSet N uMin uMax ↔ ∀ i : Fin N, u i ∈ Set.Icc uMin uMax := by rfl

/-- Symmetric $\ell_\infty$-ball feasible set $\{v \in \mathbb{R}^N \mid \forall i,\, |v_i| \le
v_{\max}\}$. -/
def linfBallSet (N : ℕ) (vMax : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {v | ∀ i : Fin N, |v i| ≤ vMax}

/-- Definitional unfolding of `linfBallSet`. -/
lemma linfBallSet_def (N : ℕ) (vMax : ℝ) :
    linfBallSet N vMax = {v | ∀ i : Fin N, |v i| ≤ vMax} := by rfl

@[simp, grind =]
lemma mem_linfBallSet_iff {N : ℕ} {vMax : ℝ} {v : EuclideanSpace ℝ (Fin N)} :
    v ∈ linfBallSet N vMax ↔ ∀ i : Fin N, |v i| ≤ vMax := by rfl

/-- `linfBallSet N vMax` coincides with `boxControlSet N (-vMax) vMax`. -/
lemma linfBallSet_eq_boxControlSet (N : ℕ) (vMax : ℝ) :
    linfBallSet N vMax = boxControlSet N (-vMax) vMax := by
  ext v; simp only [mem_linfBallSet_iff, mem_boxControlSet_iff, Set.mem_Icc, abs_le]

/-- Scalar saturating reaction map $x \mapsto v_{\max} \tanh(\kappa (v_{\mathrm{bar}} +
c_{\mathrm{react}} x))$. -/
noncomputable def tugOfWarStageBR (vMax κ vBar cReact x : ℝ) : ℝ :=
  vMax * Real.tanh (κ * (vBar + cReact * x))

/-- Definitional unfolding of `tugOfWarStageBR`. -/
lemma tugOfWarStageBR_def (vMax κ vBar cReact x : ℝ) :
    tugOfWarStageBR vMax κ vBar cReact x = vMax * Real.tanh (κ * (vBar + cReact * x)) := by rfl

/-- Elementwise saturating reaction map $\mathrm{BR}_2 : \mathbb{R}^N \to \mathbb{R}^N$. -/
noncomputable def tugOfWarBR₂ (N : ℕ) (vMax κ vBar cReact : ℝ)
    (u : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ tugOfWarStageBR vMax κ vBar cReact (u i))

/-- Definitional unfolding of `tugOfWarBR₂`. -/
lemma tugOfWarBR₂_def (N : ℕ) (vMax κ vBar cReact : ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    tugOfWarBR₂ N vMax κ vBar cReact u =
      WithLp.toLp 2 (fun i ↦ tugOfWarStageBR vMax κ vBar cReact (u i)) := by rfl

@[simp]
lemma tugOfWarBR₂_apply_coord (N : ℕ) (vMax κ vBar cReact : ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    tugOfWarBR₂ N vMax κ vBar cReact u i = tugOfWarStageBR vMax κ vBar cReact (u i) := by rfl

/-- First-order Taylor approximation of `tugOfWarStageBR` about $x = 0$. -/
noncomputable def tugOfWarStageTaylor (vMax κ vBar cReact x : ℝ) : ℝ :=
  vMax * Real.tanh (κ * vBar) + (vMax * (κ * cReact) * (1 / Real.cosh (κ * vBar) ^ 2)) * x

/-- Definitional unfolding of `tugOfWarStageTaylor`. -/
lemma tugOfWarStageTaylor_def (vMax κ vBar cReact x : ℝ) :
    tugOfWarStageTaylor vMax κ vBar cReact x =
      vMax * Real.tanh (κ * vBar) +
        (vMax * (κ * cReact) * (1 / Real.cosh (κ * vBar) ^ 2)) * x := by rfl

/-- Elementwise first-order Taylor approximate reaction map $\widehat{\mathrm{BR}}_2 :
\mathbb{R}^N \to \mathbb{R}^N$. -/
noncomputable def tugOfWarApproxBR₂ (N : ℕ) (vMax κ vBar cReact : ℝ)
    (u : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ tugOfWarStageTaylor vMax κ vBar cReact (u i))

/-- Definitional unfolding of `tugOfWarApproxBR₂`. -/
lemma tugOfWarApproxBR₂_def (N : ℕ) (vMax κ vBar cReact : ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    tugOfWarApproxBR₂ N vMax κ vBar cReact u =
      WithLp.toLp 2 (fun i ↦ tugOfWarStageTaylor vMax κ vBar cReact (u i)) := by rfl

@[simp]
lemma tugOfWarApproxBR₂_apply_coord (N : ℕ) (vMax κ vBar cReact : ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    tugOfWarApproxBR₂ N vMax κ vBar cReact u i =
      tugOfWarStageTaylor vMax κ vBar cReact (u i) := by rfl

end ModelDefinitions

/-! ### Analytical regularity and stagewise Taylor error bounds for general $N$ -/

section AnalyticalRegularity

/-- Hyperbolic tangent is bounded in magnitude by $1$ across $\mathbb{R}$. -/
theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  have hid := Real.one_sub_tanh_sq x
  have hpos : 0 ≤ 1 / Real.cosh x ^ 2 := by positivity
  have hsq : Real.tanh x ^ 2 ≤ 1 ^ 2 := by linarith
  exact (sq_le_sq.mp hsq).trans_eq abs_one

/-- Hyperbolic tangent is globally $1$-Lipschitz on $\mathbb{R}$. -/
theorem abs_tanh_sub_tanh_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hderiv : ∀ z ∈ (Set.univ : Set ℝ), ‖deriv Real.tanh z‖ ≤ (1 : ℝ) := by
    intro z _
    rw [Real.deriv_tanh, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [Real.one_le_cosh z]) (by positivity)
  simpa only [Real.norm_eq_abs, one_mul] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (Real.hasDerivAt_tanh z).differentiableAt) hderiv convex_univ
    (Set.mem_univ y) (Set.mem_univ x)

/-- Whenever $u_{\min} \le u_{\max}$, `boxControlSet N uMin uMax` is nonempty, convex, and
compact. -/
theorem isCompactConvexFeasible_boxControlSet {N : ℕ} {uMin uMax : ℝ} (hu : uMin ≤ uMax) :
    IsCompactConvexFeasible (boxControlSet N uMin uMax) := by
  rw [isCompactConvexFeasible_iff]
  refine ⟨⟨WithLp.toLp 2 (fun _ : Fin N ↦ uMin), fun _ ↦ ⟨le_rfl, hu⟩⟩,
    fun u₁ hu₁ u₂ hu₂ a b ha hb hab i ↦ (convex_Icc uMin uMax) (hu₁ i) (hu₂ i) ha hb hab, ?_⟩
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨?_, ?_⟩
  · have heq : boxControlSet N uMin uMax =
        ⋂ i : Fin N, (fun u : EuclideanSpace ℝ (Fin N) ↦ u i) ⁻¹' Set.Icc uMin uMax := by
      ext u; simp [boxControlSet_def]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  · let B : ℝ := max |uMin| |uMax|
    refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin N)))
      (r := Real.sqrt N * B) |>.subset fun u hu_mem ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ i : Fin N, ‖u i‖ ^ 2 ≤ B ^ 2 := fun i ↦ by
      obtain ⟨hlo, hhi⟩ := hu_mem i
      have habs : |u i| ≤ B := abs_le.mpr
        ⟨by linarith [neg_abs_le uMin, le_max_left |uMin| |uMax|],
         by linarith [le_abs_self uMax, le_max_right |uMin| |uMax|]⟩
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum : ‖u‖ ^ 2 ≤ (Real.sqrt N * B) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by simp)
    exact le_of_sq_le_sq hsum
      (mul_nonneg (Real.sqrt_nonneg _) (le_trans (abs_nonneg uMin) (le_max_left _ _)))

/-- For $N > 0$ and $u_{\min} < u_{\max}$, `boxControlSet N uMin uMax` is nontrivial. -/
theorem nontrivial_boxControlSet {N : ℕ} {uMin uMax : ℝ} (hN : 0 < N) (hu : uMin < uMax) :
    (boxControlSet N uMin uMax).Nontrivial := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin N ↦ uMin), fun _ ↦ ⟨le_rfl, hu.le⟩,
    WithLp.toLp 2 (fun _ : Fin N ↦ uMax), fun _ ↦ ⟨hu.le, le_rfl⟩, fun heq ↦ hu.ne ?_⟩
  exact congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u ⟨0, hN⟩) heq

/-- Whenever $v_{\max} \ge 0$, `linfBallSet N vMax` is nonempty, convex, and compact. -/
theorem isCompactConvexFeasible_linfBallSet {N : ℕ} {vMax : ℝ} (hv : 0 ≤ vMax) :
    IsCompactConvexFeasible (linfBallSet N vMax) := by
  rw [linfBallSet_eq_boxControlSet]
  exact isCompactConvexFeasible_boxControlSet (by linarith)

/-- For $v_{\max} \ge 0$, `tugOfWarBR₂` maps `boxControlSet N uMin uMax` into
`linfBallSet N vMax` and is Lipschitz with modulus $v_{\max} |\kappa c_{\mathrm{react}}|$. -/
theorem isLipschitzBestResponseMapOn_tugOfWarBR₂ {N : ℕ} {uMin uMax vMax κ vBar cReact : ℝ}
    (hv : 0 ≤ vMax) :
    IsLipschitzBestResponseMapOn (boxControlSet N uMin uMax) (linfBallSet N vMax)
      (vMax * |κ * cReact|) (tugOfWarBR₂ N vMax κ vBar cReact) := by
  rw [isLipschitzBestResponseMapOn_iff]
  refine ⟨fun u _ i ↦ ?_, mul_nonneg hv (abs_nonneg _), fun u₁ _ u₂ _ ↦ ?_⟩
  · rw [tugOfWarBR₂_apply_coord, tugOfWarStageBR_def, abs_mul, abs_of_nonneg hv]
    exact mul_le_of_le_one_right hv (abs_tanh_le_one _)
  · set L₂ : ℝ := vMax * |κ * cReact|
    have hcoord : ∀ i : Fin N,
        ‖(tugOfWarBR₂ N vMax κ vBar cReact u₁ - tugOfWarBR₂ N vMax κ vBar cReact u₂) i‖ ^ 2 ≤
          L₂ ^ 2 * ‖(u₁ - u₂) i‖ ^ 2 := fun i ↦ by
      have hsub : |tugOfWarStageBR vMax κ vBar cReact (u₁ i) -
            tugOfWarStageBR vMax κ vBar cReact (u₂ i)| ≤ L₂ * |u₁ i - u₂ i| := by
        rw [tugOfWarStageBR_def, tugOfWarStageBR_def, ← mul_sub, abs_mul, abs_of_nonneg hv]
        calc vMax * |Real.tanh (κ * (vBar + cReact * u₁ i)) -
                Real.tanh (κ * (vBar + cReact * u₂ i))|
            ≤ vMax * |κ * (vBar + cReact * u₁ i) - κ * (vBar + cReact * u₂ i)| :=
              mul_le_mul_of_nonneg_left (abs_tanh_sub_tanh_le _ _) hv
          _ = L₂ * |u₁ i - u₂ i| := by
              rw [show κ * (vBar + cReact * u₁ i) - κ * (vBar + cReact * u₂ i) =
                (κ * cReact) * (u₁ i - u₂ i) by ring, abs_mul, ← mul_assoc]
      simpa only [PiLp.sub_apply, tugOfWarBR₂_apply_coord, Real.norm_eq_abs, mul_pow] using
        pow_le_pow_left₀ (abs_nonneg _) hsub 2
    have hsum : ‖tugOfWarBR₂ N vMax κ vBar cReact u₁ - tugOfWarBR₂ N vMax κ vBar cReact u₂‖ ^ 2 ≤
        (L₂ * ‖u₁ - u₂‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hcoord i
    exact le_of_sq_le_sq hsum (mul_nonneg (mul_nonneg hv (abs_nonneg _)) (norm_nonneg _))

/-- Exact scalar derivative of `tugOfWarStageBR`. -/
theorem hasDerivAt_tugOfWarStageBR (vMax κ vBar cReact x : ℝ) :
    HasDerivAt (tugOfWarStageBR vMax κ vBar cReact)
      (vMax * (κ * cReact) * (1 / Real.cosh (κ * (vBar + cReact * x)) ^ 2)) x := by
  have hinner : HasDerivAt (fun z : ℝ ↦ κ * (vBar + cReact * z)) (κ * cReact) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul cReact).const_add vBar).const_mul κ
  exact (((Real.hasDerivAt_tanh _).comp x hinner).const_mul vMax).congr_deriv (by ring)

/-- `tugOfWarStageTaylor` equals the first-order Taylor polynomial of `tugOfWarStageBR` at $0$. -/
theorem tugOfWarStageTaylor_eq_firstOrderTaylor (vMax κ vBar cReact x : ℝ) :
    tugOfWarStageTaylor vMax κ vBar cReact x =
      tugOfWarStageBR vMax κ vBar cReact 0 +
        deriv (tugOfWarStageBR vMax κ vBar cReact) 0 * x := by
  have hd := (hasDerivAt_tugOfWarStageBR vMax κ vBar cReact 0).deriv
  simp only [mul_zero, add_zero] at hd
  rw [tugOfWarStageTaylor_def, tugOfWarStageBR_def, hd]
  simp only [mul_zero, add_zero]

/-- Stagewise-to-$\ell_2$ Taylor error bound: a stagewise bound $\varepsilon_{\mathrm{stage}}$
($\ge 0$) on $[u_{\min}, u_{\max}]$ implies an $\ell_2$ error bound of
$\sqrt{N}\,\varepsilon_{\mathrm{stage}}$ across `boxControlSet N uMin uMax`. -/
theorem norm_tugOfWarApproxBR₂_sub_le {N : ℕ} {uMin uMax vMax κ vBar cReact εStage : ℝ}
    (hε : 0 ≤ εStage)
    (hstage : ∀ x ∈ Set.Icc uMin uMax,
      |tugOfWarStageTaylor vMax κ vBar cReact x - tugOfWarStageBR vMax κ vBar cReact x| ≤ εStage)
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ boxControlSet N uMin uMax) :
    ‖tugOfWarApproxBR₂ N vMax κ vBar cReact u - tugOfWarBR₂ N vMax κ vBar cReact u‖ ≤
      Real.sqrt N * εStage := by
  have hsum : ‖tugOfWarApproxBR₂ N vMax κ vBar cReact u -
        tugOfWarBR₂ N vMax κ vBar cReact u‖ ^ 2 ≤ (Real.sqrt N * εStage) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    calc ∑ i : Fin N,
          ‖(tugOfWarApproxBR₂ N vMax κ vBar cReact u - tugOfWarBR₂ N vMax κ vBar cReact u) i‖ ^ 2
        ≤ ∑ _ : Fin N, εStage ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simp only [PiLp.sub_apply, tugOfWarApproxBR₂_apply_coord, tugOfWarBR₂_apply_coord,
            Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hstage (u i) (hu i)) 2
      _ = (N : ℝ) * εStage ^ 2 := by simp
  exact le_of_sq_le_sq hsum (mul_nonneg (Real.sqrt_nonneg _) hε)

/-- Uniform inexact best-response guarantee `IsUniformApproxBestResponseOn` induced by a stagewise
Taylor error bound $\varepsilon_{\mathrm{stage}} \ge 0$ whenever `tugOfWarApproxBR₂` maps into
$X_2$ (in particular for $X_2 = \mathrm{Set.univ}$). -/
theorem isUniformApproxBestResponseOn_tugOfWarApproxBR₂ {N : ℕ}
    {X₂ : Set (EuclideanSpace ℝ (Fin N))} {uMin uMax vMax κ vBar cReact εStage : ℝ}
    (hmaps : Set.MapsTo (tugOfWarApproxBR₂ N vMax κ vBar cReact) (boxControlSet N uMin uMax) X₂)
    (hε : 0 ≤ εStage)
    (hstage : ∀ x ∈ Set.Icc uMin uMax,
      |tugOfWarStageTaylor vMax κ vBar cReact x - tugOfWarStageBR vMax κ vBar cReact x| ≤
        εStage) :
    IsUniformApproxBestResponseOn (boxControlSet N uMin uMax) X₂ (Real.sqrt N * εStage)
      (tugOfWarBR₂ N vMax κ vBar cReact) (tugOfWarApproxBR₂ N vMax κ vBar cReact) :=
  isUniformApproxBestResponseOn_iff.mpr
    ⟨hmaps, fun _ hu ↦ norm_tugOfWarApproxBR₂_sub_le hε hstage hu⟩

/-! ### Impulse sensitivities, state-penalty Hessian, and convex/Lipschitz cost calculus -/

/-- Position impulse-sensitivity vector at step $t$. -/
noncomputable def cartPosSensitivity (N : ℕ) (dt mCart bDrag : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ (cartImpulseState dt mCart bDrag (EuclideanSpace.single i 1) t).1

/-- Velocity impulse-sensitivity vector at step $t$. -/
noncomputable def cartVelSensitivity (N : ℕ) (dt mCart bDrag : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ (cartImpulseState dt mCart bDrag (EuclideanSpace.single i 1) t).2

private lemma cartImpulseState_eq_sum_single {N : ℕ} (dt mCart bDrag : ℝ)
    (w : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    cartImpulseState dt mCart bDrag w t =
      ∑ i : Fin N, w i • cartImpulseState dt mCart bDrag (EuclideanSpace.single i 1) t := by
  have hw : w = ∑ i : Fin N, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [← cartImpulseStateLM_apply N]
  simp only [map_sum, map_smul, cartImpulseStateLM_apply]

private lemma cartState_fst_eq_inner {N : ℕ} (dt mCart bDrag : ℝ)
    (u v : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    (cartState dt mCart bDrag u v t).1 =
      inner ℝ (cartPosSensitivity N dt mCart bDrag t) (u - v) := by
  rw [cartState_eq_cartImpulseState_sub, cartImpulseState_eq_sum_single, Prod.fst_sum]
  simp [PiLp.inner_apply, cartPosSensitivity]

private lemma cartState_snd_eq_inner {N : ℕ} (dt mCart bDrag : ℝ)
    (u v : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    (cartState dt mCart bDrag u v t).2 =
      inner ℝ (cartVelSensitivity N dt mCart bDrag t) (u - v) := by
  rw [cartState_eq_cartImpulseState_sub, cartImpulseState_eq_sum_single, Prod.snd_sum]
  simp [PiLp.inner_apply, cartVelSensitivity]

/-- Self-adjoint positive semidefinite Hessian operator $M : \mathbb{R}^N \toL[\mathbb{R}]
\mathbb{R}^N$ of the state-penalty quadratic form with respect to $u - v$. -/
noncomputable def tugOfWarStateHessian (N : ℕ) (dt mCart bDrag qPos qVel : ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ∑ s : Fin N,
    (qPos • (innerSL ℝ (cartPosSensitivity N dt mCart bDrag (s.1 + 1))).smulRight
        (cartPosSensitivity N dt mCart bDrag (s.1 + 1)) +
      qVel • (innerSL ℝ (cartVelSensitivity N dt mCart bDrag (s.1 + 1))).smulRight
        (cartVelSensitivity N dt mCart bDrag (s.1 + 1)))

/-- Evaluation of `tugOfWarStateHessian` on $w \in \mathbb{R}^N$. -/
lemma tugOfWarStateHessian_apply (N : ℕ) (dt mCart bDrag qPos qVel : ℝ)
    (w : EuclideanSpace ℝ (Fin N)) :
    tugOfWarStateHessian N dt mCart bDrag qPos qVel w =
      ∑ s : Fin N,
        (qPos • inner ℝ (cartPosSensitivity N dt mCart bDrag (s.1 + 1)) w •
            cartPosSensitivity N dt mCart bDrag (s.1 + 1) +
          qVel • inner ℝ (cartVelSensitivity N dt mCart bDrag (s.1 + 1)) w •
            cartVelSensitivity N dt mCart bDrag (s.1 + 1)) := by
  simp [tugOfWarStateHessian]

/-- Self-adjointness of `tugOfWarStateHessian`: $\langle M w_1, w_2 \rangle = \langle w_1, M w_2
\rangle$. -/
theorem inner_tugOfWarStateHessian_comm {N : ℕ} (dt mCart bDrag qPos qVel : ℝ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (tugOfWarStateHessian N dt mCart bDrag qPos qVel w₁) w₂ =
      inner ℝ w₁ (tugOfWarStateHessian N dt mCart bDrag qPos qVel w₂) := by
  rw [tugOfWarStateHessian_apply, tugOfWarStateHessian_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm w₁]
  ring

/-- Positive semidefiniteness of `tugOfWarStateHessian` for $q_{\mathrm{pos}}, q_{\mathrm{vel}}
\ge 0$. -/
theorem inner_tugOfWarStateHessian_self_nonneg {N : ℕ} {dt mCart bDrag qPos qVel : ℝ}
    (hqPos : 0 ≤ qPos) (hqVel : 0 ≤ qVel) (w : EuclideanSpace ℝ (Fin N)) :
    0 ≤ inner ℝ (tugOfWarStateHessian N dt mCart bDrag qPos qVel w) w := by
  rw [tugOfWarStateHessian_apply, sum_inner]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  simp only [inner_add_left, real_inner_smul_left, ← sq]
  positivity

/-- Linear displacement-reward gradient vector $c = r_{\mathrm{pull}} \sum_{s=1}^N p_s$. -/
noncomputable def tugOfWarPullGrad (N : ℕ) (dt mCart bDrag rPull : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  rPull • ∑ s : Fin N, cartPosSensitivity N dt mCart bDrag (s.1 + 1)

/-- Definitional unfolding of `tugOfWarPullGrad`. -/
lemma tugOfWarPullGrad_def (N : ℕ) (dt mCart bDrag rPull : ℝ) :
    tugOfWarPullGrad N dt mCart bDrag rPull =
      rPull • ∑ s : Fin N, cartPosSensitivity N dt mCart bDrag (s.1 + 1) := by rfl

/-- Explicit trace upper bound $\mathrm{Tr}(M) = \sum_{s=1}^N (q_{\mathrm{pos}} \|p_s\|^2 +
q_{\mathrm{vel}} \|\dot{p}_s\|^2)$ for `‖tugOfWarStateHessian ...‖`. -/
noncomputable def tugOfWarStateTrace (N : ℕ) (dt mCart bDrag qPos qVel : ℝ) : ℝ :=
  ∑ s : Fin N, ∑ i : Fin N,
    (qPos * (cartImpulseState dt mCart bDrag (EuclideanSpace.single i 1) (s.1 + 1)).1 ^ 2 +
      qVel * (cartImpulseState dt mCart bDrag (EuclideanSpace.single i 1) (s.1 + 1)).2 ^ 2)

/-- Definitional unfolding of `tugOfWarStateTrace`. -/
lemma tugOfWarStateTrace_def (N : ℕ) (dt mCart bDrag qPos qVel : ℝ) :
    tugOfWarStateTrace N dt mCart bDrag qPos qVel =
      ∑ s : Fin N, ∑ i : Fin N,
        (qPos * (cartImpulseState dt mCart bDrag (EuclideanSpace.single i 1) (s.1 + 1)).1 ^ 2 +
          qVel *
            (cartImpulseState dt mCart bDrag (EuclideanSpace.single i 1) (s.1 + 1)).2 ^ 2) := by
  rfl

/-- Operator-norm bound `‖M‖ ≤ Tr(M)` for nonnegative state weights. -/
theorem norm_tugOfWarStateHessian_le_trace {N : ℕ} {dt mCart bDrag qPos qVel : ℝ}
    (hqPos : 0 ≤ qPos) (hqVel : 0 ≤ qVel) :
    ‖tugOfWarStateHessian N dt mCart bDrag qPos qVel‖ ≤
      tugOfWarStateTrace N dt mCart bDrag qPos qVel := by
  have htr_nn : 0 ≤ tugOfWarStateTrace N dt mCart bDrag qPos qVel := by
    rw [tugOfWarStateTrace_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ htr_nn fun w ↦ ?_
  rw [tugOfWarStateHessian_apply, tugOfWarStateTrace_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  set p := cartPosSensitivity N dt mCart bDrag (s.1 + 1)
  set v := cartVelSensitivity N dt mCart bDrag (s.1 + 1)
  have hterm : ∀ {q : ℝ} (hq : 0 ≤ q) (a : EuclideanSpace ℝ (Fin N)),
      ‖q • inner ℝ a w • a‖ ≤ q * ‖a‖ ^ 2 * ‖w‖ := fun {q} hq a ↦ by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hq, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm a w) (norm_nonneg a)) hq).trans_eq
      (by ring)
  have hnorm_p : ‖p‖ ^ 2 = ∑ i : Fin N,
      (cartImpulseState dt mCart bDrag (EuclideanSpace.single i 1) (s.1 + 1)).1 ^ 2 := by
    simp [p, cartPosSensitivity, PiLp.norm_sq_eq_of_L2]
  have hnorm_v : ‖v‖ ^ 2 = ∑ i : Fin N,
      (cartImpulseState dt mCart bDrag (EuclideanSpace.single i 1) (s.1 + 1)).2 ^ 2 := by
    simp [v, cartVelSensitivity, PiLp.norm_sq_eq_of_L2]
  calc ‖qPos • inner ℝ p w • p + qVel • inner ℝ v w • v‖
      ≤ ‖qPos • inner ℝ p w • p‖ + ‖qVel • inner ℝ v w • v‖ := norm_add_le _ _
    _ ≤ qPos * ‖p‖ ^ 2 * ‖w‖ + qVel * ‖v‖ ^ 2 * ‖w‖ :=
        add_le_add (hterm hqPos p) (hterm hqVel v)
    _ = (qPos * ‖p‖ ^ 2 + qVel * ‖v‖ ^ 2) * ‖w‖ := by ring
    _ = (∑ i : Fin N,
          (qPos * (cartImpulseState dt mCart bDrag (EuclideanSpace.single i 1) (s.1 + 1)).1 ^ 2 +
            qVel *
              (cartImpulseState dt mCart bDrag (EuclideanSpace.single i 1) (s.1 + 1)).2 ^ 2)) *
          ‖w‖ := by
        rw [hnorm_p, hnorm_v, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

private lemma tugOfWarCost_eq_inner_form {N : ℕ} (dt mCart bDrag qU qPos qVel rPull γ : ℝ)
    (u v : EuclideanSpace ℝ (Fin N)) :
    tugOfWarCost dt mCart bDrag qU qPos qVel rPull γ u v =
      qU / 2 * ‖u‖ ^ 2 +
        (1 / 2) * ∑ s : Fin N,
          (qPos * inner ℝ (cartPosSensitivity N dt mCart bDrag (s.1 + 1)) (u - v) ^ 2 +
            qVel * inner ℝ (cartVelSensitivity N dt mCart bDrag (s.1 + 1)) (u - v) ^ 2) -
        inner ℝ (tugOfWarPullGrad N dt mCart bDrag rPull) (u - v) +
        γ * inner ℝ u v := by
  have h1 : ∑ s : Fin N,
      (qPos * (cartState dt mCart bDrag u v (s.1 + 1)).1 ^ 2 +
        qVel * (cartState dt mCart bDrag u v (s.1 + 1)).2 ^ 2) =
    ∑ s : Fin N,
      (qPos * inner ℝ (cartPosSensitivity N dt mCart bDrag (s.1 + 1)) (u - v) ^ 2 +
        qVel * inner ℝ (cartVelSensitivity N dt mCart bDrag (s.1 + 1)) (u - v) ^ 2) :=
    Finset.sum_congr rfl fun s _ ↦ by rw [cartState_fst_eq_inner, cartState_snd_eq_inner]
  have h2 : ∑ s : Fin N, (cartState dt mCart bDrag u v (s.1 + 1)).1 =
      ∑ s : Fin N, inner ℝ (cartPosSensitivity N dt mCart bDrag (s.1 + 1)) (u - v) :=
    Finset.sum_congr rfl fun s _ ↦ cartState_fst_eq_inner dt mCart bDrag u v (s.1 + 1)
  rw [tugOfWarCost_def, h1, h2, tugOfWarPullGrad_def, real_inner_smul_left, sum_inner]

private lemma hasGradientAt_add_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).add (hasGradientAt_iff_hasFDerivAt.mp hg)

private lemma hasGradientAt_sub_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).sub (hasGradientAt_iff_hasFDerivAt.mp hg)

private lemma hasGradientAt_const_mul_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {f' x : E} (c : ℝ)
    (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  have hd : HasDerivAt (fun t : ℝ ↦ c * t) (c * 1) (f x) := (hasDerivAt_id (f x)).const_mul c
  simpa only [mul_one, Function.comp_def] using hd.comp_hasGradientAt hf

private lemma hasGradientAt_sum_real {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (I : Finset ι) {f : ι → E → ℝ} {f' : ι → E} {x : E}
    (hf : ∀ i ∈ I, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ I, f i y) (∑ i ∈ I, f' i) x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    simp only [sub_zero, inner_zero_left]
    exact Asymptotics.isLittleO_zero _ _
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hasGradientAt_add_real (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasGradientAt_inner_sub_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a v u : E) :
    HasGradientAt (fun y ↦ inner ℝ a (y - v)) a u := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hzero : (fun h : E ↦ inner ℝ a (u + h - v) - inner ℝ a (u - v) - inner ℝ a h) =
      fun _ ↦ 0 := by
    ext h
    rw [show u + h - v = (u - v) + h by abel, inner_add_right]
    ring
  rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

private lemma hasGradientAt_mul_inner_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (q : ℝ) (a v u : E) :
    HasGradientAt (fun y ↦ q * inner ℝ a (y - v) ^ 2) ((2 * q * inner ℝ a (u - v)) • a) u := by
  let g : E → ℝ := fun y ↦ inner ℝ a (y - v)
  have hsq : HasDerivAt (fun t : ℝ ↦ q * t ^ 2) (2 * q * g u) (g u) := by
    have ht : HasDerivAt (fun t : ℝ ↦ t * t) (1 * g u + g u * 1) (g u) :=
      (hasDerivAt_id (g u)).mul (hasDerivAt_id (g u))
    refine ((ht.const_mul q).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp; ring)).congr_deriv (by ring)
  simpa only [Function.comp_def, g] using
    hsq.comp_hasGradientAt (hasGradientAt_inner_sub_const a v u)

/-- Exact Fréchet gradient of $u \mapsto \text{`tugOfWarCost`}\dots u\,v$ at $(u, v)$. -/
theorem hasGradientAt_tugOfWarCost {N : ℕ} (dt mCart bDrag qU qPos qVel rPull γ : ℝ)
    (u v : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun y ↦ tugOfWarCost dt mCart bDrag qU qPos qVel rPull γ y v)
      (qU • u + tugOfWarStateHessian N dt mCart bDrag qPos qVel (u - v) -
        tugOfWarPullGrad N dt mCart bDrag rPull + γ • v) u := by
  have hquad :
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ qU / 2 * ‖y‖ ^ 2) (qU • u) u := by
    simpa only [add_zero] using TauCeti.hasGradientAt_mul_norm_sq_add qU 0 u
  have hstate := hasGradientAt_const_mul_real (1 / 2 : ℝ) <|
    hasGradientAt_sum_real (Finset.univ : Finset (Fin N))
      (f := fun s y ↦ qPos * inner ℝ (cartPosSensitivity N dt mCart bDrag (s.1 + 1)) (y - v) ^ 2 +
        qVel * inner ℝ (cartVelSensitivity N dt mCart bDrag (s.1 + 1)) (y - v) ^ 2)
      (fun _ _ ↦ hasGradientAt_add_real (hasGradientAt_mul_inner_sub_sq qPos _ v u)
        (hasGradientAt_mul_inner_sub_sq qVel _ v u))
  have hstate_eq : (1 / 2 : ℝ) • ∑ s : Fin N,
      (((2 * qPos * inner ℝ (cartPosSensitivity N dt mCart bDrag (s.1 + 1)) (u - v)) •
          cartPosSensitivity N dt mCart bDrag (s.1 + 1)) +
        ((2 * qVel * inner ℝ (cartVelSensitivity N dt mCart bDrag (s.1 + 1)) (u - v)) •
          cartVelSensitivity N dt mCart bDrag (s.1 + 1))) =
      tugOfWarStateHessian N dt mCart bDrag qPos qVel (u - v) := by
    rw [tugOfWarStateHessian_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  rw [hstate_eq] at hstate
  have hpull := hasGradientAt_inner_sub_const (tugOfWarPullGrad N dt mCart bDrag rPull) v u
  have hbilin : HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ γ * inner ℝ y v) (γ • v) u :=
    (hasGradientAt_const_mul_real γ (hasGradientAt_inner_sub_const v 0 u)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [real_inner_comm])
  exact (hasGradientAt_add_real
    (hasGradientAt_sub_real (hasGradientAt_add_real hquad hstate) hpull)
    hbilin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      tugOfWarCost_eq_inner_form dt mCart bDrag qU qPos qVel rPull γ y v)

/-- Closed-form expression for `partialGrad₁` of `tugOfWarCost`:
$\nabla_u J_1(u, v) = q_U u + M(u - v) - c + \gamma v$. -/
theorem partialGrad₁_tugOfWarCost {N : ℕ} (dt mCart bDrag qU qPos qVel rPull γ : ℝ)
    (u v : EuclideanSpace ℝ (Fin N)) :
    partialGrad₁ (tugOfWarCost dt mCart bDrag qU qPos qVel rPull γ) u v =
      qU • u + tugOfWarStateHessian N dt mCart bDrag qPos qVel (u - v) -
        tugOfWarPullGrad N dt mCart bDrag rPull + γ • v := by
  rw [partialGrad₁_def]
  exact (hasGradientAt_tugOfWarCost dt mCart bDrag qU qPos qVel rPull γ u v).gradient

/-- Joint continuity, slicewise differentiability, and $q_U$-strong convexity of `tugOfWarCost` on
any convex set $X_1$ and opponent set $X_2$ for $q_U > 0$ and $q_{\mathrm{pos}}, q_{\mathrm{vel}}
\ge 0$. -/
theorem isStronglyConvexDiffCostOn_tugOfWarCost {N : ℕ}
    {X₁ X₂ : Set (EuclideanSpace ℝ (Fin N))} (hX₁ : Convex ℝ X₁)
    {dt mCart bDrag qU qPos qVel rPull γ : ℝ}
    (hqU : 0 < qU) (hqPos : 0 ≤ qPos) (hqVel : 0 ≤ qVel) :
    IsStronglyConvexDiffCostOn X₁ X₂ qU
      (tugOfWarCost dt mCart bDrag qU qPos qVel rPull γ) := by
  rw [isStronglyConvexDiffCostOn_iff]
  refine ⟨?_, hqU, fun v _ u _ ↦
    (hasGradientAt_tugOfWarCost dt mCart bDrag qU qPos qVel rPull γ u v).differentiableAt,
    fun v _ ↦ ?_⟩
  · have hcont : Continuous
        (Function.uncurry (tugOfWarCost (N := N) dt mCart bDrag qU qPos qVel rPull γ)) := by
      have heq : Function.uncurry (tugOfWarCost (N := N) dt mCart bDrag qU qPos qVel rPull γ) =
          fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
            qU / 2 * ‖p.1‖ ^ 2 +
              (1 / 2) * ∑ s : Fin N,
                (qPos * inner ℝ (cartPosSensitivity N dt mCart bDrag (s.1 + 1)) (p.1 - p.2) ^ 2 +
                  qVel *
                    inner ℝ (cartVelSensitivity N dt mCart bDrag (s.1 + 1)) (p.1 - p.2) ^ 2) -
              inner ℝ (tugOfWarPullGrad N dt mCart bDrag rPull) (p.1 - p.2) +
              γ * inner ℝ p.1 p.2 := by
        ext ⟨u, v⟩; exact tugOfWarCost_eq_inner_form dt mCart bDrag qU qPos qVel rPull γ u v
      rw [heq]; fun_prop
    exact hcont.continuousOn
  · rw [strongConvexOn_iff_convex]
    refine ⟨hX₁, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
    have haff : ∀ z : EuclideanSpace ℝ (Fin N),
        inner ℝ z ((a • u₁ + b • u₂) - v) = a * inner ℝ z (u₁ - v) + b * inner ℝ z (u₂ - v) := by
      intro z
      have hv_split : (a • u₁ + b • u₂) - v = a • (u₁ - v) + b • (u₂ - v) := by
        calc (a • u₁ + b • u₂) - v = (a • u₁ + b • u₂) - (a + b) • v := by rw [hab, one_smul]
          _ = a • (u₁ - v) + b • (u₂ - v) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hv_split, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hsq_conv : ∀ t₁ t₂ : ℝ, (a * t₁ + b * t₂) ^ 2 ≤ a * t₁ ^ 2 + b * t₂ ^ 2 := by
      intro t₁ t₂
      have hb_eq : b = 1 - a := by linarith
      have hid : a * t₁ ^ 2 + (1 - a) * t₂ ^ 2 - (a * t₁ + (1 - a) * t₂) ^ 2 =
          a * (1 - a) * (t₁ - t₂) ^ 2 := by ring
      rw [← hb_eq] at hid
      nlinarith [mul_nonneg ha hb, sq_nonneg (t₁ - t₂)]
    have hsum_le : ∑ s : Fin N,
        (qPos * inner ℝ (cartPosSensitivity N dt mCart bDrag (s.1 + 1))
            ((a • u₁ + b • u₂) - v) ^ 2 +
          qVel * inner ℝ (cartVelSensitivity N dt mCart bDrag (s.1 + 1))
            ((a • u₁ + b • u₂) - v) ^ 2) ≤
      a * ∑ s : Fin N,
        (qPos * inner ℝ (cartPosSensitivity N dt mCart bDrag (s.1 + 1)) (u₁ - v) ^ 2 +
          qVel * inner ℝ (cartVelSensitivity N dt mCart bDrag (s.1 + 1)) (u₁ - v) ^ 2) +
      b * ∑ s : Fin N,
        (qPos * inner ℝ (cartPosSensitivity N dt mCart bDrag (s.1 + 1)) (u₂ - v) ^ 2 +
          qVel * inner ℝ (cartVelSensitivity N dt mCart bDrag (s.1 + 1)) (u₂ - v) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [haff, haff]
      have hp := mul_le_mul_of_nonneg_left
        (hsq_conv (inner ℝ (cartPosSensitivity N dt mCart bDrag (s.1 + 1)) (u₁ - v))
          (inner ℝ (cartPosSensitivity N dt mCart bDrag (s.1 + 1)) (u₂ - v))) hqPos
      have hv' := mul_le_mul_of_nonneg_left
        (hsq_conv (inner ℝ (cartVelSensitivity N dt mCart bDrag (s.1 + 1)) (u₁ - v))
          (inner ℝ (cartVelSensitivity N dt mCart bDrag (s.1 + 1)) (u₂ - v))) hqVel
      linarith
    simp only [tugOfWarCost_eq_inner_form, smul_eq_mul]
    rw [haff (tugOfWarPullGrad N dt mCart bDrag rPull), inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    linarith

/-- Specialization of `isStronglyConvexDiffCostOn_tugOfWarCost` to `boxControlSet N uMin uMax`. -/
theorem isStronglyConvexDiffCostOn_boxControlSet_tugOfWarCost {N : ℕ}
    {X₂ : Set (EuclideanSpace ℝ (Fin N))} {uMin uMax dt mCart bDrag qU qPos qVel rPull γ : ℝ}
    (hqU : 0 < qU) (hqPos : 0 ≤ qPos) (hqVel : 0 ≤ qVel) :
    IsStronglyConvexDiffCostOn (boxControlSet N uMin uMax) X₂ qU
      (tugOfWarCost dt mCart bDrag qU qPos qVel rPull γ) := by
  refine isStronglyConvexDiffCostOn_tugOfWarCost (X₁ := boxControlSet N uMin uMax) ?_ hqU hqPos
    hqVel
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab i
  exact (convex_Icc uMin uMax) (mem_boxControlSet_iff.mp hu₁ i) (mem_boxControlSet_iff.mp hu₂ i)
    ha hb hab

/-- Own-gradient $L_1$-smoothness of `tugOfWarCost` on arbitrary $X_1, X_2$ for any
$L_1 \ge |q_U| + \|M\|$. -/
theorem isOwnGradLipschitzOn_tugOfWarCost {N : ℕ}
    {X₁ X₂ : Set (EuclideanSpace ℝ (Fin N))} {dt mCart bDrag qU qPos qVel rPull γ L₁ : ℝ}
    (hL₁ : |qU| + ‖tugOfWarStateHessian N dt mCart bDrag qPos qVel‖ ≤ L₁) :
    IsOwnGradLipschitzOn X₁ X₂ L₁ (tugOfWarCost dt mCart bDrag qU qPos qVel rPull γ) := by
  rw [isOwnGradLipschitzOn_iff]
  intro v _ u₁ _ u₂ _
  set M := tugOfWarStateHessian N dt mCart bDrag qPos qVel
  have hM : M (u₁ - v) - M (u₂ - v) = M (u₁ - u₂) := by rw [← map_sub]; congr 1; abel
  have hdiff : partialGrad₁ (tugOfWarCost dt mCart bDrag qU qPos qVel rPull γ) u₁ v -
      partialGrad₁ (tugOfWarCost dt mCart bDrag qU qPos qVel rPull γ) u₂ v =
      qU • (u₁ - u₂) + M (u₁ - u₂) := by
    rw [partialGrad₁_tugOfWarCost, partialGrad₁_tugOfWarCost]
    calc (qU • u₁ + M (u₁ - v) - tugOfWarPullGrad N dt mCart bDrag rPull + γ • v) -
          (qU • u₂ + M (u₂ - v) - tugOfWarPullGrad N dt mCart bDrag rPull + γ • v)
        = (qU • u₁ - qU • u₂) + (M (u₁ - v) - M (u₂ - v)) := by abel
      _ = qU • (u₁ - u₂) + M (u₁ - u₂) := by rw [← smul_sub, hM]
  rw [hdiff]
  calc ‖qU • (u₁ - u₂) + M (u₁ - u₂)‖
      ≤ ‖qU • (u₁ - u₂)‖ + ‖M (u₁ - u₂)‖ := norm_add_le _ _
    _ ≤ |qU| * ‖u₁ - u₂‖ + ‖M‖ * ‖u₁ - u₂‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact add_le_add le_rfl (M.le_opNorm _)
    _ = (|qU| + ‖M‖) * ‖u₁ - u₂‖ := by ring
    _ ≤ L₁ * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right hL₁ (norm_nonneg _)

/-- Cross-gradient $L_{12}$-Lipschitz continuity of `tugOfWarCost` on arbitrary $X_1, X_2$
(including $X_2 = \mathrm{Set.univ}$) for any $L_{12} \ge |\gamma| + \|M\|$. -/
theorem isCrossGradLipschitzOn_tugOfWarCost {N : ℕ}
    {X₁ X₂ : Set (EuclideanSpace ℝ (Fin N))} {dt mCart bDrag qU qPos qVel rPull γ L₁₂ : ℝ}
    (hL₁₂ : |γ| + ‖tugOfWarStateHessian N dt mCart bDrag qPos qVel‖ ≤ L₁₂) :
    IsCrossGradLipschitzOn X₁ X₂ L₁₂ (tugOfWarCost dt mCart bDrag qU qPos qVel rPull γ) := by
  rw [isCrossGradLipschitzOn_iff]
  refine ⟨le_trans (add_nonneg (abs_nonneg γ) (norm_nonneg _)) hL₁₂, fun u _ v₁ _ v₂ _ ↦ ?_⟩
  set M := tugOfWarStateHessian N dt mCart bDrag qPos qVel
  have hM : M (u - v₁) - M (u - v₂) = -M (v₁ - v₂) := by
    rw [← map_sub, ← map_neg]; congr 1; abel
  have hdiff : partialGrad₁ (tugOfWarCost dt mCart bDrag qU qPos qVel rPull γ) u v₁ -
      partialGrad₁ (tugOfWarCost dt mCart bDrag qU qPos qVel rPull γ) u v₂ =
      γ • (v₁ - v₂) - M (v₁ - v₂) := by
    rw [partialGrad₁_tugOfWarCost, partialGrad₁_tugOfWarCost]
    calc (qU • u + M (u - v₁) - tugOfWarPullGrad N dt mCart bDrag rPull + γ • v₁) -
          (qU • u + M (u - v₂) - tugOfWarPullGrad N dt mCart bDrag rPull + γ • v₂)
        = (γ • v₁ - γ • v₂) + (M (u - v₁) - M (u - v₂)) := by abel
      _ = γ • (v₁ - v₂) - M (v₁ - v₂) := by rw [← smul_sub, hM]; abel
  rw [hdiff]
  calc ‖γ • (v₁ - v₂) - M (v₁ - v₂)‖
      ≤ ‖γ • (v₁ - v₂)‖ + ‖M (v₁ - v₂)‖ := norm_sub_le _ _
    _ ≤ |γ| * ‖v₁ - v₂‖ + ‖M‖ * ‖v₁ - v₂‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact add_le_add le_rfl (M.le_opNorm _)
    _ = (|γ| + ‖M‖) * ‖v₁ - v₂‖ := by ring
    _ ≤ L₁₂ * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_right hL₁₂ (norm_nonneg _)

end AnalyticalRegularity

end Papers.arxiv_2603_17058
