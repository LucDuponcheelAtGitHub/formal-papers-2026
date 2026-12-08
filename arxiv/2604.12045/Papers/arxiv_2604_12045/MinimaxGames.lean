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
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Papers.arxiv_2604_12045.Prerequisites.Optimization.VariationalAnalysis.AlphaPLGrowth
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2604_12045.BestResponse
public import Papers.arxiv_2604_12045.Sublevel

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Invex-Incave Minimax Games and Connected Solution Sets

Formalization of Section 3.1 and minimax auxiliary results of `arXiv:2604.12045v1`
(`chapters/{games,appendix}.tex`): `\label{assum:minmaxinvex}`,
`\label{def:lilc}`–`\label{thm:lilc}`, the local error-bound definition and `\label{prop:EB}`,
and `\label{def:2PL}`–`\label{prop:PLconnected}`.

## Source correspondence & errata

In Local Error Bound (`appendix.tex:324-330`), the literal inequality pairs
`gradX f x yBar` with `d(x, BR_x(yBar))` and `gradY f xBar y` with `d(y, BR_y(xBar))` along
coordinate slices at `(xBar, yBar)`, whereas the proof of `\label{prop:EB}` (`appendix.tex:342`)
uses `d(yBar, BR_y(x)) ≤ ν_yBar ‖gradY f x yBar‖` for `x` near `xBar` (and symmetrically in `y`).
As witnessed by `ebSliceCounterexample`, the literal slicewise condition with global invex-incave
growth and globally Lipschitz partial gradients does not imply `minimaxSet f = saddleSet f`. Both
`HasSliceLocalErrorBound` (with disproof) and repaired `HasJointLocalErrorBound` (with full proof)
are formalized here.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_12045

open Filter Set Topology
open scoped Gradient NNReal RealInnerProductSpace

/-! ### Minimax objectives, best responses, solution sets, and partial gradients -/

section MinimaxDefs

variable {E₁ E₂ : Type*}

/-- Primal worst-case objective $F(x) = \sup_{y} f(x, y)$. -/
def primalObj (f : E₁ × E₂ → ℝ) (x : E₁) : ℝ := sSup (Set.range (fun y ↦ f (x, y)))

/-- Definitional equality for `primalObj`. -/
theorem primalObj_def (f : E₁ × E₂ → ℝ) :
    primalObj f = fun x ↦ sSup (Set.range (fun y ↦ f (x, y))) := by rfl
@[simp] theorem primalObj_apply (f : E₁ × E₂ → ℝ) (x : E₁) :
    primalObj f x = sSup (Set.range (fun y ↦ f (x, y))) := by rfl

/-- Dual best-case objective $G(y) = \inf_{x} f(x, y)$. -/
def dualObj (f : E₁ × E₂ → ℝ) (y : E₂) : ℝ := sInf (Set.range (fun x ↦ f (x, y)))

/-- Definitional equality for `dualObj`. -/
theorem dualObj_def (f : E₁ × E₂ → ℝ) :
    dualObj f = fun y ↦ sInf (Set.range (fun x ↦ f (x, y))) := by rfl
@[simp] theorem dualObj_apply (f : E₁ × E₂ → ℝ) (y : E₂) :
    dualObj f y = sInf (Set.range (fun x ↦ f (x, y))) := by rfl

/-- Best-response set $\mathrm{BR}_x(y) = \arg\min_{x'} f(x', y)$ of the minimizing player. -/
def bestResponseX (f : E₁ × E₂ → ℝ) (y : E₂) : Set E₁ :=
  {x : E₁ | IsMinOn (fun x' ↦ f (x', y)) Set.univ x}

/-- Definitional equality for `bestResponseX`. -/
theorem bestResponseX_def (f : E₁ × E₂ → ℝ) (y : E₂) :
    bestResponseX f y = {x : E₁ | IsMinOn (fun x' ↦ f (x', y)) Set.univ x} := by rfl
@[simp] theorem mem_bestResponseX_iff {f : E₁ × E₂ → ℝ} {y : E₂} {x : E₁} :
    x ∈ bestResponseX f y ↔ IsMinOn (fun x' ↦ f (x', y)) Set.univ x := Iff.rfl

/-- Best-response set $\mathrm{BR}_y(x) = \arg\max_{y'} f(x, y')$ of the maximizing player. -/
def bestResponseY (f : E₁ × E₂ → ℝ) (x : E₁) : Set E₂ :=
  {y : E₂ | IsMaxOn (fun y' ↦ f (x, y')) Set.univ y}

/-- Definitional equality for `bestResponseY`. -/
theorem bestResponseY_def (f : E₁ × E₂ → ℝ) (x : E₁) :
    bestResponseY f x = {y : E₂ | IsMaxOn (fun y' ↦ f (x, y')) Set.univ y} := by rfl
@[simp] theorem mem_bestResponseY_iff {f : E₁ × E₂ → ℝ} {x : E₁} {y : E₂} :
    y ∈ bestResponseY f x ↔ IsMaxOn (fun y' ↦ f (x, y')) Set.univ y := Iff.rfl

/-- Primal optimal set $X = \arg\min_x F(x)$. -/
def primalOptSet (f : E₁ × E₂ → ℝ) : Set E₁ := {x : E₁ | IsMinOn (primalObj f) Set.univ x}

/-- Definitional equality for `primalOptSet`. -/
theorem primalOptSet_def (f : E₁ × E₂ → ℝ) :
    primalOptSet f = {x : E₁ | IsMinOn (primalObj f) Set.univ x} := by rfl
@[simp] theorem mem_primalOptSet_iff {f : E₁ × E₂ → ℝ} {x : E₁} :
    x ∈ primalOptSet f ↔ IsMinOn (primalObj f) Set.univ x := Iff.rfl

/-- Dual optimal set $Y = \arg\max_y G(y)$. -/
def dualOptSet (f : E₁ × E₂ → ℝ) : Set E₂ := {y : E₂ | IsMaxOn (dualObj f) Set.univ y}

/-- Definitional equality for `dualOptSet`. -/
theorem dualOptSet_def (f : E₁ × E₂ → ℝ) :
    dualOptSet f = {y : E₂ | IsMaxOn (dualObj f) Set.univ y} := by rfl
@[simp] theorem mem_dualOptSet_iff {f : E₁ × E₂ → ℝ} {y : E₂} :
    y ∈ dualOptSet f ↔ IsMaxOn (dualObj f) Set.univ y := Iff.rfl

/-- A pair `p = (x*, y*)` is a *minimax point* if `y* ∈ BR_y(x*)` and `x* ∈ X`. -/
def IsMinimaxPoint (f : E₁ × E₂ → ℝ) (p : E₁ × E₂) : Prop :=
  p.2 ∈ bestResponseY f p.1 ∧ p.1 ∈ primalOptSet f

/-- Definitional equality for `IsMinimaxPoint`. -/
theorem isMinimaxPoint_def (f : E₁ × E₂ → ℝ) (p : E₁ × E₂) :
    IsMinimaxPoint f p = (p.2 ∈ bestResponseY f p.1 ∧ p.1 ∈ primalOptSet f) := by rfl
@[simp] theorem isMinimaxPoint_iff {f : E₁ × E₂ → ℝ} {p : E₁ × E₂} :
    IsMinimaxPoint f p ↔ p.2 ∈ bestResponseY f p.1 ∧ p.1 ∈ primalOptSet f := Iff.rfl

/-- A pair `p = (x*, y*)` is a *maximin point* if `x* ∈ BR_x(y*)` and `y* ∈ Y`. -/
def IsMaximinPoint (f : E₁ × E₂ → ℝ) (p : E₁ × E₂) : Prop :=
  p.1 ∈ bestResponseX f p.2 ∧ p.2 ∈ dualOptSet f

/-- Definitional equality for `IsMaximinPoint`. -/
theorem isMaximinPoint_def (f : E₁ × E₂ → ℝ) (p : E₁ × E₂) :
    IsMaximinPoint f p = (p.1 ∈ bestResponseX f p.2 ∧ p.2 ∈ dualOptSet f) := by rfl
@[simp] theorem isMaximinPoint_iff {f : E₁ × E₂ → ℝ} {p : E₁ × E₂} :
    IsMaximinPoint f p ↔ p.1 ∈ bestResponseX f p.2 ∧ p.2 ∈ dualOptSet f := Iff.rfl

/-- Set of minimax points $\underline{M}$. -/
def minimaxSet (f : E₁ × E₂ → ℝ) : Set (E₁ × E₂) := {p : E₁ × E₂ | IsMinimaxPoint f p}

/-- Definitional equality for `minimaxSet`. -/
theorem minimaxSet_def (f : E₁ × E₂ → ℝ) : minimaxSet f = {p | IsMinimaxPoint f p} := by rfl
@[simp] theorem mem_minimaxSet_iff {f : E₁ × E₂ → ℝ} {p : E₁ × E₂} :
    p ∈ minimaxSet f ↔ IsMinimaxPoint f p := Iff.rfl

/-- Set of maximin points $\overline{M}$. -/
def maximinSet (f : E₁ × E₂ → ℝ) : Set (E₁ × E₂) := {p : E₁ × E₂ | IsMaximinPoint f p}

/-- Definitional equality for `maximinSet`. -/
theorem maximinSet_def (f : E₁ × E₂ → ℝ) : maximinSet f = {p | IsMaximinPoint f p} := by rfl
@[simp] theorem mem_maximinSet_iff {f : E₁ × E₂ → ℝ} {p : E₁ × E₂} :
    p ∈ maximinSet f ↔ IsMaximinPoint f p := Iff.rfl

/-- Set of saddle points (pure Nash equilibria) $E$. -/
def saddleSet (f : E₁ × E₂ → ℝ) : Set (E₁ × E₂) :=
  {p : E₁ × E₂ | IsSaddlePointOn Set.univ Set.univ (fun x y ↦ f (x, y)) p.1 p.2}

/-- Definitional equality for `saddleSet`. -/
theorem saddleSet_def (f : E₁ × E₂ → ℝ) : saddleSet f =
    {p : E₁ × E₂ | IsSaddlePointOn Set.univ Set.univ (fun x y ↦ f (x, y)) p.1 p.2} := by rfl
@[simp] theorem mem_saddleSet_iff {f : E₁ × E₂ → ℝ} {p : E₁ × E₂} :
    p ∈ saddleSet f ↔ IsSaddlePointOn Set.univ Set.univ (fun x y ↦ f (x, y)) p.1 p.2 := Iff.rfl

/-- Evaluating `primalObj f x` at any `y ∈ bestResponseY f x` gives `f (x, y)`. -/
theorem primalObj_eq_of_mem_bestResponseY {f : E₁ × E₂ → ℝ} {x : E₁} {y : E₂}
    (hy : y ∈ bestResponseY f x) : primalObj f x = f (x, y) :=
  le_antisymm (csSup_le ⟨f (x, y), Set.mem_range_self y⟩ (by rintro _ ⟨y', rfl⟩; exact hy trivial))
    (le_csSup ⟨f (x, y), by rintro _ ⟨y', rfl⟩; exact hy trivial⟩ (Set.mem_range_self y))

/-- Evaluating `dualObj f y` at any `x ∈ bestResponseX f y` gives `f (x, y)`. -/
theorem dualObj_eq_of_mem_bestResponseX {f : E₁ × E₂ → ℝ} {y : E₂} {x : E₁}
    (hx : x ∈ bestResponseX f y) : dualObj f y = f (x, y) :=
  le_antisymm (csInf_le ⟨f (x, y), by rintro _ ⟨x', rfl⟩; exact hx trivial⟩ (Set.mem_range_self x))
    (le_csInf ⟨f (x, y), Set.mem_range_self x⟩ (by rintro _ ⟨x', rfl⟩; exact hx trivial))

/-- Upper bound `f (x, y) ≤ primalObj f x` when the `y`-slice is bounded above. -/
theorem le_primalObj_of_bddAbove {f : E₁ × E₂ → ℝ} {x : E₁}
    (hbdd : BddAbove (Set.range (fun y ↦ f (x, y)))) (y : E₂) : f (x, y) ≤ primalObj f x :=
  le_csSup hbdd (Set.mem_range_self y)

/-- Lower bound `dualObj f y ≤ f (x, y)` when the `x`-slice is bounded below. -/
theorem dualObj_le_of_bddBelow {f : E₁ × E₂ → ℝ} {y : E₂}
    (hbdd : BddBelow (Set.range (fun x ↦ f (x, y)))) (x : E₁) : dualObj f y ≤ f (x, y) :=
  csInf_le hbdd (Set.mem_range_self x)

/-- Inequality characterization of `IsMinimaxPoint` matching the source definition. -/
theorem isMinimaxPoint_iff_le {f : E₁ × E₂ → ℝ} {p : E₁ × E₂} :
    IsMinimaxPoint f p ↔ ∀ x y, f (p.1, y) ≤ f p ∧ f p ≤ primalObj f x := by
  rw [isMinimaxPoint_iff, mem_bestResponseY_iff, mem_primalOptSet_iff]
  refine ⟨fun ⟨hy, hx⟩ x y ↦ ⟨hy trivial, (primalObj_eq_of_mem_bestResponseY hy) ▸ hx trivial⟩,
    fun h ↦ ?_⟩
  have hy : p.2 ∈ bestResponseY f p.1 := fun y _ ↦ (h p.1 y).1
  exact ⟨hy, fun x _ ↦ (primalObj_eq_of_mem_bestResponseY hy) ▸ (h x p.2).2⟩

/-- Inequality characterization of `IsMaximinPoint` matching the source definition. -/
theorem isMaximinPoint_iff_le {f : E₁ × E₂ → ℝ} {p : E₁ × E₂} :
    IsMaximinPoint f p ↔ ∀ x y, dualObj f y ≤ f p ∧ f p ≤ f (x, p.2) := by
  rw [isMaximinPoint_iff, mem_bestResponseX_iff, mem_dualOptSet_iff]
  refine ⟨fun ⟨hx, hy⟩ x y ↦ ⟨(dualObj_eq_of_mem_bestResponseX hx) ▸ hy trivial, hx trivial⟩,
    fun h ↦ ?_⟩
  have hx : p.1 ∈ bestResponseX f p.2 := fun x _ ↦ (h x p.2).2
  exact ⟨hx, fun y _ ↦ (dualObj_eq_of_mem_bestResponseX hx) ▸ (h p.1 y).1⟩

/-- Inequality characterization of `saddleSet f`. -/
theorem mem_saddleSet_iff_le {f : E₁ × E₂ → ℝ} {p : E₁ × E₂} :
    p ∈ saddleSet f ↔ ∀ x y, f (p.1, y) ≤ f p ∧ f p ≤ f (x, p.2) := by
  rw [mem_saddleSet_iff, IsSaddlePointOn]
  exact ⟨fun h x y ↦ ⟨h p.1 trivial y trivial, h x trivial p.2 trivial⟩,
    fun h x _ y _ ↦ (h p.1 y).1.trans (h x p.2).2⟩

/-- Every pair in `minimaxSet f ∩ maximinSet f` is a saddle point. -/
theorem minimaxSet_inter_maximinSet_subset_saddleSet (f : E₁ × E₂ → ℝ) :
    minimaxSet f ∩ maximinSet f ⊆ saddleSet f := fun _ ⟨h1, h2⟩ ↦
  mem_saddleSet_iff_le.mpr fun x y ↦
    ⟨(isMinimaxPoint_iff_le.mp h1 x y).1, (isMaximinPoint_iff_le.mp h2 x y).2⟩

/-- Under slice boundedness, the saddle set coincides with `minimaxSet f ∩ maximinSet f`. -/
theorem saddleSet_eq_inter {f : E₁ × E₂ → ℝ}
    (hbdd_y : ∀ x, BddAbove (Set.range (fun y ↦ f (x, y))))
    (hbdd_x : ∀ y, BddBelow (Set.range (fun x ↦ f (x, y)))) :
    saddleSet f = minimaxSet f ∩ maximinSet f := by
  refine Subset.antisymm (fun p hp ↦ ?_) (minimaxSet_inter_maximinSet_subset_saddleSet f)
  rw [mem_saddleSet_iff_le] at hp; exact ⟨isMinimaxPoint_iff_le.mpr fun x y ↦
      ⟨(hp x y).1, (hp x y).2.trans (le_primalObj_of_bddAbove (hbdd_y x) p.2)⟩,
    isMaximinPoint_iff_le.mpr fun x y ↦
      ⟨(dualObj_le_of_bddBelow (hbdd_x y) p.1).trans (hp x y).1, (hp x y).2⟩⟩

section NashBridge

universe u

/-- Two-player zero-sum Nash equilibrium equivalence for `saddleSet f`. -/
theorem mem_saddleSet_iff_isNashEquilibrium {E₁ E₂ : Type u} {f : E₁ × E₂ → ℝ} {x : E₁} {y : E₂} :
    (x, y) ∈ saddleSet f ↔ GameTheory.IsNashEquilibrium
      (GameTheory.zeroSumPayoff (Function.curry f)) (GameTheory.twoPlayerProfile x y) := by
  rw [mem_saddleSet_iff, GameTheory.isNashEquilibrium_zeroSumPayoff_iff]; rfl

end NashBridge

end MinimaxDefs

/-! ### Partial Fréchet derivatives, gradients, and first-order characterizations -/

section PartialDerivatives

/-- Partial Fréchet derivative of `f : E₁ × E₂ → ℝ` with respect to `x`. -/
def dx {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (f : E₁ × E₂ → ℝ) (x : E₁) (y : E₂) : E₁ →L[ℝ] ℝ := fderiv ℝ (fun x' ↦ f (x', y)) x

/-- Definitional equality for `dx`. -/
theorem dx_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (f : E₁ × E₂ → ℝ) (x : E₁) (y : E₂) : dx f x y = fderiv ℝ (fun x' ↦ f (x', y)) x := by rfl
@[simp] theorem dx_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (f : E₁ × E₂ → ℝ) (x : E₁) (y : E₂) (u : E₁) :
    dx f x y u = fderiv ℝ (fun x' ↦ f (x', y)) x u := by rfl

/-- Partial Fréchet derivative of `f : E₁ × E₂ → ℝ` with respect to `y`. -/
def dy {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (f : E₁ × E₂ → ℝ) (x : E₁) (y : E₂) : E₂ →L[ℝ] ℝ := fderiv ℝ (fun y' ↦ f (x, y')) y

/-- Definitional equality for `dy`. -/
theorem dy_def {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (f : E₁ × E₂ → ℝ) (x : E₁) (y : E₂) : dy f x y = fderiv ℝ (fun y' ↦ f (x, y')) y := by rfl
@[simp] theorem dy_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (f : E₁ × E₂ → ℝ) (x : E₁) (y : E₂) (v : E₂) :
    dy f x y v = fderiv ℝ (fun y' ↦ f (x, y')) y v := by rfl

/-- Partial gradient $\nabla_x f(x, y)$ of `f : E₁ × E₂ → ℝ` on a Hilbert space `E₁`. -/
def gradX {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (f : E₁ × E₂ → ℝ) (x : E₁) (y : E₂) : E₁ := gradient (fun x' ↦ f (x', y)) x

/-- Definitional equality for `gradX`. -/
theorem gradX_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] (f : E₁ × E₂ → ℝ) (x : E₁) (y : E₂) :
    gradX f x y = gradient (fun x' ↦ f (x', y)) x := by rfl
@[simp] theorem gradX_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [CompleteSpace E₁] (f : E₁ × E₂ → ℝ) (x : E₁) (y : E₂) :
    gradX f x y = gradient (fun x' ↦ f (x', y)) x := by rfl

/-- Partial gradient $\nabla_y f(x, y)$ of `f : E₁ × E₂ → ℝ` on a Hilbert space `E₂`. -/
def gradY {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (f : E₁ × E₂ → ℝ) (x : E₁) (y : E₂) : E₂ := gradient (fun y' ↦ f (x, y')) y

/-- Definitional equality for `gradY`. -/
theorem gradY_def {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [CompleteSpace E₂] (f : E₁ × E₂ → ℝ) (x : E₁) (y : E₂) :
    gradY f x y = gradient (fun y' ↦ f (x, y')) y := by rfl
@[simp] theorem gradY_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [CompleteSpace E₂] (f : E₁ × E₂ → ℝ) (x : E₁) (y : E₂) :
    gradY f x y = gradient (fun y' ↦ f (x, y')) y := by rfl

/-- Partial Fréchet derivative in `x` expressed via `ContinuousLinearMap.inl`. -/
theorem dx_eq_fderiv_comp_inl {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : E₁ × E₂ → ℝ} {x : E₁} {y : E₂}
    (hf : DifferentiableAt ℝ f (x, y)) :
    dx f x y = (fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ E₁ E₂) :=
  (hf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).fderiv

/-- Partial Fréchet derivative in `y` expressed via `ContinuousLinearMap.inr`. -/
theorem dy_eq_fderiv_comp_inr {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : E₁ × E₂ → ℝ} {x : E₁} {y : E₂}
    (hf : DifferentiableAt ℝ f (x, y)) :
    dy f x y = (fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ E₁ E₂) :=
  (hf.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).fderiv

/-- Total Fréchet derivative split into partial derivatives `dx` and `dy`. -/
theorem fderiv_prod_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : E₁ × E₂ → ℝ} {x : E₁} {y : E₂}
    (hf : DifferentiableAt ℝ f (x, y)) (u : E₁) (v : E₂) :
    fderiv ℝ f (x, y) (u, v) = dx f x y u + dy f x y v := by
  rw [dx_eq_fderiv_comp_inl hf, dy_eq_fderiv_comp_inr hf]
  exact (ContinuousLinearMap.comp_inl_add_comp_inr (fderiv ℝ f (x, y)) (u, v)).symm

/-- Total Fréchet derivative expressed via inner products with `gradX` and `gradY`. -/
theorem fderiv_prod_eq_inner_grad {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {f : E₁ × E₂ → ℝ} {x : E₁} {y : E₂} (hf : DifferentiableAt ℝ f (x, y)) (u : E₁) (v : E₂) :
    fderiv ℝ f (x, y) (u, v) = inner ℝ (gradX f x y) u + inner ℝ (gradY f x y) v := by
  rw [fderiv_prod_apply hf u v, dx_apply, dy_apply, gradX_apply, gradY_apply,
    inner_gradient_left, inner_gradient_left]

/-- Equivalence between `dx f x y = 0` and `gradX f x y = 0`. -/
theorem dx_eq_zero_iff_gradX_eq_zero {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] {f : E₁ × E₂ → ℝ} {x : E₁} {y : E₂} :
    dx f x y = 0 ↔ gradX f x y = 0 := by
  rw [dx_def, gradX_apply, gradient, map_eq_zero_iff _ (LinearIsometryEquiv.injective _)]

/-- Equivalence between `dy f x y = 0` and `gradY f x y = 0`. -/
theorem dy_eq_zero_iff_gradY_eq_zero {E₁ E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [CompleteSpace E₂] {f : E₁ × E₂ → ℝ} {x : E₁} {y : E₂} :
    dy f x y = 0 ↔ gradY f x y = 0 := by
  rw [dy_def, gradY_apply, gradient, map_eq_zero_iff _ (LinearIsometryEquiv.injective _)]

/-- Norm equality `‖dx f x y‖ = ‖gradX f x y‖`. -/
theorem norm_dx_eq_norm_gradX {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] (f : E₁ × E₂ → ℝ) (x : E₁) (y : E₂) :
    ‖dx f x y‖ = ‖gradX f x y‖ := by
  rw [dx_def, gradX_apply, gradient, LinearIsometryEquiv.norm_map]

/-- Norm equality `‖dy f x y‖ = ‖gradY f x y‖`. -/
theorem norm_dy_eq_norm_gradY {E₁ E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [CompleteSpace E₂] (f : E₁ × E₂ → ℝ) (x : E₁) (y : E₂) :
    ‖dy f x y‖ = ‖gradY f x y‖ := by
  rw [dy_def, gradY_apply, gradient, LinearIsometryEquiv.norm_map]

/-- Necessary first-order condition `gradX f x y = 0` for `x ∈ bestResponseX f y`. -/
theorem gradX_eq_zero_of_mem_bestResponseX {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] {f : E₁ × E₂ → ℝ} {x : E₁} {y : E₂}
    (hx : x ∈ bestResponseX f y) : gradX f x y = 0 := by
  rw [← dx_eq_zero_iff_gradX_eq_zero, dx_def]
  exact IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun x' ↦ hx trivial)

/-- Necessary first-order condition `gradY f x y = 0` for `y ∈ bestResponseY f x`. -/
theorem gradY_eq_zero_of_mem_bestResponseY {E₁ E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [CompleteSpace E₂] {f : E₁ × E₂ → ℝ} {x : E₁} {y : E₂}
    (hy : y ∈ bestResponseY f x) : gradY f x y = 0 := by
  rw [← dy_eq_zero_iff_gradY_eq_zero, dy_def]
  exact IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y' ↦ hy trivial)

/-- Under invexity in `x`, `x ∈ bestResponseX f y ↔ gradX f x y = 0`. -/
theorem mem_bestResponseX_iff_gradX_eq_zero {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] {f : E₁ × E₂ → ℝ} {y : E₂}
    (hinv : VariationalAnalysis.IsDiffInvex (fun x' ↦ f (x', y))) {x : E₁} :
    x ∈ bestResponseX f y ↔ gradX f x y = 0 := by
  refine ⟨gradX_eq_zero_of_mem_bestResponseX, fun hx ↦ ?_⟩
  rw [← dx_eq_zero_iff_gradX_eq_zero, dx_def] at hx; exact hinv.isMinOn_of_fderiv_eq_zero hx

/-- Under incavity in `y`, `y ∈ bestResponseY f x ↔ gradY f x y = 0`. -/
theorem mem_bestResponseY_iff_gradY_eq_zero {E₁ E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [CompleteSpace E₂] {f : E₁ × E₂ → ℝ} {x : E₁}
    (hinc : VariationalAnalysis.IsDiffIncave (fun y' ↦ f (x, y'))) {y : E₂} :
    y ∈ bestResponseY f x ↔ gradY f x y = 0 := by
  refine ⟨gradY_eq_zero_of_mem_bestResponseY, fun hy ↦ ?_⟩
  rw [← dy_eq_zero_iff_gradY_eq_zero, dy_def] at hy; exact hinc.isMaxOn_of_fderiv_eq_zero hy

/-- Under slicewise invexity in `x` and incavity in `y`, saddle points coincide with joint
stationary points `gradX f x y = 0 ∧ gradY f x y = 0`. -/
theorem mem_saddleSet_iff_gradient_eq_zero {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] {f : E₁ × E₂ → ℝ}
    (hinv : ∀ y, VariationalAnalysis.IsDiffInvex (fun x' ↦ f (x', y)))
    (hinc : ∀ x, VariationalAnalysis.IsDiffIncave (fun y' ↦ f (x, y')))
    {x : E₁} {y : E₂} : (x, y) ∈ saddleSet f ↔ gradX f x y = 0 ∧ gradY f x y = 0 := by
  rw [mem_saddleSet_iff_le]
  refine ⟨fun h ↦ ⟨gradX_eq_zero_of_mem_bestResponseX fun x' _ ↦ (h x' y).2,
      gradY_eq_zero_of_mem_bestResponseY fun y' _ ↦ (h x y').1⟩, fun ⟨hx, hy⟩ x' y' ↦ ?_⟩
  exact ⟨((mem_bestResponseY_iff_gradY_eq_zero (hinc x)).mpr hy) trivial,
    ((mem_bestResponseX_iff_gradX_eq_zero (hinv y)).mpr hx) trivial⟩

end PartialDerivatives

/-! ### Interchangeability and product structure of saddle points -/

section ProductStructure

variable {E₁ E₂ : Type*}

/-- **Interchangeability of saddle points**: if `p, q ∈ saddleSet f`, then `(p.1, q.2)` and
`(q.1, p.2)` belong to `saddleSet f`, and all four pairs attain the same payoff value. -/
theorem saddleSet_interchangeability {f : E₁ × E₂ → ℝ} {p q : E₁ × E₂}
    (hp : p ∈ saddleSet f) (hq : q ∈ saddleSet f) :
    (p.1, q.2) ∈ saddleSet f ∧ (q.1, p.2) ∈ saddleSet f ∧
      f p = f (p.1, q.2) ∧ f (p.1, q.2) = f (q.1, p.2) ∧ f (q.1, p.2) = f q :=
  GameTheory.isSaddlePointOn_rectangular_value (Set.mem_univ p.1) (Set.mem_univ p.2)
    (Set.mem_univ q.1) (Set.mem_univ q.2) (mem_saddleSet_iff.mp hp) (mem_saddleSet_iff.mp hq)

/-- **Product structure of saddle points**: when `saddleSet f` is nonempty and slices are bounded,
`saddleSet f = primalOptSet f ×ˢ dualOptSet f`. -/
theorem saddleSet_eq_prod {f : E₁ × E₂ → ℝ}
    (hbdd_y : ∀ x, BddAbove (Set.range (fun y ↦ f (x, y))))
    (hbdd_x : ∀ y, BddBelow (Set.range (fun x ↦ f (x, y)))) (hne : (saddleSet f).Nonempty) :
    saddleSet f = primalOptSet f ×ˢ dualOptSet f := by
  obtain ⟨⟨x₀, y₀⟩, hp₀⟩ := hne; have hp₀_inter := (saddleSet_eq_inter hbdd_y hbdd_x).subset hp₀
  have hFx0 : primalObj f x₀ = f (x₀, y₀) := primalObj_eq_of_mem_bestResponseY hp₀_inter.1.1
  have hGy0 : dualObj f y₀ = f (x₀, y₀) := dualObj_eq_of_mem_bestResponseX hp₀_inter.2.1
  ext ⟨x, y⟩; refine ⟨fun hxy ↦ let h := (saddleSet_eq_inter hbdd_y hbdd_x).subset hxy;
    ⟨h.1.2, h.2.2⟩, fun ⟨hx, hy⟩ ↦ mem_saddleSet_iff.mpr fun x' _ y' _ ↦ ?_⟩
  have h1 : primalObj f x ≤ f (x₀, y₀) := hFx0 ▸ mem_primalOptSet_iff.mp hx trivial
  have h2 : f (x₀, y₀) ≤ dualObj f y := hGy0 ▸ mem_dualOptSet_iff.mp hy trivial
  exact (le_primalObj_of_bddAbove (hbdd_y x) y').trans
    (h1.trans (h2.trans (dualObj_le_of_bddBelow (hbdd_x y) x')))

end ProductStructure

/-! ### Invex-incave minimax assumption and connectedness of $\underline{M} \cup \overline{M}$ -/

section InvexIncave

/-- Standing invex-incave minimax assumption: `f : ℝ^{n_x} × ℝ^{n_y} → ℝ` is $C^1$,
`f (x, ·)` is incave and decreasing at infinity for all `x`, and `f (·, y)` is invex and
increasing at infinity for all `y`. -/
def InvexIncaveMinimax {nx ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧
    (∀ x, VariationalAnalysis.IsDiffIncave (fun y ↦ f (x, y)) ∧
      VariationalAnalysis.DecreasingAtInfinity (fun y ↦ f (x, y))) ∧
    (∀ y, VariationalAnalysis.IsDiffInvex (fun x ↦ f (x, y)) ∧
      VariationalAnalysis.IncreasingAtInfinity (fun x ↦ f (x, y)))

/-- Definitional equality for `InvexIncaveMinimax`. -/
theorem invexIncaveMinimax_def {nx ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ) : InvexIncaveMinimax f =
      (ContDiff ℝ 1 f ∧
        (∀ x, VariationalAnalysis.IsDiffIncave (fun y ↦ f (x, y)) ∧
          VariationalAnalysis.DecreasingAtInfinity (fun y ↦ f (x, y))) ∧
        (∀ y, VariationalAnalysis.IsDiffInvex (fun x ↦ f (x, y)) ∧
          VariationalAnalysis.IncreasingAtInfinity (fun x ↦ f (x, y)))) := by rfl
@[simp] theorem invexIncaveMinimax_iff {nx ny : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} : InvexIncaveMinimax f ↔
      ContDiff ℝ 1 f ∧
        (∀ x, VariationalAnalysis.IsDiffIncave (fun y ↦ f (x, y)) ∧
          VariationalAnalysis.DecreasingAtInfinity (fun y ↦ f (x, y))) ∧
        (∀ y, VariationalAnalysis.IsDiffInvex (fun x ↦ f (x, y)) ∧
          VariationalAnalysis.IncreasingAtInfinity (fun x ↦ f (x, y))) := Iff.rfl

private def swapNeg {E₁ E₂ : Type*} (f : E₁ × E₂ → ℝ) (p : E₂ × E₁) : ℝ := -f p.swap
private lemma bestResponseY_swapNeg {E₁ E₂ : Type*} (f : E₁ × E₂ → ℝ) :
    bestResponseY (swapNeg f) = bestResponseX f := by
  ext y x; simp only [mem_bestResponseY_iff, mem_bestResponseX_iff, swapNeg, Prod.swap_prod_mk,
    isMaxOn_iff, isMinOn_iff, neg_le_neg_iff]
private lemma primalObj_swapNeg {E₁ E₂ : Type*} (f : E₁ × E₂ → ℝ) (y : E₂) :
    primalObj (swapNeg f) y = -dualObj f y := by
  rw [primalObj_apply, dualObj_apply, ← Real.sSup_neg]; congr 1; ext r
  simp only [Set.mem_range, swapNeg, Prod.swap_prod_mk, Set.mem_neg, neg_eq_iff_eq_neg]

section InvexIncaveAPI

variable {nx ny : ℕ} {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ}

/-- Joint $C^1$ regularity extracted from `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.contDiff (hf : InvexIncaveMinimax f) : ContDiff ℝ 1 f := hf.1
/-- Incavity in `y` extracted from `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.isDiffIncave_y (hf : InvexIncaveMinimax f)
    (x : EuclideanSpace ℝ (Fin nx)) :
    VariationalAnalysis.IsDiffIncave (fun y ↦ f (x, y)) := (hf.2.1 x).1
/-- Decreasing-at-infinity property in `y` extracted from `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.decreasingAtInfinity_y (hf : InvexIncaveMinimax f)
    (x : EuclideanSpace ℝ (Fin nx)) :
    VariationalAnalysis.DecreasingAtInfinity (fun y ↦ f (x, y)) := (hf.2.1 x).2
/-- Invexity in `x` extracted from `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.isDiffInvex_x (hf : InvexIncaveMinimax f)
    (y : EuclideanSpace ℝ (Fin ny)) :
    VariationalAnalysis.IsDiffInvex (fun x ↦ f (x, y)) := (hf.2.2 y).1
/-- Increasing-at-infinity property in `x` extracted from `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.increasingAtInfinity_x (hf : InvexIncaveMinimax f)
    (y : EuclideanSpace ℝ (Fin ny)) :
    VariationalAnalysis.IncreasingAtInfinity (fun x ↦ f (x, y)) := (hf.2.2 y).2
/-- Slice $C^1$ regularity in `x` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.contDiff_x (hf : InvexIncaveMinimax f) (y : EuclideanSpace ℝ (Fin ny)) :
    ContDiff ℝ 1 (fun x ↦ f (x, y)) := hf.contDiff.comp (contDiff_id.prodMk contDiff_const)
/-- Slice $C^1$ regularity in `y` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.contDiff_y (hf : InvexIncaveMinimax f) (x : EuclideanSpace ℝ (Fin nx)) :
    ContDiff ℝ 1 (fun y ↦ f (x, y)) := hf.contDiff.comp (contDiff_const.prodMk contDiff_id)

private lemma invexIncaveMinimax_swapNeg (hf : InvexIncaveMinimax f) :
    InvexIncaveMinimax (swapNeg f) := by
  refine ⟨(hf.contDiff.comp (contDiff_snd.prodMk contDiff_fst)).neg, fun y ↦ ⟨?_, ?_⟩,
    fun x ↦ ⟨VariationalAnalysis.isDiffIncave_iff_isDiffInvex_neg.mp (hf.isDiffIncave_y x),
      VariationalAnalysis.decreasingAtInfinity_iff_increasingAtInfinity_neg.mp
        (hf.decreasingAtInfinity_y x)⟩⟩
  · have hfn : (-fun x' ↦ swapNeg f (y, x')) = fun x' ↦ f (x', y) := by ext; simp [swapNeg]
    rw [VariationalAnalysis.isDiffIncave_iff_isDiffInvex_neg, hfn]; exact hf.isDiffInvex_x y
  · have hfn : (-fun x' ↦ swapNeg f (y, x')) = fun x' ↦ f (x', y) := by ext; simp [swapNeg]
    rw [VariationalAnalysis.decreasingAtInfinity_iff_increasingAtInfinity_neg, hfn]
    exact hf.increasingAtInfinity_x y

/-- Connectedness of `bestResponseY f x` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.isConnected_bestResponseY (hf : InvexIncaveMinimax f)
    (x : EuclideanSpace ℝ (Fin nx)) : IsConnected (bestResponseY f x) :=
  isConnected_globalMaxima_of_isDiffIncave (hf.contDiff_y x)
    (hf.isDiffIncave_y x) (hf.decreasingAtInfinity_y x)
/-- Nonemptiness of `bestResponseY f x` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.bestResponseY_nonempty (hf : InvexIncaveMinimax f)
    (x : EuclideanSpace ℝ (Fin nx)) : (bestResponseY f x).Nonempty :=
  (hf.isConnected_bestResponseY x).nonempty
/-- Compactness of `bestResponseY f x` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.isCompact_bestResponseY (hf : InvexIncaveMinimax f)
    (x : EuclideanSpace ℝ (Fin nx)) : IsCompact (bestResponseY f x) := by
  obtain ⟨y₀, hy₀⟩ := hf.bestResponseY_nonempty x
  obtain ⟨K, hK, hlt⟩ :=
    VariationalAnalysis.decreasingAtInfinity_iff.mp (hf.decreasingAtInfinity_y x) y₀
  have hclosed : IsClosed (bestResponseY f x) := by
    have heq : bestResponseY f x = {y | f (x, y₀) ≤ f (x, y)} := by
      ext y; exact ⟨fun hy ↦ hy trivial, fun h y' _ ↦ (hy₀ trivial).trans h⟩
    exact heq ▸ isClosed_le continuous_const (hf.contDiff_y x).continuous
  exact hK.of_isClosed_subset hclosed fun y hy ↦ by_contra fun hyK ↦ (hlt y hyK).not_ge (hy trivial)
/-- Connectedness of `bestResponseX f y` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.isConnected_bestResponseX (hf : InvexIncaveMinimax f)
    (y : EuclideanSpace ℝ (Fin ny)) : IsConnected (bestResponseX f y) :=
  isConnected_globalMinima_of_isDiffInvex (hf.contDiff_x y)
    (hf.isDiffInvex_x y) (hf.increasingAtInfinity_x y)
/-- Nonemptiness of `bestResponseX f y` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.bestResponseX_nonempty (hf : InvexIncaveMinimax f)
    (y : EuclideanSpace ℝ (Fin ny)) : (bestResponseX f y).Nonempty :=
  (hf.isConnected_bestResponseX y).nonempty
/-- Compactness of `bestResponseX f y` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.isCompact_bestResponseX (hf : InvexIncaveMinimax f)
    (y : EuclideanSpace ℝ (Fin ny)) : IsCompact (bestResponseX f y) :=
  bestResponseY_swapNeg f ▸ (invexIncaveMinimax_swapNeg hf).isCompact_bestResponseY y
/-- Upper boundedness of every `y`-slice under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.bddAbove_slice_y (hf : InvexIncaveMinimax f)
    (x : EuclideanSpace ℝ (Fin nx)) : BddAbove (Set.range (fun y ↦ f (x, y))) :=
  let ⟨y₀, hy₀⟩ := hf.bestResponseY_nonempty x; ⟨f (x, y₀), by rintro _ ⟨y, rfl⟩; exact hy₀ trivial⟩
/-- Lower boundedness of every `x`-slice under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.bddBelow_slice_x (hf : InvexIncaveMinimax f)
    (y : EuclideanSpace ℝ (Fin ny)) : BddBelow (Set.range (fun x ↦ f (x, y))) :=
  let ⟨x₀, hx₀⟩ := hf.bestResponseX_nonempty y; ⟨f (x₀, y), by rintro _ ⟨x, rfl⟩; exact hx₀ trivial⟩
/-- Lower semicontinuity of `primalObj f` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.lowerSemicontinuous_primalObj (hf : InvexIncaveMinimax f) :
    LowerSemicontinuous (primalObj f) := by
  have heq : primalObj f = fun x ↦ ⨆ y, f (x, y) := by ext x; rw [primalObj_apply, iSup]
  exact heq ▸ lowerSemicontinuous_ciSup hf.bddAbove_slice_y fun y ↦
    (hf.contDiff_x y).continuous.lowerSemicontinuous
/-- `primalObj f` is increasing at infinity under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.increasingAtInfinity_primalObj (hf : InvexIncaveMinimax f) :
    VariationalAnalysis.IncreasingAtInfinity (primalObj f) := by
  rw [VariationalAnalysis.increasingAtInfinity_iff]; intro x
  obtain ⟨y₀, hy₀⟩ := hf.bestResponseY_nonempty x
  obtain ⟨K, hK, hlt⟩ :=
    VariationalAnalysis.increasingAtInfinity_iff.mp (hf.increasingAtInfinity_x y₀) x
  exact ⟨K, hK, fun z hzK ↦ (primalObj_eq_of_mem_bestResponseY hy₀).symm ▸
    (hlt z hzK).trans_le (le_primalObj_of_bddAbove (hf.bddAbove_slice_y z) y₀)⟩
/-- Nonemptiness of `primalOptSet f` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.primalOptSet_nonempty (hf : InvexIncaveMinimax f) :
    (primalOptSet f).Nonempty :=
  VariationalAnalysis.exists_isMinOn_of_lowerSemicontinuous_increasingAtInfinity
    hf.lowerSemicontinuous_primalObj hf.increasingAtInfinity_primalObj
/-- Upper semicontinuity of `dualObj f` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.upperSemicontinuous_dualObj (hf : InvexIncaveMinimax f) :
    UpperSemicontinuous (dualObj f) := by
  have heq : dualObj f = fun y ↦ -primalObj (swapNeg f) y := by
    ext y; rw [primalObj_swapNeg, neg_neg]
  exact heq ▸ (invexIncaveMinimax_swapNeg hf).lowerSemicontinuous_primalObj.neg
/-- `dualObj f` is decreasing at infinity under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.decreasingAtInfinity_dualObj (hf : InvexIncaveMinimax f) :
    VariationalAnalysis.DecreasingAtInfinity (dualObj f) := by
  rw [VariationalAnalysis.decreasingAtInfinity_iff_increasingAtInfinity_neg]
  have heq : -dualObj f = primalObj (swapNeg f) := by ext y; exact (primalObj_swapNeg f y).symm
  exact heq ▸ (invexIncaveMinimax_swapNeg hf).increasingAtInfinity_primalObj
/-- Nonemptiness of `dualOptSet f` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.dualOptSet_nonempty (hf : InvexIncaveMinimax f) :
    (dualOptSet f).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := VariationalAnalysis.exists_isMinOn_of_lowerSemicontinuous_increasingAtInfinity
    hf.upperSemicontinuous_dualObj.neg hf.decreasingAtInfinity_dualObj
  exact ⟨y₀, fun z hz ↦ neg_le_neg_iff.mp (hy₀ hz)⟩
/-- Nonemptiness of `minimaxSet f` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.minimaxSet_nonempty (hf : InvexIncaveMinimax f) :
    (minimaxSet f).Nonempty :=
  let ⟨x, hx⟩ := hf.primalOptSet_nonempty; let ⟨y, hy⟩ := hf.bestResponseY_nonempty x
  ⟨(x, y), hy, hx⟩
/-- Nonemptiness of `maximinSet f` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.maximinSet_nonempty (hf : InvexIncaveMinimax f) :
    (maximinSet f).Nonempty :=
  let ⟨y, hy⟩ := hf.dualOptSet_nonempty; let ⟨x, hx⟩ := hf.bestResponseX_nonempty y
  ⟨(x, y), hx, hy⟩
/-- Specialization of `saddleSet_eq_inter` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.saddleSet_eq_inter (hf : InvexIncaveMinimax f) :
    saddleSet f = minimaxSet f ∩ maximinSet f :=
  Papers.arxiv_2604_12045.saddleSet_eq_inter hf.bddAbove_slice_y hf.bddBelow_slice_x
/-- Specialization of `saddleSet_eq_prod` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.saddleSet_eq_prod (hf : InvexIncaveMinimax f)
    (hne : (saddleSet f).Nonempty) : saddleSet f = primalOptSet f ×ˢ dualOptSet f :=
  Papers.arxiv_2604_12045.saddleSet_eq_prod hf.bddAbove_slice_y hf.bddBelow_slice_x hne
/-- Stationary characterization of `saddleSet f` under `InvexIncaveMinimax`. -/
theorem InvexIncaveMinimax.mem_saddleSet_iff_gradient_eq_zero (hf : InvexIncaveMinimax f)
    {x : EuclideanSpace ℝ (Fin nx)} {y : EuclideanSpace ℝ (Fin ny)} :
    (x, y) ∈ saddleSet f ↔ gradX f x y = 0 ∧ gradY f x y = 0 :=
  Papers.arxiv_2604_12045.mem_saddleSet_iff_gradient_eq_zero hf.isDiffInvex_x hf.isDiffIncave_y

end InvexIncaveAPI

private lemma connectedComponentIn_eq_prod_left {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] {M : Set (E₁ × E₂)} {S : Set E₁}
    (hS : IsConnected S) {y : E₂} (hsub : S ×ˢ ({y} : Set E₂) ⊆ M)
    {x₁ x₂ : E₁} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    connectedComponentIn M (x₁, y) = connectedComponentIn M (x₂, y) :=
  connectedComponentIn_eq
    ((hS.isPreconnected.prod isConnected_singleton.isPreconnected).subset_connectedComponentIn
      ⟨hx₁, Set.mem_singleton y⟩ hsub ⟨hx₂, Set.mem_singleton y⟩)

private lemma connectedComponentIn_eq_prod_right {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] {M : Set (E₁ × E₂)} {S : Set E₂}
    (hS : IsConnected S) {x : E₁} (hsub : ({x} : Set E₁) ×ˢ S ⊆ M)
    {y₁ y₂ : E₂} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) :
    connectedComponentIn M (x, y₁) = connectedComponentIn M (x, y₂) :=
  connectedComponentIn_eq
    ((isConnected_singleton.isPreconnected.prod hS.isPreconnected).subset_connectedComponentIn
      ⟨Set.mem_singleton x, hy₁⟩ hsub ⟨Set.mem_singleton x, hy₂⟩)

/-- **Connectedness of `minimaxSet f ∪ maximinSet f`**: under `InvexIncaveMinimax f` and
`(saddleSet f).Nonempty`, the union `minimaxSet f ∪ maximinSet f` is connected. -/
theorem isConnected_minimaxSet_union_maximinSet {nx ny : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ}
    (hf : InvexIncaveMinimax f) (hne : (saddleSet f).Nonempty) :
    IsConnected (minimaxSet f ∪ maximinSet f) := by
  obtain ⟨⟨xStar, yStar⟩, hStar⟩ := hne
  let M : Set (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)) :=
    minimaxSet f ∪ maximinSet f
  have hprod := hf.saddleSet_eq_prod ⟨_, hStar⟩; have hinter := hf.saddleSet_eq_inter
  have hStar_X : xStar ∈ primalOptSet f := (hprod.subset hStar).1
  have hStar_Y : yStar ∈ dualOptSet f := (hprod.subset hStar).2
  have hStar_mem : (xStar, yStar) ∈ minimaxSet f ∩ maximinSet f := hinter.subset hStar
  have hsubX : ∀ y ∈ dualOptSet f, bestResponseX f y ×ˢ ({y} : Set _) ⊆ M :=
    fun _ hy _ ⟨hx', hy'⟩ ↦ Or.inr ⟨(Set.mem_singleton_iff.mp hy') ▸ hx',
      (Set.mem_singleton_iff.mp hy') ▸ hy⟩
  have hsubY : ∀ x ∈ primalOptSet f, ({x} : Set _) ×ˢ bestResponseY f x ⊆ M :=
    fun _ hx _ ⟨hx', hy'⟩ ↦ Or.inl ⟨(Set.mem_singleton_iff.mp hx') ▸ hy',
      (Set.mem_singleton_iff.mp hx') ▸ hx⟩
  have hsub_comp : M ⊆ connectedComponentIn M (xStar, yStar) := by
    rintro ⟨x, y⟩ (hmin | hmax)
    · have hm : (x, yStar) ∈ minimaxSet f ∩ maximinSet f :=
        hinter.subset (hprod.symm.subset ⟨hmin.2, hStar_Y⟩)
      exact ((connectedComponentIn_eq_prod_right (hf.isConnected_bestResponseY x)
          (hsubY x hmin.2) hmin.1 hm.1.1).trans
        (connectedComponentIn_eq_prod_left (hf.isConnected_bestResponseX yStar)
          (hsubX yStar hStar_Y) hm.2.1 hStar_mem.2.1)) ▸ mem_connectedComponentIn (Or.inl hmin)
    · have hm : (xStar, y) ∈ minimaxSet f ∩ maximinSet f :=
        hinter.subset (hprod.symm.subset ⟨hStar_X, hmax.2⟩)
      exact ((connectedComponentIn_eq_prod_left (hf.isConnected_bestResponseX y)
          (hsubX y hmax.2) hmax.1 hm.2.1).trans
        (connectedComponentIn_eq_prod_right (hf.isConnected_bestResponseY xStar)
          (hsubY xStar hStar_X) hm.1.1 hStar_mem.1.1)) ▸ mem_connectedComponentIn (Or.inr hmax)
  have heq : M = connectedComponentIn M (xStar, yStar) :=
    Subset.antisymm hsub_comp (connectedComponentIn_subset M (xStar, yStar))
  change IsConnected M; exact heq ▸ isConnected_connectedComponentIn_iff.mpr (Or.inl hStar_mem.1)

end InvexIncave

/-! ### Local inner Lipschitz continuity and connectedness of $E = \underline{M} = \overline{M}$ -/

section LocalInnerLipschitz

private lemma minimaxSet_subset_saddleSet_of_isLocallyInnerLipschitzAt {nx ny : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : InvexIncaveMinimax f)
    (hlilc : ∀ p ∈ minimaxSet f, IsLocallyInnerLipschitzAt (bestResponseY f) p.1 p.2) :
    minimaxSet f ⊆ saddleSet f := by
  rintro ⟨x, y⟩ hp; have hy_grad : gradY f x y = 0 := gradY_eq_zero_of_mem_bestResponseY hp.1
  by_contra hnot_saddle
  have hx_ne : gradX f x y ≠ 0 := fun hx0 ↦
    hnot_saddle (hf.mem_saddleSet_iff_gradient_eq_zero.mpr ⟨hx0, hy_grad⟩)
  set g : EuclideanSpace ℝ (Fin nx) := gradX f x y; have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hx_ne
  obtain ⟨_, κ, hκ, N, hN, hbound⟩ := isLocallyInnerLipschitzAt_iff.mp (hlilc (x, y) hp)
  have hκ1_pos : 0 < max 1 (κ + 1) := by positivity
  let ε : ℝ := ‖g‖ / (2 * max 1 (κ + 1)); have hε_pos : 0 < ε := by positivity
  have hf_diff : DifferentiableAt ℝ f (x, y) := hf.contDiff.differentiable one_ne_zero (x, y)
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp hN
  obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (hf_diff.hasFDerivAt.isLittleO.bound hε_pos)
  let δ₀ : ℝ := min (r₁ / (2 * ‖g‖)) (r₂ / (2 * max 1 (κ + 1) * ‖g‖))
  have hδ₀_pos : 0 < δ₀ := by positivity
  let δ : ℝ := δ₀ / 2; have hδ_pos : 0 < δ := half_pos hδ₀_pos
  let xδ : EuclideanSpace ℝ (Fin nx) := x - δ • g
  have hxδ_dist : dist xδ x = δ * ‖g‖ := by
    rw [dist_eq_norm, show xδ - x = -(δ • g) by simp [xδ], norm_neg, norm_smul,
      Real.norm_of_nonneg hδ_pos.le]
  have hxδ_r₁ : dist xδ x < r₁ := by
    have h1 : δ * ‖g‖ ≤ r₁ / 2 := (mul_le_mul_of_nonneg_right
      ((half_le_self hδ₀_pos.le).trans (min_le_left _ _)) hg_pos.le).trans_eq (by field_simp)
    rw [hxδ_dist]; linarith
  obtain ⟨hxne, hinf⟩ := hbound xδ (hr₁_ball hxδ_r₁); dsimp only at hinf ⊢
  obtain ⟨yδ, hyδ_br, hyδ_dist⟩ := (Metric.infDist_lt_iff hxne).mp
    (hinf.trans_lt (show κ * dist xδ x < (κ + 1) * (δ * ‖g‖) by
      rw [hxδ_dist]; nlinarith [mul_pos hδ_pos hg_pos]))
  have hprod_norm : ‖(xδ, yδ) - (x, y)‖ ≤ max 1 (κ + 1) * (δ * ‖g‖) := by
    refine max_le ?_ ?_
    · rw [Prod.fst_sub, ← dist_eq_norm, hxδ_dist]
      exact le_mul_of_one_le_left (mul_nonneg hδ_pos.le hg_pos.le) (le_max_left _ _)
    · rw [Prod.snd_sub, ← dist_eq_norm, dist_comm]
      exact hyδ_dist.le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ_pos.le hg_pos.le))
  have hprod_r₂ : dist (xδ, yδ) (x, y) < r₂ := by
    have h2 : max 1 (κ + 1) * (δ * ‖g‖) ≤ r₂ / 2 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((half_le_self hδ₀_pos.le).trans (min_le_right _ _)) hg_pos.le)
        hκ1_pos.le).trans_eq (by field_simp)
    rw [dist_eq_norm]; linarith
  have herr := hr₂_ball hprod_r₂; rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at herr
  have hfderiv_eq : fderiv ℝ f (x, y) ((xδ, yδ) - (x, y)) = -(δ * ‖g‖ ^ 2) := by
    change fderiv ℝ f (x, y) (xδ - x, yδ - y) = -(δ * ‖g‖ ^ 2)
    rw [fderiv_prod_eq_inner_grad hf_diff, hy_grad, inner_zero_left, add_zero,
      show xδ - x = -(δ • g) by simp [xδ], inner_neg_right, inner_smul_right,
      show inner ℝ (gradX f x y) g = inner ℝ g g from rfl, real_inner_self_eq_norm_sq]
  have hε_mul : ε * ‖(xδ, yδ) - (x, y)‖ ≤ (1 / 2 : ℝ) * (δ * ‖g‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left hprod_norm hε_pos.le).trans_eq (by dsimp only [ε]; field_simp)
  have hsub_lt : f (xδ, yδ) - f (x, y) < 0 := by
    have herr_ub := (abs_le.mp herr).2
    have hpos_sq : 0 < δ * ‖g‖ ^ 2 := mul_pos hδ_pos (sq_pos_of_pos hg_pos); linarith
  have hFxδ := primalObj_eq_of_mem_bestResponseY hyδ_br
  have hFx := primalObj_eq_of_mem_bestResponseY hp.1
  have hle_opt : primalObj f x ≤ primalObj f xδ := mem_primalOptSet_iff.mp hp.2 (Set.mem_univ xδ)
  linarith

private lemma maximinSet_subset_saddleSet_of_isLocallyInnerLipschitzAt {nx ny : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : InvexIncaveMinimax f)
    (hlilc : ∀ p ∈ maximinSet f, IsLocallyInnerLipschitzAt (bestResponseX f) p.2 p.1) :
    maximinSet f ⊆ saddleSet f := by
  have hsub : minimaxSet (swapNeg f) ⊆ saddleSet (swapNeg f) := by
    refine minimaxSet_subset_saddleSet_of_isLocallyInnerLipschitzAt (invexIncaveMinimax_swapNeg hf)
      fun ⟨y, x⟩ hyx ↦ ?_
    rw [mem_minimaxSet_iff, isMinimaxPoint_iff_le] at hyx
    have hmax : (x, y) ∈ maximinSet f := by
      rw [mem_maximinSet_iff, isMaximinPoint_iff_le]; intro x' y'; have h1 := hyx y' x'
      simp only [swapNeg, Prod.swap_prod_mk, primalObj_swapNeg] at h1
      exact ⟨by linarith, by linarith⟩
    simpa only [bestResponseY_swapNeg] using hlilc (x, y) hmax
  intro ⟨x, y⟩ hxy
  have hyx : (y, x) ∈ minimaxSet (swapNeg f) := by
    rw [mem_minimaxSet_iff, isMinimaxPoint_iff_le, mem_maximinSet_iff, isMaximinPoint_iff_le] at *
    intro y' x'; have h1 := hxy x' y'
    simp only [swapNeg, Prod.swap_prod_mk, primalObj_swapNeg]; exact ⟨by linarith, by linarith⟩
  have hsat := hsub hyx; rw [mem_saddleSet_iff_le] at hsat ⊢; intro x' y'
  have h1 := hsat y' x'; simp only [swapNeg, Prod.swap_prod_mk] at h1
  exact ⟨by linarith, by linarith⟩

/-- **Connectedness under local inner Lipschitz continuity**: under `InvexIncaveMinimax f`, if
`bestResponseY f` is locally inner Lipschitz at every `p ∈ minimaxSet f` and `bestResponseX f` is
locally inner Lipschitz at every `p ∈ maximinSet f`, then
`saddleSet f = minimaxSet f`, `saddleSet f = maximinSet f`, and `saddleSet f` is connected. -/
theorem eq_and_isConnected_of_isLocallyInnerLipschitzAt {nx ny : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : InvexIncaveMinimax f)
    (hlilcY : ∀ p ∈ minimaxSet f, IsLocallyInnerLipschitzAt (bestResponseY f) p.1 p.2)
    (hlilcX : ∀ p ∈ maximinSet f, IsLocallyInnerLipschitzAt (bestResponseX f) p.2 p.1) :
    saddleSet f = minimaxSet f ∧ saddleSet f = maximinSet f ∧ IsConnected (saddleSet f) := by
  have hsub_min := minimaxSet_subset_saddleSet_of_isLocallyInnerLipschitzAt hf hlilcY
  have hsub_max := maximinSet_subset_saddleSet_of_isLocallyInnerLipschitzAt hf hlilcX
  have heq_min : saddleSet f = minimaxSet f :=
    Subset.antisymm (hf.saddleSet_eq_inter.subset.trans Set.inter_subset_left) hsub_min
  have heq_max : saddleSet f = maximinSet f :=
    Subset.antisymm (hf.saddleSet_eq_inter.subset.trans Set.inter_subset_right) hsub_max
  have hunion_eq : minimaxSet f ∪ maximinSet f = saddleSet f := by
    rw [← heq_min, ← heq_max, Set.union_self]
  exact ⟨heq_min, heq_max, hunion_eq ▸
    isConnected_minimaxSet_union_maximinSet hf (hf.minimaxSet_nonempty.mono hsub_min)⟩

end LocalInnerLipschitz

/-! ### Local error bounds: literal slicewise property, counterexample, and repaired theorem -/

section LocalErrorBound

/-- Literal slicewise local error bound at `p = (xBar, yBar)` (`appendix.tex:324-330`): compares
`x` against `BR_x(yBar)` using `∇_x f(x, yBar)` and `y` against `BR_y(xBar)` using
`∇_y f(xBar, y)`. -/
def HasSliceLocalErrorBound {nx ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ)
    (p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)) : Prop :=
  (bestResponseX f p.2).Nonempty ∧ (bestResponseY f p.1).Nonempty ∧
    ∃ νx > 0, ∃ νy > 0, ∃ Nx ∈ 𝓝 p.1, ∃ Ny ∈ 𝓝 p.2,
      ∀ x ∈ Nx, ∀ y ∈ Ny,
        Metric.infDist x (bestResponseX f p.2) ≤ νx * ‖gradX f x p.2‖ ∧
        Metric.infDist y (bestResponseY f p.1) ≤ νy * ‖gradY f p.1 y‖

/-- Definitional equality for `HasSliceLocalErrorBound`. -/
theorem hasSliceLocalErrorBound_def {nx ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ)
    (p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)) : HasSliceLocalErrorBound f p =
      ((bestResponseX f p.2).Nonempty ∧ (bestResponseY f p.1).Nonempty ∧
        ∃ νx > 0, ∃ νy > 0, ∃ Nx ∈ 𝓝 p.1, ∃ Ny ∈ 𝓝 p.2, ∀ x ∈ Nx, ∀ y ∈ Ny,
          Metric.infDist x (bestResponseX f p.2) ≤ νx * ‖gradX f x p.2‖ ∧
          Metric.infDist y (bestResponseY f p.1) ≤ νy * ‖gradY f p.1 y‖) := by rfl
@[simp] theorem hasSliceLocalErrorBound_iff {nx ny : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ}
    {p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)} : HasSliceLocalErrorBound f p ↔
      (bestResponseX f p.2).Nonempty ∧ (bestResponseY f p.1).Nonempty ∧
        ∃ νx > 0, ∃ νy > 0, ∃ Nx ∈ 𝓝 p.1, ∃ Ny ∈ 𝓝 p.2, ∀ x ∈ Nx, ∀ y ∈ Ny,
          Metric.infDist x (bestResponseX f p.2) ≤ νx * ‖gradX f x p.2‖ ∧
          Metric.infDist y (bestResponseY f p.1) ≤ νy * ‖gradY f p.1 y‖ := Iff.rfl

/-- Repaired joint neighborhood local error bound at `p = (xBar, yBar)`: bounds
`d(xBar, BR_x(y)) ≤ ν_x ‖∇_x f(xBar, y)‖` for `y` near `yBar` and
`d(yBar, BR_y(x)) ≤ ν_y ‖∇_y f(x, yBar)‖` for `x` near `xBar`. -/
def HasJointLocalErrorBound {nx ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ)
    (p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)) : Prop :=
  HasLocalErrorBoundOn (bestResponseX f) (fun y x ↦ gradX f x y) p.2 p.1 ∧
    HasLocalErrorBoundOn (bestResponseY f) (fun x y ↦ gradY f x y) p.1 p.2

/-- Definitional equality for `HasJointLocalErrorBound`. -/
theorem hasJointLocalErrorBound_def {nx ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ)
    (p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)) : HasJointLocalErrorBound f p =
      (HasLocalErrorBoundOn (bestResponseX f) (fun y x ↦ gradX f x y) p.2 p.1 ∧
        HasLocalErrorBoundOn (bestResponseY f) (fun x y ↦ gradY f x y) p.1 p.2) := by
  rfl
@[simp] theorem hasJointLocalErrorBound_iff {nx ny : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ}
    {p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)} : HasJointLocalErrorBound f p ↔
      HasLocalErrorBoundOn (bestResponseX f) (fun y x ↦ gradX f x y) p.2 p.1 ∧
        HasLocalErrorBoundOn (bestResponseY f) (fun x y ↦ gradY f x y) p.1 p.2 :=
  Iff.rfl

/-- **Repaired local error-bound connectedness theorem**: under `InvexIncaveMinimax f`, if `f`
satisfies `HasJointLocalErrorBound f p` on `minimaxSet f ∪ maximinSet f` and has locally
Lipschitz partial gradients `x ↦ gradY f x p.2` on `minimaxSet f` and `y ↦ gradX f p.1 y` on
`maximinSet f`, then `saddleSet f = minimaxSet f`, `saddleSet f = maximinSet f`, and
`saddleSet f` is connected. -/
theorem eq_and_isConnected_of_hasJointLocalErrorBound {nx ny : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} (hf : InvexIncaveMinimax f)
    (heb : ∀ p ∈ minimaxSet f ∪ maximinSet f, HasJointLocalErrorBound f p)
    (hlipY : ∀ p ∈ minimaxSet f,
      ∃ L : ℝ≥0, ∃ M ∈ 𝓝 p.1, LipschitzOnWith L (fun x ↦ gradY f x p.2) M)
    (hlipX : ∀ p ∈ maximinSet f,
      ∃ L : ℝ≥0, ∃ M ∈ 𝓝 p.2, LipschitzOnWith L (fun y ↦ gradX f p.1 y) M) :
    saddleSet f = minimaxSet f ∧ saddleSet f = maximinSet f ∧ IsConnected (saddleSet f) :=
  eq_and_isConnected_of_isLocallyInnerLipschitzAt hf
    (fun p hp ↦ isLocallyInnerLipschitzAt_of_hasLocalErrorBoundOn hp.1
      (heb p (Or.inl hp)).2 (gradY_eq_zero_of_mem_bestResponseY hp.1) (hlipY p hp))
    (fun p hp ↦ isLocallyInnerLipschitzAt_of_hasLocalErrorBoundOn hp.1
      (heb p (Or.inr hp)).1 (gradX_eq_zero_of_mem_bestResponseX hp.1) (hlipX p hp))

section SliceCounterexample

private def unitFin1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
private def coord0 (z : EuclideanSpace ℝ (Fin 1)) : ℝ := z 0
private lemma eq_smul_unitFin1 (z : EuclideanSpace ℝ (Fin 1)) : z = coord0 z • unitFin1 := by
  ext i; fin_cases i; simp [coord0, unitFin1]
private lemma norm_fin1 (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |coord0 z| := by
  rw [EuclideanSpace.norm_eq]; simp [coord0, Real.sqrt_sq_eq_abs]
private lemma dist_fin1 (z w : EuclideanSpace ℝ (Fin 1)) : dist z w = |coord0 z - coord0 w| := by
  rw [dist_eq_norm, norm_fin1]; rfl
private lemma hasGradientAt_comp_coord0 {g : ℝ → ℝ} {g' : ℝ}
    {z : EuclideanSpace ℝ (Fin 1)} (hg : HasDerivAt g g' (coord0 z)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (coord0 w)) (g' • unitFin1) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hfn : (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (coord0 w)) = g ∘ p0 := rfl
  rw [hfn]; refine (hg.hasFDerivAt.comp z p0.hasFDerivAt).congr_fderiv ?_
  ext u; rw [InnerProductSpace.toDual_apply_apply, inner_smul_left, PiLp.inner_apply]
  simp [unitFin1, p0, mul_comm]

/-- Counterexample to the literal slicewise local error bound (`appendix.tex:324-349`):
`f(x, y) = 2x^2 + xy - Optimization.flatMinimaTwoPLWitness y` on
`EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)`. -/
def ebSliceCounterexample (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  2 * p.1 0 ^ 2 + p.1 0 * p.2 0 - Optimization.flatMinimaTwoPLWitness (p.2 0)

/-- Definitional equality for `ebSliceCounterexample`. -/
theorem ebSliceCounterexample_def (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    ebSliceCounterexample p =
      2 * p.1 0 ^ 2 + p.1 0 * p.2 0 - Optimization.flatMinimaTwoPLWitness (p.2 0) := by rfl
@[simp] theorem ebSliceCounterexample_apply
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    ebSliceCounterexample p =
      2 * p.1 0 ^ 2 + p.1 0 * p.2 0 - Optimization.flatMinimaTwoPLWitness (p.2 0) := by rfl

private lemma ebSlice_eval (x y : EuclideanSpace ℝ (Fin 1)) : ebSliceCounterexample (x, y) =
    2 * coord0 x ^ 2 + coord0 x * coord0 y - Optimization.flatMinimaTwoPLWitness (coord0 y) := rfl
private lemma contDiff_ebSliceCounterexample : ContDiff ℝ 1 ebSliceCounterexample := by
  let P := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hx : ContDiff ℝ 1 (fun p : P ↦ p.1 0) := p0.contDiff.comp contDiff_fst
  have hy : ContDiff ℝ 1 (fun p : P ↦ p.2 0) := p0.contDiff.comp contDiff_snd
  exact ((contDiff_const.mul (hx.pow 2)).add (hx.mul hy)).sub
    (Optimization.contDiff_flatMinimaTwoPLWitness.comp hy)
private lemma gradX_ebSliceCounterexample (x y : EuclideanSpace ℝ (Fin 1)) :
    gradX ebSliceCounterexample x y = (4 * coord0 x + coord0 y) • unitFin1 := by
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 + t * coord0 y -
      Optimization.flatMinimaTwoPLWitness (coord0 y)) (4 * coord0 x + coord0 y) (coord0 x) :=
    (((hasDerivAt_pow 2 (coord0 x)).const_mul 2).add ((hasDerivAt_id (coord0 x)).mul_const
      (coord0 y))).sub_const (Optimization.flatMinimaTwoPLWitness (coord0 y)) |>.congr_deriv
      (by ring)
  rw [gradX_apply]; exact (hasGradientAt_comp_coord0 hd).gradient
private lemma hasDerivAt_posPartSq (x : ℝ) :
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
private lemma hasDerivAt_flatWitness (x : ℝ) :
    HasDerivAt Optimization.flatMinimaTwoPLWitness (2 * max (x - 1) 0 - 2 * max (-x - 1) 0) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (max (t - 1) 0) ^ 2) (2 * max (x - 1) 0) x := by
    simpa [Function.comp_def] using HasDerivAt.comp (h := fun t : ℝ ↦ t - 1) x
      (hasDerivAt_posPartSq (x - 1)) ((hasDerivAt_id x).sub_const 1)
  have h2 : HasDerivAt (fun t : ℝ ↦ (max (-t - 1) 0) ^ 2) (-(2 * max (-x - 1) 0)) x := by
    simpa [Function.comp_def, mul_neg] using HasDerivAt.comp (h := fun t : ℝ ↦ -t - 1) x
      (hasDerivAt_posPartSq (-x - 1)) ((hasDerivAt_id x).neg.sub_const 1)
  exact (h1.add h2).congr_deriv (by ring)
private lemma posPart_sq_sub_ge (a b : ℝ) :
    (max a 0) ^ 2 + 2 * max a 0 * (b - a) ≤ (max b 0) ^ 2 := by
  rcases le_total a 0 with ha | ha
  · simp [max_eq_right ha]
  · rw [max_eq_left ha]; have hb : b ≤ max b 0 := le_max_left b 0
    nlinarith [sq_nonneg (max b 0 - a)]
private lemma gradY_ebSliceCounterexample (x y : EuclideanSpace ℝ (Fin 1)) :
    gradY ebSliceCounterexample x y =
      (coord0 x - (2 * max (coord0 y - 1) 0 - 2 * max (-coord0 y - 1) 0)) • unitFin1 := by
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * coord0 x ^ 2 + coord0 x * t -
      Optimization.flatMinimaTwoPLWitness t)
      (coord0 x - (2 * max (coord0 y - 1) 0 - 2 * max (-coord0 y - 1) 0)) (coord0 y) :=
    ((hasDerivAt_const (coord0 y) (2 * coord0 x ^ 2)).add ((hasDerivAt_id (coord0 y)).const_mul
      (coord0 x))).sub (hasDerivAt_flatWitness (coord0 y)) |>.congr_deriv (by ring)
  rw [gradY_apply]; exact (hasGradientAt_comp_coord0 hd).gradient
private lemma bestResponseX_ebSliceCounterexample (y : EuclideanSpace ℝ (Fin 1)) :
    bestResponseX ebSliceCounterexample y = {(-coord0 y / 4) • unitFin1} := by
  ext x; rw [mem_bestResponseX_iff, Set.mem_singleton_iff]
  let xStar : EuclideanSpace ℝ (Fin 1) := (-coord0 y / 4) • unitFin1
  have hxStar : coord0 xStar = -coord0 y / 4 := by simp [xStar, coord0, unitFin1]
  have hdiff_eq : ∀ z, ebSliceCounterexample (z, y) - ebSliceCounterexample (xStar, y) =
      2 * (coord0 z + coord0 y / 4) ^ 2 := fun z ↦ by simp only [ebSlice_eval, hxStar]; ring
  refine ⟨fun hx ↦ ?_, fun h z _ ↦ ?_⟩
  · have hle := hx (Set.mem_univ xStar); dsimp only [Set.mem_ofPred_eq] at hle
    have hz : coord0 x + coord0 y / 4 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [hdiff_eq x]) (sq_nonneg _))
    rw [eq_smul_unitFin1 x, show coord0 x = -coord0 y / 4 by linarith]
  · rw [h]; change ebSliceCounterexample (xStar, y) ≤ ebSliceCounterexample (z, y)
    linarith [hdiff_eq z, sq_nonneg (coord0 z + coord0 y / 4)]
private lemma invexIncaveMinimax_ebSliceCounterexample :
    InvexIncaveMinimax ebSliceCounterexample := by
  rw [invexIncaveMinimax_iff]
  refine ⟨contDiff_ebSliceCounterexample, fun x ↦ ⟨?_, ?_⟩, fun y ↦ ⟨?_, ?_⟩⟩
  · have hdiff : Differentiable ℝ (fun y ↦ ebSliceCounterexample (x, y)) :=
      (contDiff_ebSliceCounterexample.comp (contDiff_const.prodMk contDiff_id)).differentiable
        one_ne_zero
    rw [VariationalAnalysis.isDiffIncave_iff_forall_fderiv_eq_zero_isMaxOn hdiff]; intro y hy z _
    have hdy : gradY ebSliceCounterexample x y = 0 := by
      rw [← dy_eq_zero_iff_gradY_eq_zero, dy_def]; exact hy
    rw [gradY_ebSliceCounterexample] at hdy
    have hc : coord0 x - (2 * max (coord0 y - 1) 0 - 2 * max (-coord0 y - 1) 0) = 0 := by
      simpa [coord0, unitFin1] using congr_arg coord0 hdy
    have hw_ineq : Optimization.flatMinimaTwoPLWitness (coord0 y) +
        (2 * max (coord0 y - 1) 0 - 2 * max (-coord0 y - 1) 0) * (coord0 z - coord0 y) ≤
        Optimization.flatMinimaTwoPLWitness (coord0 z) := by
      rw [Optimization.flatMinimaTwoPLWitness_apply, Optimization.flatMinimaTwoPLWitness_apply]
      linarith [posPart_sq_sub_ge (coord0 y - 1) (coord0 z - 1),
        posPart_sq_sub_ge (-coord0 y - 1) (-coord0 z - 1)]
    rw [Set.mem_ofPred_eq]; dsimp only; rw [ebSlice_eval, ebSlice_eval]
    linarith [show coord0 x * coord0 z - coord0 x * coord0 y =
      (2 * max (coord0 y - 1) 0 - 2 * max (-coord0 y - 1) 0) * (coord0 z - coord0 y) by
      linear_combination (coord0 z - coord0 y) * hc]
  · rw [VariationalAnalysis.decreasingAtInfinity_iff]; intro y
    let C : ℝ := |ebSliceCounterexample (x, y)| + 2 * coord0 x ^ 2 + 1
    let R : ℝ := max (2 + |coord0 x|) C + 1
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, fun z hz ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, norm_fin1, not_le] at hz
    have hR1 : 1 < |coord0 z| := by
      have : 0 ≤ max (2 + |coord0 x|) C := le_trans (by positivity) (le_max_left _ _); linarith
    have hw_lb : (|coord0 z| - 1) ^ 2 ≤ Optimization.flatMinimaTwoPLWitness (coord0 z) := by
      rw [Optimization.flatMinimaTwoPLWitness_apply]
      rcases le_total (coord0 z) 0 with hzn | hzp
      · have : |coord0 z| - 1 ≤ max (-coord0 z - 1) 0 := by
          rw [abs_of_nonpos hzn]; exact le_max_left _ _
        linarith [show (|coord0 z| - 1) ^ 2 ≤ (max (-coord0 z - 1) 0) ^ 2 by nlinarith,
          sq_nonneg (max (coord0 z - 1) 0)]
      · have : |coord0 z| - 1 ≤ max (coord0 z - 1) 0 := by
          rw [abs_of_nonneg hzp]; exact le_max_left _ _
        linarith [show (|coord0 z| - 1) ^ 2 ≤ (max (coord0 z - 1) 0) ^ 2 by nlinarith,
          sq_nonneg (max (-coord0 z - 1) 0)]
    have hm1 : 2 + |coord0 x| + 1 < |coord0 z| :=
      lt_of_le_of_lt (by linarith [le_max_left (2 + |coord0 x|) C]) hz
    have hm2 : C + 1 < |coord0 z| :=
      lt_of_le_of_lt (by linarith [le_max_right (2 + |coord0 x|) C]) hz
    have hquad : C < (|coord0 z| - 1) ^ 2 - |coord0 x| * |coord0 z| := by
      rw [show (|coord0 z| - 1) ^ 2 - |coord0 x| * |coord0 z| =
        |coord0 z| * (|coord0 z| - 2 - |coord0 x|) + 1 by ring]; nlinarith
    have hxz : coord0 x * coord0 z ≤ |coord0 x| * |coord0 z| :=
      (le_abs_self _).trans_eq (abs_mul _ _)
    rw [ebSlice_eval]; dsimp only [C] at *; linarith [neg_abs_le (ebSliceCounterexample (x, y))]
  · have hdiff : Differentiable ℝ (fun x ↦ ebSliceCounterexample (x, y)) :=
      (contDiff_ebSliceCounterexample.comp (contDiff_id.prodMk contDiff_const)).differentiable
        one_ne_zero
    rw [VariationalAnalysis.isDiffInvex_iff_forall_fderiv_eq_zero_isMinOn hdiff]; intro x hx
    have hdx : gradX ebSliceCounterexample x y = 0 := by
      rw [← dx_eq_zero_iff_gradX_eq_zero, dx_def]; exact hx
    rw [gradX_ebSliceCounterexample] at hdx
    have hc : 4 * coord0 x + coord0 y = 0 := by simpa [coord0, unitFin1] using congr_arg coord0 hdx
    exact mem_bestResponseX_iff.mp (by rw [bestResponseX_ebSliceCounterexample,
      Set.mem_singleton_iff, eq_smul_unitFin1 x, show coord0 x = -coord0 y / 4 by linarith])
  · rw [VariationalAnalysis.increasingAtInfinity_iff]; intro x
    let C : ℝ := |ebSliceCounterexample (x, y)| +
      |Optimization.flatMinimaTwoPLWitness (coord0 y)| + coord0 y ^ 2 / 8 + 1
    let R : ℝ := |coord0 y| / 4 + C + 1
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, fun z hz ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, norm_fin1, not_le] at hz
    have habs_lb : C < |coord0 z + coord0 y / 4| := by
      have htri : |coord0 z| ≤ |coord0 z + coord0 y / 4| + |coord0 y / 4| := by
        simpa using abs_add_le (coord0 z + coord0 y / 4) (-(coord0 y / 4))
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri; dsimp only [R] at hz; linarith
    have hsq_lb : C < (coord0 z + coord0 y / 4) ^ 2 := by
      have hC1 : 1 ≤ C := by
        have := abs_nonneg (ebSliceCounterexample (x, y))
        have := abs_nonneg (Optimization.flatMinimaTwoPLWitness (coord0 y))
        have : 0 ≤ coord0 y ^ 2 / 8 := by positivity
        dsimp only [C]; linarith
      have : 1 < |coord0 z + coord0 y / 4| := lt_of_le_of_lt hC1 habs_lb; rw [← sq_abs]; nlinarith
    have hy_ub : ebSliceCounterexample (x, y) <
        2 * C - coord0 y ^ 2 / 8 - Optimization.flatMinimaTwoPLWitness (coord0 y) := by
      rw [show 2 * C - coord0 y ^ 2 / 8 - Optimization.flatMinimaTwoPLWitness (coord0 y) =
        2 * |ebSliceCounterexample (x, y)| + 2 * |Optimization.flatMinimaTwoPLWitness (coord0 y)| -
          Optimization.flatMinimaTwoPLWitness (coord0 y) + coord0 y ^ 2 / 8 + 2 by
        dsimp only [C]; ring]
      linarith [le_abs_self (ebSliceCounterexample (x, y)),
        abs_nonneg (ebSliceCounterexample (x, y)),
        le_abs_self (Optimization.flatMinimaTwoPLWitness (coord0 y)),
        abs_nonneg (Optimization.flatMinimaTwoPLWitness (coord0 y)), sq_nonneg (coord0 y)]
    rw [show ebSliceCounterexample (z, y) = 2 * (coord0 z + coord0 y / 4) ^ 2 -
      coord0 y ^ 2 / 8 - Optimization.flatMinimaTwoPLWitness (coord0 y) by rw [ebSlice_eval]; ring]
    linarith
private lemma flatWitness_nonneg (t : ℝ) : 0 ≤ Optimization.flatMinimaTwoPLWitness t := by
  rw [Optimization.flatMinimaTwoPLWitness_apply]; positivity
private lemma minimaxSet_and_saddleSet_ebSliceCounterexample :
    primalOptSet ebSliceCounterexample = {0} ∧
      bestResponseY ebSliceCounterexample 0 = {y | coord0 y ∈ Set.Icc (-1 : ℝ) 1} ∧
      dualOptSet ebSliceCounterexample = {0} ∧
      saddleSet ebSliceCounterexample = {(0, 0)} := by
  have hw0 : Optimization.flatMinimaTwoPLWitness 0 = 0 := by
    simp [Optimization.flatMinimaTwoPLWitness_apply]
  have hc0 : coord0 0 = 0 := by simp [coord0]
  have hw_zero_iff : ∀ t : ℝ, Optimization.flatMinimaTwoPLWitness t = 0 ↔
      t ∈ Set.Icc (-1 : ℝ) 1 := fun t ↦ by
    rw [← Optimization.globalMinima_flatMinimaTwoPLWitness]
    exact ⟨fun ht s _ ↦ ht ▸ flatWitness_nonneg s,
      fun ht ↦ le_antisymm (hw0 ▸ ht (Set.mem_univ 0)) (flatWitness_nonneg t)⟩
  have hbr0 : bestResponseY ebSliceCounterexample 0 = {y | coord0 y ∈ Set.Icc (-1 : ℝ) 1} := by
    ext y; rw [mem_bestResponseY_iff, Set.mem_ofPred_eq]; refine ⟨fun hy ↦ ?_, fun hy z _ ↦ ?_⟩
    · have hle := hy (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1)))
      dsimp only [Set.mem_ofPred_eq] at hle; rw [ebSlice_eval, ebSlice_eval, hc0, hw0] at hle
      exact (hw_zero_iff (coord0 y)).mp (le_antisymm (by linarith) (flatWitness_nonneg (coord0 y)))
    · rw [Set.mem_ofPred_eq]; dsimp only
      rw [ebSlice_eval, ebSlice_eval, hc0, (hw_zero_iff (coord0 y)).mpr hy]
      linarith [flatWitness_nonneg (coord0 z)]
  have hF0 : primalObj ebSliceCounterexample 0 = 0 := by
    have h0mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ bestResponseY ebSliceCounterexample 0 := by
      rw [hbr0]; simp [coord0]
    rw [primalObj_eq_of_mem_bestResponseY h0mem, ebSlice_eval, hc0, hw0]; ring
  have hX : primalOptSet ebSliceCounterexample = {0} := by
    ext x; rw [mem_primalOptSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ by_contra fun hx0 ↦ ?_, fun h z _ ↦ ?_⟩
    · have hx0' : coord0 x ≠ 0 := fun h ↦ hx0 (by rw [eq_smul_unitFin1 x, h, zero_smul])
      let y₁ : EuclideanSpace ℝ (Fin 1) := (if 0 < coord0 x then (1 : ℝ) else -1) • unitFin1
      have hy₁ : coord0 y₁ = if 0 < coord0 x then 1 else -1 := by
        dsimp only [y₁]; split_ifs <;> simp [coord0, unitFin1]
      have hw1 : Optimization.flatMinimaTwoPLWitness (coord0 y₁) = 0 := by
        rw [hy₁]; split_ifs <;> simp [Optimization.flatMinimaTwoPLWitness_apply]
      have hpos_val : 0 < ebSliceCounterexample (x, y₁) := by
        rw [ebSlice_eval, hw1, hy₁]; rcases lt_or_gt_of_ne hx0' with hneg | hpos
        · simp only [not_lt.mpr hneg.le, ↓reduceIte]; nlinarith
        · simp only [hpos, ↓reduceIte]; nlinarith
      have hle := hx (Set.mem_univ 0); dsimp only [Set.mem_ofPred_eq] at hle
      linarith [hpos_val.trans_le (le_primalObj_of_bddAbove
        (invexIncaveMinimax_ebSliceCounterexample.bddAbove_slice_y x) y₁)]
    · rw [h, Set.mem_ofPred_eq, hF0]
      exact (show 0 ≤ ebSliceCounterexample (z, 0) by
        rw [ebSlice_eval, hc0, hw0]; nlinarith [sq_nonneg (coord0 z)]).trans
        (le_primalObj_of_bddAbove (invexIncaveMinimax_ebSliceCounterexample.bddAbove_slice_y z) 0)
  have hY : dualOptSet ebSliceCounterexample = {0} := by
    ext y; rw [mem_dualOptSet_iff, Set.mem_singleton_iff]
    have hG_eq : ∀ z, dualObj ebSliceCounterexample z =
        -coord0 z ^ 2 / 8 - Optimization.flatMinimaTwoPLWitness (coord0 z) := fun z ↦ by
      have hxmem : (-coord0 z / 4) • unitFin1 ∈ bestResponseX ebSliceCounterexample z := by
        rw [bestResponseX_ebSliceCounterexample]; exact Set.mem_singleton _
      rw [dualObj_eq_of_mem_bestResponseX hxmem, ebSlice_eval]
      simp only [coord0, PiLp.smul_apply, smul_eq_mul, unitFin1, mul_one]; ring
    have hG0 : dualObj ebSliceCounterexample 0 = 0 := by rw [hG_eq, hc0, hw0]; ring
    refine ⟨fun hy ↦ ?_, fun h z _ ↦ ?_⟩
    · have hle := hy (Set.mem_univ 0); dsimp only [Set.mem_ofPred_eq] at hle; rw [hG0, hG_eq] at hle
      have hy0 : coord0 y = 0 := sq_eq_zero_iff.mp
        (le_antisymm (by linarith [flatWitness_nonneg (coord0 y)]) (sq_nonneg _))
      rw [eq_smul_unitFin1 y, hy0, zero_smul]
    · rw [h, Set.mem_ofPred_eq, hG0, hG_eq]
      linarith [sq_nonneg (coord0 z), flatWitness_nonneg (coord0 z)]
  have hE : saddleSet ebSliceCounterexample = {(0, 0)} := by
    ext ⟨x, y⟩; rw [invexIncaveMinimax_ebSliceCounterexample.mem_saddleSet_iff_gradient_eq_zero,
      gradX_ebSliceCounterexample, gradY_ebSliceCounterexample, Set.mem_singleton_iff,
      Prod.mk.injEq]
    refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ by simp [hx, hy, coord0]⟩
    have hx0 : 4 * coord0 x + coord0 y = 0 := by simpa [coord0, unitFin1] using congr_arg coord0 hx
    have hy0 : coord0 x - (2 * max (coord0 y - 1) 0 - 2 * max (-coord0 y - 1) 0) = 0 := by
      simpa [coord0, unitFin1] using congr_arg coord0 hy
    have hmul : coord0 y * (2 * max (coord0 y - 1) 0 - 2 * max (-coord0 y - 1) 0) ≥ 0 := by
      rcases le_total (coord0 y) (-1) with _ | _
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith
      · rcases le_total (coord0 y) 1 with _ | _
        · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; norm_num
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; nlinarith
    have hy_val : coord0 y = 0 := by nlinarith [sq_nonneg (coord0 y)]
    exact ⟨by rw [eq_smul_unitFin1 x, show coord0 x = 0 by linarith, zero_smul],
      by rw [eq_smul_unitFin1 y, hy_val, zero_smul]⟩
  exact ⟨hX, hbr0, hY, hE⟩

/-- **Disproof of the literal slicewise local error bound proposition**: `ebSliceCounterexample`
satisfies `InvexIncaveMinimax`, satisfies `HasSliceLocalErrorBound` everywhere on
`minimaxSet ∪ maximinSet`, and has globally $1$-Lipschitz partial gradients, yet
`(0, WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))` lies in
`minimaxSet ebSliceCounterexample \ saddleSet ebSliceCounterexample` (so
`minimaxSet ebSliceCounterexample ≠ saddleSet ebSliceCounterexample` and `HasJointLocalErrorBound`
fails there). -/
theorem ebSliceCounterexample_disproves_slice_EB :
    let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    InvexIncaveMinimax ebSliceCounterexample ∧
      (∀ p ∈ minimaxSet ebSliceCounterexample ∪ maximinSet ebSliceCounterexample,
        HasSliceLocalErrorBound ebSliceCounterexample p) ∧
      (∀ y, LipschitzWith 1 (fun x ↦ gradY ebSliceCounterexample x y)) ∧
      (∀ x, LipschitzWith 1 (fun y ↦ gradX ebSliceCounterexample x y)) ∧
      (0, e1) ∈ minimaxSet ebSliceCounterexample ∧
      (0, e1) ∉ saddleSet ebSliceCounterexample ∧
      minimaxSet ebSliceCounterexample ≠ saddleSet ebSliceCounterexample ∧
      ¬ HasJointLocalErrorBound ebSliceCounterexample (0, e1) := by
  intro e1; have he1 : e1 = unitFin1 := rfl; rw [he1]
  obtain ⟨hX, hbr0, hY, hE⟩ := minimaxSet_and_saddleSet_ebSliceCounterexample
  have hinv := invexIncaveMinimax_ebSliceCounterexample
  have hp0_min : (0, unitFin1) ∈ minimaxSet ebSliceCounterexample :=
    ⟨by rw [hbr0]; simp [coord0, unitFin1], by rw [hX]; exact Set.mem_singleton 0⟩
  have hp0_notE : (0, unitFin1) ∉ saddleSet ebSliceCounterexample := by
    rw [hE, Set.mem_singleton_iff, Prod.mk.injEq]; rintro ⟨_, h1⟩
    simpa [coord0, unitFin1] using congr_arg coord0 h1
  have hunit_norm : ‖unitFin1‖ = 1 := by rw [norm_fin1]; simp [coord0, unitFin1]
  have hc0 : coord0 0 = 0 := by simp [coord0]
  have hslice_eb : ∀ p ∈ minimaxSet ebSliceCounterexample ∪ maximinSet ebSliceCounterexample,
      HasSliceLocalErrorBound ebSliceCounterexample p := by
    rintro ⟨xBar, yBar⟩ hp
    have hxBar_zero : xBar = 0 := by
      rcases hp with hmin | hmax
      · exact Set.mem_singleton_iff.mp (hX ▸ hmin.2)
      · have hy_opt : yBar = 0 := Set.mem_singleton_iff.mp (hY ▸ hmax.2)
        have hxmem := hmax.1; rw [hy_opt, bestResponseX_ebSliceCounterexample,
          Set.mem_singleton_iff] at hxmem; simpa [coord0] using hxmem
    subst hxBar_zero
    refine ⟨hinv.bestResponseX_nonempty yBar, hinv.bestResponseY_nonempty 0, 1 / 4, by norm_num,
      1 / 2, by norm_num, Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem,
      fun x _ y _ ↦ ⟨?_, ?_⟩⟩
    · rw [bestResponseX_ebSliceCounterexample, Metric.infDist_singleton, dist_fin1,
        gradX_ebSliceCounterexample, norm_smul, hunit_norm, mul_one, Real.norm_eq_abs,
        show coord0 ((-coord0 yBar / 4) • unitFin1) = -coord0 yBar / 4 by simp [coord0, unitFin1],
        show coord0 x - -coord0 yBar / 4 = (1 / 4 : ℝ) * (4 * coord0 x + coord0 yBar) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    · rw [hbr0, gradY_ebSliceCounterexample, norm_smul, hunit_norm, mul_one, Real.norm_eq_abs, hc0]
      have hdist_cc : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
          Metric.infDist y {z | coord0 z ∈ Set.Icc (-1 : ℝ) 1} ≤ |coord0 y - s| := fun s hs ↦ by
        simpa [dist_fin1, coord0, unitFin1] using Metric.infDist_le_dist_of_mem (x := y)
          (show (s • unitFin1) ∈ {z | coord0 z ∈ Set.Icc (-1 : ℝ) 1} by
            simpa [coord0, unitFin1] using hs)
      rcases lt_or_ge (coord0 y) (-1) with hlt1 | hge1
      · have hinf := hdist_cc (-1) (by norm_num); rw [abs_of_neg (by linarith)] at hinf
        rw [max_eq_right (by linarith), max_eq_left (by linarith), mul_zero, zero_sub, zero_sub,
          abs_neg, abs_of_neg (show -(2 * (-coord0 y - 1)) < 0 by linarith)]; linarith
      · rcases le_total (coord0 y) 1 with hle1 | hgt1
        · rw [Metric.infDist_zero_of_mem_closure (subset_closure
            (show y ∈ {z | coord0 z ∈ Set.Icc (-1 : ℝ) 1} from ⟨hge1, hle1⟩))]; positivity
        · have hinf := hdist_cc 1 (by norm_num); rw [abs_of_nonneg (by linarith)] at hinf
          rw [max_eq_left (by linarith), max_eq_right (by linarith), mul_zero, sub_zero, zero_sub,
            abs_neg, abs_of_nonneg (show 0 ≤ 2 * (coord0 y - 1) by linarith)]; linarith
  have hlipY : ∀ y, LipschitzWith 1 (fun x ↦ gradY ebSliceCounterexample x y) := fun y ↦
    LipschitzWith.mk_one fun x₁ x₂ ↦ by
      rw [gradY_ebSliceCounterexample, gradY_ebSliceCounterexample, dist_eq_norm, ← sub_smul,
        norm_smul, hunit_norm, mul_one, Real.norm_eq_abs, dist_fin1]; simp
  have hlipX : ∀ x, LipschitzWith 1 (fun y ↦ gradX ebSliceCounterexample x y) := fun x ↦
    LipschitzWith.mk_one fun y₁ y₂ ↦ by
      rw [gradX_ebSliceCounterexample, gradX_ebSliceCounterexample, dist_eq_norm, ← sub_smul,
        norm_smul, hunit_norm, mul_one, Real.norm_eq_abs, dist_fin1]; simp
  have hnot_joint : ¬ HasJointLocalErrorBound ebSliceCounterexample (0, unitFin1) := by
    intro hj
    obtain ⟨_, κ, hκ, N, hN, hbound⟩ := isLocallyInnerLipschitzAt_iff.mp
      (isLocallyInnerLipschitzAt_of_hasLocalErrorBoundOn hp0_min.1 hj.2
        (gradY_eq_zero_of_mem_bestResponseY hp0_min.1)
        ⟨1, Set.univ, Filter.univ_mem, (hlipY unitFin1).lipschitzOnWith⟩)
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp hN
    let ε : ℝ := min (r / 2) (1 / (κ + 1)); have hκ1_pos : 0 < κ + 1 := by linarith
    have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (one_div_pos.mpr hκ1_pos)
    let xε : EuclideanSpace ℝ (Fin 1) := (-ε) • unitFin1
    have hxε : coord0 xε = -ε := by simp [xε, coord0, unitFin1]
    have hdist_xε : dist xε 0 = ε := by
      rw [dist_zero_right, norm_fin1, hxε, abs_neg, abs_of_pos hε_pos]
    obtain ⟨hxne, hinf⟩ := hbound xε (hr_ball (by
      rw [Metric.mem_ball, hdist_xε]; exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)))
    have hinf_ge : 2 ≤ Metric.infDist unitFin1 (bestResponseY ebSliceCounterexample xε) := by
      rw [Metric.le_infDist hxne]; intro y hy
      have hc := congr_arg coord0 (gradY_eq_zero_of_mem_bestResponseY hy)
      rw [gradY_ebSliceCounterexample, hc0, hxε] at hc
      have hy_neg : coord0 y < -1 := by
        by_contra hy_ge; have hy_ge' : -1 ≤ coord0 y := not_lt.mp hy_ge
        rw [max_eq_right (show -coord0 y - 1 ≤ 0 by linarith),
          show coord0 ((-ε - (2 * max (coord0 y - 1) 0 - 2 * 0)) • unitFin1) =
            -ε - (2 * max (coord0 y - 1) 0 - 2 * 0) by simp [coord0, unitFin1]] at hc
        linarith [le_max_right (coord0 y - 1) 0]
      rw [dist_fin1, show coord0 unitFin1 = 1 by simp [coord0, unitFin1],
        abs_of_pos (by linarith)]; linarith
    have hκ_eps : κ * ε < 1 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hκ).trans_lt
      (by rw [mul_one_div]; exact (div_lt_one hκ1_pos).mpr (lt_add_one κ))
    rw [hdist_xε] at hinf; linarith
  exact ⟨hinv, hslice_eb, hlipY, hlipX, hp0_min, hp0_notE, fun h ↦ hp0_notE (h ▸ hp0_min),
    hnot_joint⟩

end SliceCounterexample

end LocalErrorBound

/-! ### Two-sided PL condition and connectedness of solution sets -/

section TwoSidedPL

/-- **Two-sided Polyak–Łojasiewicz (PL) condition** (`games.tex:116-125`): `f` is $C^1$,
`0 < μ₁`, `0 < μ₂`, `f (·, y)` satisfies `Optimization.HasAlphaPL _ 2 (2 * μ₁)` for all `y`, and
`-f (x, ·)` satisfies `Optimization.HasAlphaPL _ 2 (2 * μ₂)` for all `x`. -/
def SatisfiesTwoSidedPL {nx ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ) (μ₁ μ₂ : ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ 0 < μ₁ ∧ 0 < μ₂ ∧
    (∀ y, Optimization.HasAlphaPL (fun x ↦ f (x, y)) 2 (2 * μ₁)) ∧
    (∀ x, Optimization.HasAlphaPL (fun y ↦ -f (x, y)) 2 (2 * μ₂))

/-- Definitional equality for `SatisfiesTwoSidedPL`. -/
theorem satisfiesTwoSidedPL_def {nx ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ) (μ₁ μ₂ : ℝ) :
    SatisfiesTwoSidedPL f μ₁ μ₂ =
      (ContDiff ℝ 1 f ∧ 0 < μ₁ ∧ 0 < μ₂ ∧
        (∀ y, Optimization.HasAlphaPL (fun x ↦ f (x, y)) 2 (2 * μ₁)) ∧
        (∀ x, Optimization.HasAlphaPL (fun y ↦ -f (x, y)) 2 (2 * μ₂))) := by rfl
@[simp] theorem satisfiesTwoSidedPL_iff {nx ny : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} {μ₁ μ₂ : ℝ} :
    SatisfiesTwoSidedPL f μ₁ μ₂ ↔
      ContDiff ℝ 1 f ∧ 0 < μ₁ ∧ 0 < μ₂ ∧
        (∀ y, Optimization.HasAlphaPL (fun x ↦ f (x, y)) 2 (2 * μ₁)) ∧
        (∀ x, Optimization.HasAlphaPL (fun y ↦ -f (x, y)) 2 (2 * μ₂)) := Iff.rfl

private lemma sInf_neg_slice_eq {E₁ E₂ : Type*} {f : E₁ × E₂ → ℝ} {x : E₁} {yMax : E₂}
    (hyMax : yMax ∈ bestResponseY f x) :
    sInf (Set.range (fun y' ↦ -f (x, y'))) = -primalObj f x := by
  rw [primalObj_eq_of_mem_bestResponseY hyMax]; exact le_antisymm
    (csInf_le ⟨-f (x, yMax), by rintro _ ⟨y', rfl⟩; exact neg_le_neg (hyMax trivial)⟩
      (Set.mem_range_self yMax))
    (le_csInf ⟨-f (x, yMax), Set.mem_range_self yMax⟩
      (by rintro _ ⟨y', rfl⟩; exact neg_le_neg (hyMax trivial)))
private lemma norm_fderiv_neg_slice_eq {nx ny : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) (y : EuclideanSpace ℝ (Fin ny)) :
    ‖fderiv ℝ (fun y' ↦ -f (x, y')) y‖ = ‖gradY f x y‖ := by
  rw [show fderiv ℝ (fun y' ↦ -f (x, y')) y = fderiv ℝ (-(fun y' ↦ f (x, y'))) y from rfl,
    fderiv_neg, norm_neg, ← dy_def, norm_dy_eq_norm_gradY]

/-- Gradient-norm equivalence for `SatisfiesTwoSidedPL` matching `def:2PL` literally. -/
theorem satisfiesTwoSidedPL_iff_grad {nx ny : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} {μ₁ μ₂ : ℝ} :
    SatisfiesTwoSidedPL f μ₁ μ₂ ↔
      ContDiff ℝ 1 f ∧ 0 < μ₁ ∧ 0 < μ₂ ∧
        (∀ y, (bestResponseX f y).Nonempty ∧
          ∀ x, 2 * μ₁ * (f (x, y) - dualObj f y) ≤ ‖gradX f x y‖ ^ 2) ∧
        (∀ x, (bestResponseY f x).Nonempty ∧
          ∀ y, 2 * μ₂ * (primalObj f x - f (x, y)) ≤ ‖gradY f x y‖ ^ 2) := by
  rw [satisfiesTwoSidedPL_iff]; constructor
  · rintro ⟨hcd, hμ₁, hμ₂, hpl_x, hpl_y⟩; refine ⟨hcd, hμ₁, hμ₂, fun y ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨_, _, _, ⟨xMin, hxMin⟩, hineq⟩ := Optimization.hasAlphaPL_iff.mp (hpl_x y)
      refine ⟨⟨xMin, hxMin⟩, fun x ↦ ?_⟩
      simpa only [← dualObj_apply f y, ← dx_def, norm_dx_eq_norm_gradX, Real.rpow_two] using hineq x
    · obtain ⟨_, _, _, ⟨yMax, hyMax⟩, hineq⟩ := Optimization.hasAlphaPL_iff.mp (hpl_y x)
      have hyMax' : yMax ∈ bestResponseY f x := fun z hz ↦ neg_le_neg_iff.mp (hyMax hz)
      refine ⟨⟨yMax, hyMax'⟩, fun y ↦ ?_⟩; have hq := hineq y
      rw [sInf_neg_slice_eq hyMax', norm_fderiv_neg_slice_eq, Real.rpow_two] at hq; linarith
  · rintro ⟨hcd, hμ₁, hμ₂, hpl_x, hpl_y⟩; have hdiff := hcd.differentiable one_ne_zero
    refine ⟨hcd, hμ₁, hμ₂, fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [Optimization.hasAlphaPL_iff]; obtain ⟨⟨xMin, hxMin⟩, hineq⟩ := hpl_x y
      refine ⟨zero_lt_two, mul_pos two_pos hμ₁,
        hdiff.comp (differentiable_id.prodMk (differentiable_const y)), ⟨xMin, hxMin⟩, fun x ↦ ?_⟩
      simpa only [← dualObj_apply f y, ← dx_def, norm_dx_eq_norm_gradX, Real.rpow_two] using hineq x
    · rw [Optimization.hasAlphaPL_iff]; obtain ⟨⟨yMax, hyMax⟩, hineq⟩ := hpl_y x
      refine ⟨zero_lt_two, mul_pos two_pos hμ₂,
        (hdiff.comp (differentiable_const x |>.prodMk differentiable_id)).neg,
        ⟨yMax, fun z hz ↦ neg_le_neg_iff.mpr (hyMax hz)⟩, fun y ↦ ?_⟩
      have hq := hineq y
      rw [sInf_neg_slice_eq hyMax, norm_fderiv_neg_slice_eq, Real.rpow_two]; linarith

/-- Two-sided PL with bounded best responses implies `InvexIncaveMinimax f`. -/
theorem SatisfiesTwoSidedPL.invexIncaveMinimax {nx ny : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} {μ₁ μ₂ : ℝ}
    (hpl : SatisfiesTwoSidedPL f μ₁ μ₂) (hbdd_x : ∀ y, Bornology.IsBounded (bestResponseX f y))
    (hbdd_y : ∀ x, Bornology.IsBounded (bestResponseY f x)) : InvexIncaveMinimax f := by
  obtain ⟨hcd, _, _, hpl_x, hpl_y⟩ := hpl
  refine ⟨hcd, fun x ↦ ⟨VariationalAnalysis.isDiffIncave_iff_isDiffInvex_neg.mpr
    (hpl_y x).isDiffInvex, ?_⟩, fun y ↦ ⟨(hpl_x y).isDiffInvex,
    increasingAtInfinity_of_hasAlphaGrowth_isBounded
      ((hpl_x y).hasAlphaGrowth one_lt_two) (hbdd_x y)⟩⟩
  have heq_min : {z | IsMinOn (fun y ↦ -f (x, y)) Set.univ z} = bestResponseY f x := by
    ext z; rw [Set.mem_ofPred_eq, mem_bestResponseY_iff]
    exact ⟨fun hz w hw ↦ neg_le_neg_iff.mp (hz hw), fun hz w hw ↦ neg_le_neg_iff.mpr (hz hw)⟩
  rw [VariationalAnalysis.decreasingAtInfinity_iff_increasingAtInfinity_neg]
  exact increasingAtInfinity_of_hasAlphaGrowth_isBounded
    ((hpl_y x).hasAlphaGrowth one_lt_two) (heq_min ▸ hbdd_y x)

private lemma two_pl_const_simplify (μ : ℝ) :
    ((2 - 1 : ℝ) / 2) ^ ((2 : ℝ) / (2 - 1)) * (2 * μ) ^ (1 / (2 - 1 : ℝ)) = μ / 2 := by
  rw [show (2 - 1 : ℝ) / 2 = 1 / 2 by norm_num, show (2 : ℝ) / (2 - 1) = 2 by norm_num,
    show (1 : ℝ) / (2 - 1) = 1 by norm_num, Real.rpow_two, Real.rpow_one]; ring

/-- Two-sided PL implies global `HasJointLocalErrorBound f p` at every point `p`. -/
theorem SatisfiesTwoSidedPL.hasJointLocalErrorBound {nx ny : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} {μ₁ μ₂ : ℝ}
    (hpl : SatisfiesTwoSidedPL f μ₁ μ₂)
    (p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)) : HasJointLocalErrorBound f p := by
  obtain ⟨_, _, _, hgrad_x, hgrad_y⟩ := satisfiesTwoSidedPL_iff_grad.mp hpl
  obtain ⟨_, hμ₁, hμ₂, hpl_x, hpl_y⟩ := hpl; have hexp : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  rw [hasJointLocalErrorBound_iff, hasLocalErrorBoundOn_iff, hasLocalErrorBoundOn_iff]
  refine ⟨⟨1 / μ₁, by positivity, Set.univ, Filter.univ_mem, fun y _ ↦ ?_⟩,
    ⟨1 / μ₂, by positivity, Set.univ, Filter.univ_mem, fun x _ ↦ ?_⟩⟩
  · have hineq :=
      (Optimization.hasAlphaGrowth_iff.mp ((hpl_x y).hasAlphaGrowth one_lt_two)).2.2.2 p.1
    rw [two_pl_const_simplify, hexp, Real.rpow_two, ← dualObj_apply f y,
      ← bestResponseX_def f y] at hineq
    have hsq : (μ₁ * Metric.infDist p.1 (bestResponseX f y)) ^ 2 ≤ ‖gradX f p.1 y‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hineq (by positivity : 0 ≤ 2 * μ₁), (hgrad_x y).2 p.1,
        show (μ₁ * Metric.infDist p.1 (bestResponseX f y)) ^ 2 =
          2 * μ₁ * ((μ₁ / 2) * Metric.infDist p.1 (bestResponseX f y) ^ 2) by ring]
    exact ⟨(hgrad_x y).1, (by field_simp : Metric.infDist p.1 (bestResponseX f y) =
      (1 / μ₁) * (μ₁ * Metric.infDist p.1 (bestResponseX f y))).trans_le
      (mul_le_mul_of_nonneg_left (le_of_sq_le_sq hsq (norm_nonneg _)) (by positivity))⟩
  · have hineq :=
      (Optimization.hasAlphaGrowth_iff.mp ((hpl_y x).hasAlphaGrowth one_lt_two)).2.2.2 p.2
    obtain ⟨yMax, hyMax⟩ := (hgrad_y x).1
    have heq_set : {z | IsMinOn (fun y' ↦ -f (x, y')) Set.univ z} = bestResponseY f x := by
      ext z; rw [Set.mem_ofPred_eq, mem_bestResponseY_iff]
      exact ⟨fun hz w hw ↦ neg_le_neg_iff.mp (hz hw), fun hz w hw ↦ neg_le_neg_iff.mpr (hz hw)⟩
    rw [two_pl_const_simplify, hexp, Real.rpow_two, sInf_neg_slice_eq hyMax, heq_set] at hineq
    have hsq : (μ₂ * Metric.infDist p.2 (bestResponseY f x)) ^ 2 ≤ ‖gradY f x p.2‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : (μ₂ / 2) *
        Metric.infDist p.2 (bestResponseY f x) ^ 2 ≤ primalObj f x - f (x, p.2))
        (by positivity : 0 ≤ 2 * μ₂), (hgrad_y x).2 p.2,
        show (μ₂ * Metric.infDist p.2 (bestResponseY f x)) ^ 2 =
          2 * μ₂ * ((μ₂ / 2) * Metric.infDist p.2 (bestResponseY f x) ^ 2) by ring]
    exact ⟨(hgrad_y x).1, (by field_simp : Metric.infDist p.2 (bestResponseY f x) =
      (1 / μ₂) * (μ₂ * Metric.infDist p.2 (bestResponseY f x))).trans_le
      (mul_le_mul_of_nonneg_left (le_of_sq_le_sq hsq (norm_nonneg _)) (by positivity))⟩

/-- **Connectedness under the two-sided PL condition** (`prop:PLconnected`): if `f` satisfies
`SatisfiesTwoSidedPL f μ₁ μ₂`, has bounded best-response sets `bestResponseX f y` and
`bestResponseY f x`, and has locally Lipschitz partial gradients on `minimaxSet f` and
`maximinSet f`, then `saddleSet f = minimaxSet f`, `saddleSet f = maximinSet f`, and
`saddleSet f` is connected. -/
theorem eq_and_isConnected_of_satisfiesTwoSidedPL {nx ny : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) → ℝ} {μ₁ μ₂ : ℝ}
    (hpl : SatisfiesTwoSidedPL f μ₁ μ₂) (hbdd_x : ∀ y, Bornology.IsBounded (bestResponseX f y))
    (hbdd_y : ∀ x, Bornology.IsBounded (bestResponseY f x)) (hlipY : ∀ p ∈ minimaxSet f,
      ∃ L : ℝ≥0, ∃ M ∈ 𝓝 p.1, LipschitzOnWith L (fun x ↦ gradY f x p.2) M)
    (hlipX : ∀ p ∈ maximinSet f,
      ∃ L : ℝ≥0, ∃ M ∈ 𝓝 p.2, LipschitzOnWith L (fun y ↦ gradX f p.1 y) M) :
    saddleSet f = minimaxSet f ∧ saddleSet f = maximinSet f ∧ IsConnected (saddleSet f) :=
  eq_and_isConnected_of_hasJointLocalErrorBound (hpl.invexIncaveMinimax hbdd_x hbdd_y)
    (fun p _ ↦ hpl.hasJointLocalErrorBound p) hlipY hlipX

end TwoSidedPL

/-! ### Intended-domain non-vacuity witness -/

section NonVacuity

/-- Quadratic saddle witness `(x, y) ↦ ‖x‖^2 - ‖y‖^2` on
`EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)`. -/
def quadraticSaddleWitness {nx ny : ℕ}
    (p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)) : ℝ :=
  ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2

/-- Definitional equality for `quadraticSaddleWitness`. -/
theorem quadraticSaddleWitness_def {nx ny : ℕ}
    (p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)) :
    quadraticSaddleWitness p = ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 := by rfl
@[simp] theorem quadraticSaddleWitness_apply {nx ny : ℕ}
    (p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny)) :
    quadraticSaddleWitness p = ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 := by rfl

/-- Simultaneous intended-domain non-vacuity check on `Fin 2 × Fin 2`: `quadraticSaddleWitness`
satisfies `SatisfiesTwoSidedPL`, `InvexIncaveMinimax`, `HasJointLocalErrorBound`, bounded best
responses, and `saddleSet = {(0, 0)}` (connected). -/
theorem quadraticSaddleWitness_nonvacuity :
    let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := quadraticSaddleWitness
    SatisfiesTwoSidedPL f 2 2 ∧ InvexIncaveMinimax f ∧ (∀ p, HasJointLocalErrorBound f p) ∧
      (∀ y, Bornology.IsBounded (bestResponseX f y)) ∧
      (∀ x, Bornology.IsBounded (bestResponseY f x)) ∧
      saddleSet f = {(0, 0)} ∧ IsConnected (saddleSet f) := by
  intro f
  have hcd : ContDiff ℝ 1 f :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst).sub ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hgx : ∀ x y, gradX f x y = (2 : ℝ) • x := fun x y ↦ by
    rw [gradX_apply]; refine (hasGradientAt_iff_hasFDerivAt.mpr (((hasStrictFDerivAt_norm_sq
      x).hasFDerivAt.sub (hasFDerivAt_const (‖y‖ ^ 2) x)).congr_fderiv ?_)).gradient
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hgy : ∀ x y, gradY f x y = -((2 : ℝ) • y) := fun x y ↦ by
    rw [gradY_apply]; refine (hasGradientAt_iff_hasFDerivAt.mpr (((hasFDerivAt_const (‖x‖ ^ 2)
      y).sub (hasStrictFDerivAt_norm_sq y).hasFDerivAt).congr_fderiv ?_)).gradient
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hbrx : ∀ y, bestResponseX f y = {0} := fun y ↦ by
    ext x; rw [mem_bestResponseX_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h x' _ ↦ by simp [f, h]⟩
    have hle := hx (Set.mem_univ 0); dsimp only [Set.mem_ofPred_eq] at hle
    simpa [f, quadraticSaddleWitness_apply] using hle
  have hbry : ∀ x, bestResponseY f x = {0} := fun x ↦ by
    ext y; rw [mem_bestResponseY_iff, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun h y' _ ↦ by simp [f, h]⟩
    have hle := hy (Set.mem_univ 0); dsimp only [Set.mem_ofPred_eq] at hle
    simpa [f, quadraticSaddleWitness_apply] using hle
  have hpl : SatisfiesTwoSidedPL f 2 2 := by
    rw [satisfiesTwoSidedPL_iff_grad]
    refine ⟨hcd, zero_lt_two, zero_lt_two, fun y ↦ ⟨⟨0, by simp [hbrx y]⟩, fun x ↦ ?_⟩,
      fun x ↦ ⟨⟨0, by simp [hbry x]⟩, fun y ↦ ?_⟩⟩
    · rw [dualObj_eq_of_mem_bestResponseX (show (0 : _) ∈ bestResponseX f y by simp [hbrx y]),
        hgx, norm_smul, Real.norm_of_nonneg zero_le_two]
      simp [f, quadraticSaddleWitness_apply]; linarith
    · rw [primalObj_eq_of_mem_bestResponseY (show (0 : _) ∈ bestResponseY f x by simp [hbry x]),
        hgy, norm_neg, norm_smul, Real.norm_of_nonneg zero_le_two]
      simp [f, quadraticSaddleWitness_apply]; linarith
  have hbddx : ∀ y, Bornology.IsBounded (bestResponseX f y) := fun y ↦
    hbrx y ▸ Bornology.isBounded_singleton
  have hbddy : ∀ x, Bornology.IsBounded (bestResponseY f x) := fun x ↦
    hbry x ▸ Bornology.isBounded_singleton
  have hinv := hpl.invexIncaveMinimax hbddx hbddy
  have hE_eq : saddleSet f = {(0, 0)} := by
    ext ⟨x, y⟩; rw [hinv.mem_saddleSet_iff_gradient_eq_zero, hgx, hgy]; simp
  exact ⟨hpl, hinv, hpl.hasJointLocalErrorBound, hbddx, hbddy, hE_eq, hE_eq ▸ isConnected_singleton⟩

end NonVacuity

end Papers.arxiv_2604_12045

end
