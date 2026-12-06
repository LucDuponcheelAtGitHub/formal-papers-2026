module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolae Suciu, "Programming with Chebfun.
   Case study: Richards equation", arXiv:2606.18118, https://arxiv.org/abs/2606.18118. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonlinear Two-Point BVPs, Fréchet Newton Linearization, and Stopping Criteria

This module formalizes the nonlinear boundary value problem framework, Fréchet Newton linearization,
stopping criteria, and Birkisson--Driscoll benchmark from Section 1 (Introduction,
lines 121--151) of Nicolae Suciu, *"Programming with Chebfun. Case study: Richards equation"*,
`arXiv:2606.18118v3`, under standard Lean axioms:

1. **Interval and normed-space nonlinear two-point BVP formulations**:
   - Interval BVP solution predicate `IsBVPSolution` ($\Phi(u) = 0$ on $[a, b]$,
     $\alpha(u)(a) = 0$, $\beta(u)(b) = 0$) and normed-space counterpart `IsNormedBVPSolution`.
   - Linearized Fréchet Newton step `IsLinearizedBVPStep`, iterate update `newtonUpdate`, and exact
     one-step recovery for affine operators (`isNormedBVPSolution_newtonUpdate_of_affine`,
     `isBVPSolution_add_of_affine`).
2. **Newton iteration stopping criteria**:
   - Correction-norm tolerance `meetsUpdateCriterion`, Euclidean interior-and-boundary total
     residual norm `bvpTotalResidualNorm` (vanishing iff `IsNormedBVPSolution`), guarded relative
     residual criterion `meetsRelativeResidualCriterion`, iteration cap `meetsMaxIterCriterion`, and
     combined termination predicate `newtonBVPShouldStop`.
3. **Birkisson--Driscoll nonlinear BVP benchmark**:
   - Interior differential operator `birkissonOp` ($\Phi(u) = u'' + 2 u \sin u$), boundary
     operators `birkissonLeftBC` ($\alpha(u) = u'$) and `birkissonRightBC` ($\beta(u) = u u' - 2$),
     linearized interior operator `birkissonLinearizedOp`, exact directional Gateaux derivatives at
     $t = 0$ (`hasDerivAt_birkissonOp`, `hasDerivAt_birkissonLeftBC`,
     `hasDerivAt_birkissonRightBC`), and residuals on the linear initial guess $u_0(x) = x$ at
     endpoints $0$, $5$, and $1 / 2$ (`birkisson_initialGuess_id_residuals`).

## Main declarations

* `Papers.arxiv_2606_18118.IsBVPSolution`, `Papers.arxiv_2606_18118.IsNormedBVPSolution`,
  `Papers.arxiv_2606_18118.IsLinearizedBVPStep`, `Papers.arxiv_2606_18118.newtonUpdate`,
  `Papers.arxiv_2606_18118.isNormedBVPSolution_newtonUpdate_of_affine`,
  `Papers.arxiv_2606_18118.isBVPSolution_add_of_affine`
* `Papers.arxiv_2606_18118.meetsUpdateCriterion`,
  `Papers.arxiv_2606_18118.bvpTotalResidualNorm`,
  `Papers.arxiv_2606_18118.bvpTotalResidualNorm_eq_zero_iff`,
  `Papers.arxiv_2606_18118.meetsRelativeResidualCriterion`,
  `Papers.arxiv_2606_18118.meetsMaxIterCriterion`,
  `Papers.arxiv_2606_18118.newtonBVPShouldStop`
* `Papers.arxiv_2606_18118.birkissonOp`, `Papers.arxiv_2606_18118.birkissonLeftBC`,
  `Papers.arxiv_2606_18118.birkissonRightBC`, `Papers.arxiv_2606_18118.birkissonLinearizedOp`,
  `Papers.arxiv_2606_18118.hasDerivAt_birkissonOp`,
  `Papers.arxiv_2606_18118.hasDerivAt_birkissonLeftBC`,
  `Papers.arxiv_2606_18118.hasDerivAt_birkissonRightBC`,
  `Papers.arxiv_2606_18118.birkisson_initialGuess_id_residuals`

## Source correspondence

`ProgammingChebfun_v3.tex`, Section 1 (Introduction, lines 121--151):
* Lines 121--138 (Equations (2)--(8)): `IsBVPSolution`, `IsNormedBVPSolution`,
  `IsLinearizedBVPStep`, `newtonUpdate`, `isNormedBVPSolution_newtonUpdate_of_affine`,
  `isBVPSolution_add_of_affine`, `meetsUpdateCriterion`, `bvpTotalResidualNorm`,
  `bvpTotalResidualNorm_eq_zero_iff`, `meetsRelativeResidualCriterion`, `meetsMaxIterCriterion`,
  `newtonBVPShouldStop`.
* Lines 140--151: `birkissonOp`, `birkissonLeftBC`, `birkissonRightBC`,
  `birkissonLinearizedOp`, `hasDerivAt_birkissonOp`, `hasDerivAt_birkissonLeftBC`,
  `hasDerivAt_birkissonRightBC`, `birkisson_initialGuess_id_residuals`.

## Formalization Notes

None (in Equation (7), evaluating the right boundary residual $\beta(u)$ at the right endpoint
$x = b$ with non-vanishing iterate norm $\|u_k\| \neq 0$ is formalized directly under its intended
mathematical meaning).
-/

public section

namespace Papers.arxiv_2606_18118

/-! ### Part 1: Nonlinear Two-Point BVP and Fréchet Newton Linearization -/

/-- A function $u : \mathbb{R} \to \mathbb{R}$ solves the two-point nonlinear BVP $(\Phi, \alpha,
\beta)$ on $[a, b]$ if $\Phi(u)(x) = 0$ on $[a, b]$, $\alpha(u)(a) = 0$, and $\beta(u)(b) = 0$. -/
def IsBVPSolution (Φ α β : (ℝ → ℝ) → (ℝ → ℝ)) (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc a b, Φ u x = 0) ∧ α u a = 0 ∧ β u b = 0

/-- Definitional unfolding of `IsBVPSolution`. -/
theorem isBVPSolution_def (Φ α β : (ℝ → ℝ) → (ℝ → ℝ)) (a b : ℝ) (u : ℝ → ℝ) :
    IsBVPSolution Φ α β a b u = ((∀ x ∈ Set.Icc a b, Φ u x = 0) ∧ α u a = 0 ∧ β u b = 0) := by rfl

/-- Logical characterization of `IsBVPSolution`. -/
@[simp, grind =] theorem isBVPSolution_iff (Φ α β : (ℝ → ℝ) → (ℝ → ℝ)) (a b : ℝ) (u : ℝ → ℝ) :
    IsBVPSolution Φ α β a b u ↔ (∀ x ∈ Set.Icc a b, Φ u x = 0) ∧ α u a = 0 ∧ β u b = 0 := Iff.rfl

/-- Normed-space formulation of the two-point nonlinear BVP: $u \in E$ solves $(\Phi, \alpha,
\beta)$ with endpoints $a, b \in \mathbb{R}$ if $\Phi(u) = 0$, $\alpha(u)(a) = 0$, and
$\beta(u)(b) = 0$. -/
def IsNormedBVPSolution {E F : Type*} [Zero F] (Φ : E → F) (α β : E → ℝ → ℝ) (a b : ℝ)
    (u : E) : Prop :=
  Φ u = 0 ∧ α u a = 0 ∧ β u b = 0

/-- Definitional unfolding of `IsNormedBVPSolution`. -/
theorem isNormedBVPSolution_def {E F : Type*} [Zero F] (Φ : E → F) (α β : E → ℝ → ℝ) (a b : ℝ)
    (u : E) : IsNormedBVPSolution Φ α β a b u = (Φ u = 0 ∧ α u a = 0 ∧ β u b = 0) := by rfl

/-- Logical characterization of `IsNormedBVPSolution`. -/
@[simp, grind =] theorem isNormedBVPSolution_iff {E F : Type*} [Zero F] (Φ : E → F)
    (α β : E → ℝ → ℝ) (a b : ℝ) (u : E) :
    IsNormedBVPSolution Φ α β a b u ↔ Φ u = 0 ∧ α u a = 0 ∧ β u b = 0 := Iff.rfl

/-- Abstract Banach/normed-space linearized BVP Newton step: at iterate $u \in E$, the perturbation
$v \in E$ satisfies $d\Phi(u)(v) + \Phi(u) = 0$, $d\alpha(u)(v)(a) + \alpha(u)(a) = 0$, and
$d\beta(u)(v)(b) + \beta(u)(b) = 0$. -/
def IsLinearizedBVPStep {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E → F) (dΦ : E → E →L[ℝ] F)
    (α β : E → ℝ → ℝ) (dα dβ : E → E → ℝ → ℝ) (a b : ℝ) (u v : E) : Prop :=
  dΦ u v + Φ u = 0 ∧ dα u v a + α u a = 0 ∧ dβ u v b + β u b = 0

/-- Definitional unfolding of `IsLinearizedBVPStep`. -/
theorem isLinearizedBVPStep_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E → F) (dΦ : E → E →L[ℝ] F)
    (α β : E → ℝ → ℝ) (dα dβ : E → E → ℝ → ℝ) (a b : ℝ) (u v : E) :
    IsLinearizedBVPStep Φ dΦ α β dα dβ a b u v =
      (dΦ u v + Φ u = 0 ∧ dα u v a + α u a = 0 ∧ dβ u v b + β u b = 0) := by rfl

/-- Logical characterization of `IsLinearizedBVPStep`. -/
@[simp, grind =] theorem isLinearizedBVPStep_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E → F) (dΦ : E → E →L[ℝ] F)
    (α β : E → ℝ → ℝ) (dα dβ : E → E → ℝ → ℝ) (a b : ℝ) (u v : E) :
    IsLinearizedBVPStep Φ dΦ α β dα dβ a b u v ↔
      dΦ u v + Φ u = 0 ∧ dα u v a + α u a = 0 ∧ dβ u v b + β u b = 0 := Iff.rfl

/-- The Newton iterate update $u_{k+1} = u_k + v$. -/
def newtonUpdate {E : Type*} [Add E] (u v : E) : E := u + v

/-- Definitional unfolding of `newtonUpdate`. -/
theorem newtonUpdate_def {E : Type*} [Add E] (u v : E) : newtonUpdate u v = u + v := by rfl

/-- Evaluation of `newtonUpdate`. -/
@[simp, grind =] theorem newtonUpdate_apply {E : Type*} [Add E] (u v : E) :
    newtonUpdate u v = u + v := by rfl

/-- **Exact one-step Newton recovery for affine normed-space BVP operators**: if $\Phi, \alpha,
\beta$ are continuous affine operators on $E$, their Fréchet derivatives equal their linear parts
and any solution $v$ of the Fréchet-linearized step from $u \in E$ yields an exact BVP solution
$u + v$ in one Newton step. -/
theorem isNormedBVPSolution_newtonUpdate_of_affine {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (LΦ : E →L[ℝ] F) (cΦ : F) (Lα Lβ : ℝ → E →L[ℝ] ℝ) (cα cβ : ℝ → ℝ) (a b : ℝ) (u v : E) :
    let Φ : E → F := fun w ↦ LΦ w + cΦ
    let α : E → ℝ → ℝ := fun w x ↦ Lα x w + cα x
    let β : E → ℝ → ℝ := fun w x ↦ Lβ x w + cβ x
    fderiv ℝ Φ u = LΦ ∧
      fderiv ℝ (fun w ↦ α w a) u = Lα a ∧
      fderiv ℝ (fun w ↦ β w b) u = Lβ b ∧
      (IsLinearizedBVPStep Φ (fderiv ℝ Φ) α β
          (fun w δ x ↦ fderiv ℝ (fun z ↦ α z x) w δ)
          (fun w δ x ↦ fderiv ℝ (fun z ↦ β z x) w δ) a b u v ↔
        IsNormedBVPSolution Φ α β a b (newtonUpdate u v)) := by
  intro Φ α β
  have hdΦ : fderiv ℝ Φ u = LΦ := by
    have h : HasFDerivAt Φ LΦ u := by
      simpa only [add_zero] using (LΦ.hasFDerivAt (x := u)).add_const cΦ
    exact h.fderiv
  have hdα : ∀ x : ℝ, fderiv ℝ (fun w ↦ α w x) u = Lα x := fun x ↦ by
    have h : HasFDerivAt (fun w ↦ α w x) (Lα x) u := by
      simpa only [add_zero] using ((Lα x).hasFDerivAt (x := u)).add_const (cα x)
    exact h.fderiv
  have hdβ : ∀ x : ℝ, fderiv ℝ (fun w ↦ β w x) u = Lβ x := fun x ↦ by
    have h : HasFDerivAt (fun w ↦ β w x) (Lβ x) u := by
      simpa only [add_zero] using ((Lβ x).hasFDerivAt (x := u)).add_const (cβ x)
    exact h.fderiv
  refine ⟨hdΦ, hdα a, hdβ b, ?_⟩
  rw [isLinearizedBVPStep_iff, isNormedBVPSolution_iff, newtonUpdate_apply, hdΦ, hdα a, hdβ b]
  dsimp only [Φ, α, β]
  rw [map_add, map_add, map_add, show LΦ v + (LΦ u + cΦ) = LΦ u + LΦ v + cΦ from by abel]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩

/-- **Exact one-step Newton recovery for affine interval BVP operators on $\mathbb{R} \to
\mathbb{R}$**: solving the linearized problem for affine $(\Phi, \alpha, \beta)$ from any initial
guess $u$ produces an exact BVP solution $u + v$ on $[a, b]$ in one step. -/
theorem isBVPSolution_add_of_affine (LΦ Lα Lβ : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ))
    (cΦ cα cβ : ℝ → ℝ) (a b : ℝ) (u v : ℝ → ℝ) :
    let Φ : (ℝ → ℝ) → (ℝ → ℝ) := fun w x ↦ LΦ w x + cΦ x
    let α : (ℝ → ℝ) → (ℝ → ℝ) := fun w x ↦ Lα w x + cα x
    let β : (ℝ → ℝ) → (ℝ → ℝ) := fun w x ↦ Lβ w x + cβ x
    ((∀ x ∈ Set.Icc a b, LΦ v x + Φ u x = 0) ∧ Lα v a + α u a = 0 ∧ Lβ v b + β u b = 0) ↔
      IsBVPSolution Φ α β a b (newtonUpdate u v) := by
  intro Φ α β
  rw [isBVPSolution_iff, newtonUpdate_apply]
  dsimp only [Φ, α, β]
  simp_rw [map_add, Pi.add_apply]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun x hx ↦ by linarith [h1 x hx], by linarith, by linarith⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun x hx ↦ by linarith [h1 x hx], by linarith, by linarith⟩⟩

/-! ### Part 2: Newton Iteration Stopping Criteria -/

/-- First Newton stopping criterion: the norm of the correction $v$ is below tolerance
$\varepsilon$. -/
def meetsUpdateCriterion {E : Type*} [Norm E] (v : E) (ε : ℝ) : Prop := ‖v‖ < ε

/-- Definitional unfolding of `meetsUpdateCriterion`. -/
theorem meetsUpdateCriterion_def {E : Type*} [Norm E] (v : E) (ε : ℝ) :
    meetsUpdateCriterion v ε = (‖v‖ < ε) := by rfl

/-- Logical characterization of `meetsUpdateCriterion`. -/
@[simp, grind =] theorem meetsUpdateCriterion_iff {E : Type*} [Norm E] (v : E) (ε : ℝ) :
    meetsUpdateCriterion v ε ↔ ‖v‖ < ε := Iff.rfl

/-- Combined Euclidean interior-and-boundary residual norm
$\sqrt{\|\Phi(u)\|^2 + |\alpha(u)(a)|^2 + |\beta(u)(b)|^2}$ of an iterate $u \in E$. -/
noncomputable def bvpTotalResidualNorm {E F : Type*} [Norm F] (Φ : E → F) (α β : E → ℝ → ℝ)
    (a b : ℝ) (u : E) : ℝ :=
  Real.sqrt (‖Φ u‖ ^ 2 + |α u a| ^ 2 + |β u b| ^ 2)

/-- Definitional formula for `bvpTotalResidualNorm`. -/
theorem bvpTotalResidualNorm_def {E F : Type*} [Norm F] (Φ : E → F) (α β : E → ℝ → ℝ)
    (a b : ℝ) (u : E) :
    bvpTotalResidualNorm Φ α β a b u =
      Real.sqrt (‖Φ u‖ ^ 2 + |α u a| ^ 2 + |β u b| ^ 2) := by rfl

/-- Evaluation of `bvpTotalResidualNorm`. -/
@[simp, grind =] theorem bvpTotalResidualNorm_apply {E F : Type*} [Norm F] (Φ : E → F)
    (α β : E → ℝ → ℝ) (a b : ℝ) (u : E) :
    bvpTotalResidualNorm Φ α β a b u =
      Real.sqrt (‖Φ u‖ ^ 2 + |α u a| ^ 2 + |β u b| ^ 2) := by rfl

/-- `bvpTotalResidualNorm` vanishes if and only if $u$ is an exact `IsNormedBVPSolution`. -/
theorem bvpTotalResidualNorm_eq_zero_iff {E F : Type*} [NormedAddCommGroup F] (Φ : E → F)
    (α β : E → ℝ → ℝ) (a b : ℝ) (u : E) :
    bvpTotalResidualNorm Φ α β a b u = 0 ↔ IsNormedBVPSolution Φ α β a b u := by
  rw [bvpTotalResidualNorm_def, Real.sqrt_eq_zero (by positivity), isNormedBVPSolution_iff]
  constructor
  · intro h
    have h1 : ‖Φ u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Φ u‖, sq_nonneg |α u a|, sq_nonneg |β u b|]
    have h2 : |α u a| ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖Φ u‖, sq_nonneg |α u a|, sq_nonneg |β u b|]
    have h3 : |β u b| ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖Φ u‖, sq_nonneg |α u a|, sq_nonneg |β u b|]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), abs_eq_zero.mp (sq_eq_zero_iff.mp h2),
      abs_eq_zero.mp (sq_eq_zero_iff.mp h3)⟩
  · rintro ⟨h1, h2, h3⟩; simp [h1, h2, h3]

/-- Second Newton stopping criterion: relative total BVP residual norm below tolerance
$\varepsilon$, guarded by $\|u\| \neq 0$ and evaluating $\beta$ at the right endpoint $x = b$. -/
def meetsRelativeResidualCriterion {E F : Type*} [Norm E] [Norm F] (Φ : E → F)
    (α β : E → ℝ → ℝ) (a b : ℝ) (u : E) (ε : ℝ) : Prop :=
  ‖u‖ ≠ 0 ∧ bvpTotalResidualNorm Φ α β a b u / ‖u‖ < ε

/-- Definitional unfolding of `meetsRelativeResidualCriterion`. -/
theorem meetsRelativeResidualCriterion_def {E F : Type*} [Norm E] [Norm F] (Φ : E → F)
    (α β : E → ℝ → ℝ) (a b : ℝ) (u : E) (ε : ℝ) :
    meetsRelativeResidualCriterion Φ α β a b u ε =
      (‖u‖ ≠ 0 ∧ bvpTotalResidualNorm Φ α β a b u / ‖u‖ < ε) := by rfl

/-- Logical characterization of `meetsRelativeResidualCriterion`. -/
@[simp, grind =] theorem meetsRelativeResidualCriterion_iff {E F : Type*} [Norm E] [Norm F]
    (Φ : E → F) (α β : E → ℝ → ℝ) (a b : ℝ) (u : E) (ε : ℝ) :
    meetsRelativeResidualCriterion Φ α β a b u ε ↔
      ‖u‖ ≠ 0 ∧ bvpTotalResidualNorm Φ α β a b u / ‖u‖ < ε := Iff.rfl

/-- Every nonzero exact BVP solution satisfies `meetsRelativeResidualCriterion` for any
$\varepsilon > 0$. -/
theorem IsNormedBVPSolution.meetsRelativeResidualCriterion {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {Φ : E → F} {α β : E → ℝ → ℝ} {a b : ℝ} {u : E}
    (hsol : IsNormedBVPSolution Φ α β a b u) (hu : u ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Papers.arxiv_2606_18118.meetsRelativeResidualCriterion Φ α β a b u ε := by
  rw [meetsRelativeResidualCriterion_iff, (bvpTotalResidualNorm_eq_zero_iff Φ α β a b u).mpr hsol,
    zero_div]
  exact ⟨norm_ne_zero_iff.mpr hu, hε⟩

/-- Third Newton stopping criterion: the current iteration count `iter` exceeds `maxIter`. -/
def meetsMaxIterCriterion (maxIter iter : ℕ) : Prop := maxIter < iter

/-- Definitional unfolding of `meetsMaxIterCriterion`. -/
theorem meetsMaxIterCriterion_def (maxIter iter : ℕ) :
    meetsMaxIterCriterion maxIter iter = (maxIter < iter) := by rfl

/-- Logical characterization of `meetsMaxIterCriterion`. -/
@[simp, grind =] theorem meetsMaxIterCriterion_iff (maxIter iter : ℕ) :
    meetsMaxIterCriterion maxIter iter ↔ maxIter < iter := Iff.rfl

/-- Combined Newton BVP stopping predicate: termination when any of the update, relative-residual,
or maximum-iteration criteria holds. -/
def newtonBVPShouldStop {E F : Type*} [Norm E] [Norm F] (Φ : E → F) (α β : E → ℝ → ℝ)
    (a b : ℝ) (u v : E) (ε : ℝ) (maxIter iter : ℕ) : Prop :=
  meetsUpdateCriterion v ε ∨
    meetsRelativeResidualCriterion Φ α β a b u ε ∨
    meetsMaxIterCriterion maxIter iter

/-- Definitional unfolding of `newtonBVPShouldStop`. -/
theorem newtonBVPShouldStop_def {E F : Type*} [Norm E] [Norm F] (Φ : E → F) (α β : E → ℝ → ℝ)
    (a b : ℝ) (u v : E) (ε : ℝ) (maxIter iter : ℕ) :
    newtonBVPShouldStop Φ α β a b u v ε maxIter iter =
      (meetsUpdateCriterion v ε ∨
        meetsRelativeResidualCriterion Φ α β a b u ε ∨
        meetsMaxIterCriterion maxIter iter) := by rfl

/-- Logical characterization of `newtonBVPShouldStop`. -/
@[simp, grind =] theorem newtonBVPShouldStop_iff {E F : Type*} [Norm E] [Norm F] (Φ : E → F)
    (α β : E → ℝ → ℝ) (a b : ℝ) (u v : E) (ε : ℝ) (maxIter iter : ℕ) :
    newtonBVPShouldStop Φ α β a b u v ε maxIter iter ↔
      meetsUpdateCriterion v ε ∨
        meetsRelativeResidualCriterion Φ α β a b u ε ∨
        meetsMaxIterCriterion maxIter iter := Iff.rfl

/-! ### Part 3: The Birkisson--Driscoll Nonlinear BVP Benchmark -/

/-- Interior nonlinear differential operator $\Phi(u)(x) = u''(x) + 2 u(x) \sin(u(x))$ of the
Birkisson--Driscoll benchmark. -/
noncomputable def birkissonOp (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 u x + 2 * u x * Real.sin (u x)

/-- Function-level definitional equation for `birkissonOp`. -/
theorem birkissonOp_def (u : ℝ → ℝ) :
    birkissonOp u = fun x : ℝ ↦ iteratedDeriv 2 u x + 2 * u x * Real.sin (u x) := by rfl

/-- Pointwise evaluation formula for `birkissonOp`. -/
@[simp, grind =] theorem birkissonOp_apply (u : ℝ → ℝ) (x : ℝ) :
    birkissonOp u x = iteratedDeriv 2 u x + 2 * u x * Real.sin (u x) := by rfl

/-- Left homogeneous Neumann boundary operator $\alpha(u)(x) = u'(x)$ of the Birkisson--Driscoll
benchmark. -/
noncomputable def birkissonLeftBC (u : ℝ → ℝ) (x : ℝ) : ℝ := deriv u x

/-- Function-level definitional equation for `birkissonLeftBC`. -/
theorem birkissonLeftBC_def (u : ℝ → ℝ) : birkissonLeftBC u = fun x : ℝ ↦ deriv u x := by rfl

/-- Pointwise evaluation formula for `birkissonLeftBC`. -/
@[simp, grind =] theorem birkissonLeftBC_apply (u : ℝ → ℝ) (x : ℝ) :
    birkissonLeftBC u x = deriv u x := by rfl

/-- Right nonlinear Robin-type boundary operator $\beta(u)(x) = u(x) u'(x) - 2$ of the
Birkisson--Driscoll benchmark. -/
noncomputable def birkissonRightBC (u : ℝ → ℝ) (x : ℝ) : ℝ := u x * deriv u x - 2

/-- Function-level definitional equation for `birkissonRightBC`. -/
theorem birkissonRightBC_def (u : ℝ → ℝ) :
    birkissonRightBC u = fun x : ℝ ↦ u x * deriv u x - 2 := by rfl

/-- Pointwise evaluation formula for `birkissonRightBC`. -/
@[simp, grind =] theorem birkissonRightBC_apply (u : ℝ → ℝ) (x : ℝ) :
    birkissonRightBC u x = u x * deriv u x - 2 := by rfl

/-- Explicit linearized interior differential operator
$\Phi'(u)(v)(x) = v''(x) + 2 (\sin(u(x)) + u(x) \cos(u(x))) v(x)$ for the Birkisson--Driscoll
benchmark. -/
noncomputable def birkissonLinearizedOp (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 v x + 2 * (Real.sin (u x) + u x * Real.cos (u x)) * v x

/-- Function-level definitional equation for `birkissonLinearizedOp`. -/
theorem birkissonLinearizedOp_def (u v : ℝ → ℝ) :
    birkissonLinearizedOp u v =
      fun x : ℝ ↦ iteratedDeriv 2 v x + 2 * (Real.sin (u x) + u x * Real.cos (u x)) * v x := by rfl

/-- Pointwise evaluation formula for `birkissonLinearizedOp`. -/
@[simp, grind =] theorem birkissonLinearizedOp_apply (u v : ℝ → ℝ) (x : ℝ) :
    birkissonLinearizedOp u v x =
      iteratedDeriv 2 v x + 2 * (Real.sin (u x) + u x * Real.cos (u x)) * v x := by rfl

/-- **Exact Gateaux derivative of `birkissonOp`**: for $C^2$ functions $u, v : \mathbb{R} \to
\mathbb{R}$ and any $x \in \mathbb{R}$, differentiating $t \mapsto \Phi(u + t v)(x)$ at $t = 0$
yields `birkissonLinearizedOp u v x`, i.e.,
$v''(x) + 2 (\sin(u(x)) + u(x) \cos(u(x))) v(x)$. -/
theorem hasDerivAt_birkissonOp {u v : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ birkissonOp (u + t • v) x)
      (birkissonLinearizedOp u v x) 0 := by
  rw [birkissonLinearizedOp_apply]
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hv1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hu2 : Differentiable ℝ (deriv u) :=
    ((contDiff_succ_iff_deriv.mp hu).2.2).differentiable one_ne_zero
  have hv2 : Differentiable ℝ (deriv v) :=
    ((contDiff_succ_iff_deriv.mp hv).2.2).differentiable one_ne_zero
  have hiter2 : ∀ t : ℝ, iteratedDeriv 2 (u + t • v) x =
      iteratedDeriv 2 u x + t * iteratedDeriv 2 v x := fun t ↦ by
    have hd1 : deriv (u + t • v) = deriv u + t • deriv v := by
      ext y
      exact ((hu1 y).hasDerivAt.add ((hv1 y).hasDerivAt.const_mul t)).deriv
    have hd2 : deriv (deriv u + t • deriv v) x = deriv (deriv u) x + t * deriv (deriv v) x :=
      ((hu2 x).hasDerivAt.add ((hv2 x).hasDerivAt.const_mul t)).deriv
    have hi2 : ∀ w : ℝ → ℝ, iteratedDeriv 2 w x = deriv (deriv w) x := fun w ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hi2, hd1, hd2, hi2, hi2]
  have hfn : (fun t : ℝ ↦ birkissonOp (u + t • v) x) =
      fun t : ℝ ↦ (iteratedDeriv 2 u x + t * iteratedDeriv 2 v x) +
        (2 * (u x + t * v x)) * Real.sin (u x + t * v x) := by
    ext t
    simp only [birkissonOp_apply, hiter2 t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfn]
  have hlin : HasDerivAt (fun t : ℝ ↦ u x + t * v x) (v x) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const (v x)).const_add (u x)).congr_deriv (one_mul (v x))
  have hd_part1 : HasDerivAt (fun t : ℝ ↦ iteratedDeriv 2 u x + t * iteratedDeriv 2 v x)
      (iteratedDeriv 2 v x) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const (iteratedDeriv 2 v x)).const_add
      (iteratedDeriv 2 u x)).congr_deriv (one_mul (iteratedDeriv 2 v x))
  have hd_sin : HasDerivAt (fun t : ℝ ↦ Real.sin (u x + t * v x)) (Real.cos (u x) * v x) 0 := by
    have hc : HasDerivAt (Real.sin ∘ fun t : ℝ ↦ u x + t * v x)
        (Real.cos (u x + (0 : ℝ) * v x) * v x) 0 :=
      HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_sin (u x + (0 : ℝ) * v x)) hlin
    exact hc.congr_deriv (by simp only [zero_mul, add_zero])
  have hd_part2 : HasDerivAt (fun t : ℝ ↦ (2 * (u x + t * v x)) * Real.sin (u x + t * v x))
      ((2 * v x) * Real.sin (u x + (0 : ℝ) * v x) +
        (2 * (u x + (0 : ℝ) * v x)) * (Real.cos (u x) * v x)) 0 :=
    (hlin.const_mul 2).mul hd_sin
  refine (hd_part1.add hd_part2).congr_deriv ?_
  simp only [zero_mul, add_zero]; ring

/-- **Exact Gateaux derivative of `birkissonLeftBC`**: for differentiable $u, v : \mathbb{R} \to
\mathbb{R}$ at $a$, differentiating $t \mapsto \alpha(u + t v)(a)$ at $t = 0$ yields $v'(a)$. -/
theorem hasDerivAt_birkissonLeftBC {u v : ℝ → ℝ} {a : ℝ} (hu : DifferentiableAt ℝ u a)
    (hv : DifferentiableAt ℝ v a) :
    HasDerivAt (fun t : ℝ ↦ birkissonLeftBC (u + t • v) a) (deriv v a) 0 := by
  have hfn : (fun t : ℝ ↦ birkissonLeftBC (u + t • v) a) =
      fun t : ℝ ↦ deriv u a + t * deriv v a := by
    ext t
    rw [birkissonLeftBC_apply]
    exact (hu.hasDerivAt.add (hv.hasDerivAt.const_mul t)).deriv
  rw [hfn]
  exact (((hasDerivAt_id' (0 : ℝ)).mul_const (deriv v a)).const_add (deriv u a)).congr_deriv
    (one_mul (deriv v a))

/-- **Exact Gateaux derivative of `birkissonRightBC`**: for differentiable $u, v : \mathbb{R} \to
\mathbb{R}$ at $b$, differentiating $t \mapsto \beta(u + t v)(b)$ at $t = 0$ yields
$u(b) v'(b) + v(b) u'(b)$. -/
theorem hasDerivAt_birkissonRightBC {u v : ℝ → ℝ} {b : ℝ} (hu : DifferentiableAt ℝ u b)
    (hv : DifferentiableAt ℝ v b) :
    HasDerivAt (fun t : ℝ ↦ birkissonRightBC (u + t • v) b)
      (u b * deriv v b + v b * deriv u b) 0 := by
  have hfn : (fun t : ℝ ↦ birkissonRightBC (u + t • v) b) =
      fun t : ℝ ↦ (u b + t * v b) * (deriv u b + t * deriv v b) - 2 := by
    ext t
    have hd : deriv (u + t • v) b = deriv u b + t * deriv v b :=
      (hu.hasDerivAt.add (hv.hasDerivAt.const_mul t)).deriv
    simp only [birkissonRightBC_apply, hd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ ↦ u b + t * v b) (v b) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const (v b)).const_add (u b)).congr_deriv (one_mul (v b))
  have h2 : HasDerivAt (fun t : ℝ ↦ deriv u b + t * deriv v b) (deriv v b) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const (deriv v b)).const_add (deriv u b)).congr_deriv
      (one_mul (deriv v b))
  refine ((h1.mul h2).sub_const 2).congr_deriv ?_
  simp only [zero_mul, add_zero]; ring

/-- Evaluation of the Birkisson--Driscoll operators on the linear initial guess $u_0(x) = x$
at the endpoints $0$, $5$, and $1 / 2$. -/
theorem birkisson_initialGuess_id_residuals (x : ℝ) :
    birkissonOp id x = 2 * x * Real.sin x ∧
      birkissonLeftBC id 0 = 1 ∧
      birkissonRightBC id 5 = 3 ∧
      birkissonRightBC id (1 / 2) = -(3 / 2) := by
  have hd1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := by ext y; exact deriv_id y
  have hd2 : iteratedDeriv 2 (id : ℝ → ℝ) x = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
  exact ⟨by simp [birkissonOp_apply, hd2], by simp [birkissonLeftBC_apply],
    by simp [birkissonRightBC_apply]; norm_num, by simp [birkissonRightBC_apply]; norm_num⟩

end Papers.arxiv_2606_18118

end
