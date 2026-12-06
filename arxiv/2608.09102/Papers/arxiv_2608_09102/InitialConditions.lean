module

/- Source paper attribution (adapted work):
   Adapted from: Changjian Xie, "Efficient Multigrid Methods for Semi-implicit
   Landau-Lifshitz Schemes in Micromagnetic Simulations", arXiv:2608.09102 (v1),
   https://arxiv.org/abs/2608.09102v1. Copyright (c) 2026 Changjian Xie, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Micromagnetic Initial Conditions and Pointwise Normalization

Under standard Lean axioms, this module formalizes the initial magnetization profiles and
pointwise unit-sphere normalization projection used in the numerical experiments of
`arXiv:2608.09102v1` (Section 4).

## Main declarations

- **Spherical profile**: `Papers.arxiv_2608_09102.initSmoothProfile`,
  `Papers.arxiv_2608_09102.dotProduct_self_initSmoothProfile`.
- **Trivial constant states**: `Papers.arxiv_2608_09102.initTrivial1D`,
  `Papers.arxiv_2608_09102.initTrivial2D`,
  `Papers.arxiv_2608_09102.initTrivial3D`, and proofs that each equals `![0, 0, 1]` identically.
- **Smooth non-constant 3D C1 state**: `Papers.arxiv_2608_09102.initC1State3D`,
  `Papers.arxiv_2608_09102.dotProduct_self_initC1State3D`,
  `Papers.arxiv_2608_09102.initC1State3D_nonconstant`.
- **Piecewise micromagnetic domain states**: `Papers.arxiv_2608_09102.initSState`,
  `Papers.arxiv_2608_09102.initCState`, `Papers.arxiv_2608_09102.initFlowerState`, with
  pointwise unit-length
  theorems, branch-disjointness characterizations, and concrete evaluations at `xMax = 1`,
  `yMax = 1`.
- **Pointwise normalization projection**: `Papers.arxiv_2608_09102.normalizeVec`,
  `Papers.arxiv_2608_09102.dotProduct_self_normalizeVec`,
  `Papers.arxiv_2608_09102.normalizeVec_of_unit`,
  `Papers.arxiv_2608_09102.normalizeVec_idem`.

## Source correspondence

From `draft1_simulation_v1.tex` (`arXiv:2608.09102v1`):
- Section 4, 1D/2D/3D initial conditions (`\sin(0)` profiles): `initSmoothProfile`,
  `initTrivial1D`, `initTrivial2D`, `initTrivial3D`, `initTrivial1D_eq_e3`,
  `initTrivial2D_eq_e3`, `initTrivial3D_eq_e3`.
- Section 4, pointwise projection step $\boldsymbol{m}_h^{n+1} / |\boldsymbol{m}_h^{n+1}|$:
  `normalizeVec`, `dotProduct_self_normalizeVec`, `normalizeVec_of_unit`, `normalizeVec_idem`.
- Section 4.1 (`Generalization to different initial conditions`): `initC1State3D`, `initSState`,
  `initCState`, `initFlowerState`, and their unit-length and branch-evaluation lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_09102

/-! ### Spherical smooth initial profile and trivial constant states -/

section SmoothProfiles

/-- Unit-sphere magnetization vector parameterized by polar angle `θ` and azimuthal angle `φ`:
$(\cos \varphi \sin \theta,\, \sin \varphi \sin \theta,\, \cos \theta)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def initSmoothProfile (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ]

theorem initSmoothProfile_def (θ φ : ℝ) :
    initSmoothProfile θ φ = ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ] :=
  rfl

@[simp, grind =] theorem initSmoothProfile_zero (θ φ : ℝ) :
    initSmoothProfile θ φ 0 = Real.cos φ * Real.sin θ := rfl

@[simp, grind =] theorem initSmoothProfile_one (θ φ : ℝ) :
    initSmoothProfile θ φ 1 = Real.sin φ * Real.sin θ := rfl

@[simp, grind =] theorem initSmoothProfile_two (θ φ : ℝ) :
    initSmoothProfile θ φ 2 = Real.cos θ := rfl

/-- Every spherical profile `initSmoothProfile θ φ` has unit Euclidean length. -/
@[simp] theorem dotProduct_self_initSmoothProfile (θ φ : ℝ) :
    dotProduct (initSmoothProfile θ φ) (initSmoothProfile θ φ) = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, initSmoothProfile_zero, initSmoothProfile_one,
    initSmoothProfile_two]
  have hφ := Real.cos_sq_add_sin_sq φ
  have hθ := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- When the polar angle vanishes, `initSmoothProfile 0 φ` collapses to `![0, 0, 1]`. -/
@[simp] theorem initSmoothProfile_polar_zero (φ : ℝ) :
    initSmoothProfile 0 φ = ![0, 0, 1] := by
  ext i
  fin_cases i <;> simp [initSmoothProfile]

/-- The 1D initial profile with polar angle `0`:
$[\cos(\cos(\pi x))\sin(0),\, \sin(\cos(\pi x))\sin(0),\, \cos(0)]^\top$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def initTrivial1D (x : ℝ) : Fin 3 → ℝ :=
  initSmoothProfile 0 (Real.cos (Real.pi * x))

theorem initTrivial1D_def (x : ℝ) :
    initTrivial1D x = initSmoothProfile 0 (Real.cos (Real.pi * x)) := rfl

/-- The 2D initial profile with polar angle `0`:
$[\cos(\cos(\pi x)\cos(\pi y))\sin(0),\, \sin(\cos(\pi x)\cos(\pi y))\sin(0),\, \cos(0)]^\top$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def initTrivial2D (x y : ℝ) : Fin 3 → ℝ :=
  initSmoothProfile 0 (Real.cos (Real.pi * x) * Real.cos (Real.pi * y))

theorem initTrivial2D_def (x y : ℝ) :
    initTrivial2D x y = initSmoothProfile 0 (Real.cos (Real.pi * x) * Real.cos (Real.pi * y)) :=
  rfl

/-- The 3D initial profile with polar angle `0`:
$[\cos(\cos(\pi x)\cos(\pi y)\cos(\pi z))\sin(0),\,
  \sin(\cos(\pi x)\cos(\pi y)\cos(\pi z))\sin(0),\, \cos(0)]^\top$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def initTrivial3D (x y z : ℝ) : Fin 3 → ℝ :=
  initSmoothProfile 0 (Real.cos (Real.pi * x) * Real.cos (Real.pi * y) * Real.cos (Real.pi * z))

theorem initTrivial3D_def (x y z : ℝ) :
    initTrivial3D x y z =
      initSmoothProfile 0
        (Real.cos (Real.pi * x) * Real.cos (Real.pi * y) * Real.cos (Real.pi * z)) := rfl

/-- Because $\sin(0) = 0$ and $\cos(0) = 1$, `initTrivial1D` equals `![0, 0, 1]` identically. -/
@[simp] theorem initTrivial1D_eq_e3 (x : ℝ) : initTrivial1D x = ![0, 0, 1] :=
  initSmoothProfile_polar_zero _

/-- Because $\sin(0) = 0$ and $\cos(0) = 1$, `initTrivial2D` equals `![0, 0, 1]` identically. -/
@[simp] theorem initTrivial2D_eq_e3 (x y : ℝ) : initTrivial2D x y = ![0, 0, 1] :=
  initSmoothProfile_polar_zero _

/-- Because $\sin(0) = 0$ and $\cos(0) = 1$, `initTrivial3D` equals `![0, 0, 1]` identically. -/
@[simp] theorem initTrivial3D_eq_e3 (x y z : ℝ) : initTrivial3D x y z = ![0, 0, 1] :=
  initSmoothProfile_polar_zero _

/-- Unit-length verification for `initTrivial1D`, `initTrivial2D`, and `initTrivial3D`. -/
theorem dotProduct_self_initTrivial1D (x : ℝ) :
    dotProduct (initTrivial1D x) (initTrivial1D x) = 1 :=
  dotProduct_self_initSmoothProfile _ _

/-- Unit-length verification for `initTrivial2D`. -/
theorem dotProduct_self_initTrivial2D (x y : ℝ) :
    dotProduct (initTrivial2D x y) (initTrivial2D x y) = 1 :=
  dotProduct_self_initSmoothProfile _ _

/-- Unit-length verification for `initTrivial3D`. -/
theorem dotProduct_self_initTrivial3D (x y z : ℝ) :
    dotProduct (initTrivial3D x y z) (initTrivial3D x y z) = 1 :=
  dotProduct_self_initSmoothProfile _ _

/-- The 3D smooth initial C1 state with polar angle $\theta = 0.01$:
$[\cos(\cos(\pi x)\cos(\pi y)\cos(\pi z))\sin(0.01),\,
  \sin(\cos(\pi x)\cos(\pi y)\cos(\pi z))\sin(0.01),\, \cos(0.01)]^\top$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def initC1State3D (x y z : ℝ) : Fin 3 → ℝ :=
  initSmoothProfile (1 / 100 : ℝ)
    (Real.cos (Real.pi * x) * Real.cos (Real.pi * y) * Real.cos (Real.pi * z))

theorem initC1State3D_def (x y z : ℝ) :
    initC1State3D x y z =
      initSmoothProfile (1 / 100 : ℝ)
        (Real.cos (Real.pi * x) * Real.cos (Real.pi * y) * Real.cos (Real.pi * z)) := rfl

/-- `initC1State3D` has unit Euclidean length everywhere on $\mathbb{R}^3$. -/
@[simp] theorem dotProduct_self_initC1State3D (x y z : ℝ) :
    dotProduct (initC1State3D x y z) (initC1State3D x y z) = 1 :=
  dotProduct_self_initSmoothProfile _ _

/-- Unlike the trivial $\theta = 0$ profile, `initC1State3D` is genuinely non-constant:
its values at `(0, 0, 0)` and `(1, 0, 0)` differ in the second component. -/
theorem initC1State3D_nonconstant : initC1State3D 0 0 0 ≠ initC1State3D 1 0 0 := by
  intro h
  have h1 : initC1State3D 0 0 0 1 = initC1State3D 1 0 0 1 := congrFun h 1
  simp only [initC1State3D, initSmoothProfile_one, mul_zero, mul_one, Real.cos_zero, Real.cos_pi,
    neg_mul, Real.sin_neg] at h1
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  have hsin001_pos : 0 < Real.sin (1 / 100 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hprod_pos : 0 < Real.sin 1 * Real.sin (1 / 100 : ℝ) := mul_pos hsin1_pos hsin001_pos
  linarith

end SmoothProfiles

/-! ### Piecewise micromagnetic domain initializations: S, C, and Flower states -/

section PiecewiseStates

/-- S-state initial magnetization on $[0, x_{\max}]$: $(0, 1, 0)$ for $x < x_{\max}/5$ or
$x > 4x_{\max}/5$, and $(1, 0, 0)$ for $x_{\max}/5 \le x \le 4x_{\max}/5$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def initSState (xMax x : ℝ) : Fin 3 → ℝ :=
  if x < xMax / 5 ∨ x > 4 * xMax / 5 then ![0, 1, 0] else ![1, 0, 0]

theorem initSState_def (xMax x : ℝ) :
    initSState xMax x =
      if x < xMax / 5 ∨ x > 4 * xMax / 5 then ![0, 1, 0] else ![1, 0, 0] := rfl

/-- Evaluation of `initSState` on the outer left/right strips. -/
theorem initSState_of_outer {xMax x : ℝ} (hx : x < xMax / 5 ∨ x > 4 * xMax / 5) :
    initSState xMax x = ![0, 1, 0] := by
  rw [initSState_def, ite_eq_left_iff]
  exact fun hnot ↦ absurd hx hnot

/-- Evaluation of `initSState` on the central strip $x_{\max}/5 \le x \le 4x_{\max}/5$. -/
theorem initSState_of_mid {xMax x : ℝ} (hlo : xMax / 5 ≤ x) (hhi : x ≤ 4 * xMax / 5) :
    initSState xMax x = ![1, 0, 0] := by
  have hnot : ¬ (x < xMax / 5 ∨ x > 4 * xMax / 5) := by
    push Not; exact ⟨hlo, hhi⟩
  rw [initSState_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hnot

/-- `initSState` has unit Euclidean length everywhere. -/
@[simp] theorem dotProduct_self_initSState (xMax x : ℝ) :
    dotProduct (initSState xMax x) (initSState xMax x) = 1 := by
  rw [initSState_def]
  split_ifs <;> simp [dotProduct, Fin.sum_univ_three]

/-- Concrete left-strip evaluation of `initSState` at domain width `xMax = 1`. -/
theorem initSState_one_left : initSState 1 (1 / 10) = ![0, 1, 0] :=
  initSState_of_outer (Or.inl (by norm_num))

/-- Concrete central-strip evaluation of `initSState` at domain width `xMax = 1`. -/
theorem initSState_one_mid : initSState 1 (1 / 2) = ![1, 0, 0] :=
  initSState_of_mid (by norm_num) (by norm_num)

/-- Concrete right-strip evaluation of `initSState` at domain width `xMax = 1`. -/
theorem initSState_one_right : initSState 1 (9 / 10) = ![0, 1, 0] :=
  initSState_of_outer (Or.inr (by norm_num))

/-- C-state initial magnetization on $[0, x_{\max}]$: $(0, 1, 0)$ for $x < x_{\max}/5$,
$(0, -1, 0)$ for $x > 4x_{\max}/5$, and $(1, 0, 0)$ on $[x_{\max}/5, 4x_{\max}/5]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def initCState (xMax x : ℝ) : Fin 3 → ℝ :=
  if x < xMax / 5 then ![0, 1, 0]
  else if x > 4 * xMax / 5 then ![0, -1, 0]
  else ![1, 0, 0]

theorem initCState_def (xMax x : ℝ) :
    initCState xMax x =
      if x < xMax / 5 then ![0, 1, 0]
      else if x > 4 * xMax / 5 then ![0, -1, 0]
      else ![1, 0, 0] := rfl

/-- Branch disjointness for `initCState` when `0 ≤ xMax`: the left and right outer strips do not
overlap. -/
theorem initCState_branches_disjoint {xMax x : ℝ} (hxMax : 0 ≤ xMax) :
    ¬ (x < xMax / 5 ∧ x > 4 * xMax / 5) := by
  rintro ⟨h1, h2⟩; linarith

/-- Evaluation of `initCState` on the left strip $x < x_{\max}/5$. -/
theorem initCState_of_left {xMax x : ℝ} (hx : x < xMax / 5) :
    initCState xMax x = ![0, 1, 0] := by
  rw [initCState_def, ite_eq_left_iff]
  exact fun hnot ↦ absurd hx hnot

/-- Evaluation of `initCState` on the right strip $x > 4x_{\max}/5$ (for `0 ≤ xMax`). -/
theorem initCState_of_right {xMax x : ℝ} (hxMax : 0 ≤ xMax) (hx : x > 4 * xMax / 5) :
    initCState xMax x = ![0, -1, 0] := by
  have hnot : ¬ x < xMax / 5 := by linarith
  rw [initCState_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `initCState` on the central strip $x_{\max}/5 \le x \le 4x_{\max}/5$. -/
theorem initCState_of_mid {xMax x : ℝ} (hlo : xMax / 5 ≤ x) (hhi : x ≤ 4 * xMax / 5) :
    initCState xMax x = ![1, 0, 0] := by
  rw [initCState_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlo),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hhi)]

/-- `initCState` has unit Euclidean length everywhere. -/
@[simp] theorem dotProduct_self_initCState (xMax x : ℝ) :
    dotProduct (initCState xMax x) (initCState xMax x) = 1 := by
  rw [initCState_def]
  split_ifs <;> simp [dotProduct, Fin.sum_univ_three]

/-- Concrete left-strip evaluation of `initCState` at `xMax = 1`. -/
theorem initCState_one_left : initCState 1 (1 / 10) = ![0, 1, 0] :=
  initCState_of_left (by norm_num)

/-- Concrete central-strip evaluation of `initCState` at `xMax = 1`. -/
theorem initCState_one_mid : initCState 1 (1 / 2) = ![1, 0, 0] :=
  initCState_of_mid (by norm_num) (by norm_num)

/-- Concrete right-strip evaluation of `initCState` at `xMax = 1`. -/
theorem initCState_one_right : initCState 1 (9 / 10) = ![0, -1, 0] :=
  initCState_of_right (by norm_num) (by norm_num)

/-- Flower-state initial magnetization on $[0, x_{\max}] \times [0, y_{\max}]$:
four corner regions around $x < x_{\max}/10$ or $x > 9x_{\max}/10$ split by $y \gtrless y_{\max}/2$
with values $(0, \pm 1, 0)$, and $(1, 0, 0)$ elsewhere. -/
@[expose, nolint defsWithUnderscore]
noncomputable def initFlowerState (xMax yMax x y : ℝ) : Fin 3 → ℝ :=
  if x < xMax / 10 ∧ y < yMax / 2 then ![0, 1, 0]
  else if x < xMax / 10 ∧ y > yMax / 2 then ![0, -1, 0]
  else if x > 9 * xMax / 10 ∧ y < yMax / 2 then ![0, -1, 0]
  else if x > 9 * xMax / 10 ∧ y > yMax / 2 then ![0, 1, 0]
  else ![1, 0, 0]

theorem initFlowerState_def (xMax yMax x y : ℝ) :
    initFlowerState xMax yMax x y =
      if x < xMax / 10 ∧ y < yMax / 2 then ![0, 1, 0]
      else if x < xMax / 10 ∧ y > yMax / 2 then ![0, -1, 0]
      else if x > 9 * xMax / 10 ∧ y < yMax / 2 then ![0, -1, 0]
      else if x > 9 * xMax / 10 ∧ y > yMax / 2 then ![0, 1, 0]
      else ![1, 0, 0] := rfl

/-- When `0 ≤ xMax`, the four corner predicates of `initFlowerState` are pairwise disjoint. -/
theorem initFlowerState_corners_disjoint {xMax yMax x y : ℝ} (hxMax : 0 ≤ xMax) :
    (¬ ((x < xMax / 10 ∧ y < yMax / 2) ∧ (x < xMax / 10 ∧ y > yMax / 2))) ∧
    (¬ ((x < xMax / 10 ∧ y < yMax / 2) ∧ (x > 9 * xMax / 10 ∧ y < yMax / 2))) ∧
    (¬ ((x < xMax / 10 ∧ y < yMax / 2) ∧ (x > 9 * xMax / 10 ∧ y > yMax / 2))) ∧
    (¬ ((x < xMax / 10 ∧ y > yMax / 2) ∧ (x > 9 * xMax / 10 ∧ y < yMax / 2))) ∧
    (¬ ((x < xMax / 10 ∧ y > yMax / 2) ∧ (x > 9 * xMax / 10 ∧ y > yMax / 2))) ∧
    (¬ ((x > 9 * xMax / 10 ∧ y < yMax / 2) ∧ (x > 9 * xMax / 10 ∧ y > yMax / 2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> linarith

/-- Evaluation of `initFlowerState` on the bottom-left corner. -/
theorem initFlowerState_of_bottomLeft {xMax yMax x y : ℝ}
    (hx : x < xMax / 10) (hy : y < yMax / 2) :
    initFlowerState xMax yMax x y = ![0, 1, 0] := by
  rw [initFlowerState_def, ite_eq_left_iff]
  exact fun h ↦ absurd ⟨hx, hy⟩ h

/-- Evaluation of `initFlowerState` on the top-left corner. -/
theorem initFlowerState_of_topLeft {xMax yMax x y : ℝ}
    (hx : x < xMax / 10) (hy : y > yMax / 2) :
    initFlowerState xMax yMax x y = ![0, -1, 0] := by
  have h1 : ¬ (x < xMax / 10 ∧ y < yMax / 2) := fun h ↦ by linarith [h.2]
  rw [initFlowerState_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hy⟩ h]

/-- Evaluation of `initFlowerState` on the bottom-right corner (for `0 ≤ xMax`). -/
theorem initFlowerState_of_bottomRight {xMax yMax x y : ℝ} (hxMax : 0 ≤ xMax)
    (hx : x > 9 * xMax / 10) (hy : y < yMax / 2) :
    initFlowerState xMax yMax x y = ![0, -1, 0] := by
  have h1 : ¬ (x < xMax / 10 ∧ y < yMax / 2) := fun h ↦ by linarith [h.1]
  have h2 : ¬ (x < xMax / 10 ∧ y > yMax / 2) := fun h ↦ by linarith [h.1]
  rw [initFlowerState_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hy⟩ h]

/-- Evaluation of `initFlowerState` on the top-right corner (for `0 ≤ xMax`). -/
theorem initFlowerState_of_topRight {xMax yMax x y : ℝ} (hxMax : 0 ≤ xMax)
    (hx : x > 9 * xMax / 10) (hy : y > yMax / 2) :
    initFlowerState xMax yMax x y = ![0, 1, 0] := by
  have h1 : ¬ (x < xMax / 10 ∧ y < yMax / 2) := fun h ↦ by linarith [h.1]
  have h2 : ¬ (x < xMax / 10 ∧ y > yMax / 2) := fun h ↦ by linarith [h.1]
  have h3 : ¬ (x > 9 * xMax / 10 ∧ y < yMax / 2) := fun h ↦ by linarith [h.2]
  rw [initFlowerState_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h3,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hy⟩ h]

/-- Evaluation of `initFlowerState` on the interior strip $x_{\max}/10 \le x \le 9x_{\max}/10$. -/
theorem initFlowerState_of_interior {xMax yMax x y : ℝ}
    (hlo : xMax / 10 ≤ x) (hhi : x ≤ 9 * xMax / 10) :
    initFlowerState xMax yMax x y = ![1, 0, 0] := by
  have h1 : ¬ (x < xMax / 10 ∧ y < yMax / 2) := fun h ↦ by linarith [h.1]
  have h2 : ¬ (x < xMax / 10 ∧ y > yMax / 2) := fun h ↦ by linarith [h.1]
  have h3 : ¬ (x > 9 * xMax / 10 ∧ y < yMax / 2) := fun h ↦ by linarith [h.1]
  have h4 : ¬ (x > 9 * xMax / 10 ∧ y > yMax / 2) := fun h ↦ by linarith [h.1]
  rw [initFlowerState_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h3,
    ite_eq_right_iff.mpr fun h ↦ absurd h h4]

/-- `initFlowerState` has unit Euclidean length everywhere. -/
@[simp] theorem dotProduct_self_initFlowerState (xMax yMax x y : ℝ) :
    dotProduct (initFlowerState xMax yMax x y) (initFlowerState xMax yMax x y) = 1 := by
  rw [initFlowerState_def]
  split_ifs <;> simp [dotProduct, Fin.sum_univ_three]

/-- Concrete bottom-left evaluation of `initFlowerState` at `xMax = 1`, `yMax = 1`. -/
theorem initFlowerState_one_bottomLeft : initFlowerState 1 1 (1 / 20) (1 / 4) = ![0, 1, 0] :=
  initFlowerState_of_bottomLeft (by norm_num) (by norm_num)

/-- Concrete top-left evaluation of `initFlowerState` at `xMax = 1`, `yMax = 1`. -/
theorem initFlowerState_one_topLeft : initFlowerState 1 1 (1 / 20) (3 / 4) = ![0, -1, 0] :=
  initFlowerState_of_topLeft (by norm_num) (by norm_num)

/-- Concrete bottom-right evaluation of `initFlowerState` at `xMax = 1`, `yMax = 1`. -/
theorem initFlowerState_one_bottomRight : initFlowerState 1 1 (19 / 20) (1 / 4) = ![0, -1, 0] :=
  initFlowerState_of_bottomRight (by norm_num) (by norm_num) (by norm_num)

/-- Concrete top-right evaluation of `initFlowerState` at `xMax = 1`, `yMax = 1`. -/
theorem initFlowerState_one_topRight : initFlowerState 1 1 (19 / 20) (3 / 4) = ![0, 1, 0] :=
  initFlowerState_of_topRight (by norm_num) (by norm_num) (by norm_num)

/-- Concrete interior-strip evaluation of `initFlowerState` at `xMax = 1`, `yMax = 1`. -/
theorem initFlowerState_one_interior : initFlowerState 1 1 (1 / 2) (1 / 2) = ![1, 0, 0] :=
  initFlowerState_of_interior (by norm_num) (by norm_num)

end PiecewiseStates

/-! ### Pointwise unit-sphere normalization projection -/

section Normalization

/-- Pointwise unit-sphere normalization $v \mapsto v / |v|$ on $\mathbb{R}^3$ (returning `0` at
`v = 0`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def normalizeVec (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (dotProduct v v))⁻¹ • v

theorem normalizeVec_def (v : Fin 3 → ℝ) :
    normalizeVec v = (Real.sqrt (dotProduct v v))⁻¹ • v := rfl

@[simp, grind =] theorem normalizeVec_apply (v : Fin 3 → ℝ) (i : Fin 3) :
    normalizeVec v i = (Real.sqrt (dotProduct v v))⁻¹ * v i := rfl

@[simp] theorem normalizeVec_zero : normalizeVec (0 : Fin 3 → ℝ) = 0 := by
  ext i
  simp [normalizeVec_apply]

private lemma dotProduct_self_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v v := by
  have hne : ∃ i : Fin 3, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  rcases hne with ⟨i, hi⟩
  have h0 : 0 ≤ v 0 * v 0 := mul_self_nonneg (v 0)
  have h1 : 0 ≤ v 1 * v 1 := mul_self_nonneg (v 1)
  have h2 : 0 ≤ v 2 * v 2 := mul_self_nonneg (v 2)
  rw [dotProduct, Fin.sum_univ_three]
  fin_cases i
  · have hp : 0 < v 0 * v 0 := mul_self_pos.mpr hi
    linarith
  · have hp : 0 < v 1 * v 1 := mul_self_pos.mpr hi
    linarith
  · have hp : 0 < v 2 * v 2 := mul_self_pos.mpr hi
    linarith

/-- For every nonzero vector `v : Fin 3 → ℝ`, `normalizeVec v` has unit Euclidean length. -/
theorem dotProduct_self_normalizeVec {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    dotProduct (normalizeVec v) (normalizeVec v) = 1 := by
  have hpos : 0 < dotProduct v v := dotProduct_self_pos_of_ne_zero hv
  have hsq : Real.sqrt (dotProduct v v) ^ 2 = dotProduct v v := Real.sq_sqrt hpos.le
  have hsqrt_ne : Real.sqrt (dotProduct v v) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [normalizeVec_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp [hsqrt_ne]
  exact hsq.symm

/-- Every unit vector is fixed by `normalizeVec`. -/
theorem normalizeVec_of_unit {v : Fin 3 → ℝ} (hv : dotProduct v v = 1) :
    normalizeVec v = v := by
  rw [normalizeVec_def, hv, Real.sqrt_one, inv_one, one_smul]

/-- `normalizeVec` is idempotent on all vectors in $\mathbb{R}^3$. -/
@[simp] theorem normalizeVec_idem (v : Fin 3 → ℝ) :
    normalizeVec (normalizeVec v) = normalizeVec v := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact normalizeVec_of_unit (dotProduct_self_normalizeVec hv)

end Normalization

end Papers.arxiv_2608_09102
