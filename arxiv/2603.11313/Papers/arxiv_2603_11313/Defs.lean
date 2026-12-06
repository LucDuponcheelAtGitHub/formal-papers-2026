module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Mariela C. Olguin, Domingo
   A. Tarzia, "Explicit Discrete Solution for Some Optimization Problems and Estimations with
   Respect to the Exact Solution", arXiv:2603.11313 (v1), https://arxiv.org/abs/2603.11313, DOI:
   https://doi.org/10.3390/axioms15030190. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.FractionalInterval.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Shared Definitions for Discrete Mixed Elliptic Optimal Control on Rectangles

This module defines the rectangular domain $\Omega = (0, x_0) \times (0, y_0) \subset \mathbb{R}^2$,
its boundary portions $\Gamma_1, \Gamma_2, \Gamma_3$, the canonical function-space norms on
$H = L^2(\Omega)$, $Q = L^2(\Gamma_2)$, and $B = H^{1/2}(\Gamma_1)$, the exact and finite-difference
piecewise-linear states for systems $(S)$, $(S_\alpha)$, $(\widetilde{S}^h)$, and
$(\widetilde{S}^h_\alpha)$, and the continuous and discrete quadratic cost functionals for
optimization problems $(P_i)$, $(P_{i\alpha})$, $(P_i^h)$, and $(P_{i\alpha}^h)$ ($i = 1, 2, 3$).

## Main declarations

* `Papers.arxiv_2603_11313.rectDomain`, `gamma1`, `gamma2`, `gamma3`: rectangular domain and
  mixed boundary portions.
* `Papers.arxiv_2603_11313.hNorm`, `qNorm`, `bNorm`: $L^2(\Omega)$, $L^2(\Gamma_2)$, and
  $H^{1/2}(\Gamma_1)$ norms.
* `Papers.arxiv_2603_11313.exactState`, `exactRobinState`: continuous solutions $u$ and
  $u_\alpha$.
* `Papers.arxiv_2603_11313.discreteState`, `discreteRobinState`, `improvedState`,
  `improvedRobinState`: piecewise-linear finite-difference approximations $u^h$, $u_\alpha^h$,
  $\widetilde{u}^h$, and $\widetilde{u}_\alpha^h$.
* `Papers.arxiv_2603_11313.costJ1`, `costJ1Robin`, `discreteCostJ1`, `discreteCostJ1Robin`,
  `costJ2`, `costJ2Robin`, `discreteCostJ2`, `discreteCostJ2Robin`, `costJ3`, `costJ3Robin`,
  `discreteCostJ3`, `discreteCostJ3Robin`: continuous and discrete cost functionals.

## Source correspondence

* `arXiv:2603.11313v1`, Section 1: Equations (1)–(12).
* `arXiv:2603.11313v1`, Section 2: Equations (13)–(27).
* `arXiv:2603.11313v1`, Section 7: Equations (91)–(118).

## Formalization notes

See `README.md#formalization-notes` (note also the row-3 last-column sign print in the inline
display for $A_\alpha^{-1}$ in Section 2; `robinMatrixInv` encodes the true inverse satisfying
$A_\alpha A_\alpha^{-1} = I$).
-/

public section

namespace Papers.arxiv_2603_11313

open MeasureTheory Set

/-! ### Rectangular domain, boundary portions, and differential operators -/

/-- The open rectangular domain $\Omega = (0, x_0) \times (0, y_0) \subset \mathbb{R}^2$. -/
@[nolint defsWithUnderscore] def rectDomain (x₀ y₀ : ℝ) : Set (ℝ × ℝ) :=
  Ioo 0 x₀ ×ˢ Ioo 0 y₀

theorem rectDomain_def (x₀ y₀ : ℝ) : rectDomain x₀ y₀ = Ioo 0 x₀ ×ˢ Ioo 0 y₀ := by rfl

@[simp] theorem mem_rectDomain_iff {x₀ y₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ rectDomain x₀ y₀ ↔ (0 < p.1 ∧ p.1 < x₀) ∧ (0 < p.2 ∧ p.2 < y₀) := by
  simp [rectDomain]

/-- The closed rectangle $\overline{\Omega} = [0, x_0] \times [0, y_0] \subset \mathbb{R}^2$. -/
@[nolint defsWithUnderscore] def closedRectDomain (x₀ y₀ : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 x₀ ×ˢ Icc 0 y₀

theorem closedRectDomain_def (x₀ y₀ : ℝ) :
    closedRectDomain x₀ y₀ = Icc 0 x₀ ×ˢ Icc 0 y₀ := by rfl

@[simp] theorem mem_closedRectDomain_iff {x₀ y₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ closedRectDomain x₀ y₀ ↔ (0 ≤ p.1 ∧ p.1 ≤ x₀) ∧ (0 ≤ p.2 ∧ p.2 ≤ y₀) := by
  simp only [closedRectDomain, mem_prod, mem_Icc]

/-- Left vertical boundary portion $\Gamma_1 = \{(0, y) : y \in (0, y_0]\}$. -/
@[nolint defsWithUnderscore] def gamma1 (y₀ : ℝ) : Set (ℝ × ℝ) :=
  {(0 : ℝ)} ×ˢ Ioc 0 y₀

theorem gamma1_def (y₀ : ℝ) : gamma1 y₀ = {(0 : ℝ)} ×ˢ Ioc 0 y₀ := by rfl

@[simp] theorem mem_gamma1_iff {y₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ gamma1 y₀ ↔ p.1 = 0 ∧ 0 < p.2 ∧ p.2 ≤ y₀ := by
  simp [gamma1, mem_prod]

/-- Right vertical boundary portion $\Gamma_2 = \{(x_0, y) : y \in (0, y_0]\}$. -/
@[nolint defsWithUnderscore] def gamma2 (x₀ y₀ : ℝ) : Set (ℝ × ℝ) :=
  {x₀} ×ˢ Ioc 0 y₀

theorem gamma2_def (x₀ y₀ : ℝ) : gamma2 x₀ y₀ = {x₀} ×ˢ Ioc 0 y₀ := by rfl

@[simp] theorem mem_gamma2_iff {x₀ y₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ gamma2 x₀ y₀ ↔ p.1 = x₀ ∧ 0 < p.2 ∧ p.2 ≤ y₀ := by
  simp [gamma2, mem_prod]

/-- Horizontal adiabatic boundary portion
$\Gamma_3 = ([0, x_0] \times \{0\}) \cup ([0, x_0] \times \{y_0\})$. -/
@[nolint defsWithUnderscore] def gamma3 (x₀ y₀ : ℝ) : Set (ℝ × ℝ) :=
  (Icc 0 x₀ ×ˢ {(0 : ℝ)}) ∪ (Icc 0 x₀ ×ˢ {y₀})

theorem gamma3_def (x₀ y₀ : ℝ) :
    gamma3 x₀ y₀ = (Icc 0 x₀ ×ˢ {(0 : ℝ)}) ∪ (Icc 0 x₀ ×ˢ {y₀}) := by rfl

@[simp] theorem mem_gamma3_iff {x₀ y₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ gamma3 x₀ y₀ ↔
      ((0 ≤ p.1 ∧ p.1 ≤ x₀) ∧ p.2 = 0) ∨ ((0 ≤ p.1 ∧ p.1 ≤ x₀) ∧ p.2 = y₀) := by
  simp [gamma3, mem_prod]

/-- Partial derivative $\partial u / \partial x$ at $p = (x, y) \in \mathbb{R}^2$. -/
@[nolint defsWithUnderscore] noncomputable def partialX (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ u (x, p.2)) p.1

theorem partialX_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX u p = deriv (fun x ↦ u (x, p.2)) p.1 := by rfl

@[simp] theorem partialX_apply (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialX u (x, y) = deriv (fun t ↦ u (t, y)) x := by rfl

/-- Partial derivative $\partial u / \partial y$ at $p = (x, y) \in \mathbb{R}^2$. -/
@[nolint defsWithUnderscore] noncomputable def partialY (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ u (p.1, y)) p.2

theorem partialY_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY u p = deriv (fun y ↦ u (p.1, y)) p.2 := by rfl

@[simp] theorem partialY_apply (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialY u (x, y) = deriv (fun s ↦ u (x, s)) y := by rfl

/-- Planar Laplacian $\Delta u = \partial_{xx} u + \partial_{yy} u$ at
$p = (x, y) \in \mathbb{R}^2$. -/
@[nolint defsWithUnderscore] noncomputable def laplacian2D (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ partialX u (x, p.2)) p.1 + deriv (fun y ↦ partialY u (p.1, y)) p.2

theorem laplacian2D_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplacian2D u p =
      deriv (fun x ↦ partialX u (x, p.2)) p.1 + deriv (fun y ↦ partialY u (p.1, y)) p.2 := by rfl

/-! ### Canonical norms on $H = L^2(\Omega)$, $Q = L^2(\Gamma_2)$, and $B = H^{1/2}(\Gamma_1)$ -/

/-- The $L^2(\Omega)$ norm $\|\cdot\|_H$ on the rectangular domain
$\Omega = (0, x_0) \times (0, y_0)$. -/
@[nolint defsWithUnderscore] noncomputable def hNorm (x₀ y₀ : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  lpNorm u 2 (volume.restrict (rectDomain x₀ y₀))

theorem hNorm_def (x₀ y₀ : ℝ) (u : ℝ × ℝ → ℝ) :
    hNorm x₀ y₀ u = lpNorm u 2 (volume.restrict (rectDomain x₀ y₀)) := by rfl

/-- Nonnegativity of the $L^2(\Omega)$ norm `hNorm`. -/
theorem hNorm_nonneg (x₀ y₀ : ℝ) (u : ℝ × ℝ → ℝ) : 0 ≤ hNorm x₀ y₀ u :=
  lpNorm_nonneg

/-- Symmetry of the $L^2(\Omega)$ norm under subtraction of functions. -/
theorem hNorm_sub_comm (x₀ y₀ : ℝ) (u v : ℝ × ℝ → ℝ) :
    hNorm x₀ y₀ (u - v) = hNorm x₀ y₀ (v - u) :=
  lpNorm_sub_comm u v 2 _

/-- Symmetry of the $L^2(\Omega)$ norm under pointwise subtraction. -/
theorem hNorm_fun_sub_comm (x₀ y₀ : ℝ) (u v : ℝ × ℝ → ℝ) :
    hNorm x₀ y₀ (fun p ↦ u p - v p) = hNorm x₀ y₀ (fun p ↦ v p - u p) :=
  lpNorm_sub_comm u v 2 _

/-- The $L^2(\Gamma_2)$ norm $\|\cdot\|_Q$ on $\Gamma_2 \cong (0, y_0)$. -/
@[nolint defsWithUnderscore] noncomputable def qNorm (y₀ : ℝ) (φ : ℝ → ℝ) : ℝ :=
  lpNorm φ 2 (volume.restrict (Ioo 0 y₀))

theorem qNorm_def (y₀ : ℝ) (φ : ℝ → ℝ) :
    qNorm y₀ φ = lpNorm φ 2 (volume.restrict (Ioo 0 y₀)) := by rfl

/-- The $H^{1/2}(\Gamma_1)$ norm $\|\cdot\|_B$ combining the $L^2(0, y_0)$ norm and the
Gagliardo–Slobodeckij $H^{1/2}(0, y_0)$ seminorm. -/
@[nolint defsWithUnderscore] noncomputable def bNorm (y₀ : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  Real.sqrt (lpNorm ψ 2 (volume.restrict (Ioo 0 y₀)) ^ 2 + slobodeckijHalfSeminormSq 0 y₀ ψ)

theorem bNorm_def (y₀ : ℝ) (ψ : ℝ → ℝ) :
    bNorm y₀ ψ =
      Real.sqrt
        (lpNorm ψ 2 (volume.restrict (Ioo 0 y₀)) ^ 2 + slobodeckijHalfSeminormSq 0 y₀ ψ) := by
  rfl

/-! ### Uniform mesh, finite-difference matrices, and piecewise-linear states -/

/-- Uniform spatial step $h = x_0 / n$. -/
@[nolint defsWithUnderscore] noncomputable def meshStep (x₀ : ℝ) (n : ℕ) : ℝ :=
  x₀ / (n : ℝ)

theorem meshStep_def (x₀ : ℝ) (n : ℕ) : meshStep x₀ n = x₀ / (n : ℝ) := by rfl

/-- Strict positivity of the uniform spatial step $h = x_0 / n$ for $x_0 > 0$ and $n > 0$. -/
theorem meshStep_pos {x₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hn : 0 < n) : 0 < meshStep x₀ n :=
  div_pos hx₀ (Nat.cast_pos.mpr hn)

/-- Grid node $x_{k+1} = k h$ (0-indexed by $k = 0, \dots, n$, so
$x_i = \mathrm{gridNode}\,(i - 1)$). -/
@[nolint defsWithUnderscore] noncomputable def gridNode (x₀ : ℝ) (n k : ℕ) : ℝ :=
  (k : ℝ) * meshStep x₀ n

theorem gridNode_def (x₀ : ℝ) (n k : ℕ) : gridNode x₀ n k = (k : ℝ) * meshStep x₀ n := by rfl

@[simp] theorem gridNode_zero (x₀ : ℝ) (n : ℕ) : gridNode x₀ n 0 = 0 := by
  simp [gridNode]

/-- The final grid node $x_{n+1} = n h$ coincides with the right boundary endpoint $x_0$. -/
theorem gridNode_last {x₀ : ℝ} {n : ℕ} (hn : n ≠ 0) : gridNode x₀ n n = x₀ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp [gridNode, meshStep, mul_div_cancel₀ _ hn']

/-- Exact continuous temperature state $u(x, y) = -\frac{1}{2} g x^2 + (g x_0 - q) x + b$ for
system $(S)$. -/
@[nolint defsWithUnderscore] noncomputable def exactState (x₀ g q b : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / 2) * g * p.1 ^ 2 + (g * x₀ - q) * p.1 + b

theorem exactState_def (x₀ g q b : ℝ) (p : ℝ × ℝ) :
    exactState x₀ g q b p = -(1 / 2) * g * p.1 ^ 2 + (g * x₀ - q) * p.1 + b := by rfl

@[simp] theorem exactState_apply (x₀ g q b x y : ℝ) :
    exactState x₀ g q b (x, y) = -(1 / 2) * g * x ^ 2 + (g * x₀ - q) * x + b := by rfl

/-- Exact continuous temperature state
$u_\alpha(x, y) = -\frac{1}{2} g x^2 + (g x_0 - q) x + \frac{1}{\alpha}(g x_0 - q) + b$ for
system $(S_\alpha)$. -/
@[nolint defsWithUnderscore] noncomputable def exactRobinState (x₀ α g q b : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / 2) * g * p.1 ^ 2 + (g * x₀ - q) * p.1 + (g * x₀ - q) / α + b

theorem exactRobinState_def (x₀ α g q b : ℝ) (p : ℝ × ℝ) :
    exactRobinState x₀ α g q b p =
      -(1 / 2) * g * p.1 ^ 2 + (g * x₀ - q) * p.1 + (g * x₀ - q) / α + b := by rfl

@[simp] theorem exactRobinState_apply (x₀ α g q b x y : ℝ) :
    exactRobinState x₀ α g q b (x, y) =
      -(1 / 2) * g * x ^ 2 + (g * x₀ - q) * x + (g * x₀ - q) / α + b := by rfl

/-- Tridiagonal $n \times n$ finite-difference matrix $A$ for systems $(S^h)$ and
$(\widetilde{S}^h)$. -/
@[nolint defsWithUnderscore] def dirichletMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if r.1 + 1 = n then
      if c.1 + 1 = n then 1 else if c.1 + 2 = n then -1 else 0
    else
      if r.1 = c.1 then -2 else if r.1 + 1 = c.1 ∨ c.1 + 1 = r.1 then 1 else 0

theorem dirichletMatrix_apply (n : ℕ) (r c : Fin n) :
    dirichletMatrix n r c =
      if r.1 + 1 = n then
        if c.1 + 1 = n then 1 else if c.1 + 2 = n then -1 else 0
      else
        if r.1 = c.1 then -2 else if r.1 + 1 = c.1 ∨ c.1 + 1 = r.1 then 1 else 0 := by rfl

/-- Explicit inverse matrix $A^{-1}$ of `dirichletMatrix n`. -/
@[nolint defsWithUnderscore] def dirichletMatrixInv (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if c.1 + 1 = n then (r.1 + 1 : ℝ) else -((min r.1 c.1 + 1 : ℕ) : ℝ)

theorem dirichletMatrixInv_apply (n : ℕ) (r c : Fin n) :
    dirichletMatrixInv n r c =
      if c.1 + 1 = n then (r.1 + 1 : ℝ) else -((min r.1 c.1 + 1 : ℕ) : ℝ) := by rfl

/-- Right-hand side vector $T^h \in \mathbb{R}^n$ for the classical discrete system $(S^h)$. -/
@[nolint defsWithUnderscore]
noncomputable def dirichletRHS (x₀ : ℝ) (n : ℕ) (g q b : ℝ) : Fin n → ℝ :=
  let h := meshStep x₀ n
  fun r ↦
    if r.1 + 1 = n then
      if r.1 = 0 then -q * h - b else -q * h
    else if r.1 = 0 then -g * h ^ 2 - b else -g * h ^ 2

theorem dirichletRHS_apply (x₀ : ℝ) (n : ℕ) (g q b : ℝ) (r : Fin n) :
    dirichletRHS x₀ n g q b r =
      let h := meshStep x₀ n
      if r.1 + 1 = n then
        if r.1 = 0 then -q * h - b else -q * h
      else if r.1 = 0 then -g * h ^ 2 - b else -g * h ^ 2 := by rfl

/-- Right-hand side vector $\widetilde{T}^h \in \mathbb{R}^n$ for the improved discrete system
$(\widetilde{S}^h)$. -/
@[nolint defsWithUnderscore]
noncomputable def improvedDirichletRHS (x₀ : ℝ) (n : ℕ) (g q b : ℝ) : Fin n → ℝ :=
  let h := meshStep x₀ n
  fun r ↦
    if r.1 + 1 = n then
      if r.1 = 0 then -q * h + g * h ^ 2 / 2 - b else -q * h + g * h ^ 2 / 2
    else if r.1 = 0 then -g * h ^ 2 - b else -g * h ^ 2

theorem improvedDirichletRHS_apply (x₀ : ℝ) (n : ℕ) (g q b : ℝ) (r : Fin n) :
    improvedDirichletRHS x₀ n g q b r =
      let h := meshStep x₀ n
      if r.1 + 1 = n then
        if r.1 = 0 then -q * h + g * h ^ 2 / 2 - b else -q * h + g * h ^ 2 / 2
      else if r.1 = 0 then -g * h ^ 2 - b else -g * h ^ 2 := by rfl

/-- Tridiagonal $(n + 1) \times (n + 1)$ finite-difference matrix $A_\alpha$ for $(S_\alpha^h)$ and
$(\widetilde{S}_\alpha^h)$. -/
@[nolint defsWithUnderscore]
def robinMatrix (n : ℕ) (α h : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r c ↦
    if r.1 = 0 then
      if c.1 = 0 then -(1 + α * h) else if c.1 = 1 then 1 else 0
    else if r.1 = n then
      if c.1 = n then 1 else if c.1 + 1 = n then -1 else 0
    else
      if r.1 = c.1 then -2 else if r.1 + 1 = c.1 ∨ c.1 + 1 = r.1 then 1 else 0

theorem robinMatrix_apply (n : ℕ) (α h : ℝ) (r c : Fin (n + 1)) :
    robinMatrix n α h r c =
      if r.1 = 0 then
        if c.1 = 0 then -(1 + α * h) else if c.1 = 1 then 1 else 0
      else if r.1 = n then
        if c.1 = n then 1 else if c.1 + 1 = n then -1 else 0
      else
        if r.1 = c.1 then -2 else if r.1 + 1 = c.1 ∨ c.1 + 1 = r.1 then 1 else 0 := by rfl

/-- Explicit inverse matrix $A_\alpha^{-1}$ of `robinMatrix n α h`. -/
@[nolint defsWithUnderscore]
noncomputable def robinMatrixInv (n : ℕ) (α h : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r c ↦
    (1 / (α * h)) *
      if c.1 = n then 1 + (r.1 : ℝ) * α * h
      else -(1 + ((min r.1 c.1 : ℕ) : ℝ) * α * h)

theorem robinMatrixInv_apply (n : ℕ) (α h : ℝ) (r c : Fin (n + 1)) :
    robinMatrixInv n α h r c =
      (1 / (α * h)) *
        if c.1 = n then 1 + (r.1 : ℝ) * α * h
        else -(1 + ((min r.1 c.1 : ℕ) : ℝ) * α * h) := by rfl

/-- Right-hand side vector $T_\alpha^h \in \mathbb{R}^{n+1}$ for $(S_\alpha^h)$ ($n \ge 1$). -/
@[nolint defsWithUnderscore]
noncomputable def robinRHS (x₀ : ℝ) (n : ℕ) (α g q b : ℝ) : Fin (n + 1) → ℝ :=
  let h := meshStep x₀ n
  fun r ↦
    if r.1 = 0 then -α * b * h
    else if r.1 = n then -q * h
    else -g * h ^ 2

theorem robinRHS_apply (x₀ : ℝ) (n : ℕ) (α g q b : ℝ) (r : Fin (n + 1)) :
    robinRHS x₀ n α g q b r =
      let h := meshStep x₀ n
      if r.1 = 0 then -α * b * h
      else if r.1 = n then -q * h
      else -g * h ^ 2 := by rfl

/-- Right-hand side vector $\widetilde{T}_\alpha^h \in \mathbb{R}^{n+1}$ for the improved discrete
system $(\widetilde{S}_\alpha^h)$. -/
@[nolint defsWithUnderscore]
noncomputable def improvedRobinRHS (x₀ : ℝ) (n : ℕ) (α g q b : ℝ) : Fin (n + 1) → ℝ :=
  let h := meshStep x₀ n
  fun r ↦
    if r.1 = 0 then -α * b * h - g * h ^ 2 / 2
    else if r.1 = n then -q * h + g * h ^ 2 / 2
    else -g * h ^ 2

theorem improvedRobinRHS_apply (x₀ : ℝ) (n : ℕ) (α g q b : ℝ) (r : Fin (n + 1)) :
    improvedRobinRHS x₀ n α g q b r =
      let h := meshStep x₀ n
      if r.1 = 0 then -α * b * h - g * h ^ 2 / 2
      else if r.1 = n then -q * h + g * h ^ 2 / 2
      else -g * h ^ 2 := by rfl

/-- Nodal values $u^h_{k+1}$ ($k = 0, \dots, n$, corresponding to $i = k + 1$) for $(S^h)$. -/
@[nolint defsWithUnderscore]
noncomputable def discreteNodeVal (x₀ : ℝ) (n : ℕ) (g q b : ℝ) (k : ℕ) : ℝ :=
  let h := meshStep x₀ n
  b + (k : ℝ) * h * (g * x₀ - q) - h ^ 2 * g * (((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2)

theorem discreteNodeVal_def (x₀ : ℝ) (n : ℕ) (g q b : ℝ) (k : ℕ) :
    discreteNodeVal x₀ n g q b k =
      b + (k : ℝ) * meshStep x₀ n * (g * x₀ - q) -
        meshStep x₀ n ^ 2 * g * (((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) := by rfl

/-- Nodal values $u^h_{\alpha, k+1}$ ($k = 0, \dots, n$, $i = k + 1$) for $(S_\alpha^h)$. -/
@[nolint defsWithUnderscore]
noncomputable def discreteRobinNodeVal (x₀ : ℝ) (n : ℕ) (α g q b : ℝ) (k : ℕ) : ℝ :=
  let h := meshStep x₀ n
  (b + (g * x₀ - q) / α) + (k : ℝ) * (g * x₀ - q) * h - (g / α) * h -
    g * (((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) * h ^ 2

theorem discreteRobinNodeVal_def (x₀ : ℝ) (n : ℕ) (α g q b : ℝ) (k : ℕ) :
    discreteRobinNodeVal x₀ n α g q b k =
      (b + (g * x₀ - q) / α) + (k : ℝ) * (g * x₀ - q) * meshStep x₀ n -
        (g / α) * meshStep x₀ n -
        g * (((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) * meshStep x₀ n ^ 2 := by rfl

/-- Nodal values $\widetilde{u}^h_{k+1}$ ($k = 0, \dots, n$, $i = k + 1$) for
$(\widetilde{S}^h)$. -/
@[nolint defsWithUnderscore]
noncomputable def improvedNodeVal (x₀ : ℝ) (n : ℕ) (g q b : ℝ) (k : ℕ) : ℝ :=
  let h := meshStep x₀ n
  b + (k : ℝ) * h * (g * x₀ - q) - (g * h ^ 2 / 2) * (k : ℝ) ^ 2

theorem improvedNodeVal_def (x₀ : ℝ) (n : ℕ) (g q b : ℝ) (k : ℕ) :
    improvedNodeVal x₀ n g q b k =
      b + (k : ℝ) * meshStep x₀ n * (g * x₀ - q) -
        (g * meshStep x₀ n ^ 2 / 2) * (k : ℝ) ^ 2 := by rfl

/-- Nodal values $\widetilde{u}^h_{\alpha, k+1}$ ($k = 0, \dots, n$, $i = k + 1$) for
$(\widetilde{S}_\alpha^h)$. -/
@[nolint defsWithUnderscore]
noncomputable def improvedRobinNodeVal (x₀ : ℝ) (n : ℕ) (α g q b : ℝ) (k : ℕ) : ℝ :=
  let h := meshStep x₀ n
  b + (g * x₀ - q) / α + (k : ℝ) * h * (g * x₀ - q) - (g / 2) * ((k : ℝ) * h) ^ 2

theorem improvedRobinNodeVal_def (x₀ : ℝ) (n : ℕ) (α g q b : ℝ) (k : ℕ) :
    improvedRobinNodeVal x₀ n α g q b k =
      b + (g * x₀ - q) / α + (k : ℝ) * meshStep x₀ n * (g * x₀ - q) -
        (g / 2) * ((k : ℝ) * meshStep x₀ n) ^ 2 := by rfl

/-- 0-based cell index $k \in \{0, \dots, n - 1\}$ (corresponding to $i = k + 1$) for
$x \in \mathbb{R}$ on the uniform mesh of $[0, x_0]$. -/
@[nolint defsWithUnderscore] noncomputable def meshCellIndex (x₀ : ℝ) (n : ℕ) (x : ℝ) : ℕ :=
  if x ≤ 0 then 0 else min (n - 1) ⌊x / meshStep x₀ n⌋₊

theorem meshCellIndex_def (x₀ : ℝ) (n : ℕ) (x : ℝ) :
    meshCellIndex x₀ n x = if x ≤ 0 then 0 else min (n - 1) ⌊x / meshStep x₀ n⌋₊ := by rfl

/-- Piecewise-linear finite-difference state $u^h(x, y)$ associated with $(S^h)$
(Equation (22)). -/
@[nolint defsWithUnderscore]
noncomputable def discreteState (x₀ : ℝ) (n : ℕ) (g q b : ℝ) (p : ℝ × ℝ) : ℝ :=
  let h := meshStep x₀ n
  let i : ℝ := ((meshCellIndex x₀ n p.1 + 1 : ℕ) : ℝ)
  (g * x₀ - q - h * g * i) * p.1 + h ^ 2 * g * (i * (i - 1) / 2) + b

theorem discreteState_def (x₀ : ℝ) (n : ℕ) (g q b : ℝ) (p : ℝ × ℝ) :
    discreteState x₀ n g q b p =
      let h := meshStep x₀ n
      let i : ℝ := ((meshCellIndex x₀ n p.1 + 1 : ℕ) : ℝ)
      (g * x₀ - q - h * g * i) * p.1 + h ^ 2 * g * (i * (i - 1) / 2) + b := by rfl

/-- Piecewise-linear finite-difference state $u_\alpha^h(x, y)$ associated with $(S_\alpha^h)$
(Equation (27)). -/
@[nolint defsWithUnderscore]
noncomputable def discreteRobinState (x₀ : ℝ) (n : ℕ) (α g q b : ℝ) (p : ℝ × ℝ) : ℝ :=
  let h := meshStep x₀ n
  let i : ℝ := ((meshCellIndex x₀ n p.1 + 1 : ℕ) : ℝ)
  (g * x₀ - q - h * g * i) * p.1 + b + (g * x₀ - q) / α - (g * h) / α +
    ((i ^ 2 - i) / 2) * g * h ^ 2

theorem discreteRobinState_def (x₀ : ℝ) (n : ℕ) (α g q b : ℝ) (p : ℝ × ℝ) :
    discreteRobinState x₀ n α g q b p =
      let h := meshStep x₀ n
      let i : ℝ := ((meshCellIndex x₀ n p.1 + 1 : ℕ) : ℝ)
      (g * x₀ - q - h * g * i) * p.1 + b + (g * x₀ - q) / α - (g * h) / α +
        ((i ^ 2 - i) / 2) * g * h ^ 2 := by rfl

/-- Improved piecewise-linear finite-difference state $\widetilde{u}^h(x, y)$ associated with
$(\widetilde{S}^h)$ (Equation (100)). -/
@[nolint defsWithUnderscore]
noncomputable def improvedState (x₀ : ℝ) (n : ℕ) (g q b : ℝ) (p : ℝ × ℝ) : ℝ :=
  let h := meshStep x₀ n
  let i : ℝ := ((meshCellIndex x₀ n p.1 + 1 : ℕ) : ℝ)
  (g * x₀ - q - (2 * i - 1) * (g * h / 2)) * p.1 + (g * h ^ 2 / 2) * i * (i - 1) + b

theorem improvedState_def (x₀ : ℝ) (n : ℕ) (g q b : ℝ) (p : ℝ × ℝ) :
    improvedState x₀ n g q b p =
      let h := meshStep x₀ n
      let i : ℝ := ((meshCellIndex x₀ n p.1 + 1 : ℕ) : ℝ)
      (g * x₀ - q - (2 * i - 1) * (g * h / 2)) * p.1 + (g * h ^ 2 / 2) * i * (i - 1) + b := by
  rfl

/-- Improved piecewise-linear finite-difference state $\widetilde{u}_\alpha^h(x, y)$ associated with
$(\widetilde{S}_\alpha^h)$ (Equation (113)). -/
@[nolint defsWithUnderscore]
noncomputable def improvedRobinState (x₀ : ℝ) (n : ℕ) (α g q b : ℝ) (p : ℝ × ℝ) : ℝ :=
  let h := meshStep x₀ n
  let i : ℝ := ((meshCellIndex x₀ n p.1 + 1 : ℕ) : ℝ)
  (g * x₀ - q - g * h * (i - 1 / 2)) * p.1 + b + (g * x₀ - q) / α +
    (g * h ^ 2 / 2) * (i - 1) * i

theorem improvedRobinState_def (x₀ : ℝ) (n : ℕ) (α g q b : ℝ) (p : ℝ × ℝ) :
    improvedRobinState x₀ n α g q b p =
      let h := meshStep x₀ n
      let i : ℝ := ((meshCellIndex x₀ n p.1 + 1 : ℕ) : ℝ)
      (g * x₀ - q - g * h * (i - 1 / 2)) * p.1 + b + (g * x₀ - q) / α +
        (g * h ^ 2 / 2) * (i - 1) * i := by rfl

/-! ### Continuous and discrete quadratic cost functionals -/

/-- Continuous distributed cost functional $J_1(g)$ for problem $(P_1)$
(Equation (6)). -/
@[nolint defsWithUnderscore] noncomputable def costJ1 (x₀ y₀ q b zd M₁ g : ℝ) : ℝ :=
  (1 / 2) * hNorm x₀ y₀ (fun p ↦ exactState x₀ g q b p - zd) ^ 2 +
    (M₁ / 2) * hNorm x₀ y₀ (fun _ ↦ g) ^ 2

theorem costJ1_def (x₀ y₀ q b zd M₁ g : ℝ) :
    costJ1 x₀ y₀ q b zd M₁ g =
      (1 / 2) * hNorm x₀ y₀ (fun p ↦ exactState x₀ g q b p - zd) ^ 2 +
        (M₁ / 2) * hNorm x₀ y₀ (fun _ ↦ g) ^ 2 := by rfl

/-- Continuous distributed Robin cost functional $J_{1\alpha}(g)$ for problem $(P_{1\alpha})$
(Equation (6)). -/
@[nolint defsWithUnderscore] noncomputable def costJ1Robin (x₀ y₀ α q b zd M₁ g : ℝ) : ℝ :=
  (1 / 2) * hNorm x₀ y₀ (fun p ↦ exactRobinState x₀ α g q b p - zd) ^ 2 +
    (M₁ / 2) * hNorm x₀ y₀ (fun _ ↦ g) ^ 2

theorem costJ1Robin_def (x₀ y₀ α q b zd M₁ g : ℝ) :
    costJ1Robin x₀ y₀ α q b zd M₁ g =
      (1 / 2) * hNorm x₀ y₀ (fun p ↦ exactRobinState x₀ α g q b p - zd) ^ 2 +
        (M₁ / 2) * hNorm x₀ y₀ (fun _ ↦ g) ^ 2 := by rfl

/-- Discrete distributed cost functional $J_1^h(g)$ for problem $(P_1^h)$. -/
@[nolint defsWithUnderscore]
noncomputable def discreteCostJ1 (x₀ y₀ : ℝ) (n : ℕ) (q b zd M₁ g : ℝ) : ℝ :=
  (1 / 2) * hNorm x₀ y₀ (fun p ↦ discreteState x₀ n g q b p - zd) ^ 2 +
    (M₁ / 2) * hNorm x₀ y₀ (fun _ ↦ g) ^ 2

theorem discreteCostJ1_def (x₀ y₀ : ℝ) (n : ℕ) (q b zd M₁ g : ℝ) :
    discreteCostJ1 x₀ y₀ n q b zd M₁ g =
      (1 / 2) * hNorm x₀ y₀ (fun p ↦ discreteState x₀ n g q b p - zd) ^ 2 +
        (M₁ / 2) * hNorm x₀ y₀ (fun _ ↦ g) ^ 2 := by rfl

/-- Discrete distributed Robin cost functional $J_{1\alpha}^h(g)$ for problem $(P_{1\alpha}^h)$. -/
@[nolint defsWithUnderscore]
noncomputable def discreteCostJ1Robin (x₀ y₀ : ℝ) (n : ℕ) (α q b zd M₁ g : ℝ) : ℝ :=
  (1 / 2) * hNorm x₀ y₀ (fun p ↦ discreteRobinState x₀ n α g q b p - zd) ^ 2 +
    (M₁ / 2) * hNorm x₀ y₀ (fun _ ↦ g) ^ 2

theorem discreteCostJ1Robin_def (x₀ y₀ : ℝ) (n : ℕ) (α q b zd M₁ g : ℝ) :
    discreteCostJ1Robin x₀ y₀ n α q b zd M₁ g =
      (1 / 2) * hNorm x₀ y₀ (fun p ↦ discreteRobinState x₀ n α g q b p - zd) ^ 2 +
        (M₁ / 2) * hNorm x₀ y₀ (fun _ ↦ g) ^ 2 := by rfl

/-- Continuous boundary flux cost functional $J_2(q)$ for problem $(P_2)$
(Equation (9)). -/
@[nolint defsWithUnderscore] noncomputable def costJ2 (x₀ y₀ g b zd M₂ q : ℝ) : ℝ :=
  (1 / 2) * hNorm x₀ y₀ (fun p ↦ exactState x₀ g q b p - zd) ^ 2 +
    (M₂ / 2) * qNorm y₀ (fun _ ↦ q) ^ 2

theorem costJ2_def (x₀ y₀ g b zd M₂ q : ℝ) :
    costJ2 x₀ y₀ g b zd M₂ q =
      (1 / 2) * hNorm x₀ y₀ (fun p ↦ exactState x₀ g q b p - zd) ^ 2 +
        (M₂ / 2) * qNorm y₀ (fun _ ↦ q) ^ 2 := by rfl

/-- Continuous boundary flux Robin cost functional $J_{2\alpha}(q)$ for problem $(P_{2\alpha})$
(Equation (9)). -/
@[nolint defsWithUnderscore] noncomputable def costJ2Robin (x₀ y₀ α g b zd M₂ q : ℝ) : ℝ :=
  (1 / 2) * hNorm x₀ y₀ (fun p ↦ exactRobinState x₀ α g q b p - zd) ^ 2 +
    (M₂ / 2) * qNorm y₀ (fun _ ↦ q) ^ 2

theorem costJ2Robin_def (x₀ y₀ α g b zd M₂ q : ℝ) :
    costJ2Robin x₀ y₀ α g b zd M₂ q =
      (1 / 2) * hNorm x₀ y₀ (fun p ↦ exactRobinState x₀ α g q b p - zd) ^ 2 +
        (M₂ / 2) * qNorm y₀ (fun _ ↦ q) ^ 2 := by rfl

/-- Discrete boundary flux cost functional $J_2^h(q)$ for problem $(P_2^h)$. -/
@[nolint defsWithUnderscore]
noncomputable def discreteCostJ2 (x₀ y₀ : ℝ) (n : ℕ) (g b zd M₂ q : ℝ) : ℝ :=
  (1 / 2) * hNorm x₀ y₀ (fun p ↦ discreteState x₀ n g q b p - zd) ^ 2 +
    (M₂ / 2) * qNorm y₀ (fun _ ↦ q) ^ 2

theorem discreteCostJ2_def (x₀ y₀ : ℝ) (n : ℕ) (g b zd M₂ q : ℝ) :
    discreteCostJ2 x₀ y₀ n g b zd M₂ q =
      (1 / 2) * hNorm x₀ y₀ (fun p ↦ discreteState x₀ n g q b p - zd) ^ 2 +
        (M₂ / 2) * qNorm y₀ (fun _ ↦ q) ^ 2 := by rfl

/-- Discrete boundary flux Robin cost functional $J_{2\alpha}^h(q)$ for problem
$(P_{2\alpha}^h)$. -/
@[nolint defsWithUnderscore]
noncomputable def discreteCostJ2Robin (x₀ y₀ : ℝ) (n : ℕ) (α g b zd M₂ q : ℝ) : ℝ :=
  (1 / 2) * hNorm x₀ y₀ (fun p ↦ discreteRobinState x₀ n α g q b p - zd) ^ 2 +
    (M₂ / 2) * qNorm y₀ (fun _ ↦ q) ^ 2

theorem discreteCostJ2Robin_def (x₀ y₀ : ℝ) (n : ℕ) (α g b zd M₂ q : ℝ) :
    discreteCostJ2Robin x₀ y₀ n α g b zd M₂ q =
      (1 / 2) * hNorm x₀ y₀ (fun p ↦ discreteRobinState x₀ n α g q b p - zd) ^ 2 +
        (M₂ / 2) * qNorm y₀ (fun _ ↦ q) ^ 2 := by rfl

/-- Continuous boundary temperature cost functional $J_3(b)$ for problem $(P_3)$
(Equation (12)). -/
@[nolint defsWithUnderscore] noncomputable def costJ3 (x₀ y₀ g q zd M₃ b : ℝ) : ℝ :=
  (1 / 2) * hNorm x₀ y₀ (fun p ↦ exactState x₀ g q b p - zd) ^ 2 +
    (M₃ / 2) * bNorm y₀ (fun _ ↦ b) ^ 2

theorem costJ3_def (x₀ y₀ g q zd M₃ b : ℝ) :
    costJ3 x₀ y₀ g q zd M₃ b =
      (1 / 2) * hNorm x₀ y₀ (fun p ↦ exactState x₀ g q b p - zd) ^ 2 +
        (M₃ / 2) * bNorm y₀ (fun _ ↦ b) ^ 2 := by rfl

/-- Continuous boundary temperature Robin cost functional $J_{3\alpha}(b)$ for problem
$(P_{3\alpha})$ (Equation (12)). -/
@[nolint defsWithUnderscore] noncomputable def costJ3Robin (x₀ y₀ α g q zd M₃ b : ℝ) : ℝ :=
  (1 / 2) * hNorm x₀ y₀ (fun p ↦ exactRobinState x₀ α g q b p - zd) ^ 2 +
    (M₃ / 2) * bNorm y₀ (fun _ ↦ b) ^ 2

theorem costJ3Robin_def (x₀ y₀ α g q zd M₃ b : ℝ) :
    costJ3Robin x₀ y₀ α g q zd M₃ b =
      (1 / 2) * hNorm x₀ y₀ (fun p ↦ exactRobinState x₀ α g q b p - zd) ^ 2 +
        (M₃ / 2) * bNorm y₀ (fun _ ↦ b) ^ 2 := by rfl

/-- Discrete boundary temperature cost functional $J_3^h(b)$ for problem $(P_3^h)$. -/
@[nolint defsWithUnderscore]
noncomputable def discreteCostJ3 (x₀ y₀ : ℝ) (n : ℕ) (g q zd M₃ b : ℝ) : ℝ :=
  (1 / 2) * hNorm x₀ y₀ (fun p ↦ discreteState x₀ n g q b p - zd) ^ 2 +
    (M₃ / 2) * bNorm y₀ (fun _ ↦ b) ^ 2

theorem discreteCostJ3_def (x₀ y₀ : ℝ) (n : ℕ) (g q zd M₃ b : ℝ) :
    discreteCostJ3 x₀ y₀ n g q zd M₃ b =
      (1 / 2) * hNorm x₀ y₀ (fun p ↦ discreteState x₀ n g q b p - zd) ^ 2 +
        (M₃ / 2) * bNorm y₀ (fun _ ↦ b) ^ 2 := by rfl

/-- Discrete boundary temperature Robin cost functional $J_{3\alpha}^h(b)$ for problem
$(P_{3\alpha}^h)$. -/
@[nolint defsWithUnderscore]
noncomputable def discreteCostJ3Robin (x₀ y₀ : ℝ) (n : ℕ) (α g q zd M₃ b : ℝ) : ℝ :=
  (1 / 2) * hNorm x₀ y₀ (fun p ↦ discreteRobinState x₀ n α g q b p - zd) ^ 2 +
    (M₃ / 2) * bNorm y₀ (fun _ ↦ b) ^ 2

theorem discreteCostJ3Robin_def (x₀ y₀ : ℝ) (n : ℕ) (α g q zd M₃ b : ℝ) :
    discreteCostJ3Robin x₀ y₀ n α g q zd M₃ b =
      (1 / 2) * hNorm x₀ y₀ (fun p ↦ discreteRobinState x₀ n α g q b p - zd) ^ 2 +
        (M₃ / 2) * bNorm y₀ (fun _ ↦ b) ^ 2 := by rfl

end Papers.arxiv_2603_11313
