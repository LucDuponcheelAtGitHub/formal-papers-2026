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

public import Mathlib.Order.Filter.Prod
public import Papers.arxiv_2603_11313.TemperatureControl
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Papers.arxiv_2603_11313.FluxControl

/-!
# Boundary Temperature Optimal Control: Robin Problem $(P_{3\alpha})$ and $(P_{3\alpha}^h)$

This module formalizes Subsection 5.2 of `arXiv:2603.11313v1`: the continuous boundary temperature
optimal control problem $(P_{3\alpha})$ associated with the convective Robin elliptic system
$(S_\alpha)$, its finite-difference discrete counterpart $(P_{3\alpha}^h)$ associated with
$(S_\alpha^h)$, the explicit quadratic representations of $J_{3\alpha}(b)$ and $J_{3\alpha}^h(b)$,
unique global optimality of $b_{\alpha_{op}}$ and $b_{\alpha_{op}}^h$, the first-order asymptotic
rates $C_{12\alpha}, \dots, C_{16\alpha}$ as $h \to 0$, their limits $C_{i\alpha} \to C_i$ as
$\alpha \to \infty$, and the full commutative convergence diagram including joint double convergence
as $(n, \alpha) \to (\infty, +\infty)$.

## Main declarations

* `Papers.arxiv_2603_11313.costJ3Robin_eq`, `discreteCostJ3Robin_eq`: explicit polynomial
  representations of $J_{3\alpha}(b)$ and $J_{3\alpha}^h(b)$.
* `Papers.arxiv_2603_11313.bRobinOp`, `costJ3Robin_unique_minimizer`, `bRobinHop`,
  `discreteCostJ3Robin_unique_minimizer`: continuous and discrete Robin optimal boundary
  temperatures and their unique global optimality.
* `Papers.arxiv_2603_11313.c12RobinStated`, `c12RobinCorr`, `c13Robin`, `f1Robin`, `f2Robin`,
  `f3Robin`, `c14Robin`, `c15Robin`, `c16RobinStated`, `c16RobinCorr`: first-order error constants
  and `α → ∞` limits `tendsto_c12RobinCorr_atTop`..`tendsto_c16RobinCorr_atTop`.
* `Papers.arxiv_2603_11313.tendsto_bRobinHop_prod_atTop`,
  `tendsto_discreteCostJ3Robin_opt_prod_atTop`,
  `tendsto_hNorm_discreteRobinState_bRobinHop_sub_exactState_bop_prod_atTop`: all diagram edges and
  joint double convergence along `Filter.atTop ×ˢ Filter.atTop`.

## Source correspondence

* `arXiv:2603.11313v1`, Subsection 5.2: Equations (81)–(90), Lemma 18, Lemma 19, Lemma 20, and
  Remarks 9–10 concluding Section 5.

## Formalization notes

1. In the display for $C_{12\alpha}$ accompanying Equation (86) (Lemma 18), the term
   $-b(x_0 / 2 + 2 / \alpha + h / 6)$ retains $+ h / 6$ from Equation (85).
   Dropping $+ h / 6$ yields the true $h$-independent rate `c12RobinCorr`; `c12RobinStated` is
   refuted by `c12RobinStated_ne_of_meshStep` ($h$-dependence) and
   `not_tendsto_c12RobinStated_atTop_c12` (failure to converge to $C_{12}$ as $\alpha \to \infty$
   for fixed $h = 1$).
2. Equation (90) (Lemma 20(b)) sets $C_{16\alpha} = C_{16}$; using the repaired
   value $|g|\sqrt{x_0 y_0 / 3}$ (`c16RobinCorr`) gives the true rate, whereas
   $|g|\sqrt{x_0 y_0 / 2}$ (`c16RobinStated`) is refuted by `counterexample_c16RobinStated`.
-/

public section

namespace Papers.arxiv_2603_11313

open Filter MeasureTheory Set

/-! ### Continuous Robin problem $(P_{3\alpha})$ and $\alpha \to \infty$ -/

private theorem costJ3Robin_eq_costJ2_shift_add (x₀ y₀ α g q zd M₃ b : ℝ) :
    costJ3Robin x₀ y₀ α g q zd M₃ b =
      costJ2 x₀ y₀ g (b + (g * x₀ - q) / α) zd 0 q + (M₃ / 2) * bNorm y₀ (fun _ ↦ b) ^ 2 := by
  have hfun : (fun p ↦ exactRobinState x₀ α g q b p - zd) =
      (fun p ↦ exactState x₀ g q (b + (g * x₀ - q) / α) p - zd) := by
    ext p; rw [exactRobinState_def, exactState_def]; ring
  rw [costJ3Robin_def, costJ2_def, hfun]; ring

private theorem discreteCostJ3Robin_eq_discreteCostJ2_shift_add (x₀ y₀ : ℝ) (n : ℕ)
    (α g q zd M₃ b : ℝ) :
    discreteCostJ3Robin x₀ y₀ n α g q zd M₃ b =
      discreteCostJ2 x₀ y₀ n g (b + (g * x₀ - q) / α - (g * meshStep x₀ n) / α) zd 0 q +
        (M₃ / 2) * bNorm y₀ (fun _ ↦ b) ^ 2 := by
  have hfun : (fun p ↦ discreteRobinState x₀ n α g q b p - zd) =
      (fun p ↦
        discreteState x₀ n g q (b + (g * x₀ - q) / α - (g * meshStep x₀ n) / α) p - zd) := by
    ext p; rw [discreteRobinState_def, discreteState_def]; ring
  rw [discreteCostJ3Robin_def, discreteCostJ2_def, hfun]; ring

private theorem tendsto_inv_alpha_zero : Tendsto (fun α : ℝ ↦ α⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero

private theorem tendsto_cont_inv_alpha {F : ℝ → ℝ} {y : ℝ} (P : ℝ → ℝ)
    (hP : ContinuousAt P 0) (hP0 : P 0 = y) (hF : ∀ α : ℝ, F α = P α⁻¹) :
    Tendsto F atTop (nhds y) := by
  rw [← hP0]
  exact (hP.tendsto.comp tendsto_inv_alpha_zero).congr fun α ↦ (hF α).symm

/-- Explicit quadratic evaluation of the continuous Robin boundary temperature functional
$J_{3\alpha}(b)$ in terms of $J_3(b)$. -/
theorem costJ3Robin_eq {x₀ y₀ α : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hα : 0 < α)
    (g q zd M₃ b : ℝ) :
    costJ3Robin x₀ y₀ α g q zd M₃ b =
      costJ3 x₀ y₀ g q zd M₃ b +
        (x₀ * y₀ / 2) *
          ((1 / (3 * α)) * (q - g * x₀) * (-6 * b + 3 * q * x₀ - 2 * g * x₀ ^ 2 + 6 * zd) +
            (1 / α ^ 2) * (q - g * x₀) ^ 2) := by
  rw [costJ3Robin_eq_costJ2_shift_add, costJ3_eq hx₀ hy₀, costJ2_eq hx₀ hy₀, bNorm_sq_const hy₀]
  have hx₀0 : x₀ ≠ 0 := hx₀.ne'
  have hα0 : α ≠ 0 := hα.ne'
  field_simp; ring

/-- Continuous optimal boundary temperature
$b_{\alpha_{op}} = b_{op} - \frac{g x_0 - q}{\alpha (1 + M_3 / x_0)}$ for $(P_{3\alpha})$. -/
@[nolint defsWithUnderscore]
noncomputable def bRobinOp (x₀ α g q zd M₃ : ℝ) : ℝ :=
  bop x₀ g q zd M₃ - (g * x₀ - q) / (α * (1 + M₃ / x₀))

theorem bRobinOp_def (x₀ α g q zd M₃ : ℝ) :
    bRobinOp x₀ α g q zd M₃ = bop x₀ g q zd M₃ - (g * x₀ - q) / (α * (1 + M₃ / x₀)) := by rfl

/-- Unique global optimality of $b_{\alpha_{op}}$ for the continuous Robin cost functional
$J_{3\alpha}$ over $\mathbb{R}$. -/
theorem costJ3Robin_unique_minimizer {x₀ y₀ α M₃ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hα : 0 < α) (hM₃ : 0 < M₃) (g q zd : ℝ) :
    IsLeast (range (costJ3Robin x₀ y₀ α g q zd M₃))
        (costJ3Robin x₀ y₀ α g q zd M₃ (bRobinOp x₀ α g q zd M₃)) ∧
      ∀ b, costJ3Robin x₀ y₀ α g q zd M₃ (bRobinOp x₀ α g q zd M₃) ≤
          costJ3Robin x₀ y₀ α g q zd M₃ b ∧
        (costJ3Robin x₀ y₀ α g q zd M₃ b =
            costJ3Robin x₀ y₀ α g q zd M₃ (bRobinOp x₀ α g q zd M₃) ↔
          b = bRobinOp x₀ α g q zd M₃) := by
  let A := (x₀ * y₀ / 2) * (1 + M₃ / x₀)
  let B := (x₀ * y₀ / 2) * (2 * g * x₀ ^ 2 / 3 - q * x₀ - 2 * zd - 2 * (q - g * x₀) / α)
  let C := (x₀ * y₀ / 2) *
    (2 * g ^ 2 * x₀ ^ 4 / 15 - 5 * g * q * x₀ ^ 3 / 12 +
      (x₀ ^ 2 / 3) * (q ^ 2 - 2 * g * zd) + zd * (zd + q * x₀) +
      (1 / (3 * α)) * (q - g * x₀) * (3 * q * x₀ - 2 * g * x₀ ^ 2 + 6 * zd) +
      (1 / α ^ 2) * (q - g * x₀) ^ 2)
  have hA : 0 < A := by dsimp [A]; positivity
  refine quadratic_unique_minimizer (B := B) (C := C) hA (fun b ↦ ?_) ?_
  · rw [costJ3Robin_eq hx₀ hy₀.le hα, costJ3_eq hx₀ hy₀.le]
    have hα0 : α ≠ 0 := hα.ne'
    dsimp [A, B, C]; field_simp; ring
  · rw [bRobinOp_def, bop_def]; dsimp [A, B]
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    have hy₀0 : y₀ ≠ 0 := hy₀.ne'
    have hα0 : α ≠ 0 := hα.ne'
    have hden : (1 : ℝ) + M₃ / x₀ ≠ 0 := by positivity
    field_simp; ring

/-- Explicit formula for the continuous optimal Robin state $u_{\alpha, b_{\alpha_{op}}}(x, y)$. -/
theorem exactRobinState_bRobinOp_apply (x₀ α g q zd M₃ x y : ℝ) :
    exactRobinState x₀ α g q (bRobinOp x₀ α g q zd M₃) (x, y) =
      -(1 / 2) * g * x ^ 2 + (g * x₀ - q) * x + (g * x₀ - q) / α + bRobinOp x₀ α g q zd M₃ :=
  exactRobinState_apply x₀ α g q (bRobinOp x₀ α g q zd M₃) x y

/-- Pointwise convergence $\lim_{\alpha \to \infty} J_{3\alpha}(b) = J_3(b)$ for every constant
boundary temperature $b \in \mathbb{R}$. -/
theorem tendsto_costJ3Robin_atTop {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (g q zd M₃ b : ℝ) :
    Tendsto (fun α : ℝ ↦ costJ3Robin x₀ y₀ α g q zd M₃ b) atTop
      (nhds (costJ3 x₀ y₀ g q zd M₃ b)) := by
  let P : ℝ → ℝ := fun s ↦
    let b' := b + (g * x₀ - q) * s
    (x₀ * y₀ / 2) *
      (q ^ 2 * x₀ ^ 2 * (1 / 3 + 0 / x₀ ^ 3) + q * x₀ * (-(5 / 12) * g * x₀ ^ 2 - (b' - zd)) +
        (2 / 15) * g ^ 2 * x₀ ^ 4 + (b' - zd) ^ 2 + (2 / 3) * g * x₀ ^ 2 * (b' - zd)) +
      (M₃ / 2) * (b ^ 2 * y₀)
  have hP0 : P 0 = costJ3 x₀ y₀ g q zd M₃ b := by
    rw [costJ3_eq hx₀ hy₀]; dsimp [P]
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    field_simp; ring
  refine tendsto_cont_inv_alpha P (by dsimp [P]; fun_prop) hP0 fun α ↦ ?_
  rw [costJ3Robin_eq_costJ2_shift_add, costJ2_eq hx₀ hy₀, bNorm_sq_const hy₀]
  dsimp [P]; simp only [div_eq_mul_inv]

/-- Convergence $\lim_{\alpha \to \infty} b_{\alpha_{op}} = b_{op}$ of the continuous Robin optimal
boundary temperature to the Dirichlet optimal boundary temperature. -/
theorem tendsto_bRobinOp_atTop (x₀ g q zd M₃ : ℝ) :
    Tendsto (fun α : ℝ ↦ bRobinOp x₀ α g q zd M₃) atTop (nhds (bop x₀ g q zd M₃)) := by
  let P : ℝ → ℝ := fun s ↦ bop x₀ g q zd M₃ - ((g * x₀ - q) / (1 + M₃ / x₀)) * s
  refine tendsto_cont_inv_alpha P (by dsimp [P]; fun_prop) (by dsimp [P]; ring) fun α ↦ ?_
  rw [bRobinOp_def]; dsimp [P]; simp only [div_eq_mul_inv, mul_inv]; ring

/-! ### Discrete Robin problem $(P_{3\alpha}^h)$, cost rate, and the $C_{12\alpha}$ discrepancy -/

/-- Explicit polynomial representation of the discrete Robin boundary temperature functional
$J_{3\alpha}^h(b)$ as a perturbation of $J_{3\alpha}(b)$ in powers of $h = x_0 / n$. -/
theorem discreteCostJ3Robin_eq {x₀ y₀ α : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hα : 0 < α) (hn : 0 < n) (g q zd M₃ b : ℝ) :
    discreteCostJ3Robin x₀ y₀ n α g q zd M₃ b =
      let h := meshStep x₀ n
      costJ3Robin x₀ y₀ α g q zd M₃ b +
        (1 / 2) * x₀ * y₀ * g * h *
          (-b * (x₀ / 2 + 2 / α + h / 6) +
            g * (-5 * x₀ ^ 3 / 24 - 7 * x₀ ^ 2 / (6 * α) - 2 * x₀ / α ^ 2) +
            q * (x₀ ^ 2 / 3 + 3 * x₀ / (2 * α) + 2 / α ^ 2) +
            zd * (x₀ / 2 + 2 / α) +
            h * (g * (x₀ ^ 2 / 36 + x₀ / (3 * α) + 1 / α ^ 2) +
              q * (x₀ / 12 + 1 / (6 * α)) + zd / 6) +
            h ^ 2 * g * (x₀ / 24 + 1 / (6 * α)) + h ^ 3 * (g / 180)) := by
  rw [discreteCostJ3Robin_eq_discreteCostJ2_shift_add, costJ3Robin_eq_costJ2_shift_add,
    discreteCostJ2_eq hx₀ hy₀ hn, costJ2_eq hx₀ hy₀, costJ2_eq hx₀ hy₀]
  have hα0 : α ≠ 0 := hα.ne'
  field_simp; ring

/-- Literal printed expression for $C_{12\alpha}$ retaining $+ h / 6$ inside
$-b (x_0 / 2 + 2 / \alpha + h / 6)$, which still depends on the spatial mesh step $h$. -/
@[nolint defsWithUnderscore]
noncomputable def c12RobinStated (x₀ y₀ α h g q b zd : ℝ) : ℝ :=
  (x₀ * y₀ / 2) * |g| *
    |-b * (x₀ / 2 + 2 / α + h / 6) +
      g * (-5 * x₀ ^ 3 / 24 - 7 * x₀ ^ 2 / (6 * α) - 2 * x₀ / α ^ 2) +
      q * (x₀ ^ 2 / 3 + 3 * x₀ / (2 * α) + 2 / α ^ 2) +
      zd * (x₀ / 2 + 2 / α)|

theorem c12RobinStated_def (x₀ y₀ α h g q b zd : ℝ) :
    c12RobinStated x₀ y₀ α h g q b zd =
      (x₀ * y₀ / 2) * |g| *
        |-b * (x₀ / 2 + 2 / α + h / 6) +
          g * (-5 * x₀ ^ 3 / 24 - 7 * x₀ ^ 2 / (6 * α) - 2 * x₀ / α ^ 2) +
          q * (x₀ ^ 2 / 3 + 3 * x₀ / (2 * α) + 2 / α ^ 2) +
          zd * (x₀ / 2 + 2 / α)| := by rfl

/-- Repaired $h$-independent asymptotic first-order constant $C_{12\alpha}$ for
$|J_{3\alpha}^h(b) - J_{3\alpha}(b)|$. -/
@[nolint defsWithUnderscore]
noncomputable def c12RobinCorr (x₀ y₀ α g q b zd : ℝ) : ℝ :=
  (x₀ * y₀ / 2) * |g| *
    |-b * (x₀ / 2 + 2 / α) +
      g * (-5 * x₀ ^ 3 / 24 - 7 * x₀ ^ 2 / (6 * α) - 2 * x₀ / α ^ 2) +
      q * (x₀ ^ 2 / 3 + 3 * x₀ / (2 * α) + 2 / α ^ 2) +
      zd * (x₀ / 2 + 2 / α)|

theorem c12RobinCorr_def (x₀ y₀ α g q b zd : ℝ) :
    c12RobinCorr x₀ y₀ α g q b zd =
      (x₀ * y₀ / 2) * |g| *
        |-b * (x₀ / 2 + 2 / α) +
          g * (-5 * x₀ ^ 3 / 24 - 7 * x₀ ^ 2 / (6 * α) - 2 * x₀ / α ^ 2) +
          q * (x₀ ^ 2 / 3 + 3 * x₀ / (2 * α) + 2 / α ^ 2) +
          zd * (x₀ / 2 + 2 / α)| := by rfl

private noncomputable def discreteCostJ3RobinRem (x₀ α g q zd b h : ℝ) : ℝ :=
  -b * (x₀ / 2 + 2 / α + h / 6) +
    g * (-5 * x₀ ^ 3 / 24 - 7 * x₀ ^ 2 / (6 * α) - 2 * x₀ / α ^ 2) +
    q * (x₀ ^ 2 / 3 + 3 * x₀ / (2 * α) + 2 / α ^ 2) +
    zd * (x₀ / 2 + 2 / α) +
    h * (g * (x₀ ^ 2 / 36 + x₀ / (3 * α) + 1 / α ^ 2) +
      q * (x₀ / 12 + 1 / (6 * α)) + zd / 6) +
    h ^ 2 * g * (x₀ / 24 + 1 / (6 * α)) + h ^ 3 * (g / 180)

/-- First-order convergence rate
$\lim_{n \to \infty} |J_{3\alpha}^h(b) - J_{3\alpha}(b)| / h = C_{12\alpha}$ (`c12RobinCorr`). -/
theorem tendsto_abs_discreteCostJ3Robin_sub_costJ3Robin_div_meshStep {x₀ y₀ α : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hα : 0 < α) (g q zd M₃ b : ℝ) :
    Tendsto (fun n : ℕ ↦
        |discreteCostJ3Robin x₀ y₀ n α g q zd M₃ b - costJ3Robin x₀ y₀ α g q zd M₃ b| /
          meshStep x₀ n)
      atTop (nhds (c12RobinCorr x₀ y₀ α g q b zd)) := by
  let a₀ := (x₀ * y₀ / 2) * g * discreteCostJ3RobinRem x₀ α g q zd b 0
  let P : ℝ → ℝ := fun h ↦ (1 / 2) * x₀ * y₀ * g * discreteCostJ3RobinRem x₀ α g q zd b h
  have ha₀ : |a₀| = c12RobinCorr x₀ y₀ α g q b zd := by
    have ha₀_eq : a₀ = (x₀ * y₀ / 2) * g *
        (-b * (x₀ / 2 + 2 / α) +
          g * (-5 * x₀ ^ 3 / 24 - 7 * x₀ ^ 2 / (6 * α) - 2 * x₀ / α ^ 2) +
          q * (x₀ ^ 2 / 3 + 3 * x₀ / (2 * α) + 2 / α ^ 2) +
          zd * (x₀ / 2 + 2 / α)) := by dsimp [a₀, discreteCostJ3RobinRem]; ring
    rw [ha₀_eq, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x₀ * y₀ / 2), c12RobinCorr_def]
  rw [← ha₀]
  refine tendsto_abs_div_meshStep hx₀ P (by dsimp [P, discreteCostJ3RobinRem]; fun_prop)
    (by dsimp [P, a₀]; ring) fun n hn ↦ ?_
  rw [discreteCostJ3Robin_eq hx₀ hy₀ hα hn]; dsimp [P, discreteCostJ3RobinRem]; ring

/-- Concrete counterexample ($x_0 = y_0 = \alpha = g = q = z_d = 1$, $b = 6$) showing that the
literal printed expression `c12RobinStated` depends nontrivially on the mesh step $h$ ($h = 1$ vs
$h = 1 / 2$). -/
theorem c12RobinStated_ne_of_meshStep :
    c12RobinStated 1 1 1 1 1 1 6 1 ≠ c12RobinStated 1 1 1 (1 / 2) 1 1 6 1 := by
  rw [c12RobinStated_def, c12RobinStated_def]; norm_num

/-- Concrete counterexample ($x_0 = y_0 = g = q = z_d = 1$, $b = 6$, fixed mesh step $h = 1$)
showing that `c12RobinStated` does not converge to $C_{12}$ as $\alpha \to \infty$ because of the
retained $+ h / 6$ term. -/
theorem not_tendsto_c12RobinStated_atTop_c12 :
    ¬ Tendsto (fun α : ℝ ↦ c12RobinStated 1 1 α 1 1 1 6 1) atTop (nhds (c12 1 1 1 1 6 1)) := by
  intro hbad
  let P : ℝ → ℝ := fun s ↦ (1 * 1 / 2) * |(1 : ℝ)| *
    |-6 * (1 / 2 + 2 * s + 1 / 6) + 1 * (-5 / 24 - (7 / 6) * s - 2 * s ^ 2) +
      1 * (1 / 3 + (3 / 2) * s + 2 * s ^ 2) + 1 * (1 / 2 + 2 * s)|
  have hlim : Tendsto (fun α : ℝ ↦ c12RobinStated 1 1 α 1 1 1 6 1) atTop (nhds (P 0)) := by
    refine tendsto_cont_inv_alpha P (by dsimp [P]; fun_prop) rfl fun α ↦ ?_
    rw [c12RobinStated_def]; dsimp [P]; congr 2; simp only [div_eq_mul_inv]; ring
  have heq := tendsto_nhds_unique hlim hbad
  dsimp [P] at heq
  rw [c12_def] at heq
  norm_num at heq

/-! ### Discrete Robin optimal control $b_{\alpha_{op}}^h$ and rates $C_{13\alpha}, C_{14\alpha}$ -/

/-- Discrete optimal boundary temperature
$b_{\alpha_{op}}^h = b_{\alpha_{op}} + E_1 g x_0 h \left(1 + \frac{4}{\alpha x_0} +
  \frac{h}{3 x_0}\right)$ for problem $(P_{3\alpha}^h)$. -/
@[nolint defsWithUnderscore]
noncomputable def bRobinHop (x₀ : ℝ) (n : ℕ) (α g q zd M₃ : ℝ) : ℝ :=
  bRobinOp x₀ α g q zd M₃ +
    e1Temp x₀ M₃ * g * x₀ * meshStep x₀ n * (1 + 4 / (α * x₀) + meshStep x₀ n / (3 * x₀))

theorem bRobinHop_def (x₀ : ℝ) (n : ℕ) (α g q zd M₃ : ℝ) :
    bRobinHop x₀ n α g q zd M₃ =
      bRobinOp x₀ α g q zd M₃ +
        e1Temp x₀ M₃ * g * x₀ * meshStep x₀ n *
          (1 + 4 / (α * x₀) + meshStep x₀ n / (3 * x₀)) := by rfl

/-- Unique global optimality of $b_{\alpha_{op}}^h$ for the discrete Robin cost functional
$J_{3\alpha}^h$ over $\mathbb{R}$. -/
theorem discreteCostJ3Robin_unique_minimizer {x₀ y₀ α M₃ : ℝ} {n : ℕ} (hx₀ : 0 < x₀)
    (hy₀ : 0 < y₀) (hα : 0 < α) (hM₃ : 0 < M₃) (hn : 0 < n) (g q zd : ℝ) :
    IsLeast (range (discreteCostJ3Robin x₀ y₀ n α g q zd M₃))
        (discreteCostJ3Robin x₀ y₀ n α g q zd M₃ (bRobinHop x₀ n α g q zd M₃)) ∧
      ∀ b, discreteCostJ3Robin x₀ y₀ n α g q zd M₃ (bRobinHop x₀ n α g q zd M₃) ≤
          discreteCostJ3Robin x₀ y₀ n α g q zd M₃ b ∧
        (discreteCostJ3Robin x₀ y₀ n α g q zd M₃ b =
            discreteCostJ3Robin x₀ y₀ n α g q zd M₃ (bRobinHop x₀ n α g q zd M₃) ↔
          b = bRobinHop x₀ n α g q zd M₃) := by
  set h := meshStep x₀ n
  let A := (x₀ * y₀ / 2) * (1 + M₃ / x₀)
  let B := (x₀ * y₀ / 2) *
    (2 * g * x₀ ^ 2 / 3 - q * x₀ - 2 * zd - 2 * (q - g * x₀) / α -
      g * h * (x₀ / 2 + 2 / α + h / 6))
  let C := (x₀ * y₀ / 2) *
    (2 * g ^ 2 * x₀ ^ 4 / 15 - 5 * g * q * x₀ ^ 3 / 12 +
      (x₀ ^ 2 / 3) * (q ^ 2 - 2 * g * zd) + zd * (zd + q * x₀) +
      (1 / (3 * α)) * (q - g * x₀) * (3 * q * x₀ - 2 * g * x₀ ^ 2 + 6 * zd) +
      (1 / α ^ 2) * (q - g * x₀) ^ 2 +
      g * h * (g * (-5 * x₀ ^ 3 / 24 - 7 * x₀ ^ 2 / (6 * α) - 2 * x₀ / α ^ 2) +
        q * (x₀ ^ 2 / 3 + 3 * x₀ / (2 * α) + 2 / α ^ 2) +
        zd * (x₀ / 2 + 2 / α) +
        h * (g * (x₀ ^ 2 / 36 + x₀ / (3 * α) + 1 / α ^ 2) +
          q * (x₀ / 12 + 1 / (6 * α)) + zd / 6) +
        h ^ 2 * g * (x₀ / 24 + 1 / (6 * α)) + h ^ 3 * (g / 180)))
  have hA : 0 < A := by dsimp [A]; positivity
  refine quadratic_unique_minimizer (B := B) (C := C) hA (fun b ↦ ?_) ?_
  · rw [discreteCostJ3Robin_eq hx₀ hy₀.le hα hn, costJ3Robin_eq hx₀ hy₀.le hα,
      costJ3_eq hx₀ hy₀.le]
    have hα0 : α ≠ 0 := hα.ne'
    dsimp [A, B, C, h]; field_simp; ring
  · rw [bRobinHop_def, bRobinOp_def, bop_def, e1Temp_def]; dsimp [A, B, h]
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    have hy₀0 : y₀ ≠ 0 := hy₀.ne'
    have hα0 : α ≠ 0 := hα.ne'
    have hden : (1 : ℝ) + M₃ / x₀ ≠ 0 := by positivity
    field_simp; ring

/-- Asymptotic first-order constant
$C_{13\alpha} = |E_1| |g| x_0 \left|1 + \frac{4}{\alpha x_0}\right|$ for
$|b_{\alpha_{op}}^h - b_{\alpha_{op}}|$. -/
@[nolint defsWithUnderscore]
noncomputable def c13Robin (x₀ α g M₃ : ℝ) : ℝ :=
  |e1Temp x₀ M₃| * |g| * x₀ * |1 + 4 / (α * x₀)|

theorem c13Robin_def (x₀ α g M₃ : ℝ) :
    c13Robin x₀ α g M₃ = |e1Temp x₀ M₃| * |g| * x₀ * |1 + 4 / (α * x₀)| := by rfl

/-- First-order convergence rate
$\lim_{n \to \infty} |b_{\alpha_{op}}^h - b_{\alpha_{op}}| / h = C_{13\alpha}$. -/
theorem tendsto_abs_bRobinHop_sub_bRobinOp_div_meshStep {x₀ : ℝ} (hx₀ : 0 < x₀)
    (α g q zd M₃ : ℝ) :
    Tendsto (fun n : ℕ ↦ |bRobinHop x₀ n α g q zd M₃ - bRobinOp x₀ α g q zd M₃| / meshStep x₀ n)
      atTop (nhds (c13Robin x₀ α g M₃)) := by
  let a₀ := e1Temp x₀ M₃ * g * x₀ * (1 + 4 / (α * x₀))
  let P : ℝ → ℝ := fun h ↦ e1Temp x₀ M₃ * g * x₀ * (1 + 4 / (α * x₀) + h / (3 * x₀))
  have ha₀ : |a₀| = c13Robin x₀ α g M₃ := by
    dsimp [a₀]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hx₀, c13Robin_def]
  rw [← ha₀]
  refine tendsto_abs_div_meshStep hx₀ P (by dsimp [P]; fun_prop) (by dsimp [P, a₀]; ring)
    fun n _ ↦ ?_
  rw [bRobinHop_def]; dsimp [P]; ring

/-- Auxiliary first-order expansion term $F_{1\alpha}$ for
$J_{3\alpha}^h(b_{\alpha_{op}}^h) - J_{3\alpha}(b_{\alpha_{op}}^h)$. -/
@[nolint defsWithUnderscore]
noncomputable def f1Robin (x₀ y₀ α g q zd M₃ : ℝ) : ℝ :=
  let bα := bRobinOp x₀ α g q zd M₃
  (1 / 2) * x₀ ^ 2 * y₀ * g *
    (-(bα - zd) * (1 / 2 + 2 / (α * x₀)) +
      g * x₀ ^ 2 * (-5 / 24 - 7 / (6 * α * x₀) - 2 / (α ^ 2 * x₀ ^ 2)) +
      q * x₀ * (1 / 3 + 3 / (2 * α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)))

theorem f1Robin_def (x₀ y₀ α g q zd M₃ : ℝ) :
    f1Robin x₀ y₀ α g q zd M₃ =
      let bα := bRobinOp x₀ α g q zd M₃
      (1 / 2) * x₀ ^ 2 * y₀ * g *
        (-(bα - zd) * (1 / 2 + 2 / (α * x₀)) +
          g * x₀ ^ 2 * (-5 / 24 - 7 / (6 * α * x₀) - 2 / (α ^ 2 * x₀ ^ 2)) +
          q * x₀ * (1 / 3 + 3 / (2 * α * x₀) + 2 / (α ^ 2 * x₀ ^ 2))) := by rfl

/-- Auxiliary first-order expansion term $F_{2\alpha}$ for
$(J_{3\alpha} - J_3)(b_{\alpha_{op}}^h) - (J_{3\alpha} - J_3)(b_{\alpha_{op}})$. -/
@[nolint defsWithUnderscore]
noncomputable def f2Robin (x₀ y₀ α g q M₃ : ℝ) : ℝ :=
  (x₀ ^ 2 * y₀ * g / α) * e1Temp x₀ M₃ * (-q + g * x₀) * (1 + 4 / (α * x₀))

theorem f2Robin_def (x₀ y₀ α g q M₃ : ℝ) :
    f2Robin x₀ y₀ α g q M₃ =
      (x₀ ^ 2 * y₀ * g / α) * e1Temp x₀ M₃ * (-q + g * x₀) * (1 + 4 / (α * x₀)) := by rfl

/-- Auxiliary first-order expansion term $F_{3\alpha}$ for
$J_3(b_{\alpha_{op}}^h) - J_3(b_{\alpha_{op}})$. -/
@[nolint defsWithUnderscore]
noncomputable def f3Robin (x₀ y₀ α g q zd M₃ : ℝ) : ℝ :=
  let bα := bRobinOp x₀ α g q zd M₃
  (x₀ ^ 2 * y₀ * g / 2) * e1Temp x₀ M₃ * (1 + 4 / (α * x₀)) *
    (2 * bα * (1 + M₃ / x₀) + (2 / 3) * g * x₀ ^ 2 - q * x₀ - 2 * zd)

theorem f3Robin_def (x₀ y₀ α g q zd M₃ : ℝ) :
    f3Robin x₀ y₀ α g q zd M₃ =
      let bα := bRobinOp x₀ α g q zd M₃
      (x₀ ^ 2 * y₀ * g / 2) * e1Temp x₀ M₃ * (1 + 4 / (α * x₀)) *
        (2 * bα * (1 + M₃ / x₀) + (2 / 3) * g * x₀ ^ 2 - q * x₀ - 2 * zd) := by rfl

/-- Asymptotic first-order constant $C_{14\alpha} = |F_{1\alpha} + F_{2\alpha} + F_{3\alpha}|$ for
$|J_{3\alpha}^h(b_{\alpha_{op}}^h) - J_{3\alpha}(b_{\alpha_{op}})|$. -/
@[nolint defsWithUnderscore]
noncomputable def c14Robin (x₀ y₀ α g q zd M₃ : ℝ) : ℝ :=
  |f1Robin x₀ y₀ α g q zd M₃ + f2Robin x₀ y₀ α g q M₃ + f3Robin x₀ y₀ α g q zd M₃|

theorem c14Robin_def (x₀ y₀ α g q zd M₃ : ℝ) :
    c14Robin x₀ y₀ α g q zd M₃ =
      |f1Robin x₀ y₀ α g q zd M₃ + f2Robin x₀ y₀ α g q M₃ + f3Robin x₀ y₀ α g q zd M₃| := by rfl

/-- Because $J_{3\alpha}'(b_{\alpha_{op}}) = 0$, the first-order terms $F_{2\alpha}$ and
$F_{3\alpha}$ cancel identically ($F_{2\alpha} + F_{3\alpha} = 0$), so
$C_{14\alpha} = |F_{1\alpha}|$ coincides with `c12RobinCorr` at $b = b_{\alpha_{op}}$. -/
theorem c14Robin_eq_c12RobinCorr_bRobinOp {x₀ y₀ α M₃ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hα : 0 < α) (hM₃ : 0 < M₃) (g q zd : ℝ) :
    f2Robin x₀ y₀ α g q M₃ + f3Robin x₀ y₀ α g q zd M₃ = 0 ∧
      c14Robin x₀ y₀ α g q zd M₃ =
        c12RobinCorr x₀ y₀ α g q (bRobinOp x₀ α g q zd M₃) zd := by
  have hx₀0 : x₀ ≠ 0 := hx₀.ne'
  have hα0 : α ≠ 0 := hα.ne'
  have hden : (1 : ℝ) + M₃ / x₀ ≠ 0 := by positivity
  have hcancel : f2Robin x₀ y₀ α g q M₃ + f3Robin x₀ y₀ α g q zd M₃ = 0 := by
    rw [f2Robin_def, f3Robin_def, bRobinOp_def, bop_def]; dsimp only
    field_simp; ring
  refine ⟨hcancel, ?_⟩
  rw [c14Robin_def, add_assoc, hcancel, add_zero]
  have hf1 : f1Robin x₀ y₀ α g q zd M₃ =
      (x₀ * y₀ / 2) * g *
        (-bRobinOp x₀ α g q zd M₃ * (x₀ / 2 + 2 / α) +
          g * (-5 * x₀ ^ 3 / 24 - 7 * x₀ ^ 2 / (6 * α) - 2 * x₀ / α ^ 2) +
          q * (x₀ ^ 2 / 3 + 3 * x₀ / (2 * α) + 2 / α ^ 2) +
          zd * (x₀ / 2 + 2 / α)) := by
    rw [f1Robin_def]; dsimp only; field_simp; ring
  rw [hf1, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x₀ * y₀ / 2), c12RobinCorr_def]

/-- First-order convergence rate
$\lim_{n \to \infty} |J_{3\alpha}^h(b_{\alpha_{op}}^h) - J_{3\alpha}(b_{\alpha_{op}})| / h =
  C_{14\alpha}$. -/
theorem tendsto_abs_discreteCostJ3Robin_opt_sub_div_meshStep {x₀ y₀ α M₃ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hα : 0 < α) (hM₃ : 0 < M₃) (g q zd : ℝ) :
    Tendsto (fun n : ℕ ↦
        |discreteCostJ3Robin x₀ y₀ n α g q zd M₃ (bRobinHop x₀ n α g q zd M₃) -
            costJ3Robin x₀ y₀ α g q zd M₃ (bRobinOp x₀ α g q zd M₃)| / meshStep x₀ n)
      atTop (nhds (c14Robin x₀ y₀ α g q zd M₃)) := by
  let bα := bRobinOp x₀ α g q zd M₃
  let E₁ := e1Temp x₀ M₃
  let δ : ℝ → ℝ := fun h ↦ E₁ * g * x₀ * h * (1 + 4 / (α * x₀) + h / (3 * x₀))
  let δt : ℝ → ℝ := fun h ↦ E₁ * g * x₀ * (1 + 4 / (α * x₀) + h / (3 * x₀))
  let a₀ := (x₀ * y₀ / 2) * g * discreteCostJ3RobinRem x₀ α g q zd bα 0
  let P : ℝ → ℝ := fun h ↦
    (x₀ * y₀ / 2) * ((1 + M₃ / x₀) * h * δt h ^ 2) +
      (1 / 2) * x₀ * y₀ * g * discreteCostJ3RobinRem x₀ α g q zd (bα + δ h) h
  have ha₀ : |a₀| = c14Robin x₀ y₀ α g q zd M₃ := by
    rw [(c14Robin_eq_c12RobinCorr_bRobinOp hx₀ hy₀ hα hM₃ g q zd).2, c12RobinCorr_def]
    have ha₀_eq : a₀ = (x₀ * y₀ / 2) * g *
        (-bα * (x₀ / 2 + 2 / α) +
          g * (-5 * x₀ ^ 3 / 24 - 7 * x₀ ^ 2 / (6 * α) - 2 * x₀ / α ^ 2) +
          q * (x₀ ^ 2 / 3 + 3 * x₀ / (2 * α) + 2 / α ^ 2) +
          zd * (x₀ / 2 + 2 / α)) := by dsimp [a₀, discreteCostJ3RobinRem]; ring
    rw [ha₀_eq, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x₀ * y₀ / 2)]
  rw [← ha₀]
  refine tendsto_abs_div_meshStep hx₀ P
    (by dsimp [P, δ, δt, discreteCostJ3RobinRem]; fun_prop)
    (by dsimp [P, δ, δt, a₀, discreteCostJ3RobinRem]; ring) fun n hn ↦ ?_
  have hbh : bRobinHop x₀ n α g q zd M₃ = bα + δ (meshStep x₀ n) :=
    bRobinHop_def x₀ n α g q zd M₃
  have hJ_diff :
      costJ3Robin x₀ y₀ α g q zd M₃ (bα + δ (meshStep x₀ n)) - costJ3Robin x₀ y₀ α g q zd M₃ bα =
        meshStep x₀ n * ((x₀ * y₀ / 2) *
          ((1 + M₃ / x₀) * meshStep x₀ n * δt (meshStep x₀ n) ^ 2)) := by
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    have hα0 : α ≠ 0 := hα.ne'
    have hden : (1 : ℝ) + M₃ / x₀ ≠ 0 := by positivity
    rw [costJ3Robin_eq hx₀ hy₀ hα, costJ3Robin_eq hx₀ hy₀ hα, costJ3_eq hx₀ hy₀, costJ3_eq hx₀ hy₀]
    dsimp [bα, δ, δt]
    rw [bRobinOp_def, bop_def]; field_simp; ring
  rw [hbh, discreteCostJ3Robin_eq hx₀ hy₀ hα hn]
  dsimp [P, discreteCostJ3RobinRem]; linarith [hJ_diff]

/-! ### Robin optimal state and gradient $L^2(\Omega)$ rates and $\alpha \to \infty$ -/

/-- Asymptotic first-order constant $C_{15\alpha}$ for
$\|u^h_{\alpha, b_{\alpha_{op}}^h} - u_{\alpha, b_{\alpha_{op}}}\|_H$. -/
@[nolint defsWithUnderscore]
noncomputable def c15Robin (x₀ y₀ α g M₃ : ℝ) : ℝ :=
  let E₁ := e1Temp x₀ M₃
  x₀ * |g| * Real.sqrt (x₀ * y₀ / 2) *
    Real.sqrt
      (E₁ ^ 2 * (2 + 16 / (α * x₀) + 32 / (α ^ 2 * x₀ ^ 2)) +
        E₁ * (-1 - 8 / (α * x₀) - 16 / (α ^ 2 * x₀ ^ 2)) +
        1 / 6 + 1 / (α * x₀) + 2 / (α ^ 2 * x₀ ^ 2))

theorem c15Robin_def (x₀ y₀ α g M₃ : ℝ) :
    c15Robin x₀ y₀ α g M₃ =
      let E₁ := e1Temp x₀ M₃
      x₀ * |g| * Real.sqrt (x₀ * y₀ / 2) *
        Real.sqrt
          (E₁ ^ 2 * (2 + 16 / (α * x₀) + 32 / (α ^ 2 * x₀ ^ 2)) +
            E₁ * (-1 - 8 / (α * x₀) - 16 / (α ^ 2 * x₀ ^ 2)) +
            1 / 6 + 1 / (α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)) := by rfl

/-- Sum-of-squares positivity decomposition of the inner quadratic radicand in $C_{15\alpha}$. -/
theorem c15Robin_radicand_eq_sos (x₀ α E : ℝ) :
    E ^ 2 * (2 + 16 / (α * x₀) + 32 / (α ^ 2 * x₀ ^ 2)) +
        E * (-1 - 8 / (α * x₀) - 16 / (α ^ 2 * x₀ ^ 2)) +
        1 / 6 + 1 / (α * x₀) + 2 / (α ^ 2 * x₀ ^ 2) =
      2 * (1 + 4 * (1 / (α * x₀))) ^ 2 * (E - 1 / 4) ^ 2 + 1 / 24 := by
  have hsq : α ^ 2 * x₀ ^ 2 = (α * x₀) ^ 2 := by ring
  rw [hsq]; simp only [div_eq_mul_inv]; ring

/-- First-order convergence rate of
$\|u^h_{\alpha, b_{\alpha_{op}}^h} - u_{\alpha, b_{\alpha_{op}}}\|_H / h$ to $C_{15\alpha}$ as
$n \to \infty$. -/
theorem tendsto_hNorm_discreteRobinState_bRobinHop_sub_div_meshStep {x₀ y₀ α : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hα : 0 < α) (g q zd M₃ : ℝ) :
    Tendsto (fun n : ℕ ↦ hNorm x₀ y₀
        (fun p ↦ discreteRobinState x₀ n α g q (bRobinHop x₀ n α g q zd M₃) p -
          exactRobinState x₀ α g q (bRobinOp x₀ α g q zd M₃) p) / meshStep x₀ n)
      atTop (nhds (c15Robin x₀ y₀ α g M₃)) := by
  let E₁ := e1Temp x₀ M₃
  let rad := E₁ ^ 2 * (2 + 16 / (α * x₀) + 32 / (α ^ 2 * x₀ ^ 2)) +
    E₁ * (-1 - 8 / (α * x₀) - 16 / (α ^ 2 * x₀ ^ 2)) +
    1 / 6 + 1 / (α * x₀) + 2 / (α ^ 2 * x₀ ^ 2)
  let dt : ℝ → ℝ := fun h ↦ E₁ * g * x₀ * (1 + 4 / (α * x₀) + h / (3 * x₀)) - g / α
  let Q : ℝ → ℝ := fun h ↦ x₀ * y₀ *
    (dt h ^ 2 - dt h * ((1 / 2) * g * x₀ + (1 / 6) * g * h) +
      g ^ 2 * ((1 / 12) * x₀ ^ 2 + (1 / 24) * x₀ * h + (1 / 120) * h ^ 2))
  let L := (x₀ * g) ^ 2 * (x₀ * y₀ / 2) * rad
  have hL : Real.sqrt L = c15Robin x₀ y₀ α g M₃ := by
    dsimp [L, rad, E₁]
    rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (by positivity)), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hx₀, c15Robin_def]
  rw [← hL]
  have hQ0 : Q 0 = L := by
    dsimp [Q, dt, L, rad]
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    have hα0 : α ≠ 0 := hα.ne'
    field_simp; ring
  refine tendsto_sqrt_div_meshStep hx₀ Q (by dsimp [Q, dt]; fun_prop) hQ0
    (fun n ↦ hNorm_nonneg _ _ _) fun n hn ↦ ?_
  set h := meshStep x₀ n
  let b₂ := bRobinOp x₀ α g q zd M₃
  have hfun : (fun p ↦ discreteRobinState x₀ n α g q (bRobinHop x₀ n α g q zd M₃) p -
        exactRobinState x₀ α g q b₂ p) =
      (fun p ↦ discreteState x₀ n g q b₂ p - exactState x₀ g q b₂ p + h * dt h) := by
    ext p
    rw [discreteRobinState_def, exactRobinState_def, discreteState_def, exactState_def,
      bRobinHop_def]
    dsimp [b₂, dt, E₁, h]
    have hα0 : α ≠ 0 := hα.ne'
    field_simp; ring
  rw [hfun, hNorm_sq_discreteState_sub_exactState_add hx₀ hy₀ hn]
  dsimp [Q]; ring

/-- Literal printed constant $C_{16\alpha}^{\mathrm{stated}} = C_{16}^{\mathrm{stated}} =
|g|\sqrt{x_0 y_0 / 2}$. -/
@[nolint defsWithUnderscore]
noncomputable def c16RobinStated (x₀ y₀ g : ℝ) : ℝ :=
  c16Stated x₀ y₀ g

theorem c16RobinStated_def (x₀ y₀ g : ℝ) : c16RobinStated x₀ y₀ g = c16Stated x₀ y₀ g := by rfl

/-- True asymptotic first-order constant $C_{16\alpha} = C_{16} = |g|\sqrt{x_0 y_0 / 3}$ for
$\|\partial_x u^h_{\alpha, b_{\alpha_{op}}^h} - \partial_x u_{\alpha, b_{\alpha_{op}}}\|_H$. -/
@[nolint defsWithUnderscore]
noncomputable def c16RobinCorr (x₀ y₀ g : ℝ) : ℝ :=
  c16Corr x₀ y₀ g

theorem c16RobinCorr_def (x₀ y₀ g : ℝ) : c16RobinCorr x₀ y₀ g = c16Corr x₀ y₀ g := by rfl

/-- Because $\partial_x u^h_{\alpha, b_1}$ and $\partial_x u_{\alpha, b_2}$ coincide with
$\partial_x u^h_{b_1}$ and $\partial_x u_{b_2}$, their $L^2(\Omega)$ difference equals
$|g|\sqrt{x_0 y_0 / 3}\,h$ identically for every $n > 0$. -/
theorem hNorm_partialX_discreteRobinState_sub_exactRobinState_eq {x₀ y₀ : ℝ} {n : ℕ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hn : 0 < n) (α g q b₁ b₂ : ℝ) :
    hNorm x₀ y₀ (fun p ↦ partialX (discreteRobinState x₀ n α g q b₁) p -
        partialX (exactRobinState x₀ α g q b₂) p) =
      c16RobinCorr x₀ y₀ g * meshStep x₀ n := by
  have hfun : (fun p ↦ partialX (discreteRobinState x₀ n α g q b₁) p -
        partialX (exactRobinState x₀ α g q b₂) p) =
      (fun p ↦ partialX (discreteState x₀ n g q b₁) p -
        partialX (exactState x₀ g q b₂) p) := by
    ext p; simp only [partialX_def]
    have hd1 : (fun x ↦ discreteRobinState x₀ n α g q b₁ (x, p.2)) =
        fun x ↦ discreteState x₀ n g q b₁ (x, p.2) +
          ((g * x₀ - q) / α - (g * meshStep x₀ n) / α) := by
      ext x; rw [discreteRobinState_def, discreteState_def]; ring
    have hd2 : (fun x ↦ exactRobinState x₀ α g q b₂ (x, p.2)) =
        fun x ↦ exactState x₀ g q b₂ (x, p.2) + (g * x₀ - q) / α := by
      ext x; rw [exactRobinState_def, exactState_def]; ring
    rw [hd1, hd2, deriv_add_const, deriv_add_const]
  rw [hfun, hNorm_partialX_discreteState_sub_exactState_eq hx₀ hy₀ hn, c16RobinCorr_def]

/-- Exact first-order convergence rate
$\lim_{n \to \infty} \|\partial_x u^h_{\alpha, b_{\alpha_{op}}^h} -
  \partial_x u_{\alpha, b_{\alpha_{op}}}\|_H / h = C_{16\alpha}$ using `c16RobinCorr`. -/
theorem tendsto_hNorm_partialX_discreteRobinState_bRobinHop_sub_div_meshStep {x₀ y₀ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (α g q zd M₃ : ℝ) :
    Tendsto (fun n : ℕ ↦ hNorm x₀ y₀
        (fun p ↦ partialX (discreteRobinState x₀ n α g q (bRobinHop x₀ n α g q zd M₃)) p -
          partialX (exactRobinState x₀ α g q (bRobinOp x₀ α g q zd M₃)) p) / meshStep x₀ n)
      atTop (nhds (c16RobinCorr x₀ y₀ g)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hNorm_partialX_discreteRobinState_sub_exactRobinState_eq hx₀ hy₀ hn,
    mul_div_cancel_right₀ _ (meshStep_pos hx₀ hn).ne']

/-- Concrete counterexample ($x_0 = y_0 = \alpha = M_3 = g = q = z_d = 1$) refuting the printed
constant `c16RobinStated` ($\sqrt{1/2}$ vs $\sqrt{1/3}$). -/
theorem counterexample_c16RobinStated :
    ¬ Tendsto (fun n : ℕ ↦ hNorm 1 1
        (fun p ↦ partialX (discreteRobinState 1 n 1 1 1 (bRobinHop 1 n 1 1 1 1 1)) p -
          partialX (exactRobinState 1 1 1 1 (bRobinOp 1 1 1 1 1 1)) p) / meshStep 1 n)
      atTop (nhds (c16RobinStated 1 1 1)) := by
  intro hbad
  have htrue := tendsto_hNorm_partialX_discreteRobinState_bRobinHop_sub_div_meshStep
    one_pos zero_le_one 1 1 1 1 1
  have hsq := congrArg (· ^ 2) (tendsto_nhds_unique htrue hbad)
  rw [c16RobinCorr_def, c16Corr_def, c16RobinStated_def, c16Stated_def,
    mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Convergence $\lim_{\alpha \to \infty} C_{12\alpha} = C_{12}$ for the repaired constant
`c12RobinCorr` ($x_0 > 0$). -/
theorem tendsto_c12RobinCorr_atTop {x₀ : ℝ} (hx₀ : 0 < x₀) (y₀ g q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ c12RobinCorr x₀ y₀ α g q b zd) atTop (nhds (c12 x₀ y₀ g q b zd)) := by
  let P : ℝ → ℝ := fun s ↦ (x₀ * y₀ / 2) * |g| *
    |-b * (x₀ / 2 + 2 * s) + g * (-5 * x₀ ^ 3 / 24 - (7 * x₀ ^ 2 / 6) * s - (2 * x₀) * s ^ 2) +
      q * (x₀ ^ 2 / 3 + (3 * x₀ / 2) * s + 2 * s ^ 2) + zd * (x₀ / 2 + 2 * s)|
  have hP0 : P 0 = c12 x₀ y₀ g q b zd := by
    dsimp [P]
    have hfac :
        -b * (x₀ / 2 + 2 * 0) + g * (-5 * x₀ ^ 3 / 24 - (7 * x₀ ^ 2 / 6) * 0 - (2 * x₀) * 0 ^ 2) +
          q * (x₀ ^ 2 / 3 + (3 * x₀ / 2) * 0 + 2 * 0 ^ 2) + zd * (x₀ / 2 + 2 * 0) =
        x₀ * (-b / 2 + q * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 + zd / 2) := by ring
    rw [hfac, abs_mul, abs_of_pos hx₀, c12_def]; ring
  refine tendsto_cont_inv_alpha P (by dsimp [P]; fun_prop) hP0 fun α ↦ ?_
  rw [c12RobinCorr_def]; dsimp [P]; congr 2; simp only [div_eq_mul_inv]; ring

/-- Convergence $\lim_{\alpha \to \infty} C_{13\alpha} = C_{13}$ ($x_0 > 0$). -/
theorem tendsto_c13Robin_atTop {x₀ : ℝ} (hx₀ : 0 < x₀) (g M₃ : ℝ) :
    Tendsto (fun α : ℝ ↦ c13Robin x₀ α g M₃) atTop (nhds (c13 x₀ g M₃)) := by
  let P : ℝ → ℝ := fun s ↦ |e1Temp x₀ M₃| * |g| * x₀ * |1 + (4 / x₀) * s|
  have hP0 : P 0 = c13 x₀ g M₃ := by
    dsimp [P]
    rw [mul_zero, add_zero, abs_one, mul_one, c13_def, abs_mul, abs_mul, abs_of_pos hx₀]
  refine tendsto_cont_inv_alpha P (by dsimp [P]; fun_prop) hP0 fun α ↦ ?_
  rw [c13Robin_def]; dsimp [P]; congr 2; simp only [div_eq_mul_inv]; ring

/-- Convergence $\lim_{\alpha \to \infty} C_{14\alpha} = C_{14}$ to the repaired constant
`c14Corr`. -/
theorem tendsto_c14Robin_atTop {x₀ y₀ M₃ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hM₃ : 0 < M₃)
    (g q zd : ℝ) :
    Tendsto (fun α : ℝ ↦ c14Robin x₀ y₀ α g q zd M₃) atTop (nhds (c14Corr x₀ y₀ g q zd M₃)) := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦ (x₀ * y₀ / 2) * |g| *
    |-p.1 * (x₀ / 2 + 2 * p.2) +
      g * (-5 * x₀ ^ 3 / 24 - (7 * x₀ ^ 2 / 6) * p.2 - (2 * x₀) * p.2 ^ 2) +
      q * (x₀ ^ 2 / 3 + (3 * x₀ / 2) * p.2 + 2 * p.2 ^ 2) +
      zd * (x₀ / 2 + 2 * p.2)|
  have hΦ : Continuous Φ := by dsimp [Φ]; fun_prop
  have hlim := hΦ.continuousAt.tendsto.comp
    ((tendsto_bRobinOp_atTop x₀ g q zd M₃).prodMk_nhds tendsto_inv_alpha_zero)
  have hgoal : Φ (bop x₀ g q zd M₃, 0) = c14Corr x₀ y₀ g q zd M₃ := by
    rw [c14Corr_eq_c12_bop hx₀ hM₃]; dsimp [Φ]
    have hfac :
        -bop x₀ g q zd M₃ * (x₀ / 2 + 2 * 0) +
          g * (-5 * x₀ ^ 3 / 24 - (7 * x₀ ^ 2 / 6) * 0 - (2 * x₀) * 0 ^ 2) +
          q * (x₀ ^ 2 / 3 + (3 * x₀ / 2) * 0 + 2 * 0 ^ 2) + zd * (x₀ / 2 + 2 * 0) =
        x₀ * (-bop x₀ g q zd M₃ / 2 + q * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 + zd / 2) := by ring
    rw [hfac, abs_mul, abs_of_pos hx₀, c12_def]; ring
  rw [← hgoal]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  rw [(c14Robin_eq_c12RobinCorr_bRobinOp hx₀ hy₀ hα hM₃ g q zd).2, c12RobinCorr_def]
  dsimp [Φ]; congr 2; simp only [div_eq_mul_inv]; ring

/-- Convergence $\lim_{\alpha \to \infty} C_{15\alpha} = C_{15}$. -/
theorem tendsto_c15Robin_atTop (x₀ y₀ g M₃ : ℝ) :
    Tendsto (fun α : ℝ ↦ c15Robin x₀ y₀ α g M₃) atTop (nhds (c15 x₀ y₀ g M₃)) := by
  let E₁ := e1Temp x₀ M₃
  let P : ℝ → ℝ := fun s ↦ x₀ * |g| * Real.sqrt (x₀ * y₀ / 2) *
    Real.sqrt (2 * (1 + 4 * (s / x₀)) ^ 2 * (E₁ - 1 / 4) ^ 2 + 1 / 24)
  have hP0 : P 0 = c15 x₀ y₀ g M₃ := by
    dsimp [P, E₁]
    have h0 : 2 * (1 + 4 * ((0 : ℝ) / x₀)) ^ 2 * (e1Temp x₀ M₃ - 1 / 4) ^ 2 + 1 / 24 =
        2 * e1Temp x₀ M₃ ^ 2 - e1Temp x₀ M₃ + 1 / 6 := by ring
    rw [h0, c15_def]
  refine tendsto_cont_inv_alpha P (by dsimp [P]; fun_prop) hP0 fun α ↦ ?_
  rw [c15Robin_def]; dsimp only; rw [c15Robin_radicand_eq_sos]
  dsimp [P, E₁]; congr 2; simp only [div_eq_mul_inv]; ring

/-- Convergence $\lim_{\alpha \to \infty} C_{16\alpha} = C_{16}$ for `c16RobinCorr = c16Corr`. -/
theorem tendsto_c16RobinCorr_atTop (x₀ y₀ g : ℝ) :
    Tendsto (fun _ : ℝ ↦ c16RobinCorr x₀ y₀ g) atTop (nhds (c16Corr x₀ y₀ g)) := by
  rw [c16RobinCorr_def]; exact tendsto_const_nhds

/-! ### Convergence diagram and joint double convergence $(h, \alpha) \to (0, +\infty)$ -/

private theorem tendsto_zero_of_div_meshStep {x₀ c : ℝ} (hx₀ : 0 < x₀) {F : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ F n / meshStep x₀ n) atTop (nhds c)) :
    Tendsto F atTop (nhds 0) := by
  have hmul : Tendsto (fun n ↦ F n / meshStep x₀ n * meshStep x₀ n) atTop (nhds (c * 0)) :=
    hlim.mul (tendsto_meshStep_zero x₀)
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ (F n) (meshStep_pos hx₀ hn).ne'

private theorem tendsto_of_abs_sub_div_meshStep {x₀ L c : ℝ} (hx₀ : 0 < x₀) {a : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ |a n - L| / meshStep x₀ n) atTop (nhds c)) :
    Tendsto a atTop (nhds L) := by
  have habs := tendsto_zero_of_div_meshStep hx₀ hlim
  have hlow : Tendsto (fun n ↦ L - |a n - L|) atTop (nhds L) := by simpa using habs.const_sub L
  have hhigh : Tendsto (fun n ↦ L + |a n - L|) atTop (nhds L) := by simpa using habs.const_add L
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
    (fun n ↦ by linarith [neg_abs_le (a n - L)]) (fun n ↦ by linarith [le_abs_self (a n - L)])

private theorem tendsto_hNorm_const_shift_zero {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    {u : ℝ → ℝ × ℝ → ℝ} {c₀ : ℝ → ℝ} (hc₀ : Tendsto c₀ atTop (nhds 0))
    (hu : ∀ α p, u α p = c₀ α) :
    Tendsto (fun α ↦ hNorm x₀ y₀ (u α)) atTop (nhds 0) := by
  have hsq : Tendsto (fun α ↦ hNorm x₀ y₀ (u α) ^ 2) atTop (nhds 0) := by
    have hlim : Tendsto (fun α ↦ c₀ α ^ 2 * (x₀ * y₀)) atTop (nhds 0) := by
      simpa using (hc₀.pow 2).mul_const (x₀ * y₀)
    refine hlim.congr fun α ↦ ?_
    have hfn : u α = fun _ ↦ c₀ α := funext (hu α)
    rw [hfn, hNorm_sq_const hx₀.le hy₀]
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun α ↦ Real.sqrt_sq (hNorm_nonneg _ _ _)

/-- Mesh-refinement convergence $\lim_{n \to \infty} b_{op}^h = b_{op}$ along the top horizontal
edge $(P_3^h) \to (P_3)$ of the boundary temperature convergence diagram. -/
theorem tendsto_bhop_atTop {x₀ : ℝ} (hx₀ : 0 < x₀) (g q zd M₃ : ℝ) :
    Tendsto (fun n ↦ bhop x₀ n g q zd M₃) atTop (nhds (bop x₀ g q zd M₃)) :=
  tendsto_of_abs_sub_div_meshStep hx₀ (tendsto_abs_bhop_sub_bop_div_meshStep hx₀ g q zd M₃)

/-- Mesh-refinement optimal cost convergence $\lim_{n \to \infty} J_3^h(b_{op}^h) = J_3(b_{op})$
along $(P_3^h) \to (P_3)$. -/
theorem tendsto_discreteCostJ3_bhop_atTop {x₀ y₀ M₃ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hM₃ : 0 < M₃) (g q zd : ℝ) :
    Tendsto (fun n ↦ discreteCostJ3 x₀ y₀ n g q zd M₃ (bhop x₀ n g q zd M₃)) atTop
      (nhds (costJ3 x₀ y₀ g q zd M₃ (bop x₀ g q zd M₃))) :=
  tendsto_of_abs_sub_div_meshStep hx₀
    (tendsto_abs_discreteCostJ3_bhop_sub_costJ3_bop_div_meshStep hx₀ hy₀ hM₃ g q zd)

/-- Mesh-refinement optimal state convergence
$\lim_{n \to \infty} \|u^h_{b_{op}^h} - u_{b_{op}}\|_H = 0$ along $(P_3^h) \to (P_3)$. -/
theorem tendsto_hNorm_discreteState_bhop_sub_atTop {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (g q zd M₃ : ℝ) :
    Tendsto (fun n ↦ hNorm x₀ y₀ (fun p ↦ discreteState x₀ n g q (bhop x₀ n g q zd M₃) p -
        exactState x₀ g q (bop x₀ g q zd M₃) p)) atTop (nhds 0) :=
  tendsto_zero_of_div_meshStep hx₀
    (tendsto_hNorm_discreteState_bhop_sub_exactState_bop_div_meshStep hx₀ hy₀ g q zd M₃)

/-- Fixed-$\alpha$ mesh-refinement convergence
$\lim_{n \to \infty} b_{\alpha_{op}}^h = b_{\alpha_{op}}$ along the bottom horizontal edge
$(P_{3\alpha}^h) \to (P_{3\alpha})$ of the boundary temperature convergence diagram. -/
theorem tendsto_bRobinHop_atTop_nat {x₀ : ℝ} (hx₀ : 0 < x₀) (α g q zd M₃ : ℝ) :
    Tendsto (fun n ↦ bRobinHop x₀ n α g q zd M₃) atTop (nhds (bRobinOp x₀ α g q zd M₃)) :=
  tendsto_of_abs_sub_div_meshStep hx₀
    (tendsto_abs_bRobinHop_sub_bRobinOp_div_meshStep hx₀ α g q zd M₃)

/-- Fixed-$\alpha$ mesh-refinement optimal cost convergence
$\lim_{n \to \infty} J_{3\alpha}^h(b_{\alpha_{op}}^h) = J_{3\alpha}(b_{\alpha_{op}})$ along
$(P_{3\alpha}^h) \to (P_{3\alpha})$. -/
theorem tendsto_discreteCostJ3Robin_opt_atTop_nat {x₀ y₀ α M₃ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hα : 0 < α) (hM₃ : 0 < M₃) (g q zd : ℝ) :
    Tendsto (fun n ↦ discreteCostJ3Robin x₀ y₀ n α g q zd M₃ (bRobinHop x₀ n α g q zd M₃))
      atTop (nhds (costJ3Robin x₀ y₀ α g q zd M₃ (bRobinOp x₀ α g q zd M₃))) :=
  tendsto_of_abs_sub_div_meshStep hx₀
    (tendsto_abs_discreteCostJ3Robin_opt_sub_div_meshStep hx₀ hy₀ hα hM₃ g q zd)

/-- Fixed-$\alpha$ mesh-refinement optimal state convergence
$\lim_{n \to \infty} \|u^h_{\alpha, b_{\alpha_{op}}^h} - u_{\alpha, b_{\alpha_{op}}}\|_H = 0$ along
$(P_{3\alpha}^h) \to (P_{3\alpha})$. -/
theorem tendsto_hNorm_discreteRobinState_bRobinHop_sub_atTop_nat {x₀ y₀ α : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hα : 0 < α) (g q zd M₃ : ℝ) :
    Tendsto (fun n ↦ hNorm x₀ y₀
        (fun p ↦ discreteRobinState x₀ n α g q (bRobinHop x₀ n α g q zd M₃) p -
          exactRobinState x₀ α g q (bRobinOp x₀ α g q zd M₃) p)) atTop (nhds 0) :=
  tendsto_zero_of_div_meshStep hx₀
    (tendsto_hNorm_discreteRobinState_bRobinHop_sub_div_meshStep hx₀ hy₀ hα g q zd M₃)

/-- Fixed-mesh convergence $\lim_{\alpha \to \infty} b_{\alpha_{op}}^h = b_{op}^h$ along the left
vertical edge $(P_{3\alpha}^h) \to (P_3^h)$ of the boundary temperature convergence diagram. -/
theorem tendsto_bRobinHop_atTop_alpha (x₀ : ℝ) (n : ℕ) (g q zd M₃ : ℝ) :
    Tendsto (fun α : ℝ ↦ bRobinHop x₀ n α g q zd M₃) atTop
      (nhds (bhop x₀ n g q zd M₃)) := by
  let P : ℝ → ℝ := fun s ↦ bhop x₀ n g q zd M₃ - ((g * x₀ - q) / (1 + M₃ / x₀)) * s +
    (e1Temp x₀ M₃ * g * x₀ * meshStep x₀ n * (4 / x₀)) * s
  refine tendsto_cont_inv_alpha P (by dsimp [P]; fun_prop) (by dsimp [P]; ring) fun α ↦ ?_
  dsimp [P]; rw [bRobinHop_def, bRobinOp_def, bhop_def]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Continuous optimal cost convergence
$\lim_{\alpha \to \infty} J_{3\alpha}(b_{\alpha_{op}}) = J_3(b_{op})$ along the right vertical edge
$(P_{3\alpha}) \to (P_3)$ of the boundary temperature convergence diagram. -/
theorem tendsto_costJ3Robin_bRobinOp_atTop {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (g q zd M₃ : ℝ) :
    Tendsto (fun α : ℝ ↦ costJ3Robin x₀ y₀ α g q zd M₃ (bRobinOp x₀ α g q zd M₃)) atTop
      (nhds (costJ3 x₀ y₀ g q zd M₃ (bop x₀ g q zd M₃))) := by
  let ψ : ℝ × ℝ → ℝ := fun p ↦ (x₀ * y₀ / 2) *
    (q ^ 2 * x₀ ^ 2 * (1 / 3 + 0 / x₀ ^ 3) + q * x₀ * (-(5 / 12) * g * x₀ ^ 2 - (p.2 - zd)) +
      (2 / 15) * g ^ 2 * x₀ ^ 4 + (p.2 - zd) ^ 2 + (2 / 3) * g * x₀ ^ 2 * (p.2 - zd)) +
    (M₃ / 2) * (p.1 ^ 2 * y₀)
  have hψ : Continuous ψ := by dsimp [ψ]; fun_prop
  have hb := tendsto_bRobinOp_atTop x₀ g q zd M₃
  have hb' : Tendsto (fun α : ℝ ↦ bRobinOp x₀ α g q zd M₃ + (g * x₀ - q) * α⁻¹)
      atTop (nhds (bop x₀ g q zd M₃)) := by
    simpa using hb.add (tendsto_inv_alpha_zero.const_mul (g * x₀ - q))
  have hlim := hψ.continuousAt.tendsto.comp (hb.prodMk_nhds hb')
  have hgoal : ψ (bop x₀ g q zd M₃, bop x₀ g q zd M₃) =
      costJ3 x₀ y₀ g q zd M₃ (bop x₀ g q zd M₃) := by
    rw [costJ3_eq hx₀ hy₀]; dsimp [ψ]
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    field_simp; ring
  rw [← hgoal]
  refine hlim.congr fun α ↦ ?_
  rw [costJ3Robin_eq_costJ2_shift_add, costJ2_eq hx₀ hy₀, bNorm_sq_const hy₀]
  dsimp [ψ]; simp only [div_eq_mul_inv]

/-- Continuous optimal state $L^2(\Omega)$ convergence
$\lim_{\alpha \to \infty} \|u_{\alpha, b_{\alpha_{op}}} - u_{b_{op}}\|_H = 0$ along
$(P_{3\alpha}) \to (P_3)$. -/
theorem tendsto_hNorm_exactRobinState_bRobinOp_sub_atTop {x₀ y₀ : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (g q zd M₃ : ℝ) :
    Tendsto (fun α : ℝ ↦ hNorm x₀ y₀
        (fun pt ↦ exactRobinState x₀ α g q (bRobinOp x₀ α g q zd M₃) pt -
          exactState x₀ g q (bop x₀ g q zd M₃) pt))
      atTop (nhds 0) := by
  have hb := tendsto_bRobinOp_atTop x₀ g q zd M₃
  refine tendsto_hNorm_const_shift_zero hx₀ hy₀
    (c₀ := fun α ↦ (bRobinOp x₀ α g q zd M₃ - bop x₀ g q zd M₃) + (g * x₀ - q) * α⁻¹)
    (by
      simpa using ((hb.sub_const (bop x₀ g q zd M₃)).add
        (tendsto_inv_alpha_zero.const_mul (g * x₀ - q))))
    fun α pt ↦ ?_
  rw [exactRobinState_def, exactState_def, div_eq_mul_inv]; ring

/-- Fixed-mesh discrete optimal cost convergence
$\lim_{\alpha \to \infty} J_{3\alpha}^h(b_{\alpha_{op}}^h) = J_3^h(b_{op}^h)$ along
$(P_{3\alpha}^h) \to (P_3^h)$. -/
theorem tendsto_discreteCostJ3Robin_opt_atTop_alpha {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hn : 0 < n) (g q zd M₃ : ℝ) :
    Tendsto (fun α : ℝ ↦
        discreteCostJ3Robin x₀ y₀ n α g q zd M₃ (bRobinHop x₀ n α g q zd M₃))
      atTop (nhds (discreteCostJ3 x₀ y₀ n g q zd M₃ (bhop x₀ n g q zd M₃))) := by
  set h := meshStep x₀ n
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ (x₀ * y₀ / 2) *
    (q ^ 2 * x₀ ^ 2 * (1 / 3 + 0 / x₀ ^ 3) + q * x₀ * (-(5 / 12) * g * x₀ ^ 2 - (p.2 - zd)) +
      (2 / 15) * g ^ 2 * x₀ ^ 4 + (p.2 - zd) ^ 2 + (2 / 3) * g * x₀ ^ 2 * (p.2 - zd) +
      h * g * x₀ * ((1 / 3) * q * x₀ - (5 / 24) * g * x₀ ^ 2 - (1 / 2) * (p.2 - zd)) +
      h ^ 2 * g * ((1 / 36) * x₀ ^ 2 * g - (1 / 6) * (p.2 - zd) + (1 / 12) * q * x₀) +
      (1 / 24) * h ^ 3 * g ^ 2 * x₀ + (1 / 180) * h ^ 4 * g ^ 2) + (M₃ / 2) * (p.1 ^ 2 * y₀)
  have hΨ : Continuous Ψ := by dsimp [Ψ]; fun_prop
  have hbh := tendsto_bRobinHop_atTop_alpha x₀ n g q zd M₃
  have hb' : Tendsto (fun α : ℝ ↦
      bRobinHop x₀ n α g q zd M₃ + (g * x₀ - q - g * h) * α⁻¹) atTop
      (nhds (bhop x₀ n g q zd M₃)) := by
    simpa using hbh.add (tendsto_inv_alpha_zero.const_mul (g * x₀ - q - g * h))
  have hlim := hΨ.continuousAt.tendsto.comp (hbh.prodMk_nhds hb')
  have hgoal : Ψ (bhop x₀ n g q zd M₃, bhop x₀ n g q zd M₃) =
      discreteCostJ3 x₀ y₀ n g q zd M₃ (bhop x₀ n g q zd M₃) := by
    rw [discreteCostJ3_eq hx₀ hy₀ hn, costJ3_eq hx₀ hy₀]; dsimp [Ψ, h]
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    field_simp; ring
  rw [← hgoal]
  refine hlim.congr fun α ↦ ?_
  rw [discreteCostJ3Robin_eq_discreteCostJ2_shift_add, discreteCostJ2_eq hx₀ hy₀ hn,
    costJ2_eq hx₀ hy₀, bNorm_sq_const hy₀]
  dsimp [Ψ, h]; simp only [div_eq_mul_inv]; ring

/-- Fixed-mesh discrete optimal state $L^2(\Omega)$ convergence
$\lim_{\alpha \to \infty} \|u^h_{\alpha, b_{\alpha_{op}}^h} - u^h_{b_{op}^h}\|_H = 0$ along
$(P_{3\alpha}^h) \to (P_3^h)$. -/
theorem tendsto_hNorm_discreteRobinState_bRobinHop_sub_atTop_alpha {x₀ y₀ : ℝ} {n : ℕ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (g q zd M₃ : ℝ) :
    Tendsto (fun α : ℝ ↦ hNorm x₀ y₀
        (fun pt ↦ discreteRobinState x₀ n α g q (bRobinHop x₀ n α g q zd M₃) pt -
          discreteState x₀ n g q (bhop x₀ n g q zd M₃) pt))
      atTop (nhds 0) := by
  have hbh := tendsto_bRobinHop_atTop_alpha x₀ n g q zd M₃
  refine tendsto_hNorm_const_shift_zero hx₀ hy₀
    (c₀ := fun α ↦ (bRobinHop x₀ n α g q zd M₃ - bhop x₀ n g q zd M₃) +
      (g * x₀ - q - g * meshStep x₀ n) * α⁻¹)
    (by
      simpa using ((hbh.sub_const (bhop x₀ n g q zd M₃)).add
        (tendsto_inv_alpha_zero.const_mul (g * x₀ - q - g * meshStep x₀ n))))
    fun α pt ↦ ?_
  rw [discreteRobinState_def, discreteState_def]; simp only [div_eq_mul_inv]; ring

/-- Joint double convergence $\lim_{(n, \alpha) \to (\infty, +\infty)} b_{\alpha_{op}}^h = b_{op}$
of the discrete Robin optimal boundary temperature to the continuous Dirichlet optimal boundary
temperature along `Filter.atTop ×ˢ Filter.atTop`. -/
theorem tendsto_bRobinHop_prod_atTop (x₀ g q zd M₃ : ℝ) :
    Tendsto (fun p : ℕ × ℝ ↦ bRobinHop x₀ p.1 p.2 g q zd M₃)
      (atTop ×ˢ atTop) (nhds (bop x₀ g q zd M₃)) := by
  have hh : Tendsto (fun p : ℕ × ℝ ↦ meshStep x₀ p.1) (atTop ×ˢ atTop) (nhds 0) :=
    (tendsto_meshStep_zero x₀).comp tendsto_fst
  have hinv : Tendsto (fun p : ℕ × ℝ ↦ p.2⁻¹) (atTop ×ˢ atTop) (nhds 0) :=
    tendsto_inv_alpha_zero.comp tendsto_snd
  have hbα : Tendsto (fun p : ℕ × ℝ ↦ bRobinOp x₀ p.2 g q zd M₃)
      (atTop ×ˢ atTop) (nhds (bop x₀ g q zd M₃)) :=
    (tendsto_bRobinOp_atTop x₀ g q zd M₃).comp tendsto_snd
  have hfac : Tendsto (fun p : ℕ × ℝ ↦ 1 + (4 * x₀⁻¹) * p.2⁻¹ + (3 * x₀)⁻¹ * meshStep x₀ p.1)
      (atTop ×ˢ atTop) (nhds 1) := by
    simpa using ((hinv.const_mul (4 * x₀⁻¹)).const_add (1 : ℝ)).add (hh.const_mul (3 * x₀)⁻¹)
  have hpert : Tendsto
      (fun p : ℕ × ℝ ↦ e1Temp x₀ M₃ * g * x₀ * meshStep x₀ p.1 *
        (1 + (4 * x₀⁻¹) * p.2⁻¹ + (3 * x₀)⁻¹ * meshStep x₀ p.1))
      (atTop ×ˢ atTop) (nhds 0) := by
    simpa using (hh.const_mul (e1Temp x₀ M₃ * g * x₀)).mul hfac
  have hsum : Tendsto
      (fun p : ℕ × ℝ ↦ bRobinOp x₀ p.2 g q zd M₃ +
        e1Temp x₀ M₃ * g * x₀ * meshStep x₀ p.1 *
          (1 + (4 * x₀⁻¹) * p.2⁻¹ + (3 * x₀)⁻¹ * meshStep x₀ p.1))
      (atTop ×ˢ atTop) (nhds (bop x₀ g q zd M₃)) := by
    simpa using hbα.add hpert
  refine hsum.congr fun p ↦ ?_
  rw [bRobinHop_def]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Joint double convergence
$\lim_{(n, \alpha) \to (\infty, +\infty)} J_{3\alpha}^h(b_{\alpha_{op}}^h) = J_3(b_{op})$ of the
discrete Robin optimal cost to the continuous Dirichlet optimal cost along
`Filter.atTop ×ˢ Filter.atTop`. -/
theorem tendsto_discreteCostJ3Robin_opt_prod_atTop {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (g q zd M₃ : ℝ) :
    Tendsto
      (fun p : ℕ × ℝ ↦
        discreteCostJ3Robin x₀ y₀ p.1 p.2 g q zd M₃ (bRobinHop x₀ p.1 p.2 g q zd M₃))
      (atTop ×ˢ atTop) (nhds (costJ3 x₀ y₀ g q zd M₃ (bop x₀ g q zd M₃))) := by
  let Ξ : (ℝ × ℝ) × ℝ → ℝ := fun s ↦
    let b := s.1.1; let b' := s.1.2; let h := s.2
    (x₀ * y₀ / 2) *
      (q ^ 2 * x₀ ^ 2 * (1 / 3 + 0 / x₀ ^ 3) + q * x₀ * (-(5 / 12) * g * x₀ ^ 2 - (b' - zd)) +
        (2 / 15) * g ^ 2 * x₀ ^ 4 + (b' - zd) ^ 2 + (2 / 3) * g * x₀ ^ 2 * (b' - zd) +
        h * g * x₀ * ((1 / 3) * q * x₀ - (5 / 24) * g * x₀ ^ 2 - (1 / 2) * (b' - zd)) +
        h ^ 2 * g * ((1 / 36) * x₀ ^ 2 * g - (1 / 6) * (b' - zd) + (1 / 12) * q * x₀) +
        (1 / 24) * h ^ 3 * g ^ 2 * x₀ + (1 / 180) * h ^ 4 * g ^ 2) + (M₃ / 2) * (b ^ 2 * y₀)
  have hΞ : Continuous Ξ := by dsimp [Ξ]; fun_prop
  have hh : Tendsto (fun p : ℕ × ℝ ↦ meshStep x₀ p.1) (atTop ×ˢ atTop) (nhds 0) :=
    (tendsto_meshStep_zero x₀).comp tendsto_fst
  have hinv : Tendsto (fun p : ℕ × ℝ ↦ p.2⁻¹) (atTop ×ˢ atTop) (nhds 0) :=
    tendsto_inv_alpha_zero.comp tendsto_snd
  have hb := tendsto_bRobinHop_prod_atTop x₀ g q zd M₃
  have hb' : Tendsto (fun p : ℕ × ℝ ↦
      bRobinHop x₀ p.1 p.2 g q zd M₃ + (g * x₀ - q) * p.2⁻¹ -
        (g * meshStep x₀ p.1) * p.2⁻¹)
      (atTop ×ˢ atTop) (nhds (bop x₀ g q zd M₃)) := by
    have h1 : Tendsto (fun p : ℕ × ℝ ↦ (g * x₀ - q) * p.2⁻¹) (atTop ×ˢ atTop) (nhds 0) := by
      simpa using hinv.const_mul (g * x₀ - q)
    have h2 : Tendsto (fun p : ℕ × ℝ ↦ (g * meshStep x₀ p.1) * p.2⁻¹)
        (atTop ×ˢ atTop) (nhds 0) := by simpa using (hh.const_mul g).mul hinv
    simpa using (hb.add h1).sub h2
  have hlim := hΞ.continuousAt.tendsto.comp ((hb.prodMk_nhds hb').prodMk_nhds hh)
  have hgoal : Ξ ((bop x₀ g q zd M₃, bop x₀ g q zd M₃), 0) =
      costJ3 x₀ y₀ g q zd M₃ (bop x₀ g q zd M₃) := by
    rw [costJ3_eq hx₀ hy₀]; dsimp [Ξ]
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    field_simp; ring
  rw [← hgoal]
  refine hlim.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0)] with p hp1
  rw [discreteCostJ3Robin_eq_discreteCostJ2_shift_add, discreteCostJ2_eq hx₀ hy₀ hp1,
    costJ2_eq hx₀ hy₀, bNorm_sq_const hy₀]
  dsimp [Ξ]; simp only [div_eq_mul_inv]; ring

/-- Joint double convergence
$\lim_{(n, \alpha) \to (\infty, +\infty)} \|u^h_{\alpha, b_{\alpha_{op}}^h} - u_{b_{op}}\|_H = 0$
of the discrete Robin optimal state to the continuous Dirichlet optimal state in $L^2(\Omega)$
along `Filter.atTop ×ˢ Filter.atTop`. -/
theorem tendsto_hNorm_discreteRobinState_bRobinHop_sub_exactState_bop_prod_atTop {x₀ y₀ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (g q zd M₃ : ℝ) :
    Tendsto
      (fun p : ℕ × ℝ ↦ hNorm x₀ y₀
        (fun pt ↦ discreteRobinState x₀ p.1 p.2 g q (bRobinHop x₀ p.1 p.2 g q zd M₃) pt -
          exactState x₀ g q (bop x₀ g q zd M₃) pt))
      (atTop ×ˢ atTop) (nhds 0) := by
  let Ωpoly : ℝ × ℝ → ℝ := fun s ↦
    let d := s.1; let h := s.2
    x₀ * y₀ *
      (d ^ 2 - d * ((1 / 2) * g * x₀ * h + (1 / 6) * g * h ^ 2) +
        g ^ 2 * h ^ 2 * ((1 / 12) * x₀ ^ 2 + (1 / 24) * x₀ * h + (1 / 120) * h ^ 2))
  have hΩ : Continuous Ωpoly := by dsimp [Ωpoly]; fun_prop
  have hh : Tendsto (fun p : ℕ × ℝ ↦ meshStep x₀ p.1) (atTop ×ˢ atTop) (nhds 0) :=
    (tendsto_meshStep_zero x₀).comp tendsto_fst
  have hinv : Tendsto (fun p : ℕ × ℝ ↦ p.2⁻¹) (atTop ×ˢ atTop) (nhds 0) :=
    tendsto_inv_alpha_zero.comp tendsto_snd
  have hb := tendsto_bRobinHop_prod_atTop x₀ g q zd M₃
  have hd : Tendsto (fun p : ℕ × ℝ ↦
      (bRobinHop x₀ p.1 p.2 g q zd M₃ - bop x₀ g q zd M₃) +
        (g * x₀ - q) * p.2⁻¹ - (g * meshStep x₀ p.1) * p.2⁻¹)
      (atTop ×ˢ atTop) (nhds 0) := by
    have h0 : Tendsto (fun p : ℕ × ℝ ↦ bRobinHop x₀ p.1 p.2 g q zd M₃ - bop x₀ g q zd M₃)
        (atTop ×ˢ atTop) (nhds 0) := by simpa using hb.sub_const (bop x₀ g q zd M₃)
    have h1 : Tendsto (fun p : ℕ × ℝ ↦ (g * x₀ - q) * p.2⁻¹) (atTop ×ˢ atTop) (nhds 0) := by
      simpa using hinv.const_mul (g * x₀ - q)
    have h2 : Tendsto (fun p : ℕ × ℝ ↦ (g * meshStep x₀ p.1) * p.2⁻¹)
        (atTop ×ˢ atTop) (nhds 0) := by simpa using (hh.const_mul g).mul hinv
    simpa using (h0.add h1).sub h2
  have hsq : Tendsto (fun p : ℕ × ℝ ↦ hNorm x₀ y₀
      (fun pt ↦ discreteRobinState x₀ p.1 p.2 g q (bRobinHop x₀ p.1 p.2 g q zd M₃) pt -
        exactState x₀ g q (bop x₀ g q zd M₃) pt) ^ 2) (atTop ×ˢ atTop) (nhds 0) := by
    have hlim : Tendsto (Ωpoly ∘ fun p : ℕ × ℝ ↦
        ((bRobinHop x₀ p.1 p.2 g q zd M₃ - bop x₀ g q zd M₃) +
            (g * x₀ - q) * p.2⁻¹ - (g * meshStep x₀ p.1) * p.2⁻¹,
          meshStep x₀ p.1)) (atTop ×ˢ atTop) (nhds 0) := by
      simpa [Ωpoly] using hΩ.continuousAt.tendsto.comp (hd.prodMk_nhds hh)
    refine hlim.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0)] with p hp1
    let d := (bRobinHop x₀ p.1 p.2 g q zd M₃ - bop x₀ g q zd M₃) +
      (g * x₀ - q) * p.2⁻¹ - (g * meshStep x₀ p.1) * p.2⁻¹
    have hfun : (fun pt ↦ discreteRobinState x₀ p.1 p.2 g q
          (bRobinHop x₀ p.1 p.2 g q zd M₃) pt - exactState x₀ g q (bop x₀ g q zd M₃) pt) =
        (fun pt ↦ discreteState x₀ p.1 g q (bop x₀ g q zd M₃) pt -
          exactState x₀ g q (bop x₀ g q zd M₃) pt + d) := by
      ext pt
      rw [discreteRobinState_def, discreteState_def, exactState_def]
      dsimp [d]; simp only [div_eq_mul_inv]; ring
    rw [hfun, hNorm_sq_discreteState_sub_exactState_add hx₀ hy₀ hp1]
    dsimp [Ωpoly, d]; ring
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun p ↦ Real.sqrt_sq (hNorm_nonneg _ _ _)

end Papers.arxiv_2603_11313
