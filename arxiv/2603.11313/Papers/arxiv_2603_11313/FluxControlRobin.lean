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
public import Papers.arxiv_2603_11313.FluxControl
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Boundary Flux Optimal Control: Robin Problem $(P_{2\alpha})$ and Discretization $(P_{2\alpha}^h)$

This module formalizes Subsection 4.2 of `arXiv:2603.11313v1`: the continuous boundary heat flux
optimal control problem $(P_{2\alpha})$ associated with the convective Robin elliptic system
$(S_\alpha)$, its finite-difference discrete counterpart $(P_{2\alpha}^h)$ associated with
$(S_\alpha^h)$, the explicit quadratic representations of $J_{2\alpha}(q)$ and $J_{2\alpha}^h(q)$,
unique global optimality of $q_{\alpha_{op}}$ and $q_{\alpha_{op}}^h$, the first-order asymptotic
rates $C_{7\alpha}, \dots, C_{11\alpha}$ as $h \to 0$, their convergence $C_{i\alpha} \to C_i$ as
$\alpha \to \infty$, and the full commutative convergence diagram including joint double convergence
as $(n, \alpha) \to (\infty, +\infty)$.

## Main declarations

* `Papers.arxiv_2603_11313.d1Robin`..`d6Robin`, `costJ2Robin_eq`, `discreteCostJ2Robin_eq`:
  explicit polynomial representations of $J_{2\alpha}(q)$ and $J_{2\alpha}^h(q)$.
* `Papers.arxiv_2603_11313.qRobinOp`, `costJ2Robin_unique_minimizer`,
  `tendsto_costJ2Robin_atTop`, `tendsto_qRobinOp_atTop`: continuous Robin optimal flux and its
  $\alpha \to \infty$ limit to $(P_2)$.
* `Papers.arxiv_2603_11313.b1FluxRobin`, `b2FluxRobinStated`, `b2FluxRobinCorr`,
  `qRobinHopStated`, `qRobinHopCorr`, `discreteCostJ2Robin_unique_minimizer`,
  `discreteCostJ2Robin_qRobinHopCorr_lt_stated`: repaired and stated discrete optimal controls,
  unique global optimality of `qRobinHopCorr`, and strict suboptimality counterexample for
  `qRobinHopStated`.
* `Papers.arxiv_2603_11313.c7Robin`..`c11Robin`,
  `tendsto_c7Robin_atTop`..`tendsto_c11Robin_atTop`: first-order error constants and their
  $\alpha \to \infty$ limits to $C_7, \dots, C_{11}$.
* `Papers.arxiv_2603_11313.tendsto_qhop_atTop`, `tendsto_qRobinHopCorr_atTop_nat`,
  `tendsto_qRobinHopCorr_atTop_alpha`, `tendsto_qRobinHopCorr_prod_atTop`,
  `tendsto_discreteCostJ2Robin_opt_prod_atTop`,
  `tendsto_hNorm_discreteRobinState_opt_sub_exactState_qop_prod_atTop`: all single-parameter edges
  and the joint double convergence $(n, \alpha) \to (\infty, +\infty)$ along
  `Filter.atTop ×ˢ Filter.atTop`.

## Source correspondence

* `arXiv:2603.11313v1`, Subsection 4.2: Equations (60)–(71), Lemma 12, Lemma 13, Lemma 14, and
  Remarks 6–8 concluding Section 4.

## Formalization notes

In `arXiv:2603.11313v1`, Subsection 4.2, Equation (66) (Lemma 13(a)) displays
$B_{2\alpha} = (1 - 2 / (\alpha x_0))(D_{1\alpha} + M_2 / x_0^3)^{-1}$, whereas factoring
$-g h^2 / (24 x_0)$ out of the unfactored minimizer formula
$-g h^2 (x_0 / 12 + 1 / (6\alpha)) / (2 x_0^2 (D_{1\alpha} + M_2 / x_0^3))$ derived in the proof
yields the plus sign $B_{2\alpha} = (1 + 2 / (\alpha x_0))(D_{1\alpha} + M_2 / x_0^3)^{-1}$
(`b2FluxRobinCorr`, `qRobinHopCorr`). Both expressions are formalized here, and
`discreteCostJ2Robin_qRobinHopCorr_lt_stated` exhibits a concrete strictly positive parameter
instance where `qRobinHopCorr` achieves strictly smaller discrete cost than `qRobinHopStated`.
-/

public section

namespace Papers.arxiv_2603_11313

open Filter MeasureTheory Set

/-! ### Robin cost coefficients, continuous problem $(P_{2\alpha})$, and $\alpha \to \infty$ -/

/-- Coefficient $D_{1\alpha} = \frac{1}{3} + \frac{1}{\alpha x_0} + \frac{1}{\alpha^2 x_0^2}$ in the
explicit representation of $J_{2\alpha}(q)$. -/
@[nolint defsWithUnderscore] noncomputable def d1Robin (x₀ α : ℝ) : ℝ :=
  1 / 3 + 1 / (α * x₀) + 1 / (α ^ 2 * x₀ ^ 2)

theorem d1Robin_def (x₀ α : ℝ) :
    d1Robin x₀ α = 1 / 3 + 1 / (α * x₀) + 1 / (α ^ 2 * x₀ ^ 2) := by rfl

/-- Coefficient $D_{2\alpha} = -\frac{5}{12} - \frac{5}{3 \alpha x_0} - \frac{2}{\alpha^2 x_0^2}$ in
the explicit representation of $J_{2\alpha}(q)$. -/
@[nolint defsWithUnderscore] noncomputable def d2Robin (x₀ α : ℝ) : ℝ :=
  -(5 / 12) - 5 / (3 * α * x₀) - 2 / (α ^ 2 * x₀ ^ 2)

theorem d2Robin_def (x₀ α : ℝ) :
    d2Robin x₀ α = -(5 / 12) - 5 / (3 * α * x₀) - 2 / (α ^ 2 * x₀ ^ 2) := by rfl

/-- Coefficient $D_{3\alpha} = -1 - \frac{2}{\alpha x_0}$ in $J_{2\alpha}(q)$. -/
@[nolint defsWithUnderscore] noncomputable def d3Robin (x₀ α : ℝ) : ℝ :=
  -1 - 2 / (α * x₀)

theorem d3Robin_def (x₀ α : ℝ) : d3Robin x₀ α = -1 - 2 / (α * x₀) := by rfl

/-- Coefficient $D_{4\alpha} = \frac{2}{15} + \frac{2}{3 \alpha x_0} + \frac{1}{\alpha^2 x_0^2}$ in
$J_{2\alpha}(q)$. -/
@[nolint defsWithUnderscore] noncomputable def d4Robin (x₀ α : ℝ) : ℝ :=
  2 / 15 + 2 / (3 * α * x₀) + 1 / (α ^ 2 * x₀ ^ 2)

theorem d4Robin_def (x₀ α : ℝ) :
    d4Robin x₀ α = 2 / 15 + 2 / (3 * α * x₀) + 1 / (α ^ 2 * x₀ ^ 2) := by rfl

/-- Constant coefficient $D_{5\alpha} = 1$ multiplying $(b - z_d)^2$ in $J_{2\alpha}(q)$. -/
@[nolint defsWithUnderscore] def d5Robin : ℝ := 1

theorem d5Robin_def : d5Robin = 1 := by rfl

/-- Coefficient $D_{6\alpha} = \frac{2}{3} + \frac{2}{\alpha x_0}$ in $J_{2\alpha}(q)$. -/
@[nolint defsWithUnderscore] noncomputable def d6Robin (x₀ α : ℝ) : ℝ :=
  2 / 3 + 2 / (α * x₀)

theorem d6Robin_def (x₀ α : ℝ) : d6Robin x₀ α = 2 / 3 + 2 / (α * x₀) := by rfl

private theorem costJ2Robin_eq_costJ2_shift (x₀ y₀ α g b zd M₂ q : ℝ) :
    costJ2Robin x₀ y₀ α g b zd M₂ q =
      costJ2 x₀ y₀ g (b + (g * x₀ - q) / α) zd M₂ q := by
  have hfun : (fun p ↦ exactRobinState x₀ α g q b p - zd) =
      (fun p ↦ exactState x₀ g q (b + (g * x₀ - q) / α) p - zd) := by
    ext p; rw [exactRobinState_def, exactState_def]; ring
  rw [costJ2Robin_def, costJ2_def, hfun]

private theorem discreteCostJ2Robin_eq_discreteCostJ2_shift (x₀ y₀ : ℝ) (n : ℕ)
    (α g b zd M₂ q : ℝ) :
    discreteCostJ2Robin x₀ y₀ n α g b zd M₂ q =
      discreteCostJ2 x₀ y₀ n g (b + (g * x₀ - q) / α - (g * meshStep x₀ n) / α) zd M₂ q := by
  have hfun : (fun p ↦ discreteRobinState x₀ n α g q b p - zd) =
      (fun p ↦
        discreteState x₀ n g q (b + (g * x₀ - q) / α - (g * meshStep x₀ n) / α) p - zd) := by
    ext p; rw [discreteRobinState_def, discreteState_def]; ring
  rw [discreteCostJ2Robin_def, discreteCostJ2_def, hfun]

private theorem tendsto_inv_alpha_zero : Tendsto (fun α : ℝ ↦ α⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero

private theorem tendsto_cont_inv_alpha {F : ℝ → ℝ} {y : ℝ} (P : ℝ → ℝ)
    (hP : ContinuousAt P 0) (hP0 : P 0 = y) (hF : ∀ α : ℝ, F α = P α⁻¹) :
    Tendsto F atTop (nhds y) := by
  rw [← hP0]
  exact (hP.tendsto.comp tendsto_inv_alpha_zero).congr fun α ↦ (hF α).symm

/-- Explicit quadratic evaluation of the continuous Robin boundary flux cost functional
$J_{2\alpha}(q)$. -/
theorem costJ2Robin_eq {x₀ y₀ α : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hα : 0 < α)
    (g b zd M₂ q : ℝ) :
    costJ2Robin x₀ y₀ α g b zd M₂ q =
      (x₀ * y₀ / 2) *
        (q ^ 2 * x₀ ^ 2 * (d1Robin x₀ α + M₂ / x₀ ^ 3) +
          q * x₀ * (d2Robin x₀ α * g * x₀ ^ 2 + d3Robin x₀ α * (b - zd)) +
          d4Robin x₀ α * g ^ 2 * x₀ ^ 4 + d5Robin * (b - zd) ^ 2 +
          d6Robin x₀ α * g * x₀ ^ 2 * (b - zd)) := by
  rw [costJ2Robin_eq_costJ2_shift, costJ2_eq hx₀ hy₀, d1Robin_def, d2Robin_def, d3Robin_def,
    d4Robin_def, d5Robin_def, d6Robin_def]
  have hx₀0 : x₀ ≠ 0 := hx₀.ne'
  have hα0 : α ≠ 0 := hα.ne'
  field_simp; ring

/-- Continuous optimal boundary heat flux
$q_{\alpha_{op}} = -(D_{2\alpha} g x_0^2 + D_{3\alpha}(b - z_d)) /
  (2 x_0 (D_{1\alpha} + M_2 / x_0^3))$ for problem $(P_{2\alpha})$. -/
@[nolint defsWithUnderscore] noncomputable def qRobinOp (x₀ α g b zd M₂ : ℝ) : ℝ :=
  -(d2Robin x₀ α * g * x₀ ^ 2 + d3Robin x₀ α * (b - zd)) /
    (2 * x₀ * (d1Robin x₀ α + M₂ / x₀ ^ 3))

theorem qRobinOp_def (x₀ α g b zd M₂ : ℝ) :
    qRobinOp x₀ α g b zd M₂ =
      -(d2Robin x₀ α * g * x₀ ^ 2 + d3Robin x₀ α * (b - zd)) /
        (2 * x₀ * (d1Robin x₀ α + M₂ / x₀ ^ 3)) := by rfl

/-- Unique global optimality of $q_{\alpha_{op}}$ for the continuous Robin cost functional
$J_{2\alpha}$ over $\mathbb{R}$. -/
theorem costJ2Robin_unique_minimizer {x₀ y₀ α M₂ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hα : 0 < α) (hM₂ : 0 < M₂) (g b zd : ℝ) :
    IsLeast (range (costJ2Robin x₀ y₀ α g b zd M₂))
        (costJ2Robin x₀ y₀ α g b zd M₂ (qRobinOp x₀ α g b zd M₂)) ∧
      ∀ q, costJ2Robin x₀ y₀ α g b zd M₂ (qRobinOp x₀ α g b zd M₂) ≤
          costJ2Robin x₀ y₀ α g b zd M₂ q ∧
        (costJ2Robin x₀ y₀ α g b zd M₂ q =
            costJ2Robin x₀ y₀ α g b zd M₂ (qRobinOp x₀ α g b zd M₂) ↔
          q = qRobinOp x₀ α g b zd M₂) := by
  have hd1 : 0 < d1Robin x₀ α := by rw [d1Robin_def]; positivity
  let A := (x₀ * y₀ / 2) * (x₀ ^ 2 * (d1Robin x₀ α + M₂ / x₀ ^ 3))
  let B := (x₀ * y₀ / 2) * (x₀ * (d2Robin x₀ α * g * x₀ ^ 2 + d3Robin x₀ α * (b - zd)))
  let C := (x₀ * y₀ / 2) *
    (d4Robin x₀ α * g ^ 2 * x₀ ^ 4 + d5Robin * (b - zd) ^ 2 +
      d6Robin x₀ α * g * x₀ ^ 2 * (b - zd))
  have hA : 0 < A := by dsimp [A]; positivity
  refine quadratic_unique_minimizer (B := B) (C := C) hA (fun q ↦ ?_) ?_
  · rw [costJ2Robin_eq hx₀ hy₀.le hα]; dsimp [A, B, C]; ring
  · rw [qRobinOp_def]; dsimp [A, B]
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    have hy₀0 : y₀ ≠ 0 := hy₀.ne'
    have hden : d1Robin x₀ α + M₂ / x₀ ^ 3 ≠ 0 := by positivity
    field_simp

/-- Explicit formula for the continuous optimal Robin state $u_{\alpha, q_{\alpha_{op}}}(x, y)$. -/
theorem exactRobinState_qRobinOp_apply (x₀ α g b zd M₂ x y : ℝ) :
    exactRobinState x₀ α g (qRobinOp x₀ α g b zd M₂) b (x, y) =
      -(1 / 2) * g * x ^ 2 + (g * x₀ - qRobinOp x₀ α g b zd M₂) * x +
        (g * x₀ - qRobinOp x₀ α g b zd M₂) / α + b :=
  exactRobinState_apply x₀ α g (qRobinOp x₀ α g b zd M₂) b x y

/-- Pointwise convergence $\lim_{\alpha \to \infty} J_{2\alpha}(q) = J_2(q)$ for every constant
boundary flux $q \in \mathbb{R}$. -/
theorem tendsto_costJ2Robin_atTop {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (g b zd M₂ q : ℝ) :
    Tendsto (fun α : ℝ ↦ costJ2Robin x₀ y₀ α g b zd M₂ q) atTop
      (nhds (costJ2 x₀ y₀ g b zd M₂ q)) := by
  let P : ℝ → ℝ := fun s ↦
    let b' := b + (g * x₀ - q) * s
    (x₀ * y₀ / 2) *
      (q ^ 2 * x₀ ^ 2 * (1 / 3 + M₂ / x₀ ^ 3) + q * x₀ * (-(5 / 12) * g * x₀ ^ 2 - (b' - zd)) +
        (2 / 15) * g ^ 2 * x₀ ^ 4 + (b' - zd) ^ 2 + (2 / 3) * g * x₀ ^ 2 * (b' - zd))
  refine tendsto_cont_inv_alpha P (by dsimp [P]; fun_prop)
    (by rw [costJ2_eq hx₀ hy₀]; dsimp [P]; ring) fun α ↦ ?_
  rw [costJ2Robin_eq_costJ2_shift, costJ2_eq hx₀ hy₀]; dsimp [P]; simp only [div_eq_mul_inv]

/-- Convergence $\lim_{\alpha \to \infty} q_{\alpha_{op}} = q_{op}$ of the continuous Robin optimal
control to the Dirichlet optimal control. -/
theorem tendsto_qRobinOp_atTop {x₀ M₂ : ℝ} (hx₀ : 0 < x₀) (hM₂ : 0 < M₂) (g b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ qRobinOp x₀ α g b zd M₂) atTop (nhds (qop x₀ g b zd M₂)) := by
  let P : ℝ → ℝ := fun s ↦
    -((-(5 / 12) - (5 / 3) * (s / x₀) - 2 * (s / x₀) ^ 2) * g * x₀ ^ 2 +
        (-1 - 2 * (s / x₀)) * (b - zd)) /
      (2 * x₀ * ((1 / 3 + s / x₀ + (s / x₀) ^ 2) + M₂ / x₀ ^ 3))
  have hden0 : 2 * x₀ * ((1 / 3 + 0 / x₀ + (0 / x₀) ^ 2) + M₂ / x₀ ^ 3) ≠ 0 := by positivity
  refine tendsto_cont_inv_alpha P (by dsimp [P]; fun_prop (disch := exact hden0))
    (by rw [qop_def]; dsimp [P]; ring) fun α ↦ ?_
  rw [qRobinOp_def, d1Robin_def, d2Robin_def, d3Robin_def]; dsimp [P]
  simp only [div_eq_mul_inv]; ring

/-! ### Discrete Robin problem $(P_{2\alpha}^h)$, cost rate, and the $B_{2\alpha}$ discrepancy -/

/-- Explicit polynomial representation of the discrete Robin boundary flux cost functional
$J_{2\alpha}^h(q)$ as a perturbation of $J_{2\alpha}(q)$ in powers of $h = x_0 / n$. -/
theorem discreteCostJ2Robin_eq {x₀ y₀ α : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hα : 0 < α) (hn : 0 < n) (g b zd M₂ q : ℝ) :
    discreteCostJ2Robin x₀ y₀ n α g b zd M₂ q =
      let h := meshStep x₀ n
      costJ2Robin x₀ y₀ α g b zd M₂ q +
        (1 / 2) * x₀ * y₀ * g * h *
          (q * x₀ ^ 2 / 3 - 5 * g * x₀ ^ 3 / 24 - (b - zd) * x₀ / 2 +
            3 * x₀ * q / (2 * α) - 7 * g * x₀ ^ 2 / (6 * α) -
            2 * (b - zd) / α + 2 * (q - g * x₀) / α ^ 2 +
            h * (x₀ ^ 2 * g / 36 - (b - zd) / 6 + q * x₀ / 12 +
              (2 * g * x₀ + q) / (6 * α) + g / α ^ 2) +
            h ^ 2 * g * (x₀ / 24 + 1 / (6 * α)) + (1 / 180) * g * h ^ 3) := by
  rw [discreteCostJ2Robin_eq_discreteCostJ2_shift, discreteCostJ2_eq hx₀ hy₀ hn,
    costJ2Robin_eq_costJ2_shift, costJ2_eq hx₀ hy₀, costJ2_eq hx₀ hy₀]
  have hα0 : α ≠ 0 := hα.ne'
  field_simp
  ring

/-- Asymptotic first-order constant $C_{7\alpha}$ for $|J_{2\alpha}^h(q) - J_{2\alpha}(q)|$. -/
@[nolint defsWithUnderscore] noncomputable def c7Robin (x₀ y₀ α g q b zd : ℝ) : ℝ :=
  (1 / 2) * x₀ ^ 2 * y₀ *
    |g * (q * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 - (b - zd) / 2 +
      3 * q / (2 * α) - 7 * g * x₀ / (6 * α) -
      2 * (b - zd) / (x₀ * α) + 2 * (q - g * x₀) / (x₀ * α ^ 2))|

theorem c7Robin_def (x₀ y₀ α g q b zd : ℝ) :
    c7Robin x₀ y₀ α g q b zd =
      (1 / 2) * x₀ ^ 2 * y₀ *
        |g * (q * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 - (b - zd) / 2 +
          3 * q / (2 * α) - 7 * g * x₀ / (6 * α) -
          2 * (b - zd) / (x₀ * α) + 2 * (q - g * x₀) / (x₀ * α ^ 2))| := by rfl

/-- First-order convergence rate
$\lim_{n \to \infty} |J_{2\alpha}^h(q) - J_{2\alpha}(q)| / h = C_{7\alpha}$ for fixed $q$ and
$\alpha > 0$. -/
theorem tendsto_abs_discreteCostJ2Robin_sub_costJ2Robin_div_meshStep {x₀ y₀ α : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hα : 0 < α) (g b zd M₂ q : ℝ) :
    Tendsto (fun n : ℕ ↦
        |discreteCostJ2Robin x₀ y₀ n α g b zd M₂ q - costJ2Robin x₀ y₀ α g b zd M₂ q| /
          meshStep x₀ n)
      atTop (nhds (c7Robin x₀ y₀ α g q b zd)) := by
  let a₀ := (1 / 2) * x₀ * y₀ * g *
    (q * x₀ ^ 2 / 3 - 5 * g * x₀ ^ 3 / 24 - (b - zd) * x₀ / 2 +
      3 * x₀ * q / (2 * α) - 7 * g * x₀ ^ 2 / (6 * α) -
      2 * (b - zd) / α + 2 * (q - g * x₀) / α ^ 2)
  let P : ℝ → ℝ := fun h ↦ (1 / 2) * x₀ * y₀ * g *
    (q * x₀ ^ 2 / 3 - 5 * g * x₀ ^ 3 / 24 - (b - zd) * x₀ / 2 +
      3 * x₀ * q / (2 * α) - 7 * g * x₀ ^ 2 / (6 * α) -
      2 * (b - zd) / α + 2 * (q - g * x₀) / α ^ 2 +
      h * (x₀ ^ 2 * g / 36 - (b - zd) / 6 + q * x₀ / 12 +
        (2 * g * x₀ + q) / (6 * α) + g / α ^ 2) +
      h ^ 2 * g * (x₀ / 24 + 1 / (6 * α)) + (1 / 180) * g * h ^ 3)
  have ha₀ : |a₀| = c7Robin x₀ y₀ α g q b zd := by
    have hfac : a₀ = ((1 / 2) * x₀ ^ 2 * y₀) *
        (g * (q * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 - (b - zd) / 2 +
          3 * q / (2 * α) - 7 * g * x₀ / (6 * α) -
          2 * (b - zd) / (x₀ * α) + 2 * (q - g * x₀) / (x₀ * α ^ 2))) := by
      dsimp [a₀]
      have hx₀0 : x₀ ≠ 0 := hx₀.ne'
      have hα0 : α ≠ 0 := hα.ne'
      field_simp
    rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2) * x₀ ^ 2 * y₀), c7Robin_def]
  rw [← ha₀]
  refine tendsto_abs_div_meshStep hx₀ P (by dsimp [P]; fun_prop) (by dsimp [P, a₀]; ring)
    fun n hn ↦ ?_
  rw [discreteCostJ2Robin_eq hx₀ hy₀ hα hn]; dsimp [P]; ring

/-- Auxiliary coefficient
$B_{1\alpha} = (1 + 9 / (2 \alpha x_0) + 6 / (\alpha^2 x_0^2)) (D_{1\alpha} + M_2 / x_0^3)^{-1}$
in $q_{\alpha_{op}}^h$. -/
@[nolint defsWithUnderscore] noncomputable def b1FluxRobin (x₀ α M₂ : ℝ) : ℝ :=
  (1 + 9 / (2 * α * x₀) + 6 / (α ^ 2 * x₀ ^ 2)) * (d1Robin x₀ α + M₂ / x₀ ^ 3)⁻¹

theorem b1FluxRobin_def (x₀ α M₂ : ℝ) :
    b1FluxRobin x₀ α M₂ =
      (1 + 9 / (2 * α * x₀) + 6 / (α ^ 2 * x₀ ^ 2)) * (d1Robin x₀ α + M₂ / x₀ ^ 3)⁻¹ := by rfl

/-- Literal stated coefficient
$B_{2\alpha}^{\mathrm{stated}} = (1 - 2 / (\alpha x_0))(D_{1\alpha} + M_2 / x_0^3)^{-1}$ printed
in the lemma display (with $-2/(\alpha x_0)$ in place of $+2/(\alpha x_0)$). -/
@[nolint defsWithUnderscore] noncomputable def b2FluxRobinStated (x₀ α M₂ : ℝ) : ℝ :=
  (1 - 2 / (α * x₀)) * (d1Robin x₀ α + M₂ / x₀ ^ 3)⁻¹

theorem b2FluxRobinStated_def (x₀ α M₂ : ℝ) :
    b2FluxRobinStated x₀ α M₂ = (1 - 2 / (α * x₀)) * (d1Robin x₀ α + M₂ / x₀ ^ 3)⁻¹ := by rfl

/-- Repaired coefficient
$B_{2\alpha} = \left(1 + \frac{2}{\alpha x_0}\right)(D_{1\alpha} + M_2 / x_0^3)^{-1}$ matching the
unfactored critical-point equation for $J_{2\alpha}^h$. -/
@[nolint defsWithUnderscore] noncomputable def b2FluxRobinCorr (x₀ α M₂ : ℝ) : ℝ :=
  (1 + 2 / (α * x₀)) * (d1Robin x₀ α + M₂ / x₀ ^ 3)⁻¹

theorem b2FluxRobinCorr_def (x₀ α M₂ : ℝ) :
    b2FluxRobinCorr x₀ α M₂ = (1 + 2 / (α * x₀)) * (d1Robin x₀ α + M₂ / x₀ ^ 3)⁻¹ := by rfl

/-- Candidate discrete Robin control evaluated with the literal stated coefficient
`b2FluxRobinStated`. -/
@[nolint defsWithUnderscore]
noncomputable def qRobinHopStated (x₀ : ℝ) (n : ℕ) (α g b zd M₂ : ℝ) : ℝ :=
  qRobinOp x₀ α g b zd M₂ - b1FluxRobin x₀ α M₂ * (g * meshStep x₀ n / 6) -
    b2FluxRobinStated x₀ α M₂ * (g * meshStep x₀ n ^ 2 / (24 * x₀))

theorem qRobinHopStated_def (x₀ : ℝ) (n : ℕ) (α g b zd M₂ : ℝ) :
    qRobinHopStated x₀ n α g b zd M₂ =
      qRobinOp x₀ α g b zd M₂ - b1FluxRobin x₀ α M₂ * (g * meshStep x₀ n / 6) -
        b2FluxRobinStated x₀ α M₂ * (g * meshStep x₀ n ^ 2 / (24 * x₀)) := by rfl

/-- True discrete optimal boundary heat flux
$q_{\alpha_{op}}^h = q_{\alpha_{op}} - B_{1\alpha} \frac{g h}{6} - B_{2\alpha} \frac{g h^2}{24 x_0}$
for problem $(P_{2\alpha}^h)$ using `b2FluxRobinCorr`. -/
@[nolint defsWithUnderscore]
noncomputable def qRobinHopCorr (x₀ : ℝ) (n : ℕ) (α g b zd M₂ : ℝ) : ℝ :=
  qRobinOp x₀ α g b zd M₂ - b1FluxRobin x₀ α M₂ * (g * meshStep x₀ n / 6) -
    b2FluxRobinCorr x₀ α M₂ * (g * meshStep x₀ n ^ 2 / (24 * x₀))

theorem qRobinHopCorr_def (x₀ : ℝ) (n : ℕ) (α g b zd M₂ : ℝ) :
    qRobinHopCorr x₀ n α g b zd M₂ =
      qRobinOp x₀ α g b zd M₂ - b1FluxRobin x₀ α M₂ * (g * meshStep x₀ n / 6) -
        b2FluxRobinCorr x₀ α M₂ * (g * meshStep x₀ n ^ 2 / (24 * x₀)) := by rfl

/-- Agreement between `qRobinHopCorr` and the unfactored stationary-point quotient of
$J_{2\alpha}^h$. -/
theorem qRobinHopCorr_eq_quotient {x₀ α M₂ : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) (hM₂ : 0 < M₂)
    (n : ℕ) (g b zd : ℝ) :
    qRobinHopCorr x₀ n α g b zd M₂ =
      let h := meshStep x₀ n
      (-g * h * (x₀ ^ 2 / 3 + 3 * x₀ / (2 * α) + 2 / α ^ 2) -
          g * h ^ 2 * (x₀ / 12 + 1 / (6 * α)) -
          x₀ * (d2Robin x₀ α * g * x₀ ^ 2 + d3Robin x₀ α * (b - zd))) /
        (2 * x₀ ^ 2 * (d1Robin x₀ α + M₂ / x₀ ^ 3)) := by
  have hd1 : 0 < d1Robin x₀ α := by rw [d1Robin_def]; positivity
  have hx₀0 : x₀ ≠ 0 := hx₀.ne'
  have hα0 : α ≠ 0 := hα.ne'
  have hden : d1Robin x₀ α + M₂ / x₀ ^ 3 ≠ 0 := by positivity
  rw [qRobinHopCorr_def, qRobinOp_def, b1FluxRobin_def, b2FluxRobinCorr_def]
  dsimp only
  field_simp; ring

/-- Unique global optimality of `qRobinHopCorr` for the discrete Robin boundary flux cost functional
$J_{2\alpha}^h$ over $\mathbb{R}$. -/
theorem discreteCostJ2Robin_unique_minimizer {x₀ y₀ α M₂ : ℝ} {n : ℕ} (hx₀ : 0 < x₀)
    (hy₀ : 0 < y₀) (hα : 0 < α) (hM₂ : 0 < M₂) (hn : 0 < n) (g b zd : ℝ) :
    IsLeast (range (discreteCostJ2Robin x₀ y₀ n α g b zd M₂))
        (discreteCostJ2Robin x₀ y₀ n α g b zd M₂ (qRobinHopCorr x₀ n α g b zd M₂)) ∧
      ∀ q, discreteCostJ2Robin x₀ y₀ n α g b zd M₂ (qRobinHopCorr x₀ n α g b zd M₂) ≤
          discreteCostJ2Robin x₀ y₀ n α g b zd M₂ q ∧
        (discreteCostJ2Robin x₀ y₀ n α g b zd M₂ q =
            discreteCostJ2Robin x₀ y₀ n α g b zd M₂ (qRobinHopCorr x₀ n α g b zd M₂) ↔
          q = qRobinHopCorr x₀ n α g b zd M₂) := by
  have hd1 : 0 < d1Robin x₀ α := by rw [d1Robin_def]; positivity
  set h := meshStep x₀ n
  let A := (x₀ * y₀ / 2) * (x₀ ^ 2 * (d1Robin x₀ α + M₂ / x₀ ^ 3))
  let B := (x₀ * y₀ / 2) *
    (x₀ * (d2Robin x₀ α * g * x₀ ^ 2 + d3Robin x₀ α * (b - zd)) +
      g * h * (x₀ ^ 2 / 3 + 3 * x₀ / (2 * α) + 2 / α ^ 2 + h * (x₀ / 12 + 1 / (6 * α))))
  let C := (x₀ * y₀ / 2) *
    (d4Robin x₀ α * g ^ 2 * x₀ ^ 4 + d5Robin * (b - zd) ^ 2 +
      d6Robin x₀ α * g * x₀ ^ 2 * (b - zd) +
      g * h * (-5 * g * x₀ ^ 3 / 24 - (b - zd) * x₀ / 2 - 7 * g * x₀ ^ 2 / (6 * α) -
        2 * (b - zd) / α - 2 * g * x₀ / α ^ 2 +
        h * (x₀ ^ 2 * g / 36 - (b - zd) / 6 + 2 * g * x₀ / (6 * α) + g / α ^ 2) +
        h ^ 2 * g * (x₀ / 24 + 1 / (6 * α)) + (1 / 180) * g * h ^ 3))
  have hA : 0 < A := by dsimp [A]; positivity
  refine quadratic_unique_minimizer (B := B) (C := C) hA (fun q ↦ ?_) ?_
  · rw [discreteCostJ2Robin_eq hx₀ hy₀.le hα hn, costJ2Robin_eq hx₀ hy₀.le hα]
    dsimp [A, B, C, h]; ring
  · rw [qRobinHopCorr_eq_quotient hx₀ hα hM₂]
    dsimp [A, B, h]
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    have hy₀0 : y₀ ≠ 0 := hy₀.ne'
    have hden : d1Robin x₀ α + M₂ / x₀ ^ 3 ≠ 0 := by positivity
    field_simp; ring

/-- Concrete counterexample on strictly positive parameters
($x_0 = y_0 = \alpha = M_2 = g = b = z_d = 1$, $n = 1$) refuting global optimality of the literal
stated formula `qRobinHopStated`: `qRobinHopCorr` achieves strictly smaller discrete cost
$J_{2\alpha}^h$. -/
theorem discreteCostJ2Robin_qRobinHopCorr_lt_stated :
    discreteCostJ2Robin 1 1 1 1 1 1 1 1 (qRobinHopCorr 1 1 1 1 1 1 1) <
      discreteCostJ2Robin 1 1 1 1 1 1 1 1 (qRobinHopStated 1 1 1 1 1 1 1) := by
  obtain ⟨hle, heq_iff⟩ :=
    (discreteCostJ2Robin_unique_minimizer one_pos one_pos one_pos one_pos Nat.one_pos 1 1 1).2
      (qRobinHopStated 1 1 1 1 1 1 1)
  have hne : qRobinHopStated 1 1 1 1 1 1 1 ≠ qRobinHopCorr 1 1 1 1 1 1 1 := by
    rw [qRobinHopStated_def, qRobinHopCorr_def, b2FluxRobinStated_def, b2FluxRobinCorr_def,
      d1Robin_def, meshStep_def]
    norm_num
    intro heq
    linarith
  exact lt_of_le_of_ne hle fun hcost ↦ hne (heq_iff.mp hcost.symm)

/-- Asymptotic first-order constant $C_{8\alpha} = \left|\frac{g B_{1\alpha}}{6}\right|$ for
$|q_{\alpha_{op}}^h - q_{\alpha_{op}}|$. -/
@[nolint defsWithUnderscore] noncomputable def c8Robin (x₀ α g M₂ : ℝ) : ℝ :=
  |g * b1FluxRobin x₀ α M₂ / 6|

theorem c8Robin_def (x₀ α g M₂ : ℝ) : c8Robin x₀ α g M₂ = |g * b1FluxRobin x₀ α M₂ / 6| := by rfl

/-- Asymptotic first-order constant $C_{9\alpha}$ for
$|J_{2\alpha}^h(q_{\alpha_{op}}^h) - J_{2\alpha}(q_{\alpha_{op}})|$. -/
@[nolint defsWithUnderscore] noncomputable def c9Robin (x₀ y₀ α g b zd M₂ : ℝ) : ℝ :=
  let qα := qRobinOp x₀ α g b zd M₂
  (x₀ ^ 2 * y₀ / 2) * |g| *
    |-(b1FluxRobin x₀ α M₂ / 6) *
        (2 * qα * x₀ * (d1Robin x₀ α + M₂ / x₀ ^ 3) +
          d2Robin x₀ α * g * x₀ ^ 2 + d3Robin x₀ α * (b - zd)) +
      qα * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 - (b - zd) / 2 +
      3 * qα / (2 * α) - 7 * g * x₀ / (6 * α) -
      2 * (b - zd) / (α * x₀) + 2 * (qα - g * x₀) / (α ^ 2 * x₀)|

theorem c9Robin_def (x₀ y₀ α g b zd M₂ : ℝ) :
    c9Robin x₀ y₀ α g b zd M₂ =
      let qα := qRobinOp x₀ α g b zd M₂
      (x₀ ^ 2 * y₀ / 2) * |g| *
        |-(b1FluxRobin x₀ α M₂ / 6) *
            (2 * qα * x₀ * (d1Robin x₀ α + M₂ / x₀ ^ 3) +
              d2Robin x₀ α * g * x₀ ^ 2 + d3Robin x₀ α * (b - zd)) +
          qα * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 - (b - zd) / 2 +
          3 * qα / (2 * α) - 7 * g * x₀ / (6 * α) -
          2 * (b - zd) / (α * x₀) + 2 * (qα - g * x₀) / (α ^ 2 * x₀)| := by rfl

/-- Because $J_{2\alpha}'(q_{\alpha_{op}}) = 0$, the stationary-point term inside $C_{9\alpha}$
vanishes identically, so $C_{9\alpha}$ coincides with $C_{7\alpha}$ evaluated at
$q = q_{\alpha_{op}}$. -/
theorem c9Robin_eq_c7Robin_qRobinOp {x₀ α M₂ : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) (hM₂ : 0 < M₂)
    (y₀ g b zd : ℝ) :
    c9Robin x₀ y₀ α g b zd M₂ = c7Robin x₀ y₀ α g (qRobinOp x₀ α g b zd M₂) b zd := by
  have hd1 : 0 < d1Robin x₀ α := by rw [d1Robin_def]; positivity
  have hx₀0 : x₀ ≠ 0 := hx₀.ne'
  have hden : d1Robin x₀ α + M₂ / x₀ ^ 3 ≠ 0 := by positivity
  have hstat : 2 * qRobinOp x₀ α g b zd M₂ * x₀ * (d1Robin x₀ α + M₂ / x₀ ^ 3) +
      d2Robin x₀ α * g * x₀ ^ 2 + d3Robin x₀ α * (b - zd) = 0 := by
    rw [qRobinOp_def]; field_simp; ring
  rw [c9Robin_def, c7Robin_def]; dsimp only
  rw [hstat, mul_zero, zero_add, abs_mul]
  have hswap : 2 * (b - zd) / (α * x₀) = 2 * (b - zd) / (x₀ * α) := by ring
  have hswap2 : 2 * (qRobinOp x₀ α g b zd M₂ - g * x₀) / (α ^ 2 * x₀) =
      2 * (qRobinOp x₀ α g b zd M₂ - g * x₀) / (x₀ * α ^ 2) := by ring
  rw [hswap, hswap2]; ring

/-- First-order convergence rate
$\lim_{n \to \infty} |q_{\alpha_{op}}^h - q_{\alpha_{op}}| / h = C_{8\alpha}$. -/
theorem tendsto_abs_qRobinHopCorr_sub_qRobinOp_div_meshStep {x₀ : ℝ} (hx₀ : 0 < x₀)
    (α g b zd M₂ : ℝ) :
    Tendsto (fun n : ℕ ↦
        |qRobinHopCorr x₀ n α g b zd M₂ - qRobinOp x₀ α g b zd M₂| / meshStep x₀ n)
      atTop (nhds (c8Robin x₀ α g M₂)) := by
  let a₀ := -(g * b1FluxRobin x₀ α M₂ / 6)
  let P : ℝ → ℝ := fun h ↦
    -(g * b1FluxRobin x₀ α M₂ / 6) - b2FluxRobinCorr x₀ α M₂ * (g * h / (24 * x₀))
  have ha₀ : |a₀| = c8Robin x₀ α g M₂ := by dsimp [a₀]; rw [abs_neg, c8Robin_def]
  rw [← ha₀]
  refine tendsto_abs_div_meshStep hx₀ P (by dsimp [P]; fun_prop) (by dsimp [P, a₀]; ring)
    fun n _ ↦ ?_
  rw [qRobinHopCorr_def]; dsimp [P]; ring

/-- First-order convergence rate
$\lim_{n \to \infty} |J_{2\alpha}^h(q_{\alpha_{op}}^h) - J_{2\alpha}(q_{\alpha_{op}})| / h =
  C_{9\alpha}$. -/
theorem tendsto_abs_discreteCostJ2Robin_opt_sub_div_meshStep {x₀ y₀ α M₂ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hα : 0 < α) (hM₂ : 0 < M₂) (g b zd : ℝ) :
    Tendsto (fun n : ℕ ↦
        |discreteCostJ2Robin x₀ y₀ n α g b zd M₂ (qRobinHopCorr x₀ n α g b zd M₂) -
            costJ2Robin x₀ y₀ α g b zd M₂ (qRobinOp x₀ α g b zd M₂)| / meshStep x₀ n)
      atTop (nhds (c9Robin x₀ y₀ α g b zd M₂)) := by
  let qα := qRobinOp x₀ α g b zd M₂
  let B₁ := b1FluxRobin x₀ α M₂
  let B₂ := b2FluxRobinCorr x₀ α M₂
  let δ : ℝ → ℝ := fun h ↦ -(B₁ * (g * h / 6)) - B₂ * (g * h ^ 2 / (24 * x₀))
  let δtilde : ℝ → ℝ := fun h ↦ -(B₁ * (g / 6)) - B₂ * (g * h / (24 * x₀))
  let a₀ := (1 / 2) * x₀ * y₀ * g *
    (qα * x₀ ^ 2 / 3 - 5 * g * x₀ ^ 3 / 24 - (b - zd) * x₀ / 2 +
      3 * x₀ * qα / (2 * α) - 7 * g * x₀ ^ 2 / (6 * α) -
      2 * (b - zd) / α + 2 * (qα - g * x₀) / α ^ 2)
  let P : ℝ → ℝ := fun h ↦
    (x₀ * y₀ / 2) * ((d1Robin x₀ α + M₂ / x₀ ^ 3) * x₀ ^ 2 * h * δtilde h ^ 2) +
      (1 / 2) * x₀ * y₀ * g *
        ((qα + δ h) * x₀ ^ 2 / 3 - 5 * g * x₀ ^ 3 / 24 - (b - zd) * x₀ / 2 +
          3 * x₀ * (qα + δ h) / (2 * α) - 7 * g * x₀ ^ 2 / (6 * α) -
          2 * (b - zd) / α + 2 * (qα + δ h - g * x₀) / α ^ 2 +
          h * (x₀ ^ 2 * g / 36 - (b - zd) / 6 + (qα + δ h) * x₀ / 12 +
            (2 * g * x₀ + (qα + δ h)) / (6 * α) + g / α ^ 2) +
          h ^ 2 * g * (x₀ / 24 + 1 / (6 * α)) + (1 / 180) * g * h ^ 3)
  have ha₀ : |a₀| = c9Robin x₀ y₀ α g b zd M₂ := by
    rw [c9Robin_eq_c7Robin_qRobinOp hx₀ hα hM₂, c7Robin_def]
    have hfac : a₀ = ((1 / 2) * x₀ ^ 2 * y₀) *
        (g * (qα * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 - (b - zd) / 2 +
          3 * qα / (2 * α) - 7 * g * x₀ / (6 * α) -
          2 * (b - zd) / (x₀ * α) + 2 * (qα - g * x₀) / (x₀ * α ^ 2))) := by
      dsimp [a₀]
      have hx₀0 : x₀ ≠ 0 := hx₀.ne'
      have hα0 : α ≠ 0 := hα.ne'
      field_simp
    rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2) * x₀ ^ 2 * y₀)]
  rw [← ha₀]
  refine tendsto_abs_div_meshStep hx₀ P (by dsimp [P, δ, δtilde]; fun_prop)
    (by dsimp [P, δ, δtilde, a₀]; ring) fun n hn ↦ ?_
  have hqh : qRobinHopCorr x₀ n α g b zd M₂ = qα + δ (meshStep x₀ n) := by
    rw [qRobinHopCorr_def]; dsimp [qα, B₁, B₂, δ]; ring
  have hJ_diff :
      costJ2Robin x₀ y₀ α g b zd M₂ (qα + δ (meshStep x₀ n)) - costJ2Robin x₀ y₀ α g b zd M₂ qα =
        meshStep x₀ n * ((x₀ * y₀ / 2) *
          ((d1Robin x₀ α + M₂ / x₀ ^ 3) * x₀ ^ 2 * meshStep x₀ n *
            δtilde (meshStep x₀ n) ^ 2)) := by
    have hd1 : 0 < d1Robin x₀ α := by rw [d1Robin_def]; positivity
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    have hden : d1Robin x₀ α + M₂ / x₀ ^ 3 ≠ 0 := by positivity
    rw [costJ2Robin_eq hx₀ hy₀ hα, costJ2Robin_eq hx₀ hy₀ hα]
    dsimp [qα, δ, δtilde]
    rw [qRobinOp_def]; field_simp; ring
  rw [hqh, discreteCostJ2Robin_eq hx₀ hy₀ hα hn]
  dsimp [P]
  linarith [hJ_diff]

/-! ### Robin optimal state and gradient $L^2(\Omega)$ error rates and $\alpha \to \infty$ -/

/-- Asymptotic first-order constant $C_{10\alpha}$ for
$\|u^h_{\alpha, q_{\alpha_{op}}^h} - u_{\alpha, q_{\alpha_{op}}}\|_H$. -/
@[nolint defsWithUnderscore] noncomputable def c10Robin (x₀ y₀ α g M₂ : ℝ) : ℝ :=
  let B := b1FluxRobin x₀ α M₂
  |g| * x₀ * Real.sqrt (x₀ * y₀ / 108) *
    Real.sqrt
      (B ^ 2 * (3 / (α ^ 2 * x₀ ^ 2) + 3 / (α * x₀) + 1) +
        9 * (12 / (α ^ 2 * x₀ ^ 2) + 6 / (α * x₀) + 1) -
        3 * B * (12 / (α ^ 2 * x₀ ^ 2) + 9 / (α * x₀) + 2))

theorem c10Robin_def (x₀ y₀ α g M₂ : ℝ) :
    c10Robin x₀ y₀ α g M₂ =
      let B := b1FluxRobin x₀ α M₂
      |g| * x₀ * Real.sqrt (x₀ * y₀ / 108) *
        Real.sqrt
          (B ^ 2 * (3 / (α ^ 2 * x₀ ^ 2) + 3 / (α * x₀) + 1) +
            9 * (12 / (α ^ 2 * x₀ ^ 2) + 6 / (α * x₀) + 1) -
            3 * B * (12 / (α ^ 2 * x₀ ^ 2) + 9 / (α * x₀) + 2)) := by rfl

/-- Sum-of-squares decomposition of the inner quadratic radicand in $C_{10\alpha}$, certifying its
nonnegativity for all real parameters. -/
theorem c10Robin_radicand_eq_sos (x₀ α B : ℝ) :
    B ^ 2 * (3 / (α ^ 2 * x₀ ^ 2) + 3 / (α * x₀) + 1) +
        9 * (12 / (α ^ 2 * x₀ ^ 2) + 6 / (α * x₀) + 1) -
        3 * B * (12 / (α ^ 2 * x₀ ^ 2) + 9 / (α * x₀) + 2) =
      ((B - 3) + (3 / 2) * (B - 6) * (1 / (α * x₀))) ^ 2 +
        (3 / 4) * ((B - 6) * (1 / (α * x₀))) ^ 2 := by
  have hsq : α ^ 2 * x₀ ^ 2 = (α * x₀) ^ 2 := by ring
  rw [hsq]; simp only [div_eq_mul_inv]; ring

/-- Asymptotic first-order constant
$C_{11\alpha} = \frac{|g|}{6}\sqrt{x_0 y_0 (12 - 6 B_{1\alpha} + B_{1\alpha}^2)}$ for
$\|\partial_x u^h_{\alpha, q_{\alpha_{op}}^h} - \partial_x u_{\alpha, q_{\alpha_{op}}}\|_H$. -/
@[nolint defsWithUnderscore] noncomputable def c11Robin (x₀ y₀ α g M₂ : ℝ) : ℝ :=
  (|g| / 6) * Real.sqrt (x₀ * y₀ * (12 - 6 * b1FluxRobin x₀ α M₂ + b1FluxRobin x₀ α M₂ ^ 2))

theorem c11Robin_def (x₀ y₀ α g M₂ : ℝ) :
    c11Robin x₀ y₀ α g M₂ =
      (|g| / 6) *
        Real.sqrt (x₀ * y₀ * (12 - 6 * b1FluxRobin x₀ α M₂ + b1FluxRobin x₀ α M₂ ^ 2)) := by rfl

/-- First-order convergence rate of
$\|u^h_{\alpha, q_{\alpha_{op}}^h} - u_{\alpha, q_{\alpha_{op}}}\|_H / h$ to $C_{10\alpha}$ as
$n \to \infty$. -/
theorem tendsto_hNorm_discreteRobinState_opt_sub_div_meshStep {x₀ y₀ α : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hα : 0 < α) (g b zd M₂ : ℝ) :
    Tendsto (fun n : ℕ ↦ hNorm x₀ y₀
        (fun p ↦ discreteRobinState x₀ n α g (qRobinHopCorr x₀ n α g b zd M₂) b p -
          exactRobinState x₀ α g (qRobinOp x₀ α g b zd M₂) b p) / meshStep x₀ n)
      atTop (nhds (c10Robin x₀ y₀ α g M₂)) := by
  let B₁ := b1FluxRobin x₀ α M₂
  let B₂ := b2FluxRobinCorr x₀ α M₂
  let rad := B₁ ^ 2 * (3 / (α ^ 2 * x₀ ^ 2) + 3 / (α * x₀) + 1) +
    9 * (12 / (α ^ 2 * x₀ ^ 2) + 6 / (α * x₀) + 1) -
    3 * B₁ * (12 / (α ^ 2 * x₀ ^ 2) + 9 / (α * x₀) + 2)
  let δt : ℝ → ℝ := fun h ↦ -(B₁ * (g / 6)) - B₂ * (g * h / (24 * x₀))
  let dt : ℝ → ℝ := fun h ↦ -((δt h + g) / α)
  let Q : ℝ → ℝ := fun h ↦ x₀ * y₀ *
    (dt h ^ 2 - dt h * (δt h * x₀ + (1 / 2) * g * x₀ + (1 / 6) * g * h) +
      (1 / 3) * δt h ^ 2 * x₀ ^ 2 + g * δt h * ((1 / 3) * x₀ ^ 2 + (1 / 12) * x₀ * h) +
      g ^ 2 * ((1 / 12) * x₀ ^ 2 + (1 / 24) * x₀ * h + (1 / 120) * h ^ 2))
  let L := (g * x₀) ^ 2 * (x₀ * y₀ / 108) * rad
  have hrad_nn : 0 ≤ rad := by dsimp [rad]; rw [c10Robin_radicand_eq_sos]; positivity
  have hL : Real.sqrt L = c10Robin x₀ y₀ α g M₂ := by
    dsimp [L, rad, B₁]
    rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (by positivity)), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hx₀, c10Robin_def]
  rw [← hL]
  have hQ0 : Q 0 = L := by
    dsimp [Q, dt, δt, L, rad]
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    have hα0 : α ≠ 0 := hα.ne'
    field_simp; ring
  refine tendsto_sqrt_div_meshStep hx₀ Q (by dsimp [Q, dt, δt]; fun_prop) hQ0
    (fun n ↦ hNorm_nonneg _ _ _) fun n hn ↦ ?_
  set h := meshStep x₀ n
  have hfun : (fun p ↦ discreteRobinState x₀ n α g (qRobinHopCorr x₀ n α g b zd M₂) b p -
        exactRobinState x₀ α g (qRobinOp x₀ α g b zd M₂) b p) =
      (fun p ↦ discreteState x₀ n g (qRobinHopCorr x₀ n α g b zd M₂) b p -
        exactState x₀ g (qRobinOp x₀ α g b zd M₂) b p + h * dt h) := by
    ext p
    rw [discreteRobinState_def, exactRobinState_def, discreteState_def, exactState_def,
      qRobinHopCorr_def]
    dsimp [dt, δt, B₁, B₂, h]
    have hα0 : α ≠ 0 := hα.ne'
    field_simp; ring
  rw [hfun, hNorm_sq_discreteState_sub_exactState_add hx₀ hy₀ hn]
  dsimp only
  have hδ : qRobinHopCorr x₀ n α g b zd M₂ - qRobinOp x₀ α g b zd M₂ = h * δt h := by
    rw [qRobinHopCorr_def]; dsimp [δt, B₁, B₂, h]; ring
  rw [hδ]; dsimp [Q]; ring

/-- First-order convergence rate of
$\|\partial_x u^h_{\alpha, q_{\alpha_{op}}^h} - \partial_x u_{\alpha, q_{\alpha_{op}}}\|_H / h$ to
$C_{11\alpha}$ as $n \to \infty$. -/
theorem tendsto_hNorm_partialX_discreteRobinState_opt_sub_div_meshStep {x₀ y₀ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (α g b zd M₂ : ℝ) :
    Tendsto (fun n : ℕ ↦ hNorm x₀ y₀
        (fun p ↦ partialX (discreteRobinState x₀ n α g (qRobinHopCorr x₀ n α g b zd M₂) b) p -
          partialX (exactRobinState x₀ α g (qRobinOp x₀ α g b zd M₂) b) p) / meshStep x₀ n)
      atTop (nhds (c11Robin x₀ y₀ α g M₂)) := by
  let B₁ := b1FluxRobin x₀ α M₂
  let B₂ := b2FluxRobinCorr x₀ α M₂
  let δt : ℝ → ℝ := fun h ↦ -(B₁ * (g / 6)) - B₂ * (g * h / (24 * x₀))
  let L := (g / 6) ^ 2 * (x₀ * y₀ * (12 - 6 * B₁ + B₁ ^ 2))
  let Q : ℝ → ℝ := fun h ↦ x₀ * y₀ * (δt h ^ 2 + g * δt h + (1 / 3) * g ^ 2)
  have hL : Real.sqrt L = c11Robin x₀ y₀ α g M₂ := by
    dsimp [L, B₁]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 6), c11Robin_def]
  rw [← hL]
  refine tendsto_sqrt_div_meshStep hx₀ Q (by dsimp [Q, δt]; fun_prop)
    (by dsimp [Q, δt, L]; ring) (fun n ↦ hNorm_nonneg _ _ _) fun n hn ↦ ?_
  let q₁ := qRobinHopCorr x₀ n α g b zd M₂
  let q₂ := qRobinOp x₀ α g b zd M₂
  have hfun : (fun p ↦ partialX (discreteRobinState x₀ n α g q₁ b) p -
        partialX (exactRobinState x₀ α g q₂ b) p) =
      (fun p ↦ partialX (discreteState x₀ n g q₁ b) p -
        partialX (exactState x₀ g q₂ b) p) := by
    ext p
    rw [partialX_def, partialX_def, partialX_def, partialX_def]
    have hd1 : (fun x ↦ discreteRobinState x₀ n α g q₁ b (x, p.2)) =
        fun x ↦ discreteState x₀ n g q₁ b (x, p.2) +
          ((g * x₀ - q₁) / α - (g * meshStep x₀ n) / α) := by
      ext x; rw [discreteRobinState_def, discreteState_def]; ring
    have hd2 : (fun x ↦ exactRobinState x₀ α g q₂ b (x, p.2)) =
        fun x ↦ exactState x₀ g q₂ b (x, p.2) + (g * x₀ - q₂) / α := by
      ext x; rw [exactRobinState_def, exactState_def]; ring
    rw [hd1, hd2, deriv_add_const, deriv_add_const]
  rw [hfun, hNorm_sq_partialX_discreteState_sub_exactState hx₀ hy₀ hn]
  dsimp only
  have hδ : q₁ - q₂ = meshStep x₀ n * δt (meshStep x₀ n) := by
    dsimp [q₁, q₂]; rw [qRobinHopCorr_def]; dsimp [δt, B₁, B₂]; ring
  rw [hδ]; dsimp [Q]; ring

private theorem tendsto_b1FluxRobin_atTop {x₀ M₂ : ℝ} (hx₀ : 0 < x₀) (hM₂ : 0 < M₂) :
    Tendsto (fun α : ℝ ↦ b1FluxRobin x₀ α M₂) atTop (nhds (b1Flux x₀ M₂)) := by
  let P : ℝ → ℝ := fun s ↦ (1 + (9 / 2) * (s / x₀) + 6 * (s / x₀) ^ 2) *
    ((1 / 3 + s / x₀ + (s / x₀) ^ 2) + M₂ / x₀ ^ 3)⁻¹
  have hden0 : (1 / 3 + (0 : ℝ) / x₀ + (0 / x₀) ^ 2) + M₂ / x₀ ^ 3 ≠ 0 := by positivity
  refine tendsto_cont_inv_alpha P (by dsimp [P]; fun_prop (disch := exact hden0))
    (by rw [b1Flux_def]; dsimp [P]; ring) fun α ↦ ?_
  rw [b1FluxRobin_def, d1Robin_def]; dsimp [P]; simp only [div_eq_mul_inv]; ring

private theorem tendsto_b2FluxRobinCorr_atTop {x₀ M₂ : ℝ} (hx₀ : 0 < x₀) (hM₂ : 0 < M₂) :
    Tendsto (fun α : ℝ ↦ b2FluxRobinCorr x₀ α M₂) atTop (nhds (b2Flux x₀ M₂)) := by
  let P : ℝ → ℝ := fun s ↦
    (1 + 2 * (s / x₀)) * ((1 / 3 + s / x₀ + (s / x₀) ^ 2) + M₂ / x₀ ^ 3)⁻¹
  have hden0 : (1 / 3 + (0 : ℝ) / x₀ + (0 / x₀) ^ 2) + M₂ / x₀ ^ 3 ≠ 0 := by positivity
  refine tendsto_cont_inv_alpha P (by dsimp [P]; fun_prop (disch := exact hden0))
    (by rw [b2Flux_eq_b1Flux, b1Flux_def]; dsimp [P]; ring) fun α ↦ ?_
  rw [b2FluxRobinCorr_def, d1Robin_def]; dsimp [P]; simp only [div_eq_mul_inv]; ring

/-- Convergence $\lim_{\alpha \to \infty} C_{7\alpha} = C_7$. -/
theorem tendsto_c7Robin_atTop (x₀ y₀ g q b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ c7Robin x₀ y₀ α g q b zd) atTop (nhds (c7 x₀ y₀ g q b zd)) := by
  let P : ℝ → ℝ := fun s ↦ (1 / 2) * x₀ ^ 2 * y₀ *
    |g * (q * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 - (b - zd) / 2 + (3 * q / 2) * s -
      (7 * g * x₀ / 6) * s - (2 * (b - zd) / x₀) * s + (2 * (q - g * x₀) / x₀) * s ^ 2)|
  have hP0 : P 0 = c7 x₀ y₀ g q b zd := by
    dsimp [P]
    have h0 : g * (q * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 - (b - zd) / 2 + (3 * q / 2) * 0 -
        (7 * g * x₀ / 6) * 0 - (2 * (b - zd) / x₀) * 0 + (2 * (q - g * x₀) / x₀) * 0 ^ 2) =
        g * ((1 / 3) * q * x₀ - (5 / 24) * g * x₀ ^ 2 - (1 / 2) * (b - zd)) := by ring
    rw [h0, abs_mul, c7_def]; ring
  refine tendsto_cont_inv_alpha P (by dsimp [P]; fun_prop) hP0 fun α ↦ ?_
  rw [c7Robin_def]; dsimp [P]; congr 2; simp only [div_eq_mul_inv]; ring

/-- Convergence $\lim_{\alpha \to \infty} C_{8\alpha} = C_8$. -/
theorem tendsto_c8Robin_atTop {x₀ M₂ : ℝ} (hx₀ : 0 < x₀) (hM₂ : 0 < M₂) (g : ℝ) :
    Tendsto (fun α : ℝ ↦ c8Robin x₀ α g M₂) atTop (nhds (c8 x₀ g M₂)) := by
  simpa [c8Robin_def, c8_def] using
    (((tendsto_b1FluxRobin_atTop hx₀ hM₂).const_mul g).div_const 6).abs

/-- Convergence $\lim_{\alpha \to \infty} C_{9\alpha} = C_9$. -/
theorem tendsto_c9Robin_atTop {x₀ M₂ : ℝ} (hx₀ : 0 < x₀) (hM₂ : 0 < M₂) (y₀ g b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ c9Robin x₀ y₀ α g b zd M₂) atTop (nhds (c9 x₀ y₀ g b zd M₂)) := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * x₀ ^ 2 * y₀ * |g| *
    |p.1 * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 - (b - zd) / 2 + (3 * p.1 / 2) * p.2 -
      (7 * g * x₀ / 6) * p.2 - (2 * (b - zd) / x₀) * p.2 + (2 * (p.1 - g * x₀) / x₀) * p.2 ^ 2|
  have hΦ : Continuous Φ := by dsimp [Φ]; fun_prop
  have hlim := hΦ.continuousAt.tendsto.comp
    ((tendsto_qRobinOp_atTop hx₀ hM₂ g b zd).prodMk_nhds tendsto_inv_alpha_zero)
  have hgoal : Φ (qop x₀ g b zd M₂, 0) = c9 x₀ y₀ g b zd M₂ := by
    rw [c9_eq_c7_qop hx₀ hM₂, c7_def]; dsimp [Φ]
    have h0 : qop x₀ g b zd M₂ * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 - (b - zd) / 2 +
        (3 * qop x₀ g b zd M₂ / 2) * 0 - (7 * g * x₀ / 6) * 0 - (2 * (b - zd) / x₀) * 0 +
        (2 * (qop x₀ g b zd M₂ - g * x₀) / x₀) * 0 ^ 2 =
        (1 / 3) * qop x₀ g b zd M₂ * x₀ - (5 / 24) * g * x₀ ^ 2 - (1 / 2) * (b - zd) := by ring
    rw [h0]
  rw [← hgoal]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  rw [c9Robin_eq_c7Robin_qRobinOp hx₀ hα hM₂, c7Robin_def, abs_mul, ← mul_assoc]
  dsimp [Φ]; congr 2; simp only [div_eq_mul_inv]; ring

/-- Convergence $\lim_{\alpha \to \infty} C_{10\alpha} = C_{10}$. -/
theorem tendsto_c10Robin_atTop {x₀ M₂ : ℝ} (hx₀ : 0 < x₀) (hM₂ : 0 < M₂) (y₀ g : ℝ) :
    Tendsto (fun α : ℝ ↦ c10Robin x₀ y₀ α g M₂) atTop (nhds (c10 x₀ y₀ g M₂)) := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    ((p.1 - 3) + (3 / 2) * (p.1 - 6) * (p.2 / x₀)) ^ 2 + (3 / 4) * ((p.1 - 6) * (p.2 / x₀)) ^ 2
  have hΦ : Continuous Φ := by dsimp [Φ]; fun_prop
  have hrad := (hΦ.continuousAt.tendsto.comp
    ((tendsto_b1FluxRobin_atTop hx₀ hM₂).prodMk_nhds tendsto_inv_alpha_zero)).sqrt
  have hgoal : |g| * x₀ * Real.sqrt (x₀ * y₀ / 108) * Real.sqrt (Φ (b1Flux x₀ M₂, 0)) =
      c10 x₀ y₀ g M₂ := by
    have h0 : Φ (b1Flux x₀ M₂, 0) = (b1Flux x₀ M₂ - 3) ^ 2 := by dsimp [Φ]; ring
    rw [h0, Real.sqrt_sq_eq_abs, c10_def, abs_mul]; ring
  rw [← hgoal]
  refine (hrad.const_mul (|g| * x₀ * Real.sqrt (x₀ * y₀ / 108))).congr fun α ↦ ?_
  rw [c10Robin_def]; dsimp only; rw [c10Robin_radicand_eq_sos]
  dsimp [Φ]; congr 2; simp only [div_eq_mul_inv]; ring

/-- Convergence $\lim_{\alpha \to \infty} C_{11\alpha} = C_{11}$. -/
theorem tendsto_c11Robin_atTop {x₀ M₂ : ℝ} (hx₀ : 0 < x₀) (hM₂ : 0 < M₂) (y₀ g : ℝ) :
    Tendsto (fun α : ℝ ↦ c11Robin x₀ y₀ α g M₂) atTop (nhds (c11 x₀ y₀ g M₂)) := by
  let P : ℝ → ℝ := fun B ↦ (|g| / 6) * Real.sqrt (x₀ * y₀ * (12 - 6 * B + B ^ 2))
  have hP : Continuous P := by dsimp [P]; fun_prop
  simpa [Function.comp_def, P, c11Robin_def, c11_def] using
    hP.continuousAt.tendsto.comp (tendsto_b1FluxRobin_atTop hx₀ hM₂)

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

private theorem tendsto_hNorm_affine_zero {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    {u : ℝ → ℝ × ℝ → ℝ} {c₀ c₁ : ℝ → ℝ}
    (hc₀ : Tendsto c₀ atTop (nhds 0)) (hc₁ : Tendsto c₁ atTop (nhds 0))
    (hu : ∀ α, ∀ x ∈ Ioo 0 x₀, ∀ y ∈ Ioo 0 y₀, u α (x, y) = c₀ α + c₁ α * x) :
    Tendsto (fun α ↦ hNorm x₀ y₀ (u α)) atTop (nhds 0) := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦ y₀ * (p.1 ^ 2 * x₀ + p.1 * p.2 * x₀ ^ 2 + (p.2 ^ 2 / 3) * x₀ ^ 3)
  have hΦ : Continuous Φ := by dsimp [Φ]; fun_prop
  have hsq : Tendsto (fun α ↦ hNorm x₀ y₀ (u α) ^ 2) atTop (nhds 0) := by
    have hlim : Tendsto (Φ ∘ fun α ↦ (c₀ α, c₁ α)) atTop (nhds 0) := by
      simpa [Φ] using hΦ.continuousAt.tendsto.comp (hc₀.prodMk_nhds hc₁)
    refine hlim.congr fun α ↦ ?_
    let g₀ : ℝ → ℝ := fun x ↦ c₀ α + c₁ α * (x - 0) + 0 * (x - 0) ^ 2
    have hu' : ∀ x ∈ Ioo 0 x₀, ∀ y ∈ Ioo 0 y₀, u α (x, y) = g₀ x := by
      intro x hx y hy; rw [hu α x hx y hy]; dsimp [g₀]; ring
    rw [hNorm_sq_xOnly hx₀ hy₀ _ g₀ (by dsimp [g₀]; fun_prop) hu']
    have hint := integral_quadratic_sq_shift 0 x₀ (c₀ α) (c₁ α) 0
    rw [zero_add] at hint; dsimp [g₀, Φ] at hint ⊢; rw [hint]; ring
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun α ↦ Real.sqrt_sq (hNorm_nonneg _ _ _)

/-- Mesh-refinement convergence $\lim_{n \to \infty} q_{op}^h = q_{op}$ along the top horizontal
edge $(P_2^h) \to (P_2)$ of the boundary heat-flux convergence diagram. -/
theorem tendsto_qhop_atTop {x₀ : ℝ} (hx₀ : 0 < x₀) (g b zd M₂ : ℝ) :
    Tendsto (fun n ↦ qhop x₀ n g b zd M₂) atTop (nhds (qop x₀ g b zd M₂)) :=
  tendsto_of_abs_sub_div_meshStep hx₀ (tendsto_abs_qhop_sub_qop_div_meshStep hx₀ g b zd M₂)

/-- Mesh-refinement optimal cost convergence $\lim_{n \to \infty} J_2^h(q_{op}^h) = J_2(q_{op})$
along $(P_2^h) \to (P_2)$. -/
theorem tendsto_discreteCostJ2_qhop_atTop {x₀ y₀ M₂ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hM₂ : 0 < M₂) (g b zd : ℝ) :
    Tendsto (fun n ↦ discreteCostJ2 x₀ y₀ n g b zd M₂ (qhop x₀ n g b zd M₂)) atTop
      (nhds (costJ2 x₀ y₀ g b zd M₂ (qop x₀ g b zd M₂))) :=
  tendsto_of_abs_sub_div_meshStep hx₀
    (tendsto_abs_discreteCostJ2_qhop_sub_costJ2_qop_div_meshStep hx₀ hy₀ hM₂ g b zd)

/-- Mesh-refinement optimal state convergence
$\lim_{n \to \infty} \|u^h_{q_{op}^h} - u_{q_{op}}\|_H = 0$ along $(P_2^h) \to (P_2)$. -/
theorem tendsto_hNorm_discreteState_qhop_sub_atTop {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (g b zd M₂ : ℝ) :
    Tendsto (fun n ↦ hNorm x₀ y₀ (fun p ↦ discreteState x₀ n g (qhop x₀ n g b zd M₂) b p -
        exactState x₀ g (qop x₀ g b zd M₂) b p)) atTop (nhds 0) :=
  tendsto_zero_of_div_meshStep hx₀
    (tendsto_hNorm_discreteState_qhop_sub_exactState_qop_div_meshStep hx₀ hy₀ g b zd M₂)

/-- Fixed-$\alpha$ mesh-refinement convergence
$\lim_{n \to \infty} q_{\alpha_{op}}^h = q_{\alpha_{op}}$ along the bottom horizontal edge
$(P_{2\alpha}^h) \to (P_{2\alpha})$ of the boundary heat-flux convergence diagram. -/
theorem tendsto_qRobinHopCorr_atTop_nat {x₀ : ℝ} (hx₀ : 0 < x₀) (α g b zd M₂ : ℝ) :
    Tendsto (fun n ↦ qRobinHopCorr x₀ n α g b zd M₂) atTop (nhds (qRobinOp x₀ α g b zd M₂)) :=
  tendsto_of_abs_sub_div_meshStep hx₀
    (tendsto_abs_qRobinHopCorr_sub_qRobinOp_div_meshStep hx₀ α g b zd M₂)

/-- Fixed-$\alpha$ mesh-refinement optimal cost convergence
$\lim_{n \to \infty} J_{2\alpha}^h(q_{\alpha_{op}}^h) = J_{2\alpha}(q_{\alpha_{op}})$ along
$(P_{2\alpha}^h) \to (P_{2\alpha})$. -/
theorem tendsto_discreteCostJ2Robin_opt_atTop_nat {x₀ y₀ α M₂ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hα : 0 < α) (hM₂ : 0 < M₂) (g b zd : ℝ) :
    Tendsto (fun n ↦ discreteCostJ2Robin x₀ y₀ n α g b zd M₂ (qRobinHopCorr x₀ n α g b zd M₂))
      atTop (nhds (costJ2Robin x₀ y₀ α g b zd M₂ (qRobinOp x₀ α g b zd M₂))) :=
  tendsto_of_abs_sub_div_meshStep hx₀
    (tendsto_abs_discreteCostJ2Robin_opt_sub_div_meshStep hx₀ hy₀ hα hM₂ g b zd)

/-- Fixed-$\alpha$ mesh-refinement optimal state convergence
$\lim_{n \to \infty} \|u^h_{\alpha, q_{\alpha_{op}}^h} - u_{\alpha, q_{\alpha_{op}}}\|_H = 0$ along
$(P_{2\alpha}^h) \to (P_{2\alpha})$. -/
theorem tendsto_hNorm_discreteRobinState_opt_sub_atTop_nat {x₀ y₀ α : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hα : 0 < α) (g b zd M₂ : ℝ) :
    Tendsto (fun n ↦ hNorm x₀ y₀
        (fun p ↦ discreteRobinState x₀ n α g (qRobinHopCorr x₀ n α g b zd M₂) b p -
          exactRobinState x₀ α g (qRobinOp x₀ α g b zd M₂) b p)) atTop (nhds 0) :=
  tendsto_zero_of_div_meshStep hx₀
    (tendsto_hNorm_discreteRobinState_opt_sub_div_meshStep hx₀ hy₀ hα g b zd M₂)

/-- Fixed-mesh convergence $\lim_{\alpha \to \infty} q_{\alpha_{op}}^h = q_{op}^h$ along the left
vertical edge $(P_{2\alpha}^h) \to (P_2^h)$ of the boundary heat-flux convergence diagram. -/
theorem tendsto_qRobinHopCorr_atTop_alpha {x₀ M₂ : ℝ} (hx₀ : 0 < x₀) (hM₂ : 0 < M₂)
    (n : ℕ) (g b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ qRobinHopCorr x₀ n α g b zd M₂) atTop
      (nhds (qhop x₀ n g b zd M₂)) := by
  simpa [qRobinHopCorr_def, qhop_def] using
    ((tendsto_qRobinOp_atTop hx₀ hM₂ g b zd).sub
      ((tendsto_b1FluxRobin_atTop hx₀ hM₂).mul_const (g * meshStep x₀ n / 6))).sub
      ((tendsto_b2FluxRobinCorr_atTop hx₀ hM₂).mul_const (g * meshStep x₀ n ^ 2 / (24 * x₀)))

/-- Continuous optimal cost convergence
$\lim_{\alpha \to \infty} J_{2\alpha}(q_{\alpha_{op}}) = J_2(q_{op})$ along the right vertical edge
$(P_{2\alpha}) \to (P_2)$ of the boundary heat-flux convergence diagram. -/
theorem tendsto_costJ2Robin_qRobinOp_atTop {x₀ y₀ M₂ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hM₂ : 0 < M₂) (g b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ costJ2Robin x₀ y₀ α g b zd M₂ (qRobinOp x₀ α g b zd M₂)) atTop
      (nhds (costJ2 x₀ y₀ g b zd M₂ (qop x₀ g b zd M₂))) := by
  let ψ : ℝ × ℝ → ℝ := fun p ↦ (x₀ * y₀ / 2) *
    (p.1 ^ 2 * x₀ ^ 2 * (1 / 3 + M₂ / x₀ ^ 3) +
      p.1 * x₀ * (-(5 / 12) * g * x₀ ^ 2 - (p.2 - zd)) +
      (2 / 15) * g ^ 2 * x₀ ^ 4 + (p.2 - zd) ^ 2 + (2 / 3) * g * x₀ ^ 2 * (p.2 - zd))
  have hψ : Continuous ψ := by dsimp [ψ]; fun_prop
  have hq := tendsto_qRobinOp_atTop hx₀ hM₂ g b zd
  have hb : Tendsto (fun α : ℝ ↦ b + (g * x₀ - qRobinOp x₀ α g b zd M₂) * α⁻¹) atTop (nhds b) := by
    simpa using ((hq.const_sub (g * x₀)).mul tendsto_inv_alpha_zero).const_add b
  have hlim := hψ.continuousAt.tendsto.comp (hq.prodMk_nhds hb)
  have hgoal : ψ (qop x₀ g b zd M₂, b) = costJ2 x₀ y₀ g b zd M₂ (qop x₀ g b zd M₂) :=
    (costJ2_eq hx₀ hy₀ g b zd M₂ (qop x₀ g b zd M₂)).symm
  rw [← hgoal]
  refine hlim.congr fun α ↦ ?_
  dsimp [ψ]
  rw [costJ2Robin_eq_costJ2_shift, costJ2_eq hx₀ hy₀]
  simp only [div_eq_mul_inv]

/-- Continuous optimal state $L^2(\Omega)$ convergence
$\lim_{\alpha \to \infty} \|u_{\alpha, q_{\alpha_{op}}} - u_{q_{op}}\|_H = 0$ along
$(P_{2\alpha}) \to (P_2)$. -/
theorem tendsto_hNorm_exactRobinState_qRobinOp_sub_atTop {x₀ y₀ M₂ : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hM₂ : 0 < M₂) (g b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ hNorm x₀ y₀
        (fun pt ↦ exactRobinState x₀ α g (qRobinOp x₀ α g b zd M₂) b pt -
          exactState x₀ g (qop x₀ g b zd M₂) b pt))
      atTop (nhds 0) := by
  have hq := tendsto_qRobinOp_atTop hx₀ hM₂ g b zd
  refine tendsto_hNorm_affine_zero hx₀ hy₀
    (c₀ := fun α ↦ (g * x₀ - qRobinOp x₀ α g b zd M₂) * α⁻¹)
    (c₁ := fun α ↦ -(qRobinOp x₀ α g b zd M₂ - qop x₀ g b zd M₂))
    (by simpa using (hq.const_sub (g * x₀)).mul tendsto_inv_alpha_zero)
    (by simpa using (hq.sub_const (qop x₀ g b zd M₂)).neg) fun α x _ y _ ↦ ?_
  rw [exactRobinState_apply, exactState_apply, div_eq_mul_inv]; ring

/-- Fixed-mesh discrete optimal cost convergence
$\lim_{\alpha \to \infty} J_{2\alpha}^h(q_{\alpha_{op}}^h) = J_2^h(q_{op}^h)$ along
$(P_{2\alpha}^h) \to (P_2^h)$. -/
theorem tendsto_discreteCostJ2Robin_opt_atTop_alpha {x₀ y₀ M₂ : ℝ} {n : ℕ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hM₂ : 0 < M₂) (hn : 0 < n) (g b zd : ℝ) :
    Tendsto (fun α : ℝ ↦
        discreteCostJ2Robin x₀ y₀ n α g b zd M₂ (qRobinHopCorr x₀ n α g b zd M₂))
      atTop (nhds (discreteCostJ2 x₀ y₀ n g b zd M₂ (qhop x₀ n g b zd M₂))) := by
  set h := meshStep x₀ n
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ (x₀ * y₀ / 2) *
    (p.1 ^ 2 * x₀ ^ 2 * (1 / 3 + M₂ / x₀ ^ 3) +
      p.1 * x₀ * (-(5 / 12) * g * x₀ ^ 2 - (p.2 - zd)) +
      (2 / 15) * g ^ 2 * x₀ ^ 4 + (p.2 - zd) ^ 2 + (2 / 3) * g * x₀ ^ 2 * (p.2 - zd) +
      h * g * x₀ * ((1 / 3) * p.1 * x₀ - (5 / 24) * g * x₀ ^ 2 - (1 / 2) * (p.2 - zd)) +
      h ^ 2 * g * ((1 / 36) * x₀ ^ 2 * g - (1 / 6) * (p.2 - zd) + (1 / 12) * p.1 * x₀) +
      (1 / 24) * h ^ 3 * g ^ 2 * x₀ + (1 / 180) * h ^ 4 * g ^ 2)
  have hΨ : Continuous Ψ := by dsimp [Ψ]; fun_prop
  have hqh := tendsto_qRobinHopCorr_atTop_alpha hx₀ hM₂ n g b zd
  have hb : Tendsto (fun α : ℝ ↦
      b + (g * x₀ - qRobinHopCorr x₀ n α g b zd M₂) * α⁻¹ - (g * h) * α⁻¹) atTop (nhds b) := by
    have h1 : Tendsto (fun α : ℝ ↦ (g * x₀ - qRobinHopCorr x₀ n α g b zd M₂) * α⁻¹)
        atTop (nhds 0) := by simpa using (hqh.const_sub (g * x₀)).mul tendsto_inv_alpha_zero
    have h2 : Tendsto (fun α : ℝ ↦ (g * h) * α⁻¹) atTop (nhds 0) := by
      simpa using tendsto_inv_alpha_zero.const_mul (g * h)
    simpa using (h1.const_add b).sub h2
  have hlim := hΨ.continuousAt.tendsto.comp (hqh.prodMk_nhds hb)
  have hgoal : Ψ (qhop x₀ n g b zd M₂, b) =
      discreteCostJ2 x₀ y₀ n g b zd M₂ (qhop x₀ n g b zd M₂) := by
    rw [discreteCostJ2_eq hx₀ hy₀ hn, costJ2_eq hx₀ hy₀]; dsimp [Ψ, h]; ring
  rw [← hgoal]
  refine hlim.congr fun α ↦ ?_
  rw [discreteCostJ2Robin_eq_discreteCostJ2_shift, discreteCostJ2_eq hx₀ hy₀ hn, costJ2_eq hx₀ hy₀]
  dsimp [Ψ, h]; simp only [div_eq_mul_inv]; ring

/-- Fixed-mesh discrete optimal state $L^2(\Omega)$ convergence
$\lim_{\alpha \to \infty} \|u^h_{\alpha, q_{\alpha_{op}}^h} - u^h_{q_{op}^h}\|_H = 0$ along
$(P_{2\alpha}^h) \to (P_2^h)$. -/
theorem tendsto_hNorm_discreteRobinState_opt_sub_atTop_alpha {x₀ y₀ M₂ : ℝ} {n : ℕ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hM₂ : 0 < M₂) (g b zd : ℝ) :
    Tendsto (fun α : ℝ ↦ hNorm x₀ y₀
        (fun pt ↦ discreteRobinState x₀ n α g (qRobinHopCorr x₀ n α g b zd M₂) b pt -
          discreteState x₀ n g (qhop x₀ n g b zd M₂) b pt))
      atTop (nhds 0) := by
  have hqh := tendsto_qRobinHopCorr_atTop_alpha hx₀ hM₂ n g b zd
  refine tendsto_hNorm_affine_zero hx₀ hy₀
    (c₀ := fun α ↦ ((g * x₀ - qRobinHopCorr x₀ n α g b zd M₂) - g * meshStep x₀ n) * α⁻¹)
    (c₁ := fun α ↦ -(qRobinHopCorr x₀ n α g b zd M₂ - qhop x₀ n g b zd M₂))
    (by
      simpa using (((hqh.const_sub (g * x₀)).sub_const (g * meshStep x₀ n)).mul
        tendsto_inv_alpha_zero))
    (by simpa using (hqh.sub_const (qhop x₀ n g b zd M₂)).neg) fun α x _ y _ ↦ ?_
  rw [discreteRobinState_def, discreteState_def]; simp only [div_eq_mul_inv]; ring

/-- Joint double convergence $\lim_{(n, \alpha) \to (\infty, +\infty)} q_{\alpha_{op}}^h = q_{op}$
of the discrete Robin optimal boundary flux to the continuous Dirichlet optimal flux along
`Filter.atTop ×ˢ Filter.atTop`. -/
theorem tendsto_qRobinHopCorr_prod_atTop {x₀ M₂ : ℝ} (hx₀ : 0 < x₀) (hM₂ : 0 < M₂)
    (g b zd : ℝ) :
    Tendsto (fun p : ℕ × ℝ ↦ qRobinHopCorr x₀ p.1 p.2 g b zd M₂)
      (atTop ×ˢ atTop) (nhds (qop x₀ g b zd M₂)) := by
  have hh : Tendsto (fun p : ℕ × ℝ ↦ meshStep x₀ p.1) (atTop ×ˢ atTop) (nhds 0) :=
    (tendsto_meshStep_zero x₀).comp tendsto_fst
  have hqα : Tendsto (fun p : ℕ × ℝ ↦ qRobinOp x₀ p.2 g b zd M₂)
      (atTop ×ˢ atTop) (nhds (qop x₀ g b zd M₂)) :=
    (tendsto_qRobinOp_atTop hx₀ hM₂ g b zd).comp tendsto_snd
  have hb1 : Tendsto (fun p : ℕ × ℝ ↦ b1FluxRobin x₀ p.2 M₂)
      (atTop ×ˢ atTop) (nhds (b1Flux x₀ M₂)) :=
    (tendsto_b1FluxRobin_atTop hx₀ hM₂).comp tendsto_snd
  have hb2 : Tendsto (fun p : ℕ × ℝ ↦ b2FluxRobinCorr x₀ p.2 M₂)
      (atTop ×ˢ atTop) (nhds (b2Flux x₀ M₂)) :=
    (tendsto_b2FluxRobinCorr_atTop hx₀ hM₂).comp tendsto_snd
  have ht1 : Tendsto (fun p : ℕ × ℝ ↦ b1FluxRobin x₀ p.2 M₂ * (g * meshStep x₀ p.1 / 6))
      (atTop ×ˢ atTop) (nhds 0) := by
    simpa using hb1.mul ((hh.const_mul g).div_const 6)
  have ht2 : Tendsto
      (fun p : ℕ × ℝ ↦ b2FluxRobinCorr x₀ p.2 M₂ * (g * meshStep x₀ p.1 ^ 2 / (24 * x₀)))
      (atTop ×ˢ atTop) (nhds 0) := by
    simpa using hb2.mul (((hh.pow 2).const_mul g).div_const (24 * x₀))
  simpa [qRobinHopCorr_def] using (hqα.sub ht1).sub ht2

/-- Joint double convergence
$\lim_{(n, \alpha) \to (\infty, +\infty)} J_{2\alpha}^h(q_{\alpha_{op}}^h) = J_2(q_{op})$ of the
discrete Robin optimal cost to the continuous Dirichlet optimal cost along
`Filter.atTop ×ˢ Filter.atTop`. -/
theorem tendsto_discreteCostJ2Robin_opt_prod_atTop {x₀ y₀ M₂ : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hM₂ : 0 < M₂) (g b zd : ℝ) :
    Tendsto
      (fun p : ℕ × ℝ ↦
        discreteCostJ2Robin x₀ y₀ p.1 p.2 g b zd M₂ (qRobinHopCorr x₀ p.1 p.2 g b zd M₂))
      (atTop ×ˢ atTop) (nhds (costJ2 x₀ y₀ g b zd M₂ (qop x₀ g b zd M₂))) := by
  let Ξ : (ℝ × ℝ) × ℝ → ℝ := fun s ↦
    let q := s.1.1; let b' := s.1.2; let h := s.2
    (x₀ * y₀ / 2) *
      (q ^ 2 * x₀ ^ 2 * (1 / 3 + M₂ / x₀ ^ 3) +
        q * x₀ * (-(5 / 12) * g * x₀ ^ 2 - (b' - zd)) +
        (2 / 15) * g ^ 2 * x₀ ^ 4 + (b' - zd) ^ 2 + (2 / 3) * g * x₀ ^ 2 * (b' - zd) +
        h * g * x₀ * ((1 / 3) * q * x₀ - (5 / 24) * g * x₀ ^ 2 - (1 / 2) * (b' - zd)) +
        h ^ 2 * g * ((1 / 36) * x₀ ^ 2 * g - (1 / 6) * (b' - zd) + (1 / 12) * q * x₀) +
        (1 / 24) * h ^ 3 * g ^ 2 * x₀ + (1 / 180) * h ^ 4 * g ^ 2)
  have hΞ : Continuous Ξ := by dsimp [Ξ]; fun_prop
  have hh : Tendsto (fun p : ℕ × ℝ ↦ meshStep x₀ p.1) (atTop ×ˢ atTop) (nhds 0) :=
    (tendsto_meshStep_zero x₀).comp tendsto_fst
  have hinv : Tendsto (fun p : ℕ × ℝ ↦ p.2⁻¹) (atTop ×ˢ atTop) (nhds 0) :=
    tendsto_inv_alpha_zero.comp tendsto_snd
  have hq := tendsto_qRobinHopCorr_prod_atTop hx₀ hM₂ g b zd
  have hb : Tendsto (fun p : ℕ × ℝ ↦
      b + (g * x₀ - qRobinHopCorr x₀ p.1 p.2 g b zd M₂) * p.2⁻¹ -
        (g * meshStep x₀ p.1) * p.2⁻¹) (atTop ×ˢ atTop) (nhds b) := by
    have h1 : Tendsto (fun p : ℕ × ℝ ↦ (g * x₀ - qRobinHopCorr x₀ p.1 p.2 g b zd M₂) * p.2⁻¹)
        (atTop ×ˢ atTop) (nhds 0) := by simpa using (hq.const_sub (g * x₀)).mul hinv
    have h2 : Tendsto (fun p : ℕ × ℝ ↦ (g * meshStep x₀ p.1) * p.2⁻¹)
        (atTop ×ˢ atTop) (nhds 0) := by simpa using (hh.const_mul g).mul hinv
    simpa using (h1.const_add b).sub h2
  have hlim := hΞ.continuousAt.tendsto.comp ((hq.prodMk_nhds hb).prodMk_nhds hh)
  have hgoal : Ξ ((qop x₀ g b zd M₂, b), 0) = costJ2 x₀ y₀ g b zd M₂ (qop x₀ g b zd M₂) := by
    rw [costJ2_eq hx₀ hy₀]; dsimp [Ξ]; ring
  rw [← hgoal]
  refine hlim.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0)] with p hp1
  rw [discreteCostJ2Robin_eq_discreteCostJ2_shift, discreteCostJ2_eq hx₀ hy₀ hp1,
    costJ2_eq hx₀ hy₀]
  dsimp [Ξ]; simp only [div_eq_mul_inv]; ring

/-- Joint double convergence
$\lim_{(n, \alpha) \to (\infty, +\infty)} \|u^h_{\alpha, q_{\alpha_{op}}^h} - u_{q_{op}}\|_H = 0$
of the discrete Robin optimal state to the continuous Dirichlet optimal state in $L^2(\Omega)$
along `Filter.atTop ×ˢ Filter.atTop`. -/
theorem tendsto_hNorm_discreteRobinState_opt_sub_exactState_qop_prod_atTop {x₀ y₀ M₂ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hM₂ : 0 < M₂) (g b zd : ℝ) :
    Tendsto
      (fun p : ℕ × ℝ ↦ hNorm x₀ y₀
        (fun pt ↦ discreteRobinState x₀ p.1 p.2 g (qRobinHopCorr x₀ p.1 p.2 g b zd M₂) b pt -
          exactState x₀ g (qop x₀ g b zd M₂) b pt))
      (atTop ×ˢ atTop) (nhds 0) := by
  let Ωpoly : (ℝ × ℝ) × ℝ → ℝ := fun s ↦
    let δ := s.1.1; let d := s.1.2; let h := s.2
    x₀ * y₀ *
      (d ^ 2 - d * (δ * x₀ + (1 / 2) * g * x₀ * h + (1 / 6) * g * h ^ 2) +
        (1 / 3) * δ ^ 2 * x₀ ^ 2 + g * δ * h * ((1 / 3) * x₀ ^ 2 + (1 / 12) * x₀ * h) +
        g ^ 2 * h ^ 2 * ((1 / 12) * x₀ ^ 2 + (1 / 24) * x₀ * h + (1 / 120) * h ^ 2))
  have hΩ : Continuous Ωpoly := by dsimp [Ωpoly]; fun_prop
  have hh : Tendsto (fun p : ℕ × ℝ ↦ meshStep x₀ p.1) (atTop ×ˢ atTop) (nhds 0) :=
    (tendsto_meshStep_zero x₀).comp tendsto_fst
  have hinv : Tendsto (fun p : ℕ × ℝ ↦ p.2⁻¹) (atTop ×ˢ atTop) (nhds 0) :=
    tendsto_inv_alpha_zero.comp tendsto_snd
  have hq := tendsto_qRobinHopCorr_prod_atTop hx₀ hM₂ g b zd
  have hδ : Tendsto (fun p : ℕ × ℝ ↦ qRobinHopCorr x₀ p.1 p.2 g b zd M₂ - qop x₀ g b zd M₂)
      (atTop ×ˢ atTop) (nhds 0) := by simpa using hq.sub_const (qop x₀ g b zd M₂)
  have hd : Tendsto (fun p : ℕ × ℝ ↦
      (g * x₀ - qRobinHopCorr x₀ p.1 p.2 g b zd M₂) * p.2⁻¹ -
        (g * meshStep x₀ p.1) * p.2⁻¹) (atTop ×ˢ atTop) (nhds 0) := by
    have h1 : Tendsto (fun p : ℕ × ℝ ↦ (g * x₀ - qRobinHopCorr x₀ p.1 p.2 g b zd M₂) * p.2⁻¹)
        (atTop ×ˢ atTop) (nhds 0) := by simpa using (hq.const_sub (g * x₀)).mul hinv
    have h2 : Tendsto (fun p : ℕ × ℝ ↦ (g * meshStep x₀ p.1) * p.2⁻¹)
        (atTop ×ˢ atTop) (nhds 0) := by simpa using (hh.const_mul g).mul hinv
    simpa using h1.sub h2
  have hsq : Tendsto (fun p : ℕ × ℝ ↦ hNorm x₀ y₀
      (fun pt ↦ discreteRobinState x₀ p.1 p.2 g (qRobinHopCorr x₀ p.1 p.2 g b zd M₂) b pt -
        exactState x₀ g (qop x₀ g b zd M₂) b pt) ^ 2) (atTop ×ˢ atTop) (nhds 0) := by
    have hlim : Tendsto (Ωpoly ∘ fun p : ℕ × ℝ ↦
        ((qRobinHopCorr x₀ p.1 p.2 g b zd M₂ - qop x₀ g b zd M₂,
            (g * x₀ - qRobinHopCorr x₀ p.1 p.2 g b zd M₂) * p.2⁻¹ -
              (g * meshStep x₀ p.1) * p.2⁻¹),
          meshStep x₀ p.1)) (atTop ×ˢ atTop) (nhds 0) := by
      simpa [Ωpoly] using hΩ.continuousAt.tendsto.comp ((hδ.prodMk_nhds hd).prodMk_nhds hh)
    refine hlim.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0)] with p hp1
    let d := (g * x₀ - qRobinHopCorr x₀ p.1 p.2 g b zd M₂) * p.2⁻¹ -
      (g * meshStep x₀ p.1) * p.2⁻¹
    have hfun : (fun pt ↦ discreteRobinState x₀ p.1 p.2 g
          (qRobinHopCorr x₀ p.1 p.2 g b zd M₂) b pt - exactState x₀ g (qop x₀ g b zd M₂) b pt) =
        (fun pt ↦ discreteState x₀ p.1 g (qRobinHopCorr x₀ p.1 p.2 g b zd M₂) b pt -
          exactState x₀ g (qop x₀ g b zd M₂) b pt + d) := by
      ext pt
      rw [discreteRobinState_def, discreteState_def, exactState_def]
      dsimp [d]; simp only [div_eq_mul_inv]; ring
    rw [hfun, hNorm_sq_discreteState_sub_exactState_add hx₀ hy₀ hp1]
    dsimp [Ωpoly, d]
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun p ↦ Real.sqrt_sq (hNorm_nonneg _ _ _)

end Papers.arxiv_2603_11313
