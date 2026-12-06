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

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2603_11313.MeshIntegrals
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2603_11313.FluxControl

/-!
# Boundary Temperature Optimal Control: Dirichlet Problem $(P_3)$ and Discretization $(P_3^h)$

This module formalizes Subsection 5.1 of `arXiv:2603.11313v1`: the continuous boundary temperature
optimal control problem $(P_3)$ on $\Gamma_1$ (with $H^{1/2}(\Gamma_1)$ Slobodeckij norm penalty)
associated with system $(S)$, together with its finite-difference discrete counterpart $(P_3^h)$
associated with $(S^h)$. We prove the explicit quadratic representations of $J_3(b)$ and $J_3^h(b)$,
unique global optimality of $b_{op}$ and $b_{op}^h$, exact finite-$h$ $L^2(\Omega)$ state and
$x$-derivative error identities, and the first-order asymptotic rates $C_{12}, C_{13}, C_{14},
C_{15}, C_{16}$ as $n \to \infty$ ($h = x_0 / n \to 0$).

## Main declarations

* `Papers.arxiv_2603_11313.costJ3_eq`, `discreteCostJ3_eq`: explicit polynomial evaluations of
  $J_3(b)$ and $J_3^h(b)$ using `bNorm_sq_const`.
* `Papers.arxiv_2603_11313.bop`, `costJ3_unique_minimizer`: continuous optimal boundary
  temperature $b_{op}$ and its unique global optimality for $(P_3)$.
* `Papers.arxiv_2603_11313.e1Temp`, `bhop`, `discreteCostJ3_unique_minimizer`: discrete optimal
  boundary temperature $b_{op}^h$ and its unique global optimality for $(P_3^h)$.
* `Papers.arxiv_2603_11313.c12`, `c13`, `c14Stated`, `c14Corr`, `c15`, `c15_radicand_eq_sos`,
  `c16Stated`, `c16Corr`: first-order error constants and positivity decomposition.
* `Papers.arxiv_2603_11313.tendsto_abs_discreteCostJ3_sub_costJ3_div_meshStep`,
  `tendsto_abs_bhop_sub_bop_div_meshStep`,
  `tendsto_abs_discreteCostJ3_bhop_sub_costJ3_bop_div_meshStep`,
  `tendsto_hNorm_discreteState_bhop_sub_exactState_bop_div_meshStep`,
  `tendsto_hNorm_partialX_discreteState_bhop_sub_exactState_bop_div_meshStep`: first-order
  asymptotic convergence rates, together with counterexamples refuting `c14Stated` for $g < 0$ and
  `c16Stated` for $g \ne 0$.

## Source correspondence

* `arXiv:2603.11313v1`, Subsection 5.1: Equations (72)–(80), Lemma 15, Lemma 16, and
  Lemma 17.

## Formalization notes

1. Equation (73) prints $1 + M / x_0$ in place of $1 + M_3 / x_0$, and Equation (79) prints an
   extraneous factor $b$ in the constant linear perturbation term
   $-\frac{x_0 y_0}{2} g h (x_0 / 2 + h / 6)$ of $\frac{d}{db} J_3^h(b)$ (`bop` and `bhop` encode
   the exact minimizers).
2. In the proof of Equation (78) (Lemma 16(b)), the display for $C_{14}$ writes an un-absoluted
   prefactor $\frac{x_0^2 y_0 g}{2}$, which becomes negative when $g < 0$. `c14Corr` uses $|g|$, and
   `not_tendsto_abs_discreteCostJ3_bhop_sub_costJ3_bop_div_meshStep_c14Stated` refutes `c14Stated`
   on strictly positive domain/weight parameters with $g = -1$.
3. In the proof of Equation (80) (Lemma 17(b)), $C_{16}$ is displayed as
   $|g|\sqrt{x_0 y_0 / 2}$, whereas $\partial_x u^h_b - \partial_x u_{b'}$ is independent of $b, b'$
   and integrates to $|g|\sqrt{x_0 y_0 / 3}\,h$ (`c16Corr`), refuted for `c16Stated` by
   `not_tendsto_hNorm_partialX_discreteState_bhop_sub_div_meshStep_c16Stated`.
-/

public section

namespace Papers.arxiv_2603_11313

open Filter MeasureTheory Set

/-! ### Continuous boundary temperature problem $(P_3)$ -/

private theorem costJ3_eq_costJ2_zero_add (x₀ y₀ g q zd M₃ b : ℝ) :
    costJ3 x₀ y₀ g q zd M₃ b =
      costJ2 x₀ y₀ g b zd 0 q + (M₃ / 2) * bNorm y₀ (fun _ ↦ b) ^ 2 := by
  rw [costJ3_def, costJ2_def]; ring

private theorem discreteCostJ3_sub_costJ3_eq (x₀ y₀ : ℝ) (n : ℕ) (g q zd M₃ b : ℝ) :
    discreteCostJ3 x₀ y₀ n g q zd M₃ b - costJ3 x₀ y₀ g q zd M₃ b =
      discreteCostJ2 x₀ y₀ n g b zd 0 q - costJ2 x₀ y₀ g b zd 0 q := by
  rw [discreteCostJ3_def, costJ3_def, discreteCostJ2_def, costJ2_def]; ring

/-- Explicit quadratic evaluation of the continuous boundary temperature cost functional $J_3(b)$
using the $H^{1/2}(\Gamma_1)$ norm evaluation `bNorm_sq_const`. -/
theorem costJ3_eq {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (g q zd M₃ b : ℝ) :
    costJ3 x₀ y₀ g q zd M₃ b =
      (x₀ * y₀ / 2) *
        (b ^ 2 * (1 + M₃ / x₀) + b * (2 * g * x₀ ^ 2 / 3 - q * x₀ - 2 * zd) +
          (2 * g ^ 2 * x₀ ^ 4 / 15 - 5 * g * q * x₀ ^ 3 / 12 +
            (x₀ ^ 2 / 3) * (q ^ 2 - 2 * g * zd) + zd * (zd + q * x₀))) := by
  rw [costJ3_eq_costJ2_zero_add, costJ2_eq hx₀ hy₀, bNorm_sq_const hy₀]
  have hx₀0 : x₀ ≠ 0 := hx₀.ne'
  field_simp; ring

/-- Continuous optimal boundary temperature
$b_{op} = \frac{-g x_0^2 / 3 + q x_0 / 2 + z_d}{1 + M_3 / x_0}$ for problem $(P_3)$. -/
@[nolint defsWithUnderscore] noncomputable def bop (x₀ g q zd M₃ : ℝ) : ℝ :=
  (-(g * x₀ ^ 2) / 3 + q * x₀ / 2 + zd) / (1 + M₃ / x₀)

theorem bop_def (x₀ g q zd M₃ : ℝ) :
    bop x₀ g q zd M₃ = (-(g * x₀ ^ 2) / 3 + q * x₀ / 2 + zd) / (1 + M₃ / x₀) := by rfl

/-- Unique global optimality of $b_{op}$ for the continuous boundary temperature functional $J_3$
over $\mathbb{R}$. -/
theorem costJ3_unique_minimizer {x₀ y₀ M₃ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hM₃ : 0 < M₃)
    (g q zd : ℝ) :
    IsLeast (range (costJ3 x₀ y₀ g q zd M₃)) (costJ3 x₀ y₀ g q zd M₃ (bop x₀ g q zd M₃)) ∧
      ∀ b, costJ3 x₀ y₀ g q zd M₃ (bop x₀ g q zd M₃) ≤ costJ3 x₀ y₀ g q zd M₃ b ∧
        (costJ3 x₀ y₀ g q zd M₃ b = costJ3 x₀ y₀ g q zd M₃ (bop x₀ g q zd M₃) ↔
          b = bop x₀ g q zd M₃) := by
  let A := (x₀ * y₀ / 2) * (1 + M₃ / x₀)
  let B := (x₀ * y₀ / 2) * (2 * g * x₀ ^ 2 / 3 - q * x₀ - 2 * zd)
  let C := (x₀ * y₀ / 2) *
    (2 * g ^ 2 * x₀ ^ 4 / 15 - 5 * g * q * x₀ ^ 3 / 12 +
      (x₀ ^ 2 / 3) * (q ^ 2 - 2 * g * zd) + zd * (zd + q * x₀))
  have hA : 0 < A := by dsimp [A]; positivity
  refine quadratic_unique_minimizer (B := B) (C := C) hA (fun b ↦ ?_) ?_
  · rw [costJ3_eq hx₀ hy₀.le]; dsimp [A, B, C]; ring
  · rw [bop_def]; dsimp [A, B]
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    have hy₀0 : y₀ ≠ 0 := hy₀.ne'
    have hden : (1 : ℝ) + M₃ / x₀ ≠ 0 := by positivity
    field_simp; ring

/-- Explicit formula for the continuous optimal temperature state $u_{b_{op}}(x, y)$. -/
theorem exactState_bop_apply (x₀ g q zd M₃ x y : ℝ) :
    exactState x₀ g q (bop x₀ g q zd M₃) (x, y) =
      -(1 / 2) * g * x ^ 2 + (g * x₀ - q) * x + bop x₀ g q zd M₃ :=
  exactState_apply x₀ g q (bop x₀ g q zd M₃) x y

/-! ### Discrete problem $(P_3^h)$, cost rate $C_{12}$, and the $C_{14}$ sign discrepancy -/

/-- Explicit polynomial representation of the discrete boundary temperature cost functional
$J_3^h(b)$ as a perturbation of $J_3(b)$ in powers of $h = x_0 / n$. -/
theorem discreteCostJ3_eq {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hn : 0 < n)
    (g q zd M₃ b : ℝ) :
    discreteCostJ3 x₀ y₀ n g q zd M₃ b =
      let h := meshStep x₀ n
      costJ3 x₀ y₀ g q zd M₃ b +
        (x₀ * y₀ * g / 2) *
          (-b * h * (x₀ / 2 + h / 6) +
            h * x₀ * ((1 / 3) * q * x₀ - (5 / 24) * g * x₀ ^ 2 + zd / 2) +
            (1 / 6) * h ^ 2 * (q * x₀ / 2 + (1 / 6) * g * x₀ ^ 2 + zd) +
            (1 / 24) * g * h ^ 3 * x₀ + (1 / 180) * g * h ^ 4) := by
  have hdiff := discreteCostJ3_sub_costJ3_eq x₀ y₀ n g q zd M₃ b
  rw [discreteCostJ2_eq hx₀ hy₀ hn] at hdiff
  dsimp only at hdiff
  linarith

/-- Asymptotic first-order constant
$C_{12} = \frac{1}{2} x_0^2 y_0 |g| \left|-\frac{b}{2} + \frac{q x_0}{3} -
  \frac{5 g x_0^2}{24} + \frac{z_d}{2}\right|$ for $|J_3^h(b) - J_3(b)|$. -/
@[nolint defsWithUnderscore] noncomputable def c12 (x₀ y₀ g q b zd : ℝ) : ℝ :=
  (1 / 2) * x₀ ^ 2 * y₀ * |g| * |-b / 2 + q * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 + zd / 2|

theorem c12_def (x₀ y₀ g q b zd : ℝ) :
    c12 x₀ y₀ g q b zd =
      (1 / 2) * x₀ ^ 2 * y₀ * |g| * |-b / 2 + q * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 + zd / 2| := by
  rfl

/-- First-order convergence rate $\lim_{n \to \infty} |J_3^h(b) - J_3(b)| / h = C_{12}$ for fixed
constant boundary temperature $b \in \mathbb{R}$. -/
theorem tendsto_abs_discreteCostJ3_sub_costJ3_div_meshStep {x₀ y₀ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (g q zd M₃ b : ℝ) :
    Tendsto (fun n : ℕ ↦
        |discreteCostJ3 x₀ y₀ n g q zd M₃ b - costJ3 x₀ y₀ g q zd M₃ b| / meshStep x₀ n)
      atTop (nhds (c12 x₀ y₀ g q b zd)) := by
  let a₀ := ((1 / 2) * x₀ ^ 2 * y₀) * g * (-b / 2 + q * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 + zd / 2)
  let P : ℝ → ℝ := fun h ↦ (x₀ * y₀ * g / 2) *
    (-b * (x₀ / 2 + h / 6) + x₀ * ((1 / 3) * q * x₀ - (5 / 24) * g * x₀ ^ 2 + zd / 2) +
      (1 / 6) * h * (q * x₀ / 2 + (1 / 6) * g * x₀ ^ 2 + zd) +
      (1 / 24) * g * h ^ 2 * x₀ + (1 / 180) * g * h ^ 3)
  have ha₀ : |a₀| = c12 x₀ y₀ g q b zd := by
    dsimp [a₀]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2) * x₀ ^ 2 * y₀), c12_def]
  rw [← ha₀]
  refine tendsto_abs_div_meshStep hx₀ P (by dsimp [P]; fun_prop) (by dsimp [P, a₀]; ring)
    fun n hn ↦ ?_
  rw [discreteCostJ3_eq hx₀ hy₀ hn]; dsimp [P]; ring

/-- Auxiliary coefficient $E_1 = \frac{1}{4 (1 + M_3 / x_0)}$ in the discrete optimal boundary
temperature $b_{op}^h$. -/
@[nolint defsWithUnderscore] noncomputable def e1Temp (x₀ M₃ : ℝ) : ℝ :=
  1 / (4 * (1 + M₃ / x₀))

theorem e1Temp_def (x₀ M₃ : ℝ) : e1Temp x₀ M₃ = 1 / (4 * (1 + M₃ / x₀)) := by rfl

/-- Discrete optimal boundary temperature
$b_{op}^h = b_{op} + E_1 g x_0 h \left(1 + \frac{h}{3 x_0}\right)$ for problem $(P_3^h)$. -/
@[nolint defsWithUnderscore] noncomputable def bhop (x₀ : ℝ) (n : ℕ) (g q zd M₃ : ℝ) : ℝ :=
  bop x₀ g q zd M₃ + e1Temp x₀ M₃ * g * x₀ * meshStep x₀ n * (1 + meshStep x₀ n / (3 * x₀))

theorem bhop_def (x₀ : ℝ) (n : ℕ) (g q zd M₃ : ℝ) :
    bhop x₀ n g q zd M₃ =
      bop x₀ g q zd M₃ +
        e1Temp x₀ M₃ * g * x₀ * meshStep x₀ n * (1 + meshStep x₀ n / (3 * x₀)) := by rfl

/-- Unique global optimality of $b_{op}^h$ for the discrete boundary temperature functional $J_3^h$
over $\mathbb{R}$. -/
theorem discreteCostJ3_unique_minimizer {x₀ y₀ M₃ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hM₃ : 0 < M₃) (hn : 0 < n) (g q zd : ℝ) :
    IsLeast (range (discreteCostJ3 x₀ y₀ n g q zd M₃))
        (discreteCostJ3 x₀ y₀ n g q zd M₃ (bhop x₀ n g q zd M₃)) ∧
      ∀ b, discreteCostJ3 x₀ y₀ n g q zd M₃ (bhop x₀ n g q zd M₃) ≤
          discreteCostJ3 x₀ y₀ n g q zd M₃ b ∧
        (discreteCostJ3 x₀ y₀ n g q zd M₃ b =
            discreteCostJ3 x₀ y₀ n g q zd M₃ (bhop x₀ n g q zd M₃) ↔
          b = bhop x₀ n g q zd M₃) := by
  set h := meshStep x₀ n
  let A := (x₀ * y₀ / 2) * (1 + M₃ / x₀)
  let B := (x₀ * y₀ / 2) * (2 * g * x₀ ^ 2 / 3 - q * x₀ - 2 * zd - g * h * (x₀ / 2 + h / 6))
  let C := (x₀ * y₀ / 2) *
    (2 * g ^ 2 * x₀ ^ 4 / 15 - 5 * g * q * x₀ ^ 3 / 12 +
      (x₀ ^ 2 / 3) * (q ^ 2 - 2 * g * zd) + zd * (zd + q * x₀) +
      g * (h * x₀ * ((1 / 3) * q * x₀ - (5 / 24) * g * x₀ ^ 2 + zd / 2) +
        (1 / 6) * h ^ 2 * (q * x₀ / 2 + (1 / 6) * g * x₀ ^ 2 + zd) +
        (1 / 24) * g * h ^ 3 * x₀ + (1 / 180) * g * h ^ 4))
  have hA : 0 < A := by dsimp [A]; positivity
  refine quadratic_unique_minimizer (B := B) (C := C) hA (fun b ↦ ?_) ?_
  · rw [discreteCostJ3_eq hx₀ hy₀.le hn, costJ3_eq hx₀ hy₀.le]; dsimp [A, B, C, h]; ring
  · rw [bhop_def, bop_def, e1Temp_def]; dsimp [A, B, h]
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    have hy₀0 : y₀ ≠ 0 := hy₀.ne'
    have hden : (1 : ℝ) + M₃ / x₀ ≠ 0 := by positivity
    field_simp; ring

/-- Asymptotic first-order constant $C_{13} = |E_1 g x_0|$ for $|b_{op}^h - b_{op}|$. -/
@[nolint defsWithUnderscore] noncomputable def c13 (x₀ g M₃ : ℝ) : ℝ :=
  |e1Temp x₀ M₃ * g * x₀|

theorem c13_def (x₀ g M₃ : ℝ) : c13 x₀ g M₃ = |e1Temp x₀ M₃ * g * x₀| := by rfl

/-- First-order convergence rate $\lim_{n \to \infty} |b_{op}^h - b_{op}| / h = C_{13}$. -/
theorem tendsto_abs_bhop_sub_bop_div_meshStep {x₀ : ℝ} (hx₀ : 0 < x₀) (g q zd M₃ : ℝ) :
    Tendsto (fun n : ℕ ↦ |bhop x₀ n g q zd M₃ - bop x₀ g q zd M₃| / meshStep x₀ n)
      atTop (nhds (c13 x₀ g M₃)) := by
  let a₀ := e1Temp x₀ M₃ * g * x₀
  let P : ℝ → ℝ := fun h ↦ e1Temp x₀ M₃ * g * x₀ * (1 + h / (3 * x₀))
  have ha₀ : |a₀| = c13 x₀ g M₃ := (c13_def x₀ g M₃).symm
  rw [← ha₀]
  refine tendsto_abs_div_meshStep hx₀ P (by dsimp [P]; fun_prop) (by dsimp [P, a₀]; ring)
    fun n _ ↦ ?_
  rw [bhop_def]; dsimp [P]; ring

/-- Literal printed expression for $C_{14}$ with un-absoluted prefactor $\frac{x_0^2 y_0 g}{2}$,
which is negative whenever $g < 0$ and the second factor is nonzero. -/
@[nolint defsWithUnderscore] noncomputable def c14Stated (x₀ y₀ g q zd M₃ : ℝ) : ℝ :=
  let b₀ := bop x₀ g q zd M₃
  (x₀ ^ 2 * y₀ * g / 2) *
    |e1Temp x₀ M₃ * (2 * b₀ * (1 + M₃ / x₀) + (2 / 3) * g * x₀ ^ 2 - q * x₀ - 2 * zd) -
      b₀ / 2 + q * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 + zd / 2|

theorem c14Stated_def (x₀ y₀ g q zd M₃ : ℝ) :
    c14Stated x₀ y₀ g q zd M₃ =
      let b₀ := bop x₀ g q zd M₃
      (x₀ ^ 2 * y₀ * g / 2) *
        |e1Temp x₀ M₃ * (2 * b₀ * (1 + M₃ / x₀) + (2 / 3) * g * x₀ ^ 2 - q * x₀ - 2 * zd) -
          b₀ / 2 + q * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 + zd / 2| := by rfl

/-- Repaired asymptotic first-order constant $C_{14}$ replacing $g$ by $|g|$ in the outer prefactor
for $|J_3^h(b_{op}^h) - J_3(b_{op})|$. -/
@[nolint defsWithUnderscore] noncomputable def c14Corr (x₀ y₀ g q zd M₃ : ℝ) : ℝ :=
  let b₀ := bop x₀ g q zd M₃
  (x₀ ^ 2 * y₀ * |g| / 2) *
    |e1Temp x₀ M₃ * (2 * b₀ * (1 + M₃ / x₀) + (2 / 3) * g * x₀ ^ 2 - q * x₀ - 2 * zd) -
      b₀ / 2 + q * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 + zd / 2|

theorem c14Corr_def (x₀ y₀ g q zd M₃ : ℝ) :
    c14Corr x₀ y₀ g q zd M₃ =
      let b₀ := bop x₀ g q zd M₃
      (x₀ ^ 2 * y₀ * |g| / 2) *
        |e1Temp x₀ M₃ * (2 * b₀ * (1 + M₃ / x₀) + (2 / 3) * g * x₀ ^ 2 - q * x₀ - 2 * zd) -
          b₀ / 2 + q * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 + zd / 2| := by rfl

/-- Stationarity $J_3'(b_{op}) = 0$ eliminates the $E_1$ bracket in `c14Corr`, identifying it with
`c12` evaluated at $b = b_{op}$. -/
theorem c14Corr_eq_c12_bop {x₀ M₃ : ℝ} (hx₀ : 0 < x₀) (hM₃ : 0 < M₃) (y₀ g q zd : ℝ) :
    c14Corr x₀ y₀ g q zd M₃ = c12 x₀ y₀ g q (bop x₀ g q zd M₃) zd := by
  have hden : (1 : ℝ) + M₃ / x₀ ≠ 0 := by positivity
  have hstat :
      2 * bop x₀ g q zd M₃ * (1 + M₃ / x₀) + (2 / 3) * g * x₀ ^ 2 - q * x₀ - 2 * zd = 0 := by
    rw [bop_def]; field_simp; ring
  rw [c14Corr_def, c12_def]; dsimp only; rw [hstat, mul_zero, zero_sub, neg_div]; ring

/-- First-order convergence rate
$\lim_{n \to \infty} |J_3^h(b_{op}^h) - J_3(b_{op})| / h = C_{14}$ using `c14Corr`. -/
theorem tendsto_abs_discreteCostJ3_bhop_sub_costJ3_bop_div_meshStep {x₀ y₀ M₃ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hM₃ : 0 < M₃) (g q zd : ℝ) :
    Tendsto (fun n : ℕ ↦
        |discreteCostJ3 x₀ y₀ n g q zd M₃ (bhop x₀ n g q zd M₃) -
            costJ3 x₀ y₀ g q zd M₃ (bop x₀ g q zd M₃)| / meshStep x₀ n)
      atTop (nhds (c14Corr x₀ y₀ g q zd M₃)) := by
  let b₀ := bop x₀ g q zd M₃
  let E₁ := e1Temp x₀ M₃
  let δ : ℝ → ℝ := fun h ↦ E₁ * g * x₀ * h * (1 + h / (3 * x₀))
  let δt : ℝ → ℝ := fun h ↦ E₁ * g * x₀ * (1 + h / (3 * x₀))
  let a₀ := ((1 / 2) * x₀ ^ 2 * y₀) * g * (-b₀ / 2 + q * x₀ / 3 - 5 * g * x₀ ^ 2 / 24 + zd / 2)
  let P : ℝ → ℝ := fun h ↦
    (x₀ * y₀ / 2) * ((1 + M₃ / x₀) * h * δt h ^ 2) +
      (x₀ * y₀ * g / 2) *
        (-(b₀ + δ h) * (x₀ / 2 + h / 6) +
          x₀ * ((1 / 3) * q * x₀ - (5 / 24) * g * x₀ ^ 2 + zd / 2) +
          (1 / 6) * h * (q * x₀ / 2 + (1 / 6) * g * x₀ ^ 2 + zd) +
          (1 / 24) * g * h ^ 2 * x₀ + (1 / 180) * g * h ^ 3)
  have ha₀ : |a₀| = c14Corr x₀ y₀ g q zd M₃ := by
    rw [c14Corr_eq_c12_bop hx₀ hM₃, c12_def]; dsimp [a₀, b₀]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2) * x₀ ^ 2 * y₀)]
  rw [← ha₀]
  refine tendsto_abs_div_meshStep hx₀ P (by dsimp [P, δ, δt]; fun_prop)
    (by dsimp [P, δ, δt, a₀]; ring) fun n hn ↦ ?_
  have hbh : bhop x₀ n g q zd M₃ = b₀ + δ (meshStep x₀ n) := bhop_def x₀ n g q zd M₃
  have hJ3_diff :
      costJ3 x₀ y₀ g q zd M₃ (b₀ + δ (meshStep x₀ n)) - costJ3 x₀ y₀ g q zd M₃ b₀ =
        meshStep x₀ n * ((x₀ * y₀ / 2) *
          ((1 + M₃ / x₀) * meshStep x₀ n * δt (meshStep x₀ n) ^ 2)) := by
    have hden : (1 : ℝ) + M₃ / x₀ ≠ 0 := by positivity
    rw [costJ3_eq hx₀ hy₀, costJ3_eq hx₀ hy₀]; dsimp [b₀, δ, δt]
    rw [bop_def]; field_simp; ring
  rw [hbh, discreteCostJ3_eq hx₀ hy₀ hn]; dsimp [P]; linarith [hJ3_diff]

/-- Concrete counterexample ($x_0 = y_0 = M_3 = q = z_d = 1$, $g = -1$) refuting the un-absoluted
formula `c14Stated`: `c14Stated` is strictly negative ($-7/24$), so the nonnegative ratio
$|J_3^h(b_{op}^h) - J_3(b_{op})| / h$ does not converge to `c14Stated`. -/
theorem not_tendsto_abs_discreteCostJ3_bhop_sub_costJ3_bop_div_meshStep_c14Stated :
    c14Stated 1 1 (-1) 1 1 1 < 0 ∧
      ¬ Tendsto (fun n : ℕ ↦
          |discreteCostJ3 1 1 n (-1) 1 1 1 (bhop 1 n (-1) 1 1 1) -
              costJ3 1 1 (-1) 1 1 1 (bop 1 (-1) 1 1 1)| / meshStep 1 n)
        atTop (nhds (c14Stated 1 1 (-1) 1 1 1)) := by
  have hneg : c14Stated 1 1 (-1) 1 1 1 < 0 := by
    rw [c14Stated_def, bop_def, e1Temp_def]; norm_num
  refine ⟨hneg, fun hbad ↦ ?_⟩
  have htrue := tendsto_abs_discreteCostJ3_bhop_sub_costJ3_bop_div_meshStep
    one_pos zero_le_one one_pos (-1) 1 1
  have heq := tendsto_nhds_unique htrue hbad
  have hnn : 0 ≤ c14Corr 1 1 (-1) 1 1 1 := by rw [c14Corr_def]; positivity
  linarith

/-! ### Optimal state and gradient $L^2(\Omega)$ error rates and the $C_{16}$ discrepancy -/

/-- Asymptotic first-order constant
$C_{15} = x_0 |g| \sqrt{\frac{x_0 y_0}{2}} \sqrt{2 E_1^2 - E_1 + \frac{1}{6}}$ for
$\|u^h_{b_{op}^h} - u_{b_{op}}\|_H$. -/
@[nolint defsWithUnderscore] noncomputable def c15 (x₀ y₀ g M₃ : ℝ) : ℝ :=
  x₀ * |g| * Real.sqrt (x₀ * y₀ / 2) *
    Real.sqrt (2 * e1Temp x₀ M₃ ^ 2 - e1Temp x₀ M₃ + 1 / 6)

theorem c15_def (x₀ y₀ g M₃ : ℝ) :
    c15 x₀ y₀ g M₃ =
      x₀ * |g| * Real.sqrt (x₀ * y₀ / 2) *
        Real.sqrt (2 * e1Temp x₀ M₃ ^ 2 - e1Temp x₀ M₃ + 1 / 6) := by rfl

/-- Sum-of-squares positivity identity
$2 E_1^2 - E_1 + \frac{1}{6} = 2 (E_1 - \frac{1}{4})^2 + \frac{1}{24}$ for the quadratic radicand
in $C_{15}$. -/
theorem c15_radicand_eq_sos (x₀ M₃ : ℝ) :
    2 * e1Temp x₀ M₃ ^ 2 - e1Temp x₀ M₃ + 1 / 6 = 2 * (e1Temp x₀ M₃ - 1 / 4) ^ 2 + 1 / 24 := by
  ring

/-- Exact finite-$h$ squared $L^2(\Omega)$ norm identity for the optimal state error
$u^h_{b_{op}^h} - u_{b_{op}}$ in problem $(P_3^h)$. -/
theorem hNorm_sq_discreteState_bhop_sub_exactState_bop {x₀ y₀ : ℝ} {n : ℕ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hn : 0 < n) (g q zd M₃ : ℝ) :
    hNorm x₀ y₀ (fun p ↦ discreteState x₀ n g q (bhop x₀ n g q zd M₃) p -
        exactState x₀ g q (bop x₀ g q zd M₃) p) ^ 2 =
      let h := meshStep x₀ n
      let E₁ := e1Temp x₀ M₃
      (x₀ * y₀ * g ^ 2 / 2) *
        ((2 * E₁ ^ 2 - E₁ + 1 / 6) * x₀ ^ 2 * h ^ 2 +
          ((4 * E₁ ^ 2 - 2 * E₁) / 3 + 1 / 12) * x₀ * h ^ 3 +
          ((2 * E₁ ^ 2 - E₁) / 9 + 1 / 60) * h ^ 4) := by
  let b₁ := bhop x₀ n g q zd M₃
  let b₂ := bop x₀ g q zd M₃
  have hfun : (fun p ↦ discreteState x₀ n g q b₁ p - exactState x₀ g q b₂ p) =
      (fun p ↦ discreteState x₀ n g q b₂ p - exactState x₀ g q b₂ p + (b₁ - b₂)) := by
    ext p; rw [discreteState_def, discreteState_def]; ring
  rw [hfun, hNorm_sq_discreteState_sub_exactState_add hx₀ hy₀ hn]
  dsimp [b₁, b₂]; rw [bhop_def]
  have hx₀0 : x₀ ≠ 0 := hx₀.ne'
  field_simp; ring

/-- First-order convergence rate $\lim_{n \to \infty} \|u^h_{b_{op}^h} - u_{b_{op}}\|_H / h =
C_{15}$. -/
theorem tendsto_hNorm_discreteState_bhop_sub_exactState_bop_div_meshStep {x₀ y₀ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (g q zd M₃ : ℝ) :
    Tendsto (fun n : ℕ ↦ hNorm x₀ y₀
        (fun p ↦ discreteState x₀ n g q (bhop x₀ n g q zd M₃) p -
          exactState x₀ g q (bop x₀ g q zd M₃) p) / meshStep x₀ n)
      atTop (nhds (c15 x₀ y₀ g M₃)) := by
  let E₁ := e1Temp x₀ M₃
  let L := (x₀ * g) ^ 2 * (x₀ * y₀ / 2) * (2 * E₁ ^ 2 - E₁ + 1 / 6)
  let Q : ℝ → ℝ := fun h ↦ (x₀ * y₀ * g ^ 2 / 2) *
    ((2 * E₁ ^ 2 - E₁ + 1 / 6) * x₀ ^ 2 +
      ((4 * E₁ ^ 2 - 2 * E₁) / 3 + 1 / 12) * x₀ * h +
      ((2 * E₁ ^ 2 - E₁) / 9 + 1 / 60) * h ^ 2)
  have hL : Real.sqrt L = c15 x₀ y₀ g M₃ := by
    dsimp [L, E₁]
    rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (by positivity)), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hx₀, c15_def]
  rw [← hL]
  refine tendsto_sqrt_div_meshStep hx₀ Q (by dsimp [Q]; fun_prop) (by dsimp [Q, L]; ring)
    (fun n ↦ hNorm_nonneg _ _ _) fun n hn ↦ ?_
  rw [hNorm_sq_discreteState_bhop_sub_exactState_bop hx₀ hy₀ hn]; dsimp [Q, E₁]; ring

/-- Literal printed constant $C_{16}^{\mathrm{stated}} = |g| \sqrt{\frac{x_0 y_0}{2}}$ (with
denominator $2$ in place of $3$). -/
@[nolint defsWithUnderscore] noncomputable def c16Stated (x₀ y₀ g : ℝ) : ℝ :=
  |g| * Real.sqrt (x₀ * y₀ / 2)

theorem c16Stated_def (x₀ y₀ g : ℝ) : c16Stated x₀ y₀ g = |g| * Real.sqrt (x₀ * y₀ / 2) := by rfl

/-- True asymptotic first-order constant $C_{16} = |g| \sqrt{\frac{x_0 y_0}{3}}$ for
$\|\partial_x u^h_{b_{op}^h} - \partial_x u_{b_{op}}\|_H$. -/
@[nolint defsWithUnderscore] noncomputable def c16Corr (x₀ y₀ g : ℝ) : ℝ :=
  |g| * Real.sqrt (x₀ * y₀ / 3)

theorem c16Corr_def (x₀ y₀ g : ℝ) : c16Corr x₀ y₀ g = |g| * Real.sqrt (x₀ * y₀ / 3) := by rfl

/-- Because $\partial_x u^h_b$ and $\partial_x u_{b'}$ do not depend on the constant boundary
temperatures $b, b'$, their $L^2(\Omega)$ difference equals $|g|\sqrt{x_0 y_0 / 3}\,h$ identically
for every $n > 0$. -/
theorem hNorm_partialX_discreteState_sub_exactState_eq {x₀ y₀ : ℝ} {n : ℕ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hn : 0 < n) (g q b₁ b₂ : ℝ) :
    hNorm x₀ y₀ (fun p ↦ partialX (discreteState x₀ n g q b₁) p -
        partialX (exactState x₀ g q b₂) p) =
      c16Corr x₀ y₀ g * meshStep x₀ n := by
  have hfun : (fun p ↦ partialX (discreteState x₀ n g q b₁) p -
        partialX (exactState x₀ g q b₂) p) =
      (fun p ↦ partialX (discreteState x₀ n g q b₂) p -
        partialX (exactState x₀ g q b₂) p) := by
    ext p; congr 1; rw [partialX_def, partialX_def]
    have hd : (fun x ↦ discreteState x₀ n g q b₁ (x, p.2)) =
        fun x ↦ discreteState x₀ n g q b₂ (x, p.2) + (b₁ - b₂) := by
      ext x; rw [discreteState_def, discreteState_def]; ring
    rw [hd, deriv_add_const]
  have hsq : hNorm x₀ y₀ (fun p ↦ partialX (discreteState x₀ n g q b₁) p -
        partialX (exactState x₀ g q b₂) p) ^ 2 =
      (c16Corr x₀ y₀ g * meshStep x₀ n) ^ 2 := by
    rw [hfun, hNorm_sq_partialX_discreteState_sub_exactState hx₀ hy₀ hn]
    dsimp only
    rw [c16Corr_def, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ x₀ * y₀ / 3)]
    ring
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  have hrhs_nn : 0 ≤ c16Corr x₀ y₀ g * meshStep x₀ n := by rw [c16Corr_def]; positivity
  rw [← Real.sqrt_sq (hNorm_nonneg _ _ _), hsq, Real.sqrt_sq hrhs_nn]

/-- Exact first-order convergence rate
$\lim_{n \to \infty} \|\partial_x u^h_{b_{op}^h} - \partial_x u_{b_{op}}\|_H / h = C_{16}$ using
`c16Corr`. -/
theorem tendsto_hNorm_partialX_discreteState_bhop_sub_exactState_bop_div_meshStep {x₀ y₀ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (g q zd M₃ : ℝ) :
    Tendsto (fun n : ℕ ↦ hNorm x₀ y₀
        (fun p ↦ partialX (discreteState x₀ n g q (bhop x₀ n g q zd M₃)) p -
          partialX (exactState x₀ g q (bop x₀ g q zd M₃)) p) / meshStep x₀ n)
      atTop (nhds (c16Corr x₀ y₀ g)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hNorm_partialX_discreteState_sub_exactState_eq hx₀ hy₀ hn,
    mul_div_cancel_right₀ _ (meshStep_pos hx₀ hn).ne']

/-- Concrete counterexample ($x_0 = y_0 = M_3 = g = q = z_d = 1$) refuting the printed constant
`c16Stated`: $\|\partial_x u^h_{b_{op}^h} - \partial_x u_{b_{op}}\|_H / h$ converges to
$\sqrt{1/3} \ne \sqrt{1/2}$. -/
theorem not_tendsto_hNorm_partialX_discreteState_bhop_sub_div_meshStep_c16Stated :
    ¬ Tendsto (fun n : ℕ ↦ hNorm 1 1
        (fun p ↦ partialX (discreteState 1 n 1 1 (bhop 1 n 1 1 1 1)) p -
          partialX (exactState 1 1 1 (bop 1 1 1 1 1)) p) / meshStep 1 n)
      atTop (nhds (c16Stated 1 1 1)) := by
  intro hbad
  have htrue := tendsto_hNorm_partialX_discreteState_bhop_sub_exactState_bop_div_meshStep
    one_pos zero_le_one 1 1 1 1
  have hsq := congrArg (· ^ 2) (tendsto_nhds_unique htrue hbad)
  rw [c16Corr_def, c16Stated_def, mul_pow, mul_pow, sq_abs,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end Papers.arxiv_2603_11313
