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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Separation.Hausdorff

/-!
# Distributed Optimal Control Problem $(P_1)$ and Discrete Approximation $(P_1^h)$

This module formalizes Subsection 3.1 of `arXiv:2603.11313v1` under standard Lean axioms:
explicit polynomial representations of the continuous and discrete distributed cost functionals
$J_1(g)$ and $J_1^h(g)$, global existence and uniqueness of the continuous and discrete optimal
internal-energy controls $g_{\mathrm{op}}$ and $g_{\mathrm{op}}^h$ for all real data $q, b, z_d$,
and exact first-order asymptotic convergence rates as $h = x_0 / n \to 0$ for the cost functional,
optimal control, optimal value, optimal temperature state in $H = L^2(\Omega)$, and spatial
derivative $\partial_x u$ in $H = L^2(\Omega)$. It also provides reusable cellwise polynomial
$L^2(\Omega)$ norm identities shared with Subsection 3.2.

## Main declarations

* `Papers.arxiv_2603_11313.gop`, `ghop`: continuous and discrete optimal distributed controls
  for $(P_1)$ and $(P_1^h)$, defined without division by $q$.
* `Papers.arxiv_2603_11313.a1Coeff`–`a5Coeff`: auxiliary dimensionless coefficients $A_1$–$A_5$
  and bridge identities for $q \ne 0$.
* `Papers.arxiv_2603_11313.c2Corr`, `c2Stated`, `c3Star`, `c3`, `c4`, `c5`, `c6`: asymptotic
  first-order rate constants for $(P_1)$ and $(P_1^h)$.
* `Papers.arxiv_2603_11313.costJ1_gop_isLeast`, `discreteCostJ1_ghop_isLeast`: global optimality
  and uniqueness for $(P_1)$ and $(P_1^h)$.
* `Papers.arxiv_2603_11313.tendsto_costJ1_sub_discreteCostJ1_div_meshStep`,
  `counterexample_c2Stated`: repaired first-order convergence of $|J_1(g) - J_1^h(g)| / h$ to
  `c2Corr` and counterexample for the unguarded sign in `c2Stated`.
* `Papers.arxiv_2603_11313.tendsto_gop_sub_ghop_abs_div_meshStep`,
  `tendsto_costJ1_gop_sub_discreteCostJ1_ghop_div_meshStep`,
  `tendsto_hNorm_state_gop_ghop_div_meshStep`,
  `tendsto_hNorm_partialX_gop_ghop_div_meshStep`: first-order convergence rates for optimal
  controls, optimal costs, states, and spatial derivatives.

## Source correspondence

* `arXiv:2603.11313v1`, Section 3, Subsection 3.1: Equations (28)–(38), Lemma 3, Lemma 4, and
  Lemma 5.

## Formalization notes

In Lemma 3, the printed constant $C_2$ places $g q$ outside the absolute
value; when $g q < 0$, $C_2 < 0$ whereas $|J_1(g) - J_1^h(g)| / h \ge 0$
(`counterexample_c2Stated`). Replacing $g q$ by $|g q|$ (in `q`-division-free form, `c2Corr`)
yields the exact limit for all real parameters. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_11313

open Filter MeasureTheory Set

/-! ### Reusable cellwise $L^2(\Omega)$ norm identities and asymptotic helpers -/

/-- Exact $L^2(\Omega)$ squared norm of a profile matching
$A x^2 + (M - h G_h (k + 1)) x + h^2 G_h \frac{(k + 1) k}{2} + C$ on each open strip
$(k h, (k + 1) h) \times (0, y_0)$. -/
theorem hNorm_sq_of_quad_cell {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hn : 0 < n)
    (u : ℝ × ℝ → ℝ) (A Gh M C : ℝ)
    (hu : ∀ k < n, ∀ x ∈ Ioo (gridNode x₀ n k) (gridNode x₀ n (k + 1)),
      ∀ y ∈ Ioo 0 y₀,
        u (x, y) = A * x ^ 2 + (M - meshStep x₀ n * Gh * ((k + 1 : ℕ) : ℝ)) * x +
          meshStep x₀ n ^ 2 * Gh * (((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) + C) :
    hNorm x₀ y₀ u ^ 2 =
      let t := meshStep x₀ n / x₀
      let a := A * x₀ ^ 2
      let gh := Gh * x₀ ^ 2
      let m := M * x₀
      x₀ * y₀ *
        ((1 / 5) * a ^ 2 +
          gh ^ 2 * (1 / 20 + (1 / 8) * t + (1 / 9) * t ^ 2 + (1 / 24) * t ^ 3 +
            (1 / 180) * t ^ 4) +
          (1 / 3) * m ^ 2 + C ^ 2 +
          a * gh * (-(1 / 5) - (1 / 4) * t - (1 / 18) * t ^ 2 + (1 / 180) * t ^ 4) +
          (1 / 2) * a * m + (2 / 3) * a * C +
          gh * m * (-(1 / 4) - (1 / 3) * t - (1 / 12) * t ^ 2) +
          gh * C * (-(1 / 3) - (1 / 2) * t - (1 / 6) * t ^ 2) + m * C) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ht : meshStep x₀ n / x₀ = 1 / (n : ℝ) := by
    rw [meshStep_def]
    field_simp [hx₀.ne']
  set h := meshStep x₀ n with hh_def
  have hnh : (n : ℝ) * h = x₀ := by
    rw [hh_def, meshStep_def, mul_div_cancel₀ _ hn0]
  let g : ℕ → ℝ → ℝ := fun k x ↦
    A * x ^ 2 + (M - h * Gh * ((k + 1 : ℕ) : ℝ)) * x +
      h ^ 2 * Gh * (((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) + C
  have hg : ∀ k < n, Continuous (g k) := fun _ _ ↦ by
    dsimp [g]
    fun_prop
  rw [hNorm_sq_of_cell_eq hx₀ hy₀ hn u g hg hu]
  have hcell : ∀ k : ℕ,
      (∫ x in gridNode x₀ n k..gridNode x₀ n (k + 1), (g k x) ^ 2) =
        let c₀ := A * (k : ℝ) ^ 2 * h ^ 2 + M * (k : ℝ) * h -
          (1 / 2) * Gh * h ^ 2 * (k : ℝ) * ((k : ℝ) + 1) + C
        let c₁ := 2 * A * (k : ℝ) * h + M - h * Gh * ((k : ℝ) + 1)
        c₀ ^ 2 * h + c₀ * c₁ * h ^ 2 + (c₁ ^ 2 / 3 + 2 * c₀ * A / 3) * h ^ 3 +
          (c₁ * A / 2) * h ^ 4 + (A ^ 2 / 5) * h ^ 5 := by
    intro k
    have hstep : gridNode x₀ n (k + 1) = gridNode x₀ n k + h := by
      rw [gridNode_def, gridNode_def, ← hh_def]
      push_cast
      ring
    rw [hstep]
    let c₀ := A * (k : ℝ) ^ 2 * h ^ 2 + M * (k : ℝ) * h -
      (1 / 2) * Gh * h ^ 2 * (k : ℝ) * ((k : ℝ) + 1) + C
    let c₁ := 2 * A * (k : ℝ) * h + M - h * Gh * ((k : ℝ) + 1)
    have hfun : (fun x ↦ (g k x) ^ 2) =
        fun x ↦ (c₀ + c₁ * (x - gridNode x₀ n k) + A * (x - gridNode x₀ n k) ^ 2) ^ 2 := by
      ext x
      dsimp [g, c₀, c₁]
      rw [gridNode_def, ← hh_def]
      push_cast
      ring
    rw [hfun, integral_quadratic_sq_shift]
  simp_rw [hcell]
  let d₀ := C ^ 2 * h + C * (M - h * Gh) * h ^ 2 + ((M - h * Gh) ^ 2 / 3 + 2 * C * A / 3) * h ^ 3 +
    ((M - h * Gh) * A / 2) * h ^ 4 + (A ^ 2 / 5) * h ^ 5
  let d₁ := (2 * C * (M - (1 / 2) * Gh * h) * h ^ 2 +
    (C * (2 * A - Gh) + (M - (1 / 2) * Gh * h) * (M - h * Gh)) * h ^ 3 +
    (2 * (M - h * Gh) * (2 * A - Gh) / 3 + 2 * (M - (1 / 2) * Gh * h) * A / 3) * h ^ 4 +
    ((2 * A - Gh) * A / 2) * h ^ 5)
  let d₂ := (((M - (1 / 2) * Gh * h) ^ 2 + 2 * C * (A - (1 / 2) * Gh)) * h ^ 3 +
    ((A - (1 / 2) * Gh) * (M - h * Gh) + (M - (1 / 2) * Gh * h) * (2 * A - Gh)) * h ^ 4 +
    ((2 * A - Gh) ^ 2 / 3 + 2 * (A - (1 / 2) * Gh) * A / 3) * h ^ 5)
  let d₃ := (2 * (A - (1 / 2) * Gh) * (M - (1 / 2) * Gh * h) * h ^ 4 +
    (A - (1 / 2) * Gh) * (2 * A - Gh) * h ^ 5)
  let d₄ := (A - (1 / 2) * Gh) ^ 2 * h ^ 5
  have hexp : ∀ k : ℕ,
      (let c₀ := A * (k : ℝ) ^ 2 * h ^ 2 + M * (k : ℝ) * h -
          (1 / 2) * Gh * h ^ 2 * (k : ℝ) * ((k : ℝ) + 1) + C
       let c₁ := 2 * A * (k : ℝ) * h + M - h * Gh * ((k : ℝ) + 1)
       c₀ ^ 2 * h + c₀ * c₁ * h ^ 2 + (c₁ ^ 2 / 3 + 2 * c₀ * A / 3) * h ^ 3 +
         (c₁ * A / 2) * h ^ 4 + (A ^ 2 / 5) * h ^ 5) =
        d₀ + d₁ * (k : ℝ) + d₂ * (k : ℝ) ^ 2 + d₃ * (k : ℝ) ^ 3 + d₄ * (k : ℝ) ^ 4 := by
    intro k
    dsimp [d₀, d₁, d₂, d₃, d₄]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_range_cast_one, sum_range_cast_sq, sum_range_cast_cube,
    sum_range_cast_fourth]
  dsimp only [d₀, d₁, d₂, d₃, d₄]
  rw [ht, ← hnh]
  field_simp [hn0]
  ring

/-- Exact $L^2(\Omega)$ squared norm of a cellwise affine derivative-error profile matching
$-G x + (G - G_h) x_0 + h G_h (k + 1)$ on $(k h, (k + 1) h) \times (0, y_0)$. -/
theorem hNorm_sq_of_deriv_cell {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hn : 0 < n)
    (w : ℝ × ℝ → ℝ) (G Gh : ℝ)
    (hw : ∀ k < n, ∀ x ∈ Ioo (gridNode x₀ n k) (gridNode x₀ n (k + 1)),
      ∀ y ∈ Ioo 0 y₀,
        w (x, y) = -G * x + (G - Gh) * x₀ + meshStep x₀ n * Gh * ((k + 1 : ℕ) : ℝ)) :
    hNorm x₀ y₀ w ^ 2 =
      (x₀ * y₀ / 6) *
        (2 * x₀ ^ 2 * (G - Gh) ^ 2 + 3 * meshStep x₀ n * x₀ * Gh * (G - Gh) +
          meshStep x₀ n ^ 2 * Gh * (G + Gh)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set h := meshStep x₀ n with hh_def
  have hnh : (n : ℝ) * h = x₀ := by
    rw [hh_def, meshStep_def, mul_div_cancel₀ _ hn0]
  let g : ℕ → ℝ → ℝ := fun k x ↦ -G * x + (G - Gh) * x₀ + h * Gh * ((k + 1 : ℕ) : ℝ)
  have hg : ∀ k < n, Continuous (g k) := fun _ _ ↦ by
    dsimp [g]
    fun_prop
  rw [hNorm_sq_of_cell_eq hx₀ hy₀ hn w g hg hw]
  have hcell : ∀ k : ℕ,
      (∫ x in gridNode x₀ n k..gridNode x₀ n (k + 1), (g k x) ^ 2) =
        ((G - Gh) * x₀ + h * Gh) ^ 2 * h - G * ((G - Gh) * x₀ + h * Gh) * h ^ 2 +
          (G ^ 2 / 3) * h ^ 3 +
          (2 * (Gh - G) * ((G - Gh) * x₀ + h * Gh) * h ^ 2 - G * (Gh - G) * h ^ 3) * (k : ℝ) +
          (Gh - G) ^ 2 * h ^ 3 * (k : ℝ) ^ 2 := by
    intro k
    have hstep : gridNode x₀ n (k + 1) = gridNode x₀ n k + h := by
      rw [gridNode_def, gridNode_def, ← hh_def]
      push_cast
      ring
    rw [hstep]
    let c₀ := -G * (k : ℝ) * h + (G - Gh) * x₀ + h * Gh * ((k : ℝ) + 1)
    have hfun : (fun x ↦ (g k x) ^ 2) =
        fun x ↦ (c₀ + (-G) * (x - gridNode x₀ n k) + 0 * (x - gridNode x₀ n k) ^ 2) ^ 2 := by
      ext x
      dsimp [g, c₀]
      rw [gridNode_def, ← hh_def]
      push_cast
      ring
    rw [hfun, integral_quadratic_sq_shift]
    dsimp [c₀]
    ring
  simp_rw [hcell, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_range_cast_one, sum_range_cast_sq]
  rw [← hnh]
  ring

/-- As $n \to \infty$, the uniform mesh step $h = x_0 / n$ tends to $0$. -/
theorem tendsto_meshStep_atTop_zero (x₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ meshStep x₀ n) atTop (nhds 0) := by
  simp_rw [meshStep_def]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Partial derivative $\partial_x u$ of `exactState`. -/
theorem partialX_exactState_apply (x₀ g q b x y : ℝ) :
    partialX (exactState x₀ g q b) (x, y) = -g * x + (g * x₀ - q) := by
  rw [partialX_apply]
  simp only [exactState_apply]
  have hd : HasDerivAt (fun t : ℝ ↦ -(1 / 2) * g * t ^ 2 + (g * x₀ - q) * t + b)
      (-(1 / 2) * g * (2 * x ^ 1 * 1) + (g * x₀ - q) * 1 + 0) x :=
    ((((hasDerivAt_id x).pow 2).const_mul (-(1 / 2) * g)).add
      ((hasDerivAt_id x).const_mul (g * x₀ - q))).add (hasDerivAt_const x b)
  rw [hd.deriv]
  ring

/-- Partial derivative $\partial_x u_\alpha$ of `exactRobinState`. -/
theorem partialX_exactRobinState_apply (x₀ α g q b x y : ℝ) :
    partialX (exactRobinState x₀ α g q b) (x, y) = -g * x + (g * x₀ - q) := by
  rw [partialX_apply]
  simp only [exactRobinState_apply]
  have hd : HasDerivAt
      (fun t : ℝ ↦ -(1 / 2) * g * t ^ 2 + (g * x₀ - q) * t + (g * x₀ - q) / α + b)
      (-(1 / 2) * g * (2 * x ^ 1 * 1) + (g * x₀ - q) * 1 + 0 + 0) x :=
    (((((hasDerivAt_id x).pow 2).const_mul (-(1 / 2) * g)).add
      ((hasDerivAt_id x).const_mul (g * x₀ - q))).add
      (hasDerivAt_const x ((g * x₀ - q) / α))).add (hasDerivAt_const x b)
  rw [hd.deriv]
  ring

/-- First-order $L^2(\Omega)$ convergence rate $\lim_{n \to \infty} \|u_n\|_H / h = \sqrt{R}$
from convergence of the squared quotient $\|u_n\|_H^2 / h^2 \to R$. -/
theorem tendsto_hNorm_div_meshStep_of_sq {x₀ y₀ R : ℝ} (hx₀ : 0 < x₀) (u : ℕ → ℝ × ℝ → ℝ)
    (hsq : Tendsto (fun n : ℕ ↦ hNorm x₀ y₀ (u n) ^ 2 / meshStep x₀ n ^ 2) atTop (nhds R)) :
    Tendsto (fun n : ℕ ↦ hNorm x₀ y₀ (u n) / meshStep x₀ n) atTop (nhds (Real.sqrt R)) := by
  refine hsq.sqrt.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  have hnn : 0 ≤ hNorm x₀ y₀ (u n) / meshStep x₀ n := div_nonneg (hNorm_nonneg x₀ y₀ (u n)) hh.le
  rw [← div_pow, Real.sqrt_sq hnn]

/-! ### Auxiliary coefficients, optimal controls, and rate constants for $(P_1)$ and $(P_1^h)$ -/

/-- Auxiliary dimensionless coefficient $A_1 = \frac{5}{8} - \frac{b - z_d}{q x_0}$. -/
@[nolint defsWithUnderscore] noncomputable def a1Coeff (x₀ q b zd : ℝ) : ℝ :=
  5 / 8 - (b - zd) / (q * x₀)

/-- Definitional expansion of `a1Coeff`. -/
theorem a1Coeff_def (x₀ q b zd : ℝ) : a1Coeff x₀ q b zd = 5 / 8 - (b - zd) / (q * x₀) := by rfl

/-- Auxiliary dimensionless coefficient $A_2 = \frac{3(b - z_d)}{4 q x_0} - \frac{1}{2}$. -/
@[nolint defsWithUnderscore] noncomputable def a2Coeff (x₀ q b zd : ℝ) : ℝ :=
  3 * (b - zd) / (4 * q * x₀) - 1 / 2

/-- Definitional expansion of `a2Coeff`. -/
theorem a2Coeff_def (x₀ q b zd : ℝ) :
    a2Coeff x₀ q b zd = 3 * (b - zd) / (4 * q * x₀) - 1 / 2 := by rfl

/-- Auxiliary dimensionless coefficient $A_3 = \frac{b - z_d}{4 q x_0} - \frac{1}{8}$. -/
@[nolint defsWithUnderscore] noncomputable def a3Coeff (x₀ q b zd : ℝ) : ℝ :=
  (b - zd) / (4 * q * x₀) - 1 / 8

/-- Definitional expansion of `a3Coeff`. -/
theorem a3Coeff_def (x₀ q b zd : ℝ) :
    a3Coeff x₀ q b zd = (b - zd) / (4 * q * x₀) - 1 / 8 := by rfl

/-- Strictly positive dimensionless coercivity coefficient
$A_4 = \frac{2}{15} + \frac{M_1}{x_0^4}$. -/
@[nolint defsWithUnderscore] noncomputable def a4Coeff (x₀ M₁ : ℝ) : ℝ :=
  2 / 15 + M₁ / x₀ ^ 4

/-- Definitional expansion of `a4Coeff`. -/
theorem a4Coeff_def (x₀ M₁ : ℝ) : a4Coeff x₀ M₁ = 2 / 15 + M₁ / x₀ ^ 4 := by rfl

/-- Discretization perturbation $A_5(h) = \frac{h}{12 x_0}\left(\frac{h^3}{15 x_0^3} +
\frac{h^2}{2 x_0^2} + \frac{h}{3 x_0} - \frac{5}{2}\right)$ of the quadratic coefficient. -/
@[nolint defsWithUnderscore] noncomputable def a5Coeff (x₀ h : ℝ) : ℝ :=
  (h / (12 * x₀)) * (h ^ 3 / (15 * x₀ ^ 3) + h ^ 2 / (2 * x₀ ^ 2) + h / (3 * x₀) - 5 / 2)

/-- Definitional expansion of `a5Coeff`. -/
theorem a5Coeff_def (x₀ h : ℝ) :
    a5Coeff x₀ h =
      (h / (12 * x₀)) * (h ^ 3 / (15 * x₀ ^ 3) + h ^ 2 / (2 * x₀ ^ 2) + h / (3 * x₀) - 5 / 2) := by
  rfl

/-- Positivity of $A_4 = \frac{2}{15} + \frac{M_1}{x_0^4}$ for $x_0 > 0$ and $M_1 > 0$. -/
theorem a4Coeff_pos {x₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hM₁ : 0 < M₁) : 0 < a4Coeff x₀ M₁ := by
  rw [a4Coeff_def]
  positivity

/-- Positivity of the discrete quadratic coefficient $A_4 + A_5(h)$ for all $n \ge 1$. -/
theorem a4Coeff_add_a5Coeff_pos {x₀ M₁ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hM₁ : 0 < M₁)
    (hn : 0 < n) : 0 < a4Coeff x₀ M₁ + a5Coeff x₀ (meshStep x₀ n) := by
  let t := meshStep x₀ n / x₀
  have ht0 : 0 < t := div_pos (meshStep_pos hx₀ hn) hx₀
  have ht1 : t ≤ 1 := by
    dsimp [t]
    have hdiv : meshStep x₀ n / x₀ = 1 / (n : ℝ) := by
      rw [meshStep_def]
      field_simp [hx₀.ne']
    rw [hdiv]
    exact div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n)
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ht3 : t ^ 3 ≤ 1 := by nlinarith
  have hfac : 2 / 15 + a5Coeff x₀ (meshStep x₀ n) =
      (1 - t) * (48 - 27 * t - 17 * t ^ 2 - 2 * t ^ 3) / 360 := by
    rw [a5Coeff_def]
    dsimp [t]
    field_simp [hx₀.ne']
    ring
  have hnonneg : 0 ≤ 2 / 15 + a5Coeff x₀ (meshStep x₀ n) := by
    rw [hfac]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hM : 0 < M₁ / x₀ ^ 4 := by positivity
  rw [a4Coeff_def]
  linarith

/-- Continuous optimal distributed control $g_{\mathrm{op}}$ for problem $(P_1)$, defined in
`q`-division-free form for all $q, b, z_d \in \mathbb{R}$. -/
@[nolint defsWithUnderscore] noncomputable def gop (x₀ q b zd M₁ : ℝ) : ℝ :=
  ((5 / 8) * q - (b - zd) / x₀) / (3 * x₀ * a4Coeff x₀ M₁)

/-- Definitional expansion of `gop`. -/
theorem gop_def (x₀ q b zd M₁ : ℝ) :
    gop x₀ q b zd M₁ = ((5 / 8) * q - (b - zd) / x₀) / (3 * x₀ * a4Coeff x₀ M₁) := by rfl

/-- Discrete optimal distributed control $g_{\mathrm{op}}^h$ for problem $(P_1^h)$, defined in
`q`-division-free form for all $q, b, z_d \in \mathbb{R}$. -/
@[nolint defsWithUnderscore] noncomputable def ghop (x₀ : ℝ) (n : ℕ) (q b zd M₁ : ℝ) : ℝ :=
  let h := meshStep x₀ n
  (((5 / 8) * q - (b - zd) / x₀) +
      (h / x₀) * (3 * (b - zd) / (4 * x₀) - (1 / 2) * q) +
      (h ^ 2 / x₀ ^ 2) * ((b - zd) / (4 * x₀) - (1 / 8) * q)) /
    (3 * x₀ * (a4Coeff x₀ M₁ + a5Coeff x₀ h))

/-- Definitional expansion of `ghop`. -/
theorem ghop_def (x₀ : ℝ) (n : ℕ) (q b zd M₁ : ℝ) :
    ghop x₀ n q b zd M₁ =
      (((5 / 8) * q - (b - zd) / x₀) +
          (meshStep x₀ n / x₀) * (3 * (b - zd) / (4 * x₀) - (1 / 2) * q) +
          (meshStep x₀ n ^ 2 / x₀ ^ 2) * ((b - zd) / (4 * x₀) - (1 / 8) * q)) /
        (3 * x₀ * (a4Coeff x₀ M₁ + a5Coeff x₀ (meshStep x₀ n))) := by rfl

/-- Exact nonnegative first-order asymptotic rate constant $C_2$ for $|J_1(g) - J_1^h(g)| / h$,
valid for all $q, b, z_d, g \in \mathbb{R}$. -/
@[nolint defsWithUnderscore] noncomputable def c2Corr (x₀ y₀ q b zd g : ℝ) : ℝ :=
  (1 / 2) * x₀ ^ 2 * y₀ * |g| * |-(5 / 24) * g * x₀ ^ 2 + (1 / 3) * q * x₀ - (1 / 2) * (b - zd)|

/-- Definitional expansion of `c2Corr`. -/
theorem c2Corr_def (x₀ y₀ q b zd g : ℝ) :
    c2Corr x₀ y₀ q b zd g =
      (1 / 2) * x₀ ^ 2 * y₀ * |g| *
        |-(5 / 24) * g * x₀ ^ 2 + (1 / 3) * q * x₀ - (1 / 2) * (b - zd)| := by rfl

/-- Literally printed constant $C_2$ with unguarded factor $g q$ outside the absolute value. -/
@[nolint defsWithUnderscore] noncomputable def c2Stated (x₀ y₀ q b zd g : ℝ) : ℝ :=
  (1 / 2) * x₀ ^ 3 * y₀ * g * q *
    |-(5 / 24) * (g * x₀ / q) + 1 / 3 - (1 / 2) * ((b - zd) / (q * x₀))|

/-- Definitional expansion of `c2Stated`. -/
theorem c2Stated_def (x₀ y₀ q b zd g : ℝ) :
    c2Stated x₀ y₀ q b zd g =
      (1 / 2) * x₀ ^ 3 * y₀ * g * q *
        |-(5 / 24) * (g * x₀ / q) + 1 / 3 - (1 / 2) * ((b - zd) / (q * x₀))| := by rfl

/-- Signed first-order asymptotic slope $C_3^*$ of $(g_{\mathrm{op}}^h - g_{\mathrm{op}}) / h$. -/
@[nolint defsWithUnderscore] noncomputable def c3Star (x₀ q b zd M₁ : ℝ) : ℝ :=
  ((3 * (b - zd) / (4 * x₀) - (1 / 2) * q) * a4Coeff x₀ M₁ +
      (5 / 24) * ((5 / 8) * q - (b - zd) / x₀)) /
    (3 * x₀ ^ 2 * a4Coeff x₀ M₁ ^ 2)

/-- Definitional expansion of `c3Star`. -/
theorem c3Star_def (x₀ q b zd M₁ : ℝ) :
    c3Star x₀ q b zd M₁ =
      ((3 * (b - zd) / (4 * x₀) - (1 / 2) * q) * a4Coeff x₀ M₁ +
          (5 / 24) * ((5 / 8) * q - (b - zd) / x₀)) /
        (3 * x₀ ^ 2 * a4Coeff x₀ M₁ ^ 2) := by rfl

/-- Nonnegative first-order convergence constant $C_3 = |C_3^*|$ for
$|g_{\mathrm{op}} - g_{\mathrm{op}}^h| / h$. -/
@[nolint defsWithUnderscore] noncomputable def c3 (x₀ q b zd M₁ : ℝ) : ℝ :=
  |c3Star x₀ q b zd M₁|

/-- Definitional expansion of `c3`. -/
theorem c3_def (x₀ q b zd M₁ : ℝ) : c3 x₀ q b zd M₁ = |c3Star x₀ q b zd M₁| := by rfl

/-- First-order optimal-cost convergence constant $C_4$ for
$|J_1(g_{\mathrm{op}}) - J_1^h(g_{\mathrm{op}}^h)| / h$. -/
@[nolint defsWithUnderscore] noncomputable def c4 (x₀ y₀ q b zd M₁ : ℝ) : ℝ :=
  let qA₁ := (5 / 8) * q - (b - zd) / x₀
  let qA₂ := 3 * (b - zd) / (4 * x₀) - (1 / 2) * q
  (1 / 2) * x₀ ^ 2 * y₀ * |qA₁ * (5 * qA₁ + 48 * qA₂ * a4Coeff x₀ M₁) / (216 * a4Coeff x₀ M₁ ^ 2)|

/-- Definitional expansion of `c4`. -/
theorem c4_def (x₀ y₀ q b zd M₁ : ℝ) :
    c4 x₀ y₀ q b zd M₁ =
      let qA₁ := (5 / 8) * q - (b - zd) / x₀
      let qA₂ := 3 * (b - zd) / (4 * x₀) - (1 / 2) * q
      (1 / 2) * x₀ ^ 2 * y₀ *
        |qA₁ * (5 * qA₁ + 48 * qA₂ * a4Coeff x₀ M₁) / (216 * a4Coeff x₀ M₁ ^ 2)| := by rfl

/-- First-order $L^2(\Omega)$ state-error constant $C_5$ for
$\|u_{g_{\mathrm{op}}} - u^h_{g_{\mathrm{op}}^h}\|_H / h$. -/
@[nolint defsWithUnderscore] noncomputable def c5 (x₀ y₀ q b zd M₁ : ℝ) : ℝ :=
  let G := gop x₀ q b zd M₁
  let c := c3Star x₀ q b zd M₁
  Real.sqrt ((1 / 120) * x₀ ^ 3 * y₀ * (10 * G ^ 2 - 25 * x₀ * G * c + 16 * x₀ ^ 2 * c ^ 2))

/-- Definitional expansion of `c5`. -/
theorem c5_def (x₀ y₀ q b zd M₁ : ℝ) :
    c5 x₀ y₀ q b zd M₁ =
      let G := gop x₀ q b zd M₁
      let c := c3Star x₀ q b zd M₁
      Real.sqrt
        ((1 / 120) * x₀ ^ 3 * y₀ * (10 * G ^ 2 - 25 * x₀ * G * c + 16 * x₀ ^ 2 * c ^ 2)) := by
  rfl

/-- First-order $L^2(\Omega)$ spatial-derivative error constant $C_6$ for
$\|\partial_x u_{g_{\mathrm{op}}} - \partial_x u^h_{g_{\mathrm{op}}^h}\|_H / h$. -/
@[nolint defsWithUnderscore] noncomputable def c6 (x₀ y₀ q b zd M₁ : ℝ) : ℝ :=
  let G := gop x₀ q b zd M₁
  let c := c3Star x₀ q b zd M₁
  Real.sqrt ((x₀ * y₀ / 6) * (2 * G ^ 2 - 3 * x₀ * G * c + 2 * x₀ ^ 2 * c ^ 2))

/-- Definitional expansion of `c6`. -/
theorem c6_def (x₀ y₀ q b zd M₁ : ℝ) :
    c6 x₀ y₀ q b zd M₁ =
      let G := gop x₀ q b zd M₁
      let c := c3Star x₀ q b zd M₁
      Real.sqrt ((x₀ * y₀ / 6) * (2 * G ^ 2 - 3 * x₀ * G * c + 2 * x₀ ^ 2 * c ^ 2)) := by rfl

/-! ### Factored-form bridge identities ($q \ne 0$ and $g_{\mathrm{op}} \ne 0$) -/

/-- When $q \ne 0$, `gop` coincides with the $q$-factored quotient
$\frac{q}{3 x_0} \frac{A_1}{A_4}$. -/
theorem gop_eq_factored {x₀ q b zd M₁ : ℝ} (hq : q ≠ 0) :
    gop x₀ q b zd M₁ = (q / (3 * x₀)) * (a1Coeff x₀ q b zd / a4Coeff x₀ M₁) := by
  rw [gop_def, a1Coeff_def]
  by_cases hx : x₀ = 0
  · subst hx
    simp
  · by_cases ha4 : a4Coeff x₀ M₁ = 0
    · rw [ha4]
      simp
    · field_simp [hq, hx, ha4]

/-- Explicit formula for the optimal continuous temperature state $u_{g_{\mathrm{op}}}(x, y)$. -/
theorem exactState_gop_apply (x₀ q b zd M₁ x y : ℝ) :
    exactState x₀ (gop x₀ q b zd M₁) q b (x, y) =
      -(1 / 2) * gop x₀ q b zd M₁ * x ^ 2 + (gop x₀ q b zd M₁ * x₀ - q) * x + b :=
  exactState_apply _ _ _ _ _ _

/-- When $q \ne 0$, `ghop` coincides with
$\frac{q}{3 x_0} \frac{A_1 + (h/x_0) A_2 + (h^2/x_0^2) A_3}{A_4 + A_5(h)}$. -/
theorem ghop_eq_factored {x₀ : ℝ} (n : ℕ) {q b zd M₁ : ℝ} (hq : q ≠ 0) :
    ghop x₀ n q b zd M₁ =
      (q / (3 * x₀)) *
        ((a1Coeff x₀ q b zd + (meshStep x₀ n / x₀) * a2Coeff x₀ q b zd +
            (meshStep x₀ n ^ 2 / x₀ ^ 2) * a3Coeff x₀ q b zd) /
          (a4Coeff x₀ M₁ + a5Coeff x₀ (meshStep x₀ n))) := by
  rw [ghop_def, a1Coeff_def, a2Coeff_def, a3Coeff_def]
  by_cases hx : x₀ = 0
  · subst hx
    simp
  · by_cases hden : a4Coeff x₀ M₁ + a5Coeff x₀ (meshStep x₀ n) = 0
    · rw [hden]
      simp
    · field_simp [hq, hx, hden]

/-- Relation $C_2^{\mathrm{corr}} = |C_2^{\mathrm{stated}}|$ whenever $x_0 \ge 0$, $y_0 \ge 0$,
and $q \ne 0$. -/
theorem c2Corr_eq_abs_c2Stated {x₀ y₀ q b zd g : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) (hq : q ≠ 0) :
    c2Corr x₀ y₀ q b zd g = |c2Stated x₀ y₀ q b zd g| := by
  rw [c2Corr_def, c2Stated_def]
  by_cases hx : x₀ = 0
  · subst hx
    simp
  · have hpos : 0 ≤ (1 / 2) * x₀ ^ 2 * y₀ := by positivity
    have hrew : (1 / 2) * x₀ ^ 3 * y₀ * g * q *
        |-(5 / 24) * (g * x₀ / q) + 1 / 3 - (1 / 2) * ((b - zd) / (q * x₀))| =
        (1 / 2) * x₀ ^ 2 * y₀ * g *
          (q * x₀ *
            |-(5 / 24) * (g * x₀ / q) + 1 / 3 - (1 / 2) * ((b - zd) / (q * x₀))|) := by ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg hpos, abs_mul, abs_abs, ← abs_mul]
    congr 2
    field_simp [hq, hx]

/-- When $q \ne 0$, `c3Star` coincides with
$\frac{q}{3 x_0^2} \frac{A_2 A_4 + \frac{5}{24} A_1}{A_4^2}$. -/
theorem c3Star_eq_factored {x₀ q b zd M₁ : ℝ} (hq : q ≠ 0) :
    c3Star x₀ q b zd M₁ =
      (q / (3 * x₀ ^ 2)) *
        ((a2Coeff x₀ q b zd * a4Coeff x₀ M₁ + (5 / 24) * a1Coeff x₀ q b zd) /
          a4Coeff x₀ M₁ ^ 2) := by
  rw [c3Star_def, a1Coeff_def, a2Coeff_def]
  by_cases hx : x₀ = 0
  · subst hx
    simp
  · by_cases ha4 : a4Coeff x₀ M₁ = 0
    · rw [ha4]
      simp
    · field_simp [hq, hx, ha4]

/-- When $q \ne 0$, `c4` coincides with
$\frac{1}{2} x_0^2 y_0 q^2 \left|\frac{A_1 (5 A_1 + 48 A_2 A_4)}{216 A_4^2}\right|$. -/
theorem c4_eq_factored {x₀ y₀ q b zd M₁ : ℝ} (hq : q ≠ 0) :
    c4 x₀ y₀ q b zd M₁ =
      (1 / 2) * x₀ ^ 2 * y₀ * q ^ 2 *
        |a1Coeff x₀ q b zd * (5 * a1Coeff x₀ q b zd + 48 * a2Coeff x₀ q b zd * a4Coeff x₀ M₁) /
          (216 * a4Coeff x₀ M₁ ^ 2)| := by
  rw [c4_def, a1Coeff_def, a2Coeff_def]
  dsimp only
  by_cases hx : x₀ = 0
  · subst hx
    simp
  · by_cases ha4 : a4Coeff x₀ M₁ = 0
    · rw [ha4]
      simp
    · have hmul : ((5 / 8) * q - (b - zd) / x₀) *
          (5 * ((5 / 8) * q - (b - zd) / x₀) +
            48 * (3 * (b - zd) / (4 * x₀) - (1 / 2) * q) * a4Coeff x₀ M₁) /
          (216 * a4Coeff x₀ M₁ ^ 2) =
          q ^ 2 * ((5 / 8 - (b - zd) / (q * x₀)) *
            (5 * (5 / 8 - (b - zd) / (q * x₀)) +
              48 * (3 * (b - zd) / (4 * q * x₀) - 1 / 2) * a4Coeff x₀ M₁) /
            (216 * a4Coeff x₀ M₁ ^ 2)) := by
        field_simp [hq, hx, ha4]
      rw [hmul, abs_mul, abs_of_nonneg (sq_nonneg q)]
      ring

/-- When $g_{\mathrm{op}} \ne 0$, `c5` coincides with the $|g_{\mathrm{op}}|$-factored square-root
expression. -/
theorem c5_eq_factored {x₀ y₀ q b zd M₁ : ℝ} (hgop : gop x₀ q b zd M₁ ≠ 0) :
    c5 x₀ y₀ q b zd M₁ =
      |gop x₀ q b zd M₁| *
        Real.sqrt ((1 / 120) * x₀ ^ 3 * y₀ *
          (10 - 25 * (x₀ * c3Star x₀ q b zd M₁ / gop x₀ q b zd M₁) +
            16 * (x₀ * c3Star x₀ q b zd M₁ / gop x₀ q b zd M₁) ^ 2)) := by
  rw [c5_def]
  dsimp only
  set G := gop x₀ q b zd M₁
  set c := c3Star x₀ q b zd M₁
  have hrad : (1 / 120) * x₀ ^ 3 * y₀ * (10 * G ^ 2 - 25 * x₀ * G * c + 16 * x₀ ^ 2 * c ^ 2) =
      G ^ 2 * ((1 / 120) * x₀ ^ 3 * y₀ *
        (10 - 25 * (x₀ * c / G) + 16 * (x₀ * c / G) ^ 2)) := by
    field_simp [hgop]
  rw [hrad, Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq_eq_abs]

/-- When $g_{\mathrm{op}} \ne 0$, `c6` coincides with the $|g_{\mathrm{op}}|$-factored square-root
expression. -/
theorem c6_eq_factored {x₀ y₀ q b zd M₁ : ℝ} (hgop : gop x₀ q b zd M₁ ≠ 0) :
    c6 x₀ y₀ q b zd M₁ =
      |gop x₀ q b zd M₁| *
        Real.sqrt ((x₀ * y₀ / 6) *
          (2 - 3 * (x₀ * c3Star x₀ q b zd M₁ / gop x₀ q b zd M₁) +
            2 * (x₀ * c3Star x₀ q b zd M₁ / gop x₀ q b zd M₁) ^ 2)) := by
  rw [c6_def]
  dsimp only
  set G := gop x₀ q b zd M₁
  set c := c3Star x₀ q b zd M₁
  have hrad : (x₀ * y₀ / 6) * (2 * G ^ 2 - 3 * x₀ * G * c + 2 * x₀ ^ 2 * c ^ 2) =
      G ^ 2 * ((x₀ * y₀ / 6) * (2 - 3 * (x₀ * c / G) + 2 * (x₀ * c / G) ^ 2)) := by
    field_simp [hgop]
  rw [hrad, Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq_eq_abs]

/-! ### Explicit cost expansions and global optimality for $(P_1)$ and $(P_1^h)$ -/

/-- Explicit `q`-division-free polynomial representation of the continuous cost $J_1(g)$. -/
theorem costJ1_eq_explicit {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (q b zd M₁ g : ℝ) :
    costJ1 x₀ y₀ q b zd M₁ g =
      (1 / 2) * x₀ * y₀ *
        (g ^ 2 * x₀ ^ 4 * a4Coeff x₀ M₁ +
          g * x₀ ^ 2 * (-(5 / 12) * q * x₀ + (2 / 3) * (b - zd)) +
          (1 / 3) * q ^ 2 * x₀ ^ 2 - q * x₀ * (b - zd) + (b - zd) ^ 2) := by
  rw [costJ1_def, hNorm_sq_const hx₀.le hy₀ g, a4Coeff_def]
  have hu : hNorm x₀ y₀ (fun p ↦ exactState x₀ g q b p - zd) ^ 2 =
      let a := -(1 / 2) * g * x₀ ^ 2
      let m := (g * x₀ - q) * x₀
      let c := b - zd
      x₀ * y₀ * ((1 / 5) * a ^ 2 + (1 / 3) * m ^ 2 + c ^ 2 + (1 / 2) * a * m +
        (2 / 3) * a * c + m * c) := by
    have h1 := hNorm_sq_of_quad_cell (n := 1) hx₀ hy₀ Nat.one_pos
      (fun p ↦ exactState x₀ g q b p - zd) (-(1 / 2) * g) 0 (g * x₀ - q) (b - zd)
      (fun k hk x _ y _ ↦ by
        rw [exactState_apply]
        ring)
    simpa using h1
  rw [hu]
  dsimp only
  field_simp [hx₀.ne']
  ring

/-- When $q \ne 0$, $J_1(g)$ equals the $q^2$-factored expression. -/
theorem costJ1_eq_factored {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) {q : ℝ} (hq : q ≠ 0)
    (b zd M₁ g : ℝ) :
    costJ1 x₀ y₀ q b zd M₁ g =
      (1 / 2) * x₀ ^ 3 * y₀ * q ^ 2 *
        (g ^ 2 * (x₀ ^ 2 / q ^ 2) * (2 / 15 + M₁ / x₀ ^ 4) +
          g * (x₀ / q) * (-(5 / 12) + (2 / 3) * ((b - zd) / (q * x₀))) +
          1 / 3 - (b - zd) / (q * x₀) + (b - zd) ^ 2 / (q ^ 2 * x₀ ^ 2)) := by
  rw [costJ1_eq_explicit hx₀ hy₀, a4Coeff_def]
  field_simp [hx₀.ne', hq]

/-- Global optimality and uniqueness of $g_{\mathrm{op}}$ as the minimizer of $J_1$ over
$\mathbb{R}$ for all real data $q, b, z_d$. -/
theorem costJ1_gop_isLeast {x₀ y₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hM₁ : 0 < M₁)
    (q b zd : ℝ) :
    IsLeast (range (costJ1 x₀ y₀ q b zd M₁)) (costJ1 x₀ y₀ q b zd M₁ (gop x₀ q b zd M₁)) ∧
      ∀ g, costJ1 x₀ y₀ q b zd M₁ (gop x₀ q b zd M₁) ≤ costJ1 x₀ y₀ q b zd M₁ g ∧
        (costJ1 x₀ y₀ q b zd M₁ g = costJ1 x₀ y₀ q b zd M₁ (gop x₀ q b zd M₁) ↔
          g = gop x₀ q b zd M₁) := by
  have ha4 : 0 < a4Coeff x₀ M₁ := a4Coeff_pos hx₀ hM₁
  let A := (1 / 2) * x₀ ^ 5 * y₀ * a4Coeff x₀ M₁
  let B := -(1 / 3) * x₀ ^ 4 * y₀ * ((5 / 8) * q - (b - zd) / x₀)
  let C := (1 / 2) * x₀ * y₀ * ((1 / 3) * q ^ 2 * x₀ ^ 2 - q * x₀ * (b - zd) + (b - zd) ^ 2)
  have hA : 0 < A := by positivity
  refine quadratic_unique_minimizer (B := B) (C := C) hA (fun g ↦ ?_) ?_
  · rw [costJ1_eq_explicit hx₀ hy₀.le]
    dsimp [A, B, C]
    field_simp [hx₀.ne']
    ring
  · rw [gop_def]
    dsimp [A, B]
    field_simp [hx₀.ne', hy₀.ne', ha4.ne']

/-- Cellwise integral decomposition of the discrete distributed cost functional $J_1^h(g)$. -/
theorem discreteCostJ1_eq_sum {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hn : 0 < n)
    (q b zd M₁ g : ℝ) :
    discreteCostJ1 x₀ y₀ n q b zd M₁ g =
      (1 / 2) * y₀ *
        (M₁ * g ^ 2 * x₀ +
          ∑ k ∈ Finset.range n,
            ∫ x in gridNode x₀ n k..gridNode x₀ n (k + 1),
              (discreteState x₀ n g q b (x, 0) - zd) ^ 2) := by
  rw [discreteCostJ1_def, hNorm_sq_const hx₀.le hy₀ g]
  let cellf : ℕ → ℝ → ℝ := fun k x ↦
    (g * x₀ - q - meshStep x₀ n * g * ((k + 1 : ℕ) : ℝ)) * x +
      meshStep x₀ n ^ 2 * g * (((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) + b - zd
  have hnorm := hNorm_sq_of_cell_eq hx₀ hy₀ hn (fun p ↦ discreteState x₀ n g q b p - zd) cellf
    (fun _ _ ↦ by dsimp [cellf]; fun_prop)
    (fun k hk x hx y _ ↦ by
      rw [discreteState_eq_on_Icc hx₀ hk g q b ⟨hx.1.le, hx.2.le⟩ y]
      dsimp [cellf]
      push_cast
      ring)
  rw [hnorm]
  have hsum : (∑ k ∈ Finset.range n, ∫ x in gridNode x₀ n k..gridNode x₀ n (k + 1),
        (cellf k x) ^ 2) =
      ∑ k ∈ Finset.range n, ∫ x in gridNode x₀ n k..gridNode x₀ n (k + 1),
        (discreteState x₀ n g q b (x, 0) - zd) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
    have hab : gridNode x₀ n k ≤ gridNode x₀ n (k + 1) := by
      rw [gridNode_def, gridNode_def]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh.le
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    rw [discreteState_eq_on_Icc hx₀ hkn g q b hx 0]
    dsimp [cellf]
    push_cast
    ring
  rw [hsum]
  ring

/-- Explicit `q`-division-free polynomial representation of the discrete cost $J_1^h(g)$. -/
theorem discreteCostJ1_eq_explicit {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hn : 0 < n)
    (q b zd M₁ g : ℝ) :
    discreteCostJ1 x₀ y₀ n q b zd M₁ g =
      costJ1 x₀ y₀ q b zd M₁ g +
        (1 / 2) * x₀ ^ 2 * y₀ * meshStep x₀ n *
          (g ^ 2 * x₀ ^ 2 *
              (-(5 / 24) + (1 / 36) * (meshStep x₀ n / x₀) +
                (1 / 24) * (meshStep x₀ n / x₀) ^ 2 + (1 / 180) * (meshStep x₀ n / x₀) ^ 3) +
            g * (q * x₀ * (1 / 3 + (1 / 12) * (meshStep x₀ n / x₀)) -
              (b - zd) * (1 / 2 + (1 / 6) * (meshStep x₀ n / x₀)))) := by
  rw [discreteCostJ1_def, hNorm_sq_const hx₀.le hy₀ g, costJ1_eq_explicit hx₀ hy₀, a4Coeff_def]
  have hu := hNorm_sq_of_quad_cell hx₀ hy₀ hn (fun p ↦ discreteState x₀ n g q b p - zd)
    0 g (g * x₀ - q) (b - zd) (fun k hk x hx y _ ↦ by
      rw [discreteState_eq_on_Icc hx₀ hk g q b ⟨hx.1.le, hx.2.le⟩ y]
      push_cast
      ring)
  rw [hu]
  dsimp only
  field_simp [hx₀.ne']
  ring

/-- When $q \ne 0$, $J_1^h(g)$ coincides with the $q^2$-factored explicit formula. -/
theorem discreteCostJ1_eq_factored {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hn : 0 < n)
    {q : ℝ} (hq : q ≠ 0) (b zd M₁ g : ℝ) :
    discreteCostJ1 x₀ y₀ n q b zd M₁ g =
      let h := meshStep x₀ n
      (1 / 2) * x₀ ^ 3 * y₀ * q ^ 2 *
        (g ^ 2 * (x₀ ^ 2 / q ^ 2) *
            (2 / 15 + M₁ / x₀ ^ 4 + (1 / 180) * (h ^ 4 / x₀ ^ 4) + (1 / 24) * (h ^ 3 / x₀ ^ 3) +
              (1 / 36) * (h ^ 2 / x₀ ^ 2) - (5 / 24) * (h / x₀)) +
          g * (x₀ / q) *
            (-(5 / 12) + (2 / 3) * ((b - zd) / (q * x₀)) +
              (h / x₀) * (1 / 3 + (1 / 12) * (h / x₀)) -
              (h / x₀) * ((b - zd) / (q * x₀)) * (1 / 2 + (1 / 6) * (h / x₀))) +
          1 / 3 - (b - zd) / (q * x₀) + (b - zd) ^ 2 / (q ^ 2 * x₀ ^ 2)) := by
  rw [discreteCostJ1_eq_explicit hx₀ hy₀ hn, costJ1_eq_factored hx₀ hy₀ hq]
  dsimp only
  field_simp [hx₀.ne', hq]
  ring

/-- Global optimality and uniqueness of $g_{\mathrm{op}}^h$ as the minimizer of $J_1^h$ over
$\mathbb{R}$ for all $n \ge 1$ and all real data $q, b, z_d$. -/
theorem discreteCostJ1_ghop_isLeast {x₀ y₀ M₁ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hM₁ : 0 < M₁) (hn : 0 < n) (q b zd : ℝ) :
    IsLeast (range (discreteCostJ1 x₀ y₀ n q b zd M₁))
        (discreteCostJ1 x₀ y₀ n q b zd M₁ (ghop x₀ n q b zd M₁)) ∧
      ∀ g, discreteCostJ1 x₀ y₀ n q b zd M₁ (ghop x₀ n q b zd M₁) ≤
          discreteCostJ1 x₀ y₀ n q b zd M₁ g ∧
        (discreteCostJ1 x₀ y₀ n q b zd M₁ g =
            discreteCostJ1 x₀ y₀ n q b zd M₁ (ghop x₀ n q b zd M₁) ↔
          g = ghop x₀ n q b zd M₁) := by
  let h := meshStep x₀ n
  have ha45 : 0 < a4Coeff x₀ M₁ + a5Coeff x₀ h := a4Coeff_add_a5Coeff_pos hx₀ hM₁ hn
  let A := (1 / 2) * x₀ ^ 5 * y₀ * (a4Coeff x₀ M₁ + a5Coeff x₀ h)
  let num := ((5 / 8) * q - (b - zd) / x₀) +
    (h / x₀) * (3 * (b - zd) / (4 * x₀) - (1 / 2) * q) +
    (h ^ 2 / x₀ ^ 2) * ((b - zd) / (4 * x₀) - (1 / 8) * q)
  let B := -(1 / 3) * x₀ ^ 4 * y₀ * num
  let C := (1 / 2) * x₀ * y₀ * ((1 / 3) * q ^ 2 * x₀ ^ 2 - q * x₀ * (b - zd) + (b - zd) ^ 2)
  have hA : 0 < A := by positivity
  refine quadratic_unique_minimizer (B := B) (C := C) hA (fun g ↦ ?_) ?_
  · rw [discreteCostJ1_eq_explicit hx₀ hy₀.le hn, costJ1_eq_explicit hx₀ hy₀.le]
    dsimp [A, B, C, num, h]
    rw [a5Coeff_def]
    field_simp [hx₀.ne']
    ring
  · rw [ghop_def]
    dsimp [A, B, num, h]
    field_simp [hx₀.ne', hy₀.ne', ha45.ne']

/-! ### First-order asymptotic error estimates and counterexample for $(P_1^h)$ -/

/-- Repaired first-order asymptotic estimate $\lim_{n \to \infty} |J_1(g) - J_1^h(g)| / h = C_2$
holding for all $q, b, z_d, g \in \mathbb{R}$. -/
theorem tendsto_costJ1_sub_discreteCostJ1_div_meshStep {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (q b zd M₁ g : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        |costJ1 x₀ y₀ q b zd M₁ g - discreteCostJ1 x₀ y₀ n q b zd M₁ g| / meshStep x₀ n)
      atTop (nhds (c2Corr x₀ y₀ q b zd g)) := by
  let P : ℝ → ℝ := fun h ↦
    -(1 / 2) * x₀ ^ 2 * y₀ * g *
      (g * x₀ ^ 2 * (-(5 / 24) + (1 / 36) * (h / x₀) + (1 / 24) * (h / x₀) ^ 2 +
          (1 / 180) * (h / x₀) ^ 3) +
        (q * x₀ * (1 / 3 + (1 / 12) * (h / x₀)) - (b - zd) * (1 / 2 + (1 / 6) * (h / x₀))))
  have hcont : Continuous (fun h ↦ |P h|) := continuous_abs.comp (by dsimp [P]; fun_prop)
  have hlim : Tendsto (fun n : ℕ ↦ |P (meshStep x₀ n)|) atTop (nhds |P 0|) :=
    (hcont.tendsto 0).comp (tendsto_meshStep_atTop_zero x₀)
  have hP0 : |P 0| = c2Corr x₀ y₀ q b zd g := by
    dsimp [P]
    rw [c2Corr_def]
    have hnn : 0 ≤ (1 / 2) * x₀ ^ 2 * y₀ := by positivity
    have heq : -(1 / 2) * x₀ ^ 2 * y₀ * g *
        (g * x₀ ^ 2 * (-(5 / 24) + (1 / 36) * (0 / x₀) + (1 / 24) * (0 / x₀) ^ 2 +
            (1 / 180) * (0 / x₀) ^ 3) +
          (q * x₀ * (1 / 3 + (1 / 12) * (0 / x₀)) - (b - zd) * (1 / 2 + (1 / 6) * (0 / x₀)))) =
        (1 / 2) * x₀ ^ 2 * y₀ * (-g) *
          (-(5 / 24) * g * x₀ ^ 2 + (1 / 3) * q * x₀ - (1 / 2) * (b - zd)) := by ring
    rw [heq, abs_mul, abs_mul, abs_of_nonneg hnn, abs_neg]
  rw [← hP0]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  change |P (meshStep x₀ n)| = _
  rw [discreteCostJ1_eq_explicit hx₀ hy₀ hn]
  have hsub : costJ1 x₀ y₀ q b zd M₁ g -
      (costJ1 x₀ y₀ q b zd M₁ g +
        (1 / 2) * x₀ ^ 2 * y₀ * meshStep x₀ n *
          (g ^ 2 * x₀ ^ 2 * (-(5 / 24) + (1 / 36) * (meshStep x₀ n / x₀) +
              (1 / 24) * (meshStep x₀ n / x₀) ^ 2 + (1 / 180) * (meshStep x₀ n / x₀) ^ 3) +
            g * (q * x₀ * (1 / 3 + (1 / 12) * (meshStep x₀ n / x₀)) -
              (b - zd) * (1 / 2 + (1 / 6) * (meshStep x₀ n / x₀))))) =
      meshStep x₀ n * P (meshStep x₀ n) := by
    dsimp [P]
    ring
  rw [hsub, abs_mul (meshStep x₀ n), abs_of_pos hh, mul_div_cancel_left₀ _ hh.ne']

/-- Counterexample on admissible parameters ($x_0 = y_0 = M_1 = b = z_d = q = 1$, $g = -1$) showing
that `c2Stated` is strictly negative and therefore cannot be the limit of
$|J_1(g) - J_1^h(g)| / h$. -/
theorem counterexample_c2Stated :
    c2Stated 1 1 1 1 1 (-1) < 0 ∧
      ¬ Tendsto
        (fun n : ℕ ↦ |costJ1 1 1 1 1 1 1 (-1) - discreteCostJ1 1 1 n 1 1 1 1 (-1)| / meshStep 1 n)
        atTop (nhds (c2Stated 1 1 1 1 1 (-1))) := by
  have hneg : c2Stated 1 1 1 1 1 (-1) < 0 := by
    rw [c2Stated_def]
    norm_num
  refine ⟨hneg, fun hlim ↦ ?_⟩
  have hcorr := tendsto_costJ1_sub_discreteCostJ1_div_meshStep
    (x₀ := 1) (y₀ := 1) (by norm_num) (by norm_num) 1 1 1 1 (-1)
  have heq := tendsto_nhds_unique hlim hcorr
  have hnn : 0 ≤ c2Corr 1 1 1 1 1 (-1) := by
    rw [c2Corr_def]
    positivity
  linarith

/-- Signed first-order convergence
$\lim_{n \to \infty} (g_{\mathrm{op}}^h - g_{\mathrm{op}}) / h = C_3^*$. -/
theorem tendsto_ghop_sub_gop_div_meshStep {x₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hM₁ : 0 < M₁)
    (q b zd : ℝ) :
    Tendsto (fun n : ℕ ↦ (ghop x₀ n q b zd M₁ - gop x₀ q b zd M₁) / meshStep x₀ n)
      atTop (nhds (c3Star x₀ q b zd M₁)) := by
  have ha4 : 0 < a4Coeff x₀ M₁ := a4Coeff_pos hx₀ hM₁
  let qA₁ := (5 / 8) * q - (b - zd) / x₀
  let qA₂ := 3 * (b - zd) / (4 * x₀) - (1 / 2) * q
  let qA₃ := (b - zd) / (4 * x₀) - (1 / 8) * q
  let B₅ : ℝ → ℝ := fun t ↦ -(5 / 24) + (1 / 36) * t + (1 / 24) * t ^ 2 + (1 / 180) * t ^ 3
  let numF : ℝ → ℝ := fun t ↦ (qA₂ + t * qA₃) * a4Coeff x₀ M₁ - qA₁ * B₅ t
  let denF : ℝ → ℝ := fun t ↦ 3 * x₀ ^ 2 * a4Coeff x₀ M₁ * (a4Coeff x₀ M₁ + t * B₅ t)
  have ht0 : Tendsto (fun n : ℕ ↦ meshStep x₀ n / x₀) atTop (nhds 0) := by
    simpa using (tendsto_meshStep_atTop_zero x₀).div_const x₀
  have hnum : Tendsto (fun n : ℕ ↦ numF (meshStep x₀ n / x₀)) atTop (nhds (numF 0)) :=
    ((by dsimp [numF, B₅]; fun_prop : Continuous numF).tendsto 0).comp ht0
  have hden : Tendsto (fun n : ℕ ↦ denF (meshStep x₀ n / x₀)) atTop (nhds (denF 0)) :=
    ((by dsimp [denF, B₅]; fun_prop : Continuous denF).tendsto 0).comp ht0
  have hden0 : denF 0 ≠ 0 := by
    dsimp [denF]
    rw [zero_mul, add_zero]
    positivity
  have hquot := hnum.div hden hden0
  have hval : numF 0 / denF 0 = c3Star x₀ q b zd M₁ := by
    dsimp [numF, denF, B₅, qA₁, qA₂]
    rw [c3Star_def]
    ring
  rw [← hval]
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  have ha45 : 0 < a4Coeff x₀ M₁ + a5Coeff x₀ (meshStep x₀ n) := a4Coeff_add_a5Coeff_pos hx₀ hM₁ hn
  have ha5 : a5Coeff x₀ (meshStep x₀ n) = (meshStep x₀ n / x₀) * B₅ (meshStep x₀ n / x₀) := by
    rw [a5Coeff_def]
    dsimp [B₅]
    field_simp [hx₀.ne']
    ring
  dsimp only [Pi.div_apply, numF, denF, qA₁, qA₂, qA₃]
  rw [ghop_def, gop_def, ha5]
  rw [ha5] at ha45
  set t := meshStep x₀ n / x₀
  have htpos : 0 < t := div_pos hh hx₀
  have hhmul : meshStep x₀ n = t * x₀ := (div_mul_cancel₀ _ hx₀.ne').symm
  rw [hhmul]
  set b5 := B₅ t
  field_simp [hx₀.ne', htpos.ne', ha4.ne', ha45.ne']
  ring

/-- Convergence $\lim_{n \to \infty} g_{\mathrm{op}}^h = g_{\mathrm{op}}$ of the discrete optimal
control to the continuous optimal control. -/
theorem tendsto_ghop_gop {x₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto (fun n : ℕ ↦ ghop x₀ n q b zd M₁) atTop (nhds (gop x₀ q b zd M₁)) := by
  have hslope := tendsto_ghop_sub_gop_div_meshStep hx₀ hM₁ q b zd
  have hprod := hslope.mul (tendsto_meshStep_atTop_zero x₀)
  have hsum := hprod.add (tendsto_const_nhds (x := gop x₀ q b zd M₁))
  rw [mul_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  change (ghop x₀ n q b zd M₁ - gop x₀ q b zd M₁) / meshStep x₀ n * meshStep x₀ n +
    gop x₀ q b zd M₁ = ghop x₀ n q b zd M₁
  rw [div_mul_cancel₀ _ hh.ne', sub_add_cancel]

/-- First-order convergence rate
$\lim_{n \to \infty} |g_{\mathrm{op}} - g_{\mathrm{op}}^h| / h = C_3$. -/
theorem tendsto_gop_sub_ghop_abs_div_meshStep {x₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hM₁ : 0 < M₁)
    (q b zd : ℝ) :
    Tendsto (fun n : ℕ ↦ |gop x₀ q b zd M₁ - ghop x₀ n q b zd M₁| / meshStep x₀ n)
      atTop (nhds (c3 x₀ q b zd M₁)) := by
  rw [c3_def]
  have h := (continuous_abs.tendsto (c3Star x₀ q b zd M₁)).comp
    (tendsto_ghop_sub_gop_div_meshStep hx₀ hM₁ q b zd)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  dsimp only [Function.comp_apply]
  rw [abs_div, abs_of_pos hh, abs_sub_comm]

/-- Value of a quadratic $A t^2 + B t + C$ ($A \ne 0$) at its vertex $t^* = -B / (2 A)$. -/
theorem quadratic_eval_vertex {A B C tStar : ℝ} (hA : A ≠ 0) (ht : tStar = -B / (2 * A)) :
    A * tStar ^ 2 + B * tStar + C = C - A * tStar ^ 2 := by
  rw [ht]
  field_simp [hA]
  ring

/-- First-order optimal-cost convergence rate
$\lim_{n \to \infty} |J_1(g_{\mathrm{op}}) - J_1^h(g_{\mathrm{op}}^h)| / h = C_4$. -/
theorem tendsto_costJ1_gop_sub_discreteCostJ1_ghop_div_meshStep {x₀ y₀ M₁ : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        |costJ1 x₀ y₀ q b zd M₁ (gop x₀ q b zd M₁) -
            discreteCostJ1 x₀ y₀ n q b zd M₁ (ghop x₀ n q b zd M₁)| /
          meshStep x₀ n)
      atTop (nhds (c4 x₀ y₀ q b zd M₁)) := by
  have ha4 : 0 < a4Coeff x₀ M₁ := a4Coeff_pos hx₀ hM₁
  let G := gop x₀ q b zd M₁
  let B₅ : ℝ → ℝ := fun t ↦ -(5 / 24) + (1 / 36) * t + (1 / 24) * t ^ 2 + (1 / 180) * t ^ 3
  have ht0 : Tendsto (fun n : ℕ ↦ meshStep x₀ n / x₀) atTop (nhds 0) := by
    simpa using (tendsto_meshStep_atTop_zero x₀).div_const x₀
  have hB5 : Tendsto (fun n : ℕ ↦ B₅ (meshStep x₀ n / x₀)) atTop (nhds (-(5 / 24))) := by
    have hc : Continuous B₅ := by dsimp [B₅]; fun_prop
    have h0 : B₅ 0 = -(5 / 24) := by dsimp [B₅]; ring
    rw [← h0]
    exact (hc.tendsto 0).comp ht0
  have hgh : Tendsto (fun n : ℕ ↦ ghop x₀ n q b zd M₁) atTop (nhds G) :=
    tendsto_ghop_gop hx₀ hM₁ q b zd
  have hsl := tendsto_ghop_sub_gop_div_meshStep hx₀ hM₁ q b zd
  let S : ℕ → ℝ := fun n ↦
    (1 / 2) * x₀ ^ 5 * y₀ *
      (a4Coeff x₀ M₁ * (ghop x₀ n q b zd M₁ + G) *
          ((ghop x₀ n q b zd M₁ - G) / meshStep x₀ n) +
        (B₅ (meshStep x₀ n / x₀) / x₀) * ghop x₀ n q b zd M₁ ^ 2)
  let L := (1 / 2) * x₀ ^ 5 * y₀ *
    (a4Coeff x₀ M₁ * (G + G) * c3Star x₀ q b zd M₁ + (-(5 / 24) / x₀) * G ^ 2)
  have hS : Tendsto S atTop (nhds L) := by
    dsimp [S, L]
    exact tendsto_const_nhds.mul
      (((tendsto_const_nhds.mul (hgh.add tendsto_const_nhds)).mul hsl).add
        ((hB5.div_const x₀).mul (hgh.pow 2)))
  have hL : |L| = c4 x₀ y₀ q b zd M₁ := by
    dsimp [L, G]
    rw [gop_def, c3Star_def, c4_def]
    dsimp only
    have hnn : 0 ≤ (1 / 2) * x₀ ^ 2 * y₀ := by positivity
    have hrew : (1 / 2) * x₀ ^ 5 * y₀ *
        (a4Coeff x₀ M₁ *
            (((5 / 8) * q - (b - zd) / x₀) / (3 * x₀ * a4Coeff x₀ M₁) +
              ((5 / 8) * q - (b - zd) / x₀) / (3 * x₀ * a4Coeff x₀ M₁)) *
            (((3 * (b - zd) / (4 * x₀) - (1 / 2) * q) * a4Coeff x₀ M₁ +
                (5 / 24) * ((5 / 8) * q - (b - zd) / x₀)) /
              (3 * x₀ ^ 2 * a4Coeff x₀ M₁ ^ 2)) +
          (-(5 / 24) / x₀) *
            (((5 / 8) * q - (b - zd) / x₀) / (3 * x₀ * a4Coeff x₀ M₁)) ^ 2) =
        (1 / 2) * x₀ ^ 2 * y₀ *
          (((5 / 8) * q - (b - zd) / x₀) *
            (5 * ((5 / 8) * q - (b - zd) / x₀) +
              48 * (3 * (b - zd) / (4 * x₀) - (1 / 2) * q) * a4Coeff x₀ M₁) /
            (216 * a4Coeff x₀ M₁ ^ 2)) := by
      field_simp [hx₀.ne', ha4.ne']
      ring
    rw [hrew, abs_mul, abs_of_nonneg hnn]
  rw [← hL]
  refine ((continuous_abs.tendsto L).comp hS).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rcases eq_or_lt_of_le hy₀ with rfl | hypos
  · dsimp only [Function.comp_apply, S]
    rw [discreteCostJ1_eq_explicit hx₀ le_rfl hn, costJ1_eq_explicit hx₀ le_rfl,
      costJ1_eq_explicit hx₀ le_rfl]
    simp
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  have ha45 : 0 < a4Coeff x₀ M₁ + a5Coeff x₀ (meshStep x₀ n) := a4Coeff_add_a5Coeff_pos hx₀ hM₁ hn
  let C₀ := (1 / 2) * x₀ * y₀ * ((1 / 3) * q ^ 2 * x₀ ^ 2 - q * x₀ * (b - zd) + (b - zd) ^ 2)
  have hJG : costJ1 x₀ y₀ q b zd M₁ G =
      C₀ - (1 / 2) * x₀ ^ 5 * y₀ * a4Coeff x₀ M₁ * G ^ 2 := by
    let A := (1 / 2) * x₀ ^ 5 * y₀ * a4Coeff x₀ M₁
    let B := -(1 / 3) * x₀ ^ 4 * y₀ * ((5 / 8) * q - (b - zd) / x₀)
    have hqform : costJ1 x₀ y₀ q b zd M₁ G = A * G ^ 2 + B * G + C₀ := by
      rw [costJ1_eq_explicit hx₀ hy₀]
      dsimp [A, B, C₀]
      field_simp [hx₀.ne']
      ring
    rw [hqform, quadratic_eval_vertex (by positivity)]
    dsimp [G, A, B]
    rw [gop_def]
    field_simp [hx₀.ne', hypos.ne', ha4.ne']
  have hJGh : discreteCostJ1 x₀ y₀ n q b zd M₁ (ghop x₀ n q b zd M₁) =
      C₀ - (1 / 2) * x₀ ^ 5 * y₀ * (a4Coeff x₀ M₁ + a5Coeff x₀ (meshStep x₀ n)) *
        ghop x₀ n q b zd M₁ ^ 2 := by
    let h := meshStep x₀ n
    let A := (1 / 2) * x₀ ^ 5 * y₀ * (a4Coeff x₀ M₁ + a5Coeff x₀ h)
    let num := ((5 / 8) * q - (b - zd) / x₀) +
      (h / x₀) * (3 * (b - zd) / (4 * x₀) - (1 / 2) * q) +
      (h ^ 2 / x₀ ^ 2) * ((b - zd) / (4 * x₀) - (1 / 8) * q)
    let B := -(1 / 3) * x₀ ^ 4 * y₀ * num
    have hqform : discreteCostJ1 x₀ y₀ n q b zd M₁ (ghop x₀ n q b zd M₁) =
        A * ghop x₀ n q b zd M₁ ^ 2 + B * ghop x₀ n q b zd M₁ + C₀ := by
      rw [discreteCostJ1_eq_explicit hx₀ hy₀ hn, costJ1_eq_explicit hx₀ hy₀]
      dsimp [A, B, C₀, num, h]
      rw [a5Coeff_def]
      field_simp [hx₀.ne']
      ring
    rw [hqform, quadratic_eval_vertex (by positivity)]
    dsimp [A, B, num, h]
    rw [ghop_def]
    field_simp [hx₀.ne', hypos.ne', ha45.ne']
  have ha5 : a5Coeff x₀ (meshStep x₀ n) = (meshStep x₀ n / x₀) * B₅ (meshStep x₀ n / x₀) := by
    rw [a5Coeff_def]
    dsimp [B₅]
    field_simp [hx₀.ne']
    ring
  have hid : costJ1 x₀ y₀ q b zd M₁ G - discreteCostJ1 x₀ y₀ n q b zd M₁ (ghop x₀ n q b zd M₁) =
      meshStep x₀ n * S n := by
    rw [hJG, hJGh, ha5]
    dsimp only [S]
    set Gh := ghop x₀ n q b zd M₁
    set b5 := B₅ (meshStep x₀ n / x₀)
    field_simp [hx₀.ne', hh.ne']
    ring
  dsimp only [Function.comp_apply]
  rw [hid, abs_mul (meshStep x₀ n), abs_of_pos hh, mul_div_cancel_left₀ _ hh.ne']

/-- Squared $L^2(\Omega)$ quotient formula for a shifted state difference
$(u^h_{G_h} - u_G + K h) / h$. -/
theorem hNorm_sq_state_shift_div_sq {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hn : 0 < n) (v : ℝ × ℝ → ℝ) (G Gh q b K : ℝ)
    (hv : ∀ p, v p = discreteState x₀ n Gh q b p - exactState x₀ G q b p + K * meshStep x₀ n) :
    hNorm x₀ y₀ v ^ 2 / meshStep x₀ n ^ 2 =
      let h := meshStep x₀ n
      let t := h / x₀
      let u := (Gh - G) / h
      x₀ * y₀ *
        (G ^ 2 * x₀ ^ 2 * (1 / 12 + (1 / 24) * t + (1 / 120) * t ^ 2) +
          G * u * x₀ ^ 3 * (-(5 / 24) + (1 / 9) * t + (1 / 12) * t ^ 2 + (1 / 72) * t ^ 3) +
          u ^ 2 * x₀ ^ 4 *
            (2 / 15 - (5 / 24) * t + (1 / 36) * t ^ 2 + (1 / 24) * t ^ 3 + (1 / 180) * t ^ 4) +
          K ^ 2 + K * ((2 / 3) * u * x₀ ^ 2 - (G + u * h) * x₀ * (1 / 2 + (1 / 6) * t))) := by
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  have hcell := hNorm_sq_of_quad_cell hx₀ hy₀ hn v ((1 / 2) * G) Gh ((Gh - G) * x₀)
    (K * meshStep x₀ n) (fun k hk x hx y _ ↦ by
      rw [hv (x, y), discreteState_eq_on_Icc hx₀ hk Gh q b ⟨hx.1.le, hx.2.le⟩ y, exactState_apply]
      push_cast
      ring)
  rw [hcell]
  dsimp only
  set u := (Gh - G) / meshStep x₀ n
  have hGh : Gh = G + u * meshStep x₀ n := by
    dsimp [u]
    rw [div_mul_cancel₀ _ hh.ne']
    ring
  rw [hGh]
  field_simp [hx₀.ne', hh.ne']
  ring

/-- First-order $L^2(\Omega)$ state-error rate
$\lim_{n \to \infty} \|u_{g_{\mathrm{op}}} - u^h_{g_{\mathrm{op}}^h}\|_H / h = C_5$. -/
theorem tendsto_hNorm_state_gop_ghop_div_meshStep {x₀ y₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        hNorm x₀ y₀ (fun p ↦
            exactState x₀ (gop x₀ q b zd M₁) q b p -
              discreteState x₀ n (ghop x₀ n q b zd M₁) q b p) /
          meshStep x₀ n)
      atTop (nhds (c5 x₀ y₀ q b zd M₁)) := by
  let G := gop x₀ q b zd M₁
  let c := c3Star x₀ q b zd M₁
  rw [c5_def]
  refine tendsto_hNorm_div_meshStep_of_sq hx₀ _ ?_
  let Q : ℝ → ℝ → ℝ := fun t u ↦
    x₀ * y₀ *
      (G ^ 2 * x₀ ^ 2 * (1 / 12 + (1 / 24) * t + (1 / 120) * t ^ 2) +
        G * u * x₀ ^ 3 * (-(5 / 24) + (1 / 9) * t + (1 / 12) * t ^ 2 + (1 / 72) * t ^ 3) +
        u ^ 2 * x₀ ^ 4 *
          (2 / 15 - (5 / 24) * t + (1 / 36) * t ^ 2 + (1 / 24) * t ^ 3 + (1 / 180) * t ^ 4))
  have hQcont : Continuous (fun p : ℝ × ℝ ↦ Q p.1 p.2) := by dsimp [Q]; fun_prop
  have ht0 : Tendsto (fun n : ℕ ↦ meshStep x₀ n / x₀) atTop (nhds 0) := by
    simpa using (tendsto_meshStep_atTop_zero x₀).div_const x₀
  have hpair := ht0.prodMk_nhds (tendsto_ghop_sub_gop_div_meshStep hx₀ hM₁ q b zd)
  have hlim := (hQcont.tendsto (0, c)).comp hpair
  have hQ0 : Q 0 c =
      (1 / 120) * x₀ ^ 3 * y₀ * (10 * G ^ 2 - 25 * x₀ * G * c + 16 * x₀ ^ 2 * c ^ 2) := by
    dsimp [Q]
    ring
  rw [← hQ0]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  set Gh := ghop x₀ n q b zd M₁
  rw [hNorm_fun_sub_comm x₀ y₀ (exactState x₀ G q b) (discreteState x₀ n Gh q b)]
  have hsh := hNorm_sq_state_shift_div_sq hx₀ hy₀ hn
    (fun p ↦ discreteState x₀ n Gh q b p - exactState x₀ G q b p) G Gh q b 0
    (fun p ↦ by ring)
  rw [hsh]
  dsimp [Q]
  ring

/-- First-order $L^2(\Omega)$ spatial-derivative error rate
$\lim_{n \to \infty}
  \|\partial_x u_{g_{\mathrm{op}}} - \partial_x u^h_{g_{\mathrm{op}}^h}\|_H / h = C_6$. -/
theorem tendsto_hNorm_partialX_gop_ghop_div_meshStep {x₀ y₀ M₁ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀)
    (hM₁ : 0 < M₁) (q b zd : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        hNorm x₀ y₀ (fun p ↦
            partialX (exactState x₀ (gop x₀ q b zd M₁) q b) p -
              partialX (discreteState x₀ n (ghop x₀ n q b zd M₁) q b) p) /
          meshStep x₀ n)
      atTop (nhds (c6 x₀ y₀ q b zd M₁)) := by
  let G := gop x₀ q b zd M₁
  let c := c3Star x₀ q b zd M₁
  rw [c6_def]
  refine tendsto_hNorm_div_meshStep_of_sq hx₀ _ ?_
  have hgh := tendsto_ghop_gop hx₀ hM₁ q b zd
  have hsl := tendsto_ghop_sub_gop_div_meshStep hx₀ hM₁ q b zd
  let S : ℕ → ℝ := fun n ↦
    (x₀ * y₀ / 6) *
      (2 * x₀ ^ 2 * ((ghop x₀ n q b zd M₁ - G) / meshStep x₀ n) ^ 2 -
        3 * x₀ * ghop x₀ n q b zd M₁ * ((ghop x₀ n q b zd M₁ - G) / meshStep x₀ n) +
        ghop x₀ n q b zd M₁ * (G + ghop x₀ n q b zd M₁))
  have hS : Tendsto S atTop
      (nhds ((x₀ * y₀ / 6) * (2 * G ^ 2 - 3 * x₀ * G * c + 2 * x₀ ^ 2 * c ^ 2))) := by
    have h1 : Tendsto S atTop
        (nhds ((x₀ * y₀ / 6) * (2 * x₀ ^ 2 * c ^ 2 - 3 * x₀ * G * c + G * (G + G)))) := by
      dsimp [S]
      exact tendsto_const_nhds.mul
        (((tendsto_const_nhds.mul (hsl.pow 2)).sub
          ((tendsto_const_nhds.mul hgh).mul hsl)).add
          (hgh.mul (tendsto_const_nhds.add hgh)))
    convert h1 using 2
    ring
  refine hS.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  set Gh := ghop x₀ n q b zd M₁
  have hcell := hNorm_sq_of_deriv_cell hx₀ hy₀ hn
    (fun p ↦ partialX (exactState x₀ G q b) p - partialX (discreteState x₀ n Gh q b) p) G Gh
    (fun k hk x hx y _ ↦ by
      rw [partialX_exactState_apply, partialX_discreteState_of_mem_Ioo hx₀ hk Gh q b hx y]
      ring)
  rw [hcell]
  dsimp [S]
  field_simp [hh.ne']
  ring

end Papers.arxiv_2603_11313
