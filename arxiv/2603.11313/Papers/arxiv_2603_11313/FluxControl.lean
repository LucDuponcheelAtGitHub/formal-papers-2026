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
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Boundary Heat Flux Optimal Control: Dirichlet Problem $(P_2)$ and Discretization $(P_2^h)$

This module formalizes Subsection 4.1 of `arXiv:2603.11313v1`: the continuous boundary heat flux
optimal control problem $(P_2)$ on $\Gamma_2$ associated with the mixed Dirichlet–Neumann–adiabatic
elliptic system $(S)$, together with its finite-difference discrete counterpart $(P_2^h)$ associated
with $(S^h)$. We prove the explicit quadratic formulas for $J_2(q)$ and $J_2^h(q)$, global
optimality and uniqueness of the continuous and discrete optimal controls $q_{op}$ and $q_{op}^h$,
exact finite-$h$ $L^2(\Omega)$ squared error identities for the optimal states and their
$x$-derivatives, and the exact $O(h)$ asymptotic rates $C_7, C_8, C_9, C_{10}, C_{11}$ as
$n \to \infty$ ($h = x_0 / n \to 0$).

## Main declarations

* `Papers.arxiv_2603_11313.costJ2_eq`, `discreteCostJ2_eq`: explicit polynomial evaluations of
  $J_2(q)$ and $J_2^h(q)$.
* `Papers.arxiv_2603_11313.qop`, `costJ2_unique_minimizer`: continuous optimal heat flux $q_{op}$
  and its unique global optimality for $(P_2)$.
* `Papers.arxiv_2603_11313.b1Flux`, `b2Flux`, `qhop`, `discreteCostJ2_unique_minimizer`: discrete
  optimal heat flux $q_{op}^h$ and its unique global optimality for $(P_2^h)$.
* `Papers.arxiv_2603_11313.c7`, `c8`, `c9`, `c10`, `c11`: asymptotic error constants independent
  of the spatial mesh step $h$.
* `Papers.arxiv_2603_11313.tendsto_abs_discreteCostJ2_sub_costJ2_div_meshStep`,
  `tendsto_abs_qhop_sub_qop_div_meshStep`,
  `tendsto_abs_discreteCostJ2_qhop_sub_costJ2_qop_div_meshStep`,
  `hNorm_sq_discreteState_qhop_sub_exactState_qop`,
  `hNorm_sq_partialX_discreteState_qhop_sub_exactState_qop`,
  `tendsto_hNorm_discreteState_qhop_sub_exactState_qop_div_meshStep`,
  `tendsto_hNorm_partialX_discreteState_qhop_sub_exactState_qop_div_meshStep`: cost, control, state,
  and gradient error identities and first-order convergence rates.

## Source correspondence

* `arXiv:2603.11313v1`, Subsection 4.1: Equations (49)–(58), Lemma 9, Lemma 10, and Lemma 11.

## Formalization notes

None in Subsection 4.1 (see `Papers/arxiv_2603_11313/FluxControlRobin.lean` for the $B_{2\alpha}$
sign discrepancy in Subsection 4.2).
-/

public section

namespace Papers.arxiv_2603_11313

open Filter MeasureTheory Set

/-! ### Mesh-step limit and general finite-$h$ state/gradient difference norms -/

/-- The uniform spatial step $h = x_0 / n$ tends to $0$ as the mesh subdivision count
$n \to \infty$. -/
theorem tendsto_meshStep_zero (x₀ : ℝ) : Tendsto (meshStep x₀) atTop (nhds 0) := by
  have heq : meshStep x₀ = fun n : ℕ ↦ x₀ / (n : ℝ) := funext (meshStep_def x₀)
  rw [heq]
  exact tendsto_const_div_atTop_nhds_zero_nat x₀

/-- First-order absolute-error asymptotic helper: if $F(n) = h P(h)$ for $n > 0$ with $P$
continuous and $P(0) = a_0$, then $|F(n)| / h \to |a_0|$ as $n \to \infty$ ($x_0 > 0$). -/
theorem tendsto_abs_div_meshStep {x₀ a₀ : ℝ} (hx₀ : 0 < x₀) {F : ℕ → ℝ} (P : ℝ → ℝ)
    (hP : Continuous P) (hP0 : P 0 = a₀)
    (hF : ∀ n : ℕ, 0 < n → F n = meshStep x₀ n * P (meshStep x₀ n)) :
    Tendsto (fun n : ℕ ↦ |F n| / meshStep x₀ n) atTop (nhds |a₀|) := by
  have hlim : Tendsto (fun n : ℕ ↦ |P (meshStep x₀ n)|) atTop (nhds |a₀|) := by
    rw [← hP0]
    exact (hP.continuousAt.tendsto.comp (tendsto_meshStep_zero x₀)).abs
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  rw [hF n hn, abs_mul, abs_of_pos hh, mul_div_cancel_left₀ _ hh.ne']

/-- First-order norm-error asymptotic helper: if $N(n) \ge 0$ and $N(n)^2 = h^2 Q(h)$ for $n > 0$
with $Q$ continuous and $Q(0) = L$, then $N(n) / h \to \sqrt{L}$ as $n \to \infty$ ($x_0 > 0$). -/
theorem tendsto_sqrt_div_meshStep {x₀ L : ℝ} (hx₀ : 0 < x₀) {N : ℕ → ℝ} (Q : ℝ → ℝ)
    (hQ : Continuous Q) (hQ0 : Q 0 = L) (hN0 : ∀ n : ℕ, 0 ≤ N n)
    (hN : ∀ n : ℕ, 0 < n → N n ^ 2 = meshStep x₀ n ^ 2 * Q (meshStep x₀ n)) :
    Tendsto (fun n : ℕ ↦ N n / meshStep x₀ n) atTop (nhds (Real.sqrt L)) := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt (Q (meshStep x₀ n))) atTop (nhds (Real.sqrt L)) := by
    rw [← hQ0]
    exact (hQ.continuousAt.tendsto.comp (tendsto_meshStep_zero x₀)).sqrt
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < meshStep x₀ n := meshStep_pos hx₀ hn
  have hdiv_nn : 0 ≤ N n / meshStep x₀ n := div_nonneg (hN0 n) hh.le
  rw [← Real.sqrt_sq hdiv_nn, div_pow, hN n hn, mul_div_cancel_left₀ _ (pow_ne_zero 2 hh.ne')]

private theorem partialX_exactState (x₀ g q b x y : ℝ) :
    partialX (exactState x₀ g q b) (x, y) = -g * x + g * x₀ - q := by
  rw [partialX_apply]
  have hd : HasDerivAt (fun t : ℝ ↦ exactState x₀ g q b (t, y))
      (-(1 / 2) * g * (2 * x ^ 1 * 1) + (g * x₀ - q) * 1 + 0) x := by
    simp only [exactState_apply]
    exact ((((hasDerivAt_id x).pow 2).const_mul (-(1 / 2) * g)).add
      ((hasDerivAt_id x).const_mul (g * x₀ - q))).add (hasDerivAt_const x b)
  convert hd.deriv using 1
  ring

/-- General finite-$h$ squared $L^2(\Omega)$ norm identity for the shifted difference
$u^h_{q_1} - u_{q_2} + d$ between a discrete state at flux $q_1$ and an exact state at flux $q_2$
plus a constant offset $d$. -/
theorem hNorm_sq_discreteState_sub_exactState_add {x₀ y₀ : ℝ} {n : ℕ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hn : 0 < n) (g q₁ q₂ b d : ℝ) :
    hNorm x₀ y₀ (fun p ↦ discreteState x₀ n g q₁ b p - exactState x₀ g q₂ b p + d) ^ 2 =
      let h := meshStep x₀ n
      let δ := q₁ - q₂
      x₀ * y₀ *
        (d ^ 2 - d * (δ * x₀ + (1 / 2) * g * x₀ * h + (1 / 6) * g * h ^ 2) +
          (1 / 3) * δ ^ 2 * x₀ ^ 2 +
          g * δ * h * ((1 / 3) * x₀ ^ 2 + (1 / 12) * x₀ * h) +
          g ^ 2 * h ^ 2 * ((1 / 12) * x₀ ^ 2 + (1 / 24) * x₀ * h + (1 / 120) * h ^ 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnh : (n : ℝ) * meshStep x₀ n = x₀ := by
    rw [meshStep_def, mul_div_cancel₀ _ hn0]
  set h := meshStep x₀ n
  set δ := q₁ - q₂
  let c₀ : ℕ → ℝ := fun k ↦ d - (δ * h + (1 / 2) * g * h ^ 2) * (k : ℝ)
  let c₁ : ℝ := -(δ + g * h)
  let c₂ : ℝ := (1 / 2) * g
  let prof : ℕ → ℝ → ℝ := fun k x ↦
    c₀ k + c₁ * (x - gridNode x₀ n k) + c₂ * (x - gridNode x₀ n k) ^ 2
  have hcont : ∀ k < n, Continuous (prof k) := fun k _ ↦ by dsimp [prof]; fun_prop
  have hcell : ∀ k < n, ∀ x ∈ Ioo (gridNode x₀ n k) (gridNode x₀ n (k + 1)),
      ∀ y ∈ Ioo 0 y₀, discreteState x₀ n g q₁ b (x, y) - exactState x₀ g q₂ b (x, y) + d =
        prof k x := by
    intro k hk x hx y _
    rw [discreteState_eq_on_Icc hx₀ hk g q₁ b ⟨hx.1.le, hx.2.le⟩ y, exactState_apply]
    dsimp [prof, c₀, c₁, c₂, δ, h]
    rw [gridNode_def, Nat.cast_add, Nat.cast_one]
    ring
  rw [hNorm_sq_of_cell_eq hx₀ hy₀ hn _ prof hcont hcell]
  have hint : ∀ k : ℕ,
      (∫ x in gridNode x₀ n k..gridNode x₀ n (k + 1), (prof k x) ^ 2) =
        (d ^ 2 * h + d * (c₁ * h ^ 2 + 2 * c₂ * h ^ 3 / 3) +
            (c₁ ^ 2 / 3 * h ^ 3 + c₁ * c₂ / 2 * h ^ 4 + c₂ ^ 2 / 5 * h ^ 5)) +
          (-(2 * d * (δ * h + (1 / 2) * g * h ^ 2) * h +
              (δ * h + (1 / 2) * g * h ^ 2) * (c₁ * h ^ 2 + 2 * c₂ * h ^ 3 / 3))) * (k : ℝ) +
          ((δ * h + (1 / 2) * g * h ^ 2) ^ 2 * h) * (k : ℝ) ^ 2 := by
    intro k
    have hgn : gridNode x₀ n (k + 1) = gridNode x₀ n k + h := by
      rw [gridNode_def, gridNode_def, Nat.cast_add, Nat.cast_one]; ring
    rw [hgn]
    dsimp [prof]
    rw [integral_quadratic_sq_shift (gridNode x₀ n k) h (c₀ k) c₁ c₂]
    dsimp [c₀]
    ring
  simp_rw [hint, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_range_cast_one, sum_range_cast_sq]
  dsimp [c₁, c₂]
  rw [← hnh]
  ring

/-- General finite-$h$ squared $L^2(\Omega)$ norm identity for the $x$-derivative difference
$\partial_x u^h_{q_1} - \partial_x u_{q_2}$ between a discrete state at flux $q_1$ and an exact
state at flux $q_2$. -/
theorem hNorm_sq_partialX_discreteState_sub_exactState {x₀ y₀ : ℝ} {n : ℕ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hn : 0 < n) (g q₁ q₂ b : ℝ) :
    hNorm x₀ y₀
        (fun p ↦ partialX (discreteState x₀ n g q₁ b) p -
          partialX (exactState x₀ g q₂ b) p) ^ 2 =
      let h := meshStep x₀ n
      let δ := q₁ - q₂
      x₀ * y₀ * (δ ^ 2 + g * δ * h + (1 / 3) * g ^ 2 * h ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnh : (n : ℝ) * meshStep x₀ n = x₀ := by
    rw [meshStep_def, mul_div_cancel₀ _ hn0]
  set h := meshStep x₀ n
  set δ := q₁ - q₂
  let prof : ℕ → ℝ → ℝ := fun k x ↦
    -(δ + g * h) + g * (x - gridNode x₀ n k) + 0 * (x - gridNode x₀ n k) ^ 2
  have hcont : ∀ k < n, Continuous (prof k) := fun k _ ↦ by dsimp [prof]; fun_prop
  have hcell : ∀ k < n, ∀ x ∈ Ioo (gridNode x₀ n k) (gridNode x₀ n (k + 1)),
      ∀ y ∈ Ioo 0 y₀,
        partialX (discreteState x₀ n g q₁ b) (x, y) - partialX (exactState x₀ g q₂ b) (x, y) =
          prof k x := by
    intro k hk x hx y _
    rw [partialX_discreteState_of_mem_Ioo hx₀ hk g q₁ b hx y, partialX_exactState]
    dsimp [prof, δ, h]
    rw [gridNode_def, Nat.cast_add, Nat.cast_one]
    ring
  rw [hNorm_sq_of_cell_eq hx₀ hy₀ hn _ prof hcont hcell]
  have hint : ∀ k : ℕ,
      (∫ x in gridNode x₀ n k..gridNode x₀ n (k + 1), (prof k x) ^ 2) =
        h * (δ ^ 2 + g * δ * h + (1 / 3) * g ^ 2 * h ^ 2) := by
    intro k
    have hgn : gridNode x₀ n (k + 1) = gridNode x₀ n k + h := by
      rw [gridNode_def, gridNode_def, Nat.cast_add, Nat.cast_one]; ring
    rw [hgn]
    dsimp [prof]
    rw [integral_quadratic_sq_shift (gridNode x₀ n k) h (-(δ + g * h)) g 0]
    ring
  simp_rw [hint, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← hnh]
  ring

/-! ### Continuous boundary flux optimization problem $(P_2)$ -/

/-- Explicit quadratic evaluation of the continuous boundary flux cost functional $J_2(q)$ on
$\Omega = (0, x_0) \times (0, y_0)$. -/
theorem costJ2_eq {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (g b zd M₂ q : ℝ) :
    costJ2 x₀ y₀ g b zd M₂ q =
      (x₀ * y₀ / 2) *
        (q ^ 2 * x₀ ^ 2 * (1 / 3 + M₂ / x₀ ^ 3) +
          q * x₀ * (-(5 / 12) * g * x₀ ^ 2 - (b - zd)) +
          (2 / 15) * g ^ 2 * x₀ ^ 4 + (b - zd) ^ 2 + (2 / 3) * g * x₀ ^ 2 * (b - zd)) := by
  rw [costJ2_def, qNorm_sq_const hy₀]
  let g₀ : ℝ → ℝ := fun x ↦
    (b - zd) + (g * x₀ - q) * (x - 0) + (-(1 / 2) * g) * (x - 0) ^ 2
  have hg₀ : Continuous g₀ := by dsimp [g₀]; fun_prop
  have hu : ∀ x ∈ Ioo 0 x₀, ∀ y ∈ Ioo 0 y₀, exactState x₀ g q b (x, y) - zd = g₀ x := by
    intro x _ y _; rw [exactState_apply]; dsimp [g₀]; ring
  rw [hNorm_sq_xOnly hx₀ hy₀ _ g₀ hg₀ hu]
  have hint := integral_quadratic_sq_shift 0 x₀ (b - zd) (g * x₀ - q) (-(1 / 2) * g)
  rw [zero_add] at hint
  dsimp [g₀]
  rw [hint]
  have hx₀0 : x₀ ≠ 0 := hx₀.ne'
  field_simp
  ring

/-- Continuous optimal boundary heat flux
$q_{op} = \frac{\frac{5}{12} g x_0^2 + (b - z_d)}{2 x_0 (1/3 + M_2 / x_0^3)}$ for $(P_2)$. -/
@[nolint defsWithUnderscore] noncomputable def qop (x₀ g b zd M₂ : ℝ) : ℝ :=
  ((5 / 12) * g * x₀ ^ 2 + (b - zd)) / (2 * x₀ * (1 / 3 + M₂ / x₀ ^ 3))

theorem qop_def (x₀ g b zd M₂ : ℝ) :
    qop x₀ g b zd M₂ = ((5 / 12) * g * x₀ ^ 2 + (b - zd)) / (2 * x₀ * (1 / 3 + M₂ / x₀ ^ 3)) := by
  rfl

/-- Unique global optimality of $q_{op}$ for the continuous boundary flux functional $J_2$ over
$\mathbb{R}$. -/
theorem costJ2_unique_minimizer {x₀ y₀ M₂ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hM₂ : 0 < M₂)
    (g b zd : ℝ) :
    IsLeast (range (costJ2 x₀ y₀ g b zd M₂)) (costJ2 x₀ y₀ g b zd M₂ (qop x₀ g b zd M₂)) ∧
      ∀ q, costJ2 x₀ y₀ g b zd M₂ (qop x₀ g b zd M₂) ≤ costJ2 x₀ y₀ g b zd M₂ q ∧
        (costJ2 x₀ y₀ g b zd M₂ q = costJ2 x₀ y₀ g b zd M₂ (qop x₀ g b zd M₂) ↔
          q = qop x₀ g b zd M₂) := by
  let A := (x₀ * y₀ / 2) * (x₀ ^ 2 * (1 / 3 + M₂ / x₀ ^ 3))
  let B := (x₀ * y₀ / 2) * (x₀ * (-(5 / 12) * g * x₀ ^ 2 - (b - zd)))
  let C := (x₀ * y₀ / 2) *
    ((2 / 15) * g ^ 2 * x₀ ^ 4 + (b - zd) ^ 2 + (2 / 3) * g * x₀ ^ 2 * (b - zd))
  have hA : 0 < A := by dsimp [A]; positivity
  refine quadratic_unique_minimizer (B := B) (C := C) hA (fun q ↦ ?_) ?_
  · rw [costJ2_eq hx₀ hy₀.le]; dsimp [A, B, C]; ring
  · rw [qop_def]
    dsimp [A, B]
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    have hy₀0 : y₀ ≠ 0 := hy₀.ne'
    have hden : (1 : ℝ) / 3 + M₂ / x₀ ^ 3 ≠ 0 := by positivity
    field_simp
    ring

/-- Explicit formula for the continuous optimal temperature state $u_{q_{op}}(x, y)$. -/
theorem exactState_qop_apply (x₀ g b zd M₂ x y : ℝ) :
    exactState x₀ g (qop x₀ g b zd M₂) b (x, y) =
      -(1 / 2) * g * x ^ 2 + (g * x₀ - qop x₀ g b zd M₂) * x + b :=
  exactState_apply x₀ g (qop x₀ g b zd M₂) b x y

/-! ### Discrete boundary flux optimization problem $(P_2^h)$ and cost error rate -/

/-- Explicit polynomial representation of the discrete boundary flux cost functional $J_2^h(q)$ as
a perturbation of $J_2(q)$ in powers of $h = x_0 / n$. -/
theorem discreteCostJ2_eq {x₀ y₀ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hn : 0 < n)
    (g b zd M₂ q : ℝ) :
    discreteCostJ2 x₀ y₀ n g b zd M₂ q =
      let h := meshStep x₀ n
      costJ2 x₀ y₀ g b zd M₂ q +
        (x₀ * y₀ / 2) *
          (h * g * x₀ * ((1 / 3) * q * x₀ - (5 / 24) * g * x₀ ^ 2 - (1 / 2) * (b - zd)) +
            h ^ 2 * g * ((1 / 36) * x₀ ^ 2 * g - (1 / 6) * (b - zd) + (1 / 12) * q * x₀) +
            (1 / 24) * h ^ 3 * g ^ 2 * x₀ + (1 / 180) * h ^ 4 * g ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnh : (n : ℝ) * meshStep x₀ n = x₀ := by
    rw [meshStep_def, mul_div_cancel₀ _ hn0]
  set h := meshStep x₀ n
  rw [discreteCostJ2_def, costJ2_eq hx₀ hy₀, qNorm_sq_const hy₀]
  let c₀ : ℕ → ℝ := fun k ↦
    (b - zd) + (g * x₀ - q - (1 / 2) * g * h) * h * (k : ℝ) - (1 / 2) * g * h ^ 2 * (k : ℝ) ^ 2
  let c₁ : ℕ → ℝ := fun k ↦ (g * x₀ - q - g * h) - g * h * (k : ℝ)
  let prof : ℕ → ℝ → ℝ := fun k x ↦
    c₀ k + c₁ k * (x - gridNode x₀ n k) + 0 * (x - gridNode x₀ n k) ^ 2
  have hcont : ∀ k < n, Continuous (prof k) := fun k _ ↦ by dsimp [prof]; fun_prop
  have hcell : ∀ k < n, ∀ x ∈ Ioo (gridNode x₀ n k) (gridNode x₀ n (k + 1)),
      ∀ y ∈ Ioo 0 y₀, discreteState x₀ n g q b (x, y) - zd = prof k x := by
    intro k hk x hx y _
    rw [discreteState_eq_on_Icc hx₀ hk g q b ⟨hx.1.le, hx.2.le⟩ y]
    dsimp [prof, c₀, c₁, h]
    rw [gridNode_def, Nat.cast_add, Nat.cast_one]
    ring
  rw [hNorm_sq_of_cell_eq hx₀ hy₀ hn _ prof hcont hcell]
  let e₀ := b - zd
  let e₁ := (g * x₀ - q - (1 / 2) * g * h) * h
  let e₂ := -(1 / 2) * g * h ^ 2
  let m₀ := g * x₀ - q - g * h
  let m₁ := -(g * h)
  have hint : ∀ k : ℕ,
      (∫ x in gridNode x₀ n k..gridNode x₀ n (k + 1), (prof k x) ^ 2) =
        (e₀ ^ 2 * h + e₀ * m₀ * h ^ 2 + m₀ ^ 2 / 3 * h ^ 3) +
          (2 * e₀ * e₁ * h + (e₀ * m₁ + e₁ * m₀) * h ^ 2 + 2 * m₀ * m₁ / 3 * h ^ 3) * (k : ℝ) +
          ((e₁ ^ 2 + 2 * e₀ * e₂) * h + (e₁ * m₁ + e₂ * m₀) * h ^ 2 + m₁ ^ 2 / 3 * h ^ 3) *
            (k : ℝ) ^ 2 +
          (2 * e₁ * e₂ * h + e₂ * m₁ * h ^ 2) * (k : ℝ) ^ 3 +
          (e₂ ^ 2 * h) * (k : ℝ) ^ 4 := by
    intro k
    have hgn : gridNode x₀ n (k + 1) = gridNode x₀ n k + h := by
      rw [gridNode_def, gridNode_def, Nat.cast_add, Nat.cast_one]; ring
    rw [hgn]
    dsimp [prof]
    rw [integral_quadratic_sq_shift (gridNode x₀ n k) h (c₀ k) (c₁ k) 0]
    dsimp [c₀, c₁, e₀, e₁, e₂, m₀, m₁]
    ring
  simp_rw [hint, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_range_cast_one, sum_range_cast_sq, sum_range_cast_cube,
    sum_range_cast_fourth]
  dsimp [e₀, e₁, e₂, m₀, m₁]
  have hx₀0 : x₀ ≠ 0 := hx₀.ne'
  have hM₂_term : q ^ 2 * x₀ ^ 2 * (1 / 3 + M₂ / x₀ ^ 3) =
      (1 / 3) * q ^ 2 * x₀ ^ 2 + M₂ * q ^ 2 / x₀ := by field_simp
  rw [hM₂_term]
  have hM₂_cancel : (x₀ * y₀ / 2) * (M₂ * q ^ 2 / x₀) = (M₂ / 2) * (q ^ 2 * y₀) := by field_simp
  linear_combination (norm := (rw [← hnh]; ring)) -hM₂_cancel

/-- Asymptotic first-order constant
$C_7 = \frac{1}{2} x_0^2 y_0 |g| |\frac{1}{3} q x_0 - \frac{5}{24} g x_0^2 - \frac{1}{2}(b - z_d)|$
for $|J_2^h(q) - J_2(q)|$. -/
@[nolint defsWithUnderscore] noncomputable def c7 (x₀ y₀ g q b zd : ℝ) : ℝ :=
  (1 / 2) * x₀ ^ 2 * y₀ * |g| * |(1 / 3) * q * x₀ - (5 / 24) * g * x₀ ^ 2 - (1 / 2) * (b - zd)|

theorem c7_def (x₀ y₀ g q b zd : ℝ) :
    c7 x₀ y₀ g q b zd =
      (1 / 2) * x₀ ^ 2 * y₀ * |g| *
        |(1 / 3) * q * x₀ - (5 / 24) * g * x₀ ^ 2 - (1 / 2) * (b - zd)| := by rfl

/-- First-order convergence rate $\lim_{n \to \infty} |J_2^h(q) - J_2(q)| / h = C_7$ for any fixed
constant boundary heat flux $q$. -/
theorem tendsto_abs_discreteCostJ2_sub_costJ2_div_meshStep {x₀ y₀ : ℝ} (hx₀ : 0 < x₀)
    (hy₀ : 0 ≤ y₀) (g b zd M₂ q : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        |discreteCostJ2 x₀ y₀ n g b zd M₂ q - costJ2 x₀ y₀ g b zd M₂ q| / meshStep x₀ n)
      atTop (nhds (c7 x₀ y₀ g q b zd)) := by
  let a₀ := (x₀ * y₀ / 2) *
    (g * x₀ * ((1 / 3) * q * x₀ - (5 / 24) * g * x₀ ^ 2 - (1 / 2) * (b - zd)))
  let P : ℝ → ℝ := fun h ↦
    (x₀ * y₀ / 2) *
      (g * x₀ * ((1 / 3) * q * x₀ - (5 / 24) * g * x₀ ^ 2 - (1 / 2) * (b - zd)) +
        h * g * ((1 / 36) * x₀ ^ 2 * g - (1 / 6) * (b - zd) + (1 / 12) * q * x₀) +
        (1 / 24) * h ^ 2 * g ^ 2 * x₀ + (1 / 180) * h ^ 3 * g ^ 2)
  have ha₀ : |a₀| = c7 x₀ y₀ g q b zd := by
    dsimp [a₀]
    rw [c7_def, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x₀ * y₀ / 2),
      abs_of_pos hx₀]
    ring
  rw [← ha₀]
  refine tendsto_abs_div_meshStep hx₀ P (by dsimp [P]; fun_prop) (by dsimp [P, a₀]; ring) ?_
  intro n hn
  rw [discreteCostJ2_eq hx₀ hy₀ hn]
  dsimp [P]
  ring

/-! ### Discrete optimal flux $q_{op}^h$ and control/cost convergence rates -/

/-- Auxiliary coefficient $B_1 = \left(\frac{1}{3} + \frac{M_2}{x_0^3}\right)^{-1}$ in the discrete
optimal boundary flux $q_{op}^h$. -/
@[nolint defsWithUnderscore] noncomputable def b1Flux (x₀ M₂ : ℝ) : ℝ :=
  (1 / 3 + M₂ / x₀ ^ 3)⁻¹

theorem b1Flux_def (x₀ M₂ : ℝ) : b1Flux x₀ M₂ = (1 / 3 + M₂ / x₀ ^ 3)⁻¹ := by rfl

/-- Auxiliary coefficient $B_2 = \left(\frac{1}{3} + \frac{M_2}{x_0^3}\right)^{-1} = B_1$ in the
discrete optimal boundary flux $q_{op}^h$. -/
@[nolint defsWithUnderscore] noncomputable def b2Flux (x₀ M₂ : ℝ) : ℝ :=
  (1 / 3 + M₂ / x₀ ^ 3)⁻¹

theorem b2Flux_def (x₀ M₂ : ℝ) : b2Flux x₀ M₂ = (1 / 3 + M₂ / x₀ ^ 3)⁻¹ := by rfl

@[simp] theorem b2Flux_eq_b1Flux (x₀ M₂ : ℝ) : b2Flux x₀ M₂ = b1Flux x₀ M₂ := by rfl

/-- Discrete optimal boundary heat flux
$q_{op}^h = q_{op} - B_1 \frac{g h}{6} - B_2 \frac{g h^2}{24 x_0}$ for problem $(P_2^h)$. -/
@[nolint defsWithUnderscore] noncomputable def qhop (x₀ : ℝ) (n : ℕ) (g b zd M₂ : ℝ) : ℝ :=
  qop x₀ g b zd M₂ - b1Flux x₀ M₂ * (g * meshStep x₀ n / 6) -
    b2Flux x₀ M₂ * (g * meshStep x₀ n ^ 2 / (24 * x₀))

theorem qhop_def (x₀ : ℝ) (n : ℕ) (g b zd M₂ : ℝ) :
    qhop x₀ n g b zd M₂ =
      qop x₀ g b zd M₂ - b1Flux x₀ M₂ * (g * meshStep x₀ n / 6) -
        b2Flux x₀ M₂ * (g * meshStep x₀ n ^ 2 / (24 * x₀)) := by rfl

/-- Unfactored quotient representation of the discrete optimal boundary flux $q_{op}^h$. -/
theorem qhop_eq_quotient {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (n : ℕ) (g b zd M₂ : ℝ) :
    qhop x₀ n g b zd M₂ =
      ((5 / 12) * g * x₀ ^ 2 + (b - zd) - (1 / 12) * g * meshStep x₀ n ^ 2 -
          (1 / 3) * g * x₀ * meshStep x₀ n) /
        (2 * x₀ * (1 / 3 + M₂ / x₀ ^ 3)) := by
  rw [qhop_def, qop_def, b1Flux_def, b2Flux_def]
  by_cases hden : (1 : ℝ) / 3 + M₂ / x₀ ^ 3 = 0
  · rw [hden]; simp
  · field_simp; ring

/-- Unique global optimality of $q_{op}^h$ for the discrete boundary flux cost functional $J_2^h$
over $\mathbb{R}$. -/
theorem discreteCostJ2_unique_minimizer {x₀ y₀ M₂ : ℝ} {n : ℕ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hM₂ : 0 < M₂) (hn : 0 < n) (g b zd : ℝ) :
    IsLeast (range (discreteCostJ2 x₀ y₀ n g b zd M₂))
        (discreteCostJ2 x₀ y₀ n g b zd M₂ (qhop x₀ n g b zd M₂)) ∧
      ∀ q, discreteCostJ2 x₀ y₀ n g b zd M₂ (qhop x₀ n g b zd M₂) ≤
          discreteCostJ2 x₀ y₀ n g b zd M₂ q ∧
        (discreteCostJ2 x₀ y₀ n g b zd M₂ q =
            discreteCostJ2 x₀ y₀ n g b zd M₂ (qhop x₀ n g b zd M₂) ↔
          q = qhop x₀ n g b zd M₂) := by
  set h := meshStep x₀ n
  let A := (x₀ * y₀ / 2) * (x₀ ^ 2 * (1 / 3 + M₂ / x₀ ^ 3))
  let B := (x₀ ^ 2 * y₀ / 2) *
    (-(5 / 12) * g * x₀ ^ 2 - (b - zd) + (1 / 3) * g * x₀ * h + (1 / 12) * g * h ^ 2)
  let C := (x₀ * y₀ / 2) *
    ((2 / 15) * g ^ 2 * x₀ ^ 4 + (b - zd) ^ 2 + (2 / 3) * g * x₀ ^ 2 * (b - zd) +
      h * g * x₀ * (-(5 / 24) * g * x₀ ^ 2 - (1 / 2) * (b - zd)) +
      h ^ 2 * g * ((1 / 36) * x₀ ^ 2 * g - (1 / 6) * (b - zd)) +
      (1 / 24) * h ^ 3 * g ^ 2 * x₀ + (1 / 180) * h ^ 4 * g ^ 2)
  have hA : 0 < A := by dsimp [A]; positivity
  refine quadratic_unique_minimizer (B := B) (C := C) hA (fun q ↦ ?_) ?_
  · rw [discreteCostJ2_eq hx₀ hy₀.le hn, costJ2_eq hx₀ hy₀.le]; dsimp [A, B, C, h]; ring
  · rw [qhop_eq_quotient hx₀.ne']
    dsimp [A, B, h]
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    have hy₀0 : y₀ ≠ 0 := hy₀.ne'
    have hden : (1 : ℝ) / 3 + M₂ / x₀ ^ 3 ≠ 0 := by positivity
    field_simp
    ring

/-- Asymptotic first-order constant $C_8 = \left|\frac{g B_1}{6}\right|$ for
$|q_{op}^h - q_{op}|$. -/
@[nolint defsWithUnderscore] noncomputable def c8 (x₀ g M₂ : ℝ) : ℝ :=
  |g * b1Flux x₀ M₂ / 6|

theorem c8_def (x₀ g M₂ : ℝ) : c8 x₀ g M₂ = |g * b1Flux x₀ M₂ / 6| := by rfl

/-- Asymptotic first-order constant $C_9$ for $|J_2^h(q_{op}^h) - J_2(q_{op})|$. -/
@[nolint defsWithUnderscore] noncomputable def c9 (x₀ y₀ g b zd M₂ : ℝ) : ℝ :=
  (|g| * x₀ ^ 2 * y₀ / 2) *
    |(b1Flux x₀ M₂ / 6) *
        (-(2 * x₀ / b1Flux x₀ M₂) * qop x₀ g b zd M₂ + (5 / 12) * g * x₀ ^ 2 + b - zd) +
      (1 / 3) * qop x₀ g b zd M₂ * x₀ - (5 / 24) * g * x₀ ^ 2 - (1 / 2) * (b - zd)|

theorem c9_def (x₀ y₀ g b zd M₂ : ℝ) :
    c9 x₀ y₀ g b zd M₂ =
      (|g| * x₀ ^ 2 * y₀ / 2) *
        |(b1Flux x₀ M₂ / 6) *
            (-(2 * x₀ / b1Flux x₀ M₂) * qop x₀ g b zd M₂ + (5 / 12) * g * x₀ ^ 2 + b - zd) +
          (1 / 3) * qop x₀ g b zd M₂ * x₀ - (5 / 24) * g * x₀ ^ 2 - (1 / 2) * (b - zd)| := by rfl

/-- Because $J_2'(q_{op}) = 0$, the stationary-point group inside $C_9$ vanishes identically, so
$C_9$ coincides with $C_7$ evaluated at $q = q_{op}$. -/
theorem c9_eq_c7_qop {x₀ M₂ : ℝ} (hx₀ : 0 < x₀) (hM₂ : 0 < M₂) (y₀ g b zd : ℝ) :
    c9 x₀ y₀ g b zd M₂ = c7 x₀ y₀ g (qop x₀ g b zd M₂) b zd := by
  have hx₀0 : x₀ ≠ 0 := hx₀.ne'
  have hden : (1 : ℝ) / 3 + M₂ / x₀ ^ 3 ≠ 0 := by positivity
  have hstat :
      -(2 * x₀ / b1Flux x₀ M₂) * qop x₀ g b zd M₂ + (5 / 12) * g * x₀ ^ 2 + b - zd = 0 := by
    rw [b1Flux_def, qop_def]
    field_simp
    ring
  rw [c9_def, c7_def, hstat, mul_zero, zero_add]
  ring

/-- First-order convergence rate $\lim_{n \to \infty} |q_{op}^h - q_{op}| / h = C_8$. -/
theorem tendsto_abs_qhop_sub_qop_div_meshStep {x₀ : ℝ} (hx₀ : 0 < x₀) (g b zd M₂ : ℝ) :
    Tendsto (fun n : ℕ ↦ |qhop x₀ n g b zd M₂ - qop x₀ g b zd M₂| / meshStep x₀ n)
      atTop (nhds (c8 x₀ g M₂)) := by
  let a₀ := -(g * b1Flux x₀ M₂ / 6)
  let P : ℝ → ℝ := fun h ↦ -(g * b1Flux x₀ M₂ / 6) - b2Flux x₀ M₂ * (g * h / (24 * x₀))
  have ha₀ : |a₀| = c8 x₀ g M₂ := by dsimp [a₀]; rw [abs_neg, c8_def]
  rw [← ha₀]
  refine tendsto_abs_div_meshStep hx₀ P (by dsimp [P]; fun_prop) (by dsimp [P, a₀]; ring) ?_
  intro n _
  rw [qhop_def]
  dsimp [P]
  ring

/-- First-order convergence rate $\lim_{n \to \infty} |J_2^h(q_{op}^h) - J_2(q_{op})| / h = C_9$. -/
theorem tendsto_abs_discreteCostJ2_qhop_sub_costJ2_qop_div_meshStep {x₀ y₀ M₂ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hM₂ : 0 < M₂) (g b zd : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        |discreteCostJ2 x₀ y₀ n g b zd M₂ (qhop x₀ n g b zd M₂) -
            costJ2 x₀ y₀ g b zd M₂ (qop x₀ g b zd M₂)| /
          meshStep x₀ n)
      atTop (nhds (c9 x₀ y₀ g b zd M₂)) := by
  let q₀ := qop x₀ g b zd M₂
  let B₁ := b1Flux x₀ M₂
  let δ : ℝ → ℝ := fun h ↦ -(B₁ * (g * h / 6)) - B₁ * (g * h ^ 2 / (24 * x₀))
  let δtilde : ℝ → ℝ := fun h ↦ -(B₁ * (g / 6)) - B₁ * (g * h / (24 * x₀))
  let a₀ := (x₀ * y₀ / 2) *
    (g * x₀ * ((1 / 3) * q₀ * x₀ - (5 / 24) * g * x₀ ^ 2 - (1 / 2) * (b - zd)))
  let P : ℝ → ℝ := fun h ↦
    (x₀ * y₀ / 2) *
      ((1 / 3 + M₂ / x₀ ^ 3) * x₀ ^ 2 * h * δtilde h ^ 2 +
        g * x₀ *
          ((1 / 3) * (q₀ + δ h) * x₀ - (5 / 24) * g * x₀ ^ 2 - (1 / 2) * (b - zd)) +
        h * g * ((1 / 36) * x₀ ^ 2 * g - (1 / 6) * (b - zd) + (1 / 12) * (q₀ + δ h) * x₀) +
        (1 / 24) * h ^ 2 * g ^ 2 * x₀ + (1 / 180) * h ^ 3 * g ^ 2)
  have ha₀ : |a₀| = c9 x₀ y₀ g b zd M₂ := by
    rw [c9_eq_c7_qop hx₀ hM₂, c7_def]
    dsimp [a₀, q₀]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x₀ * y₀ / 2),
      abs_of_pos hx₀]
    ring
  rw [← ha₀]
  refine tendsto_abs_div_meshStep hx₀ P (by dsimp [P, δ, δtilde]; fun_prop)
    (by dsimp [P, δ, δtilde, a₀]; ring) ?_
  intro n hn
  have hqhop : qhop x₀ n g b zd M₂ = q₀ + δ (meshStep x₀ n) := by
    rw [qhop_def, b2Flux_eq_b1Flux]; dsimp [q₀, B₁, δ]; ring
  have hJ2_diff : costJ2 x₀ y₀ g b zd M₂ (q₀ + δ (meshStep x₀ n)) - costJ2 x₀ y₀ g b zd M₂ q₀ =
      meshStep x₀ n * ((x₀ * y₀ / 2) *
        ((1 / 3 + M₂ / x₀ ^ 3) * x₀ ^ 2 * meshStep x₀ n * δtilde (meshStep x₀ n) ^ 2)) := by
    rw [costJ2_eq hx₀ hy₀, costJ2_eq hx₀ hy₀]
    dsimp [q₀, δ, δtilde]
    rw [qop_def]
    have hx₀0 : x₀ ≠ 0 := hx₀.ne'
    have hden : (1 : ℝ) / 3 + M₂ / x₀ ^ 3 ≠ 0 := by positivity
    field_simp
    ring
  rw [hqhop, discreteCostJ2_eq hx₀ hy₀ hn]
  dsimp [P]
  linarith [hJ2_diff]

/-! ### Optimal state and gradient $L^2(\Omega)$ error identities and rates -/

/-- Asymptotic first-order constant
$C_{10} = |g (B_1 - 3)| x_0 \sqrt{\frac{x_0 y_0}{108}}$ for $\|u^h_{q_{op}^h} - u_{q_{op}}\|_H$. -/
@[nolint defsWithUnderscore] noncomputable def c10 (x₀ y₀ g M₂ : ℝ) : ℝ :=
  |g * (b1Flux x₀ M₂ - 3)| * x₀ * Real.sqrt (x₀ * y₀ / 108)

theorem c10_def (x₀ y₀ g M₂ : ℝ) :
    c10 x₀ y₀ g M₂ = |g * (b1Flux x₀ M₂ - 3)| * x₀ * Real.sqrt (x₀ * y₀ / 108) := by rfl

/-- Asymptotic first-order constant
$C_{11} = \frac{|g|}{6} \sqrt{x_0 y_0 (12 - 6 B_1 + B_1^2)}$ for
$\|\partial_x u^h_{q_{op}^h} - \partial_x u_{q_{op}}\|_H$. -/
@[nolint defsWithUnderscore] noncomputable def c11 (x₀ y₀ g M₂ : ℝ) : ℝ :=
  (|g| / 6) * Real.sqrt (x₀ * y₀ * (12 - 6 * b1Flux x₀ M₂ + b1Flux x₀ M₂ ^ 2))

theorem c11_def (x₀ y₀ g M₂ : ℝ) :
    c11 x₀ y₀ g M₂ =
      (|g| / 6) * Real.sqrt (x₀ * y₀ * (12 - 6 * b1Flux x₀ M₂ + b1Flux x₀ M₂ ^ 2)) := by rfl

/-- Exact finite-$h$ squared $L^2(\Omega)$ norm identity for the optimal state error
$u^h_{q_{op}^h} - u_{q_{op}}$. -/
theorem hNorm_sq_discreteState_qhop_sub_exactState_qop {x₀ y₀ : ℝ} {n : ℕ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hn : 0 < n) (g b zd M₂ : ℝ) :
    hNorm x₀ y₀ (fun p ↦ discreteState x₀ n g (qhop x₀ n g b zd M₂) b p -
        exactState x₀ g (qop x₀ g b zd M₂) b p) ^ 2 =
      let h := meshStep x₀ n
      let B₁ := b1Flux x₀ M₂
      x₀ * y₀ * g ^ 2 *
        ((1 / 108) * (B₁ - 3) ^ 2 * h ^ 2 * x₀ ^ 2 + (1 / 216) * h ^ 3 * x₀ * (B₁ - 3) ^ 2 +
          (1 / 8640) * h ^ 4 * (72 - 30 * B₁ + 5 * B₁ ^ 2)) := by
  have h0 := hNorm_sq_discreteState_sub_exactState_add hx₀ hy₀ hn g
    (qhop x₀ n g b zd M₂) (qop x₀ g b zd M₂) b 0
  simp only [add_zero] at h0
  rw [h0]; dsimp only; rw [qhop_def, b2Flux_eq_b1Flux]
  have hx₀0 : x₀ ≠ 0 := hx₀.ne'
  field_simp; ring

/-- Exact finite-$h$ squared $L^2(\Omega)$ norm identity for the optimal $x$-derivative error
$\partial_x u^h_{q_{op}^h} - \partial_x u_{q_{op}}$. -/
theorem hNorm_sq_partialX_discreteState_qhop_sub_exactState_qop {x₀ y₀ : ℝ} {n : ℕ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (hn : 0 < n) (g b zd M₂ : ℝ) :
    hNorm x₀ y₀ (fun p ↦ partialX (discreteState x₀ n g (qhop x₀ n g b zd M₂) b) p -
        partialX (exactState x₀ g (qop x₀ g b zd M₂) b) p) ^ 2 =
      let h := meshStep x₀ n
      let B₁ := b1Flux x₀ M₂
      y₀ * g ^ 2 * ((1 / 36) * (12 - 6 * B₁ + B₁ ^ 2) * h ^ 2 * x₀ +
        (1 / 72) * (B₁ - 3) * B₁ * h ^ 3 + (1 / 576) * B₁ ^ 2 * (h ^ 4 / x₀)) := by
  rw [hNorm_sq_partialX_discreteState_sub_exactState hx₀ hy₀ hn]
  dsimp only; rw [qhop_def, b2Flux_eq_b1Flux]
  have hx₀0 : x₀ ≠ 0 := hx₀.ne'
  field_simp; ring

/-- First-order convergence rate
$\lim_{n \to \infty} \|u^h_{q_{op}^h} - u_{q_{op}}\|_H / h = C_{10}$. -/
theorem tendsto_hNorm_discreteState_qhop_sub_exactState_qop_div_meshStep {x₀ y₀ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (g b zd M₂ : ℝ) :
    Tendsto (fun n : ℕ ↦ hNorm x₀ y₀
        (fun p ↦ discreteState x₀ n g (qhop x₀ n g b zd M₂) b p -
          exactState x₀ g (qop x₀ g b zd M₂) b p) / meshStep x₀ n)
      atTop (nhds (c10 x₀ y₀ g M₂)) := by
  let B₁ := b1Flux x₀ M₂
  let L := (g * (B₁ - 3) * x₀) ^ 2 * (x₀ * y₀ / 108)
  let Q : ℝ → ℝ := fun h ↦ x₀ * y₀ * g ^ 2 *
    ((1 / 108) * (B₁ - 3) ^ 2 * x₀ ^ 2 + (1 / 216) * h * x₀ * (B₁ - 3) ^ 2 +
      (1 / 8640) * h ^ 2 * (72 - 30 * B₁ + 5 * B₁ ^ 2))
  have hL : Real.sqrt L = c10 x₀ y₀ g M₂ := by
    dsimp [L, B₁]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hx₀, c10_def]
  rw [← hL]
  refine tendsto_sqrt_div_meshStep hx₀ Q (by dsimp [Q]; fun_prop) (by dsimp [Q, L]; ring)
    (fun n ↦ hNorm_nonneg _ _ _) fun n hn ↦ ?_
  rw [hNorm_sq_discreteState_qhop_sub_exactState_qop hx₀ hy₀ hn]; dsimp [Q, B₁]; ring

/-- First-order convergence rate
$\lim_{n \to \infty} \|\partial_x u^h_{q_{op}^h} - \partial_x u_{q_{op}}\|_H / h = C_{11}$. -/
theorem tendsto_hNorm_partialX_discreteState_qhop_sub_exactState_qop_div_meshStep {x₀ y₀ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) (g b zd M₂ : ℝ) :
    Tendsto (fun n : ℕ ↦ hNorm x₀ y₀
        (fun p ↦ partialX (discreteState x₀ n g (qhop x₀ n g b zd M₂) b) p -
          partialX (exactState x₀ g (qop x₀ g b zd M₂) b) p) / meshStep x₀ n)
      atTop (nhds (c11 x₀ y₀ g M₂)) := by
  let B₁ := b1Flux x₀ M₂
  let L := (g / 6) ^ 2 * (x₀ * y₀ * (12 - 6 * B₁ + B₁ ^ 2))
  let Q : ℝ → ℝ := fun h ↦ y₀ * g ^ 2 *
    ((1 / 36) * (12 - 6 * B₁ + B₁ ^ 2) * x₀ + (1 / 72) * (B₁ - 3) * B₁ * h +
      (1 / 576) * B₁ ^ 2 * (h ^ 2 / x₀))
  have hL : Real.sqrt L = c11 x₀ y₀ g M₂ := by
    dsimp [L, B₁]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 6), c11_def]
  rw [← hL]
  refine tendsto_sqrt_div_meshStep hx₀ Q (by dsimp [Q]; fun_prop) (by dsimp [Q, L]; ring)
    (fun n ↦ hNorm_nonneg _ _ _) fun n hn ↦ ?_
  rw [hNorm_sq_partialX_discreteState_qhop_sub_exactState_qop hx₀ hy₀ hn]; dsimp [Q, B₁]; ring

end Papers.arxiv_2603_11313
