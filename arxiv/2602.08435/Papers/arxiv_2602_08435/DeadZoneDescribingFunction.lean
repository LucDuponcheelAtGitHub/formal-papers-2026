module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Tebaldi, Roberto Zanasi, "An
   Approach for the Qualitative Graphical Representation of the Describing Function in Nonlinear
   Systems Stability Analysis", arXiv:2602.08435 (v1), https://arxiv.org/abs/2602.08435v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08435.DescribingFunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dead-Zone Nonlinearity and Describing Function

This module formalizes Section II.1 (Equations (5)–(6) and Figure 2) of Davide Tebaldi and
Roberto Zanasi, *An Approach for the Qualitative Graphical Representation of the Describing
Function in Nonlinear Systems Stability Analysis* (`arXiv:2602.08435v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2602_08435.deadZoneNonlinearity`: Odd dead-zone nonlinearity $y_d(m, X_1, x)$.
* `Papers.arxiv_2602_08435.phiKernel`: Dead-zone describing-function kernel $\Phi(u)$.
* `Papers.arxiv_2602_08435.deadZoneDF`: Closed-form describing function $F_d(m, X_1, X)$.
* `Papers.arxiv_2602_08435.describingFunction_deadZoneNonlinearity`: Direct proof from the
  quarter-period Bochner integral that `describingFunction (deadZoneNonlinearity m X₁) X =
  deadZoneDF m X₁ X` for $X_1 > 0, X > 0$.
* `Papers.arxiv_2602_08435.hasDerivAt_deadZoneDF`,
  `Papers.arxiv_2602_08435.hasDerivAt_deadZoneDF_self`,
  `Papers.arxiv_2602_08435.strictMonoOn_deadZoneDF`,
  `Papers.arxiv_2602_08435.continuous_deadZoneDF`,
  `Papers.arxiv_2602_08435.tendsto_deadZoneDF_atTop`: Smoothness, vanishing slope at $X_1$,
  strict monotonicity, continuity, and asymptotic convergence to $m$.

## Source correspondence

* Section II.1 (Eqs. (5)–(6), Fig. 2):
  `deadZoneNonlinearity`, `phiKernel`, `deadZoneDF`, `describingFunction_deadZoneNonlinearity`,
  `hasDerivAt_deadZoneDF`, `hasDerivAt_deadZoneDF_self`, `strictMonoOn_deadZoneDF`,
  `continuous_deadZoneDF`, `tendsto_deadZoneDF_atTop`.
-/

public section

namespace Papers.arxiv_2602_08435

open MeasureTheory intervalIntegral Filter Topology

/-! ### Section II.1: Dead-Zone Nonlinearity and Describing Function -/

/-- Odd dead-zone nonlinearity $y_d(m, X_1, x)$ with slope $m$ and dead-zone threshold $X_1$:
$m(x - X_1)$ for $x > X_1$, $m(x + X_1)$ for $x < -X_1$, and $0$ for $|x| \le X_1$. -/
noncomputable def deadZoneNonlinearity (m X₁ x : ℝ) : ℝ :=
  if x > X₁ then m * (x - X₁) else if x < -X₁ then m * (x + X₁) else 0

theorem deadZoneNonlinearity_def (m X₁ x : ℝ) :
    deadZoneNonlinearity m X₁ x =
      if x > X₁ then m * (x - X₁) else if x < -X₁ then m * (x + X₁) else 0 := by rfl

@[simp, grind =]
theorem deadZoneNonlinearity_zero_left (X₁ x : ℝ) :
    deadZoneNonlinearity 0 X₁ x = 0 := by
  rw [deadZoneNonlinearity_def]
  split_ifs <;> ring

@[simp, grind =]
theorem deadZoneNonlinearity_of_gt (m : ℝ) {X₁ x : ℝ} (hx : X₁ < x) :
    deadZoneNonlinearity m X₁ x = m * (x - X₁) := by
  unfold deadZoneNonlinearity; split_ifs with h1 <;> [rfl; linarith]

theorem deadZoneNonlinearity_of_ge (m : ℝ) {X₁ x : ℝ} (hX₁ : 0 ≤ X₁) (hx : X₁ ≤ x) :
    deadZoneNonlinearity m X₁ x = m * (x - X₁) := by
  unfold deadZoneNonlinearity
  split_ifs with h1 h2
  · rfl
  · linarith
  · have h_eq : x = X₁ := by linarith
    rw [h_eq, sub_self, mul_zero]

@[simp, grind =]
theorem deadZoneNonlinearity_of_abs_le (m : ℝ) {X₁ x : ℝ} (hx : |x| ≤ X₁) :
    deadZoneNonlinearity m X₁ x = 0 := by
  have hbounds := abs_le.mp hx
  unfold deadZoneNonlinearity; split_ifs with h1 h2 <;> [linarith; linarith; rfl]

theorem deadZoneNonlinearity_of_lt_neg (m : ℝ) {X₁ x : ℝ} (hX₁ : 0 ≤ X₁) (hx : x < -X₁) :
    deadZoneNonlinearity m X₁ x = m * (x + X₁) := by
  unfold deadZoneNonlinearity; split_ifs with h1 <;> [linarith; rfl]

/-- For $X_1 \ge 0$, the dead-zone nonlinearity is odd (`IsSymmetricNonlinearity`). -/
theorem deadZoneNonlinearity_odd (m : ℝ) {X₁ : ℝ} (hX₁ : 0 ≤ X₁) :
    IsSymmetricNonlinearity (deadZoneNonlinearity m X₁) := by
  rw [isSymmetricNonlinearity_iff]
  intro x; unfold deadZoneNonlinearity; split_ifs <;> linarith

/-- Representation of `deadZoneNonlinearity` via `max` and `min` for $X_1 \ge 0$. -/
private theorem deadZoneNonlinearity_eq_max_add_min (m : ℝ) {X₁ : ℝ} (hX₁ : 0 ≤ X₁) :
    deadZoneNonlinearity m X₁ = fun x ↦ m * (max x X₁ + min x (-X₁)) := by
  ext x; unfold deadZoneNonlinearity
  split_ifs with h1 h2
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring

/-- The dead-zone nonlinearity is continuous on $\mathbb{R}$ for $X_1 \ge 0$. -/
theorem continuous_deadZoneNonlinearity (m : ℝ) {X₁ : ℝ} (hX₁ : 0 ≤ X₁) :
    Continuous (deadZoneNonlinearity m X₁) := by
  rw [deadZoneNonlinearity_eq_max_add_min m hX₁]
  exact continuous_const.mul
    ((continuous_id.max continuous_const).add (continuous_id.min continuous_const))

/-- Dead-zone describing-function kernel
$\Phi(u) = 1 - \frac{2}{\pi}
\left(\arcsin\frac{1}{u} + \frac{1}{u}\sqrt{1 - \left(\frac{1}{u}\right)^2}\right)$. -/
noncomputable def phiKernel (u : ℝ) : ℝ :=
  1 - (2 / Real.pi) * (Real.arcsin (1 / u) + (1 / u) * Real.sqrt (1 - (1 / u) ^ 2))

theorem phiKernel_def (u : ℝ) :
    phiKernel u =
      1 - (2 / Real.pi) *
        (Real.arcsin (1 / u) + (1 / u) * Real.sqrt (1 - (1 / u) ^ 2)) := by rfl

@[simp, grind =]
theorem phiKernel_one : phiKernel 1 = 0 := by
  unfold phiKernel; simp [Real.arcsin_one, Real.pi_ne_zero]

/-- Closed-form describing function $F_d(m, X_1, X)$ of the dead-zone nonlinearity:
$0$ if $X < X_1$, and $m \, \Phi(X / X_1)$ if $X \ge X_1$. -/
noncomputable def deadZoneDF (m X₁ X : ℝ) : ℝ :=
  if X < X₁ then 0 else m * phiKernel (X / X₁)

theorem deadZoneDF_def (m X₁ X : ℝ) :
    deadZoneDF m X₁ X = if X < X₁ then 0 else m * phiKernel (X / X₁) := by rfl

@[simp, grind =]
theorem deadZoneDF_zero_left (X₁ X : ℝ) :
    deadZoneDF 0 X₁ X = 0 := by
  rw [deadZoneDF_def]
  split_ifs <;> ring

@[simp, grind =]
theorem deadZoneDF_of_lt (m : ℝ) {X₁ X : ℝ} (h : X < X₁) :
    deadZoneDF m X₁ X = 0 := by
  unfold deadZoneDF; split_ifs; rfl

theorem deadZoneDF_of_ge (m : ℝ) {X₁ X : ℝ} (h : X₁ ≤ X) :
    deadZoneDF m X₁ X = m * phiKernel (X / X₁) := by
  unfold deadZoneDF; split_ifs with hlt <;> [linarith; rfl]

@[simp, grind =]
theorem deadZoneDF_self (m : ℝ) {X₁ : ℝ} (hX₁ : X₁ ≠ 0) :
    deadZoneDF m X₁ X₁ = 0 := by
  rw [deadZoneDF_of_ge m le_rfl, div_self hX₁, phiKernel_one, mul_zero]

/-- For $X \le X_1$ with $X_1 \neq 0$, the dead-zone describing function vanishes. -/
theorem deadZoneDF_of_le (m : ℝ) {X₁ X : ℝ} (hX₁ : X₁ ≠ 0) (h : X ≤ X₁) :
    deadZoneDF m X₁ X = 0 := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact deadZoneDF_of_lt m hlt
  · exact deadZoneDF_self m hX₁

/-- Interval integrability of the dead-zone describing-function integrand on any interval
$[a, b]$ for $X_1 \ge 0$. -/
theorem intervalIntegrable_deadZoneNonlinearity (m : ℝ) {X₁ : ℝ} (hX₁ : 0 ≤ X₁)
    (X a b : ℝ) :
    IntervalIntegrable (fun θ ↦ deadZoneNonlinearity m X₁ (X * Real.sin θ) * Real.sin θ)
      volume a b :=
  (((continuous_deadZoneNonlinearity m hX₁).comp
    (continuous_const.mul Real.continuous_sin)).mul Real.continuous_sin).intervalIntegrable a b

/-- Fundamental Integral Theorem for the Dead Zone: for $X_1 > 0$ and $X > 0$, the quarter-period
describing function of `deadZoneNonlinearity m X₁` equals `deadZoneDF m X₁ X`. -/
theorem describingFunction_deadZoneNonlinearity (m : ℝ) {X₁ X : ℝ}
    (hX₁ : 0 < X₁) (hX : 0 < X) :
    describingFunction (deadZoneNonlinearity m X₁) X = deadZoneDF m X₁ X := by
  by_cases hlt : X < X₁
  · rw [deadZoneDF_of_lt m hlt, describingFunction_def]
    have hzero : ∀ θ : ℝ, deadZoneNonlinearity m X₁ (X * Real.sin θ) * Real.sin θ = 0 := by
      intro θ
      have habs : |X * Real.sin θ| ≤ X₁ := by
        calc |X * Real.sin θ|
          _ = |X| * |Real.sin θ| := abs_mul X (Real.sin θ)
          _ = X * |Real.sin θ| := by rw [abs_of_pos hX]
          _ ≤ X * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hX.le
          _ ≤ X₁ := by linarith
      rw [deadZoneNonlinearity_of_abs_le m habs, zero_mul]
    simp_rw [hzero, intervalIntegral.integral_zero, mul_zero]
  · have hle : X₁ ≤ X := not_lt.mp hlt
    rw [deadZoneDF_of_ge m hle, describingFunction_def]
    set g : ℝ → ℝ := fun θ ↦ deadZoneNonlinearity m X₁ (X * Real.sin θ) * Real.sin θ
    set θ₁ : ℝ := Real.arcsin (X₁ / X)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hq_pos : 0 < X₁ / X := div_pos hX₁ hX
    have hq_le : X₁ / X ≤ 1 := (div_le_one hX).mpr hle
    have hθ₁_nonneg : 0 ≤ θ₁ := Real.arcsin_nonneg.mpr hq_pos.le
    have hθ₁_le : θ₁ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two (X₁ / X)
    have hsin_θ₁ : Real.sin θ₁ = X₁ / X := Real.sin_arcsin (by linarith) hq_le
    have hcos_θ₁ : Real.cos θ₁ = Real.sqrt (1 - (X₁ / X) ^ 2) := Real.cos_arcsin (X₁ / X)
    have hg_cont : Continuous g :=
      ((continuous_deadZoneNonlinearity m hX₁.le).comp
        (continuous_const.mul Real.continuous_sin)).mul Real.continuous_sin
    have hsplit : ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ =
        (∫ θ in (0 : ℝ)..θ₁, g θ) + ∫ θ in θ₁..(Real.pi / 2), g θ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 θ₁)
        (hg_cont.intervalIntegrable θ₁ (Real.pi / 2))).symm
    have hint1 : ∫ θ in (0 : ℝ)..θ₁, g θ = 0 := by
      have hcongr : ∫ θ in (0 : ℝ)..θ₁, g θ = ∫ _ in (0 : ℝ)..θ₁, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [Set.uIcc_of_le hθ₁_nonneg] at hθ
        rcases hθ with ⟨hθ0, hθ1⟩
        have hsin_nonneg : 0 ≤ Real.sin θ :=
          Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
        have hsin_le : Real.sin θ ≤ Real.sin θ₁ :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ₁_le hθ1
        have habs : |X * Real.sin θ| ≤ X₁ := by
          rw [abs_of_nonneg (mul_nonneg hX.le hsin_nonneg)]
          calc X * Real.sin θ
            _ ≤ X * Real.sin θ₁ := mul_le_mul_of_nonneg_left hsin_le hX.le
            _ = X * (X₁ / X) := by rw [hsin_θ₁]
            _ = X₁ := mul_div_cancel₀ X₁ hX.ne'
        dsimp only [g]
        rw [deadZoneNonlinearity_of_abs_le m habs, zero_mul]
      rw [hcongr, intervalIntegral.integral_zero]
    have hint2 : ∫ θ in θ₁..(Real.pi / 2), g θ =
        m * X * (Real.pi / 4) -
          (m * X * (θ₁ / 2 - Real.sin θ₁ * Real.cos θ₁ / 2) + m * X₁ * Real.cos θ₁) := by
      have hcongr : ∫ θ in θ₁..(Real.pi / 2), g θ =
          ∫ θ in θ₁..(Real.pi / 2), (m * (X * Real.sin θ - X₁) * Real.sin θ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [Set.uIcc_of_le hθ₁_le] at hθ
        rcases hθ with ⟨hθ0, hθ1⟩
        have hsin_ge : Real.sin θ₁ ≤ Real.sin θ :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ1 hθ0
        have hXsin : X₁ ≤ X * Real.sin θ := by
          calc X₁
            _ = X * (X₁ / X) := (mul_div_cancel₀ X₁ hX.ne').symm
            _ = X * Real.sin θ₁ := by rw [hsin_θ₁]
            _ ≤ X * Real.sin θ := mul_le_mul_of_nonneg_left hsin_ge hX.le
        dsimp only [g]
        rw [deadZoneNonlinearity_of_ge m hX₁.le hXsin]
      let F : ℝ → ℝ := fun θ ↦
        m * X * (θ / 2 - Real.sin θ * Real.cos θ / 2) + m * X₁ * Real.cos θ
      have hF_deriv : ∀ θ ∈ Set.uIcc θ₁ (Real.pi / 2),
          HasDerivAt F (m * (X * Real.sin θ - X₁) * Real.sin θ) θ := by
        intro θ _
        have hd1 := (hasDerivAt_sin_sq_antideriv θ).const_mul (m * X)
        have hd2 := (Real.hasDerivAt_cos θ).const_mul (m * X₁)
        convert hd1.add hd2 using 1
        ring
      have hF_int : IntervalIntegrable
          (fun θ ↦ m * (X * Real.sin θ - X₁) * Real.sin θ) volume θ₁ (Real.pi / 2) :=
        ((continuous_const.mul
          ((continuous_const.mul Real.continuous_sin).sub continuous_const)).mul
          Real.continuous_sin).intervalIntegrable θ₁ (Real.pi / 2)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int]
      dsimp only [F]
      rw [Real.cos_pi_div_two]
      ring
    change (4 / (Real.pi * X)) * ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ =
      m * phiKernel (X / X₁)
    rw [hsplit, hint1, zero_add, hint2, hsin_θ₁, hcos_θ₁]
    unfold phiKernel
    have hdiv : 1 / (X / X₁) = X₁ / X := one_div_div X X₁
    rw [hdiv]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hX_ne : X ≠ 0 := hX.ne'
    field_simp
    ring

/-- Radical factorization $\sqrt{X^2 - X_1^2} = X \sqrt{1 - (X_1 / X)^2}$ for $X > 0$. -/
private theorem sqrt_sq_sub_sq_eq {X₁ X : ℝ} (hX : 0 < X) :
    Real.sqrt (X ^ 2 - X₁ ^ 2) = X * Real.sqrt (1 - (X₁ / X) ^ 2) := by
  have h : X ^ 2 - X₁ ^ 2 = X ^ 2 * (1 - (X₁ / X) ^ 2) := by
    have hX_ne : X ≠ 0 := hX.ne'
    field_simp
  rw [h, Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX.le]

/-- Derivative of the dead-zone describing function $F_d(m, X_1, X)$ with respect to $X$ for
$X > X_1 > 0$:
$\frac{d F_d(X)}{dX} = \frac{4 m X_1 (X^2 - X_1^2)}{\pi X^3 \sqrt{X^2 - X_1^2}}$. -/
theorem hasDerivAt_deadZoneDF (m : ℝ) {X₁ X : ℝ} (hX₁ : 0 < X₁) (hX : X₁ < X) :
    HasDerivAt (deadZoneDF m X₁)
      (4 * m * X₁ * (X ^ 2 - X₁ ^ 2) / (Real.pi * X ^ 3 * Real.sqrt (X ^ 2 - X₁ ^ 2))) X := by
  have hX_pos : 0 < X := lt_trans hX₁ hX
  have hq_pos : 0 < X₁ / X := div_pos hX₁ hX_pos
  have hq_lt : X₁ / X < 1 := (div_lt_one hX_pos).mpr hX
  have hq_sq_lt : (X₁ / X) ^ 2 < 1 := by nlinarith
  have h1_sub_pos : 0 < 1 - (X₁ / X) ^ 2 := sub_pos.mpr hq_sq_lt
  set q : ℝ → ℝ := fun y ↦ X₁ / y
  set q' : ℝ := -X₁ / X ^ 2
  have hq : HasDerivAt q q' X := by
    have h0 := (hasDerivAt_const X X₁).div (hasDerivAt_id' X) hX_pos.ne'
    convert h0 using 1
    ring
  have harcsin : HasDerivAt (fun y ↦ Real.arcsin (q y))
      ((1 / Real.sqrt (1 - (X₁ / X) ^ 2)) * q') X :=
    (Real.hasDerivAt_arcsin (by linarith) (by linarith)).comp X hq
  have h1_sub : HasDerivAt (fun y ↦ 1 - q y ^ 2) (-(2 * (X₁ / X) * q')) X := by
    have hpow : HasDerivAt (fun y ↦ q y ^ 2) (2 * (X₁ / X) ^ (2 - 1) * q') X :=
      HasDerivAt.pow hq 2
    convert (hasDerivAt_const X (1 : ℝ)).sub hpow using 1
    ring
  have hsqrt : HasDerivAt (fun y ↦ Real.sqrt (1 - q y ^ 2))
      ((-(2 * (X₁ / X) * q')) / (2 * Real.sqrt (1 - (X₁ / X) ^ 2))) X :=
    HasDerivAt.sqrt h1_sub h1_sub_pos.ne'
  have hprod : HasDerivAt (fun y ↦ q y * Real.sqrt (1 - q y ^ 2))
      (q' * Real.sqrt (1 - (X₁ / X) ^ 2) +
        (X₁ / X) * ((-(2 * (X₁ / X) * q')) / (2 * Real.sqrt (1 - (X₁ / X) ^ 2)))) X :=
    hq.mul hsqrt
  let G : ℝ → ℝ := fun y ↦
    m * (1 - (2 / Real.pi) * (Real.arcsin (q y) + q y * Real.sqrt (1 - q y ^ 2)))
  have hG_raw : HasDerivAt G
      (m * (0 - (2 / Real.pi) *
        ((1 / Real.sqrt (1 - (X₁ / X) ^ 2)) * q' +
          (q' * Real.sqrt (1 - (X₁ / X) ^ 2) +
            (X₁ / X) * ((-(2 * (X₁ / X) * q')) / (2 * Real.sqrt (1 - (X₁ / X) ^ 2))))))) X :=
    ((hasDerivAt_const X (1 : ℝ)).sub
      ((harcsin.add hprod).const_mul (2 / Real.pi))).const_mul m
  have hG : HasDerivAt G
      (4 * m * X₁ * (X ^ 2 - X₁ ^ 2) / (Real.pi * X ^ 3 * Real.sqrt (X ^ 2 - X₁ ^ 2))) X := by
    convert hG_raw using 1
    rw [sqrt_sq_sub_sq_eq hX_pos]
    set S : ℝ := Real.sqrt (1 - (X₁ / X) ^ 2)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr h1_sub_pos
    have hS_ne : S ≠ 0 := hS_pos.ne'
    have hS_sq : S ^ 2 = 1 - (X₁ / X) ^ 2 := Real.sq_sqrt h1_sub_pos.le
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hX_ne : X ≠ 0 := hX_pos.ne'
    dsimp only [q']
    field_simp
    rw [hS_sq]
    field_simp
    ring
  apply hG.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hX] with y hy
  have hy_le : X₁ ≤ y := le_of_lt hy
  rw [deadZoneDF_of_ge m hy_le]
  unfold phiKernel G
  dsimp only [q]
  rw [one_div_div]

/-- Simplified derivative formula for the dead-zone describing function on $(X_1, \infty)$:
$F_d'(X) = \frac{4 m X_1 \sqrt{X^2 - X_1^2}}{\pi X^3}$. -/
theorem deriv_deadZoneDF_eq_sqrt (m : ℝ) {X₁ X : ℝ} (hX₁ : 0 < X₁) (hX : X₁ < X) :
    deriv (deadZoneDF m X₁) X =
      4 * m * X₁ * Real.sqrt (X ^ 2 - X₁ ^ 2) / (Real.pi * X ^ 3) := by
  rw [(hasDerivAt_deadZoneDF m hX₁ hX).deriv]
  have hX_pos : 0 < X := lt_trans hX₁ hX
  have hdiff_pos : 0 < X ^ 2 - X₁ ^ 2 := by nlinarith
  set S : ℝ := Real.sqrt (X ^ 2 - X₁ ^ 2)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hdiff_pos).ne'
  have hS_sq : S ^ 2 = X ^ 2 - X₁ ^ 2 := Real.sq_sqrt hdiff_pos.le
  rw [← hS_sq]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hX_ne : X ≠ 0 := hX_pos.ne'
  field_simp

/-- For $m > 0$ and $X > X_1 > 0$, the derivative of the dead-zone describing function is strictly
positive. -/
theorem deriv_deadZoneDF_pos {m X₁ X : ℝ} (hm : 0 < m) (hX₁ : 0 < X₁) (hX : X₁ < X) :
    0 < deriv (deadZoneDF m X₁) X := by
  rw [deriv_deadZoneDF_eq_sqrt m hX₁ hX]
  have hX_pos : 0 < X := lt_trans hX₁ hX
  have hdiff_pos : 0 < X ^ 2 - X₁ ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (X ^ 2 - X₁ ^ 2) := Real.sqrt_pos.mpr hdiff_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  positivity

/-- Continuity helper for piecewise functions vanishing below $X_1$ and matching a continuous branch
$g$ with $g(X_1) = 0$ for $X \ge X_1$. -/
private theorem continuous_if_lt_zero {g : ℝ → ℝ} {X₁ : ℝ}
    (hg_zero : g X₁ = 0) (hg_cont : ∀ x ≥ X₁, ContinuousAt g x) :
    Continuous (fun x ↦ if x < X₁ then (0 : ℝ) else g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x X₁ with hlt | rfl | hgt
  · have h_ev : (fun y ↦ if y < X₁ then (0 : ℝ) else g y) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with y (hy : y < X₁)
      split_ifs
      rfl
    exact continuousAt_const.congr h_ev.symm
  · have hval : (if x < x then (0 : ℝ) else g x) = 0 := by
      split_ifs with h
      · rfl
      · exact hg_zero
    rw [ContinuousAt, hval]
    have h_abs : Tendsto (fun y ↦ |if y < x then (0 : ℝ) else g y|) (nhds x) (nhds 0) := by
      have hg_abs : Tendsto (fun y ↦ |g y|) (nhds x) (nhds 0) := by
        simpa [hg_zero] using (hg_cont x le_rfl).norm.tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_abs
        (fun y ↦ abs_nonneg _) (fun y ↦ ?_)
      split_ifs
      · simp
      · exact le_rfl
    exact tendsto_zero_iff_norm_tendsto_zero.mpr h_abs
  · have h_ev : (fun y ↦ if y < X₁ then (0 : ℝ) else g y) =ᶠ[nhds x] g := by
      filter_upwards [Ioi_mem_nhds hgt] with y (hy : X₁ < y)
      split_ifs with h
      · linarith
      · rfl
    exact (hg_cont x (le_of_lt hgt)).congr h_ev.symm

private theorem continuousAt_phiKernel {u : ℝ} (hu : u ≠ 0) :
    ContinuousAt phiKernel u := by
  unfold phiKernel
  have h_inv : ContinuousAt (fun y : ℝ ↦ 1 / y) u :=
    continuousAt_const.div continuousAt_id hu
  have h_rad : ContinuousAt (fun y : ℝ ↦ 1 - (1 / y) ^ 2) u :=
    continuousAt_const.sub (h_inv.pow 2)
  exact continuousAt_const.sub (continuousAt_const.mul
    ((Real.continuous_arcsin.continuousAt.comp h_inv).add
      (h_inv.mul (Real.continuous_sqrt.continuousAt.comp h_rad))))

/-- The dead-zone describing function $F_d(m, X_1, \cdot)$ is continuous on all of $\mathbb{R}$ for
$X_1 > 0$. -/
theorem continuous_deadZoneDF (m : ℝ) {X₁ : ℝ} (hX₁ : 0 < X₁) :
    Continuous (deadZoneDF m X₁) := by
  unfold deadZoneDF
  apply continuous_if_lt_zero
  · rw [div_self hX₁.ne', phiKernel_one, mul_zero]
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hX₁ hx
    have h_div : ContinuousAt (fun y : ℝ ↦ y / X₁) x := continuousAt_id.div_const X₁
    have h_phi : ContinuousAt phiKernel (x / X₁) :=
      continuousAt_phiKernel (div_pos hx_pos hX₁).ne'
    exact continuousAt_const.mul (ContinuousAt.comp (g := phiKernel) h_phi h_div)

/-- At $X = X_1 > 0$, the dead-zone describing function is differentiable with zero slope:
$F_d'(X_1) = 0$. -/
theorem hasDerivAt_deadZoneDF_self (m : ℝ) {X₁ : ℝ} (hX₁ : 0 < X₁) :
    HasDerivAt (deadZoneDF m X₁) 0 X₁ := by
  rw [hasDerivAt_iff_tendsto]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let B : ℝ → ℝ := fun X ↦
    (4 * |m| * X₁ / (Real.pi * X₁ ^ 3)) * Real.sqrt |X ^ 2 - X₁ ^ 2|
  have hB_cont : Continuous B :=
    continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_abs.comp ((continuous_id.pow 2).sub continuous_const)))
  have hB_lim : Tendsto B (nhds X₁) (nhds 0) := by
    have h0 : B X₁ = 0 := by simp [B]
    rw [← h0]
    exact hB_cont.tendsto X₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim
    (fun X ↦ by positivity) (fun X ↦ ?_)
  simp only [Real.norm_eq_abs, deadZoneDF_self m hX₁.ne', sub_zero, smul_zero]
  rcases le_or_gt X X₁ with hle | hgt
  · rcases lt_or_eq_of_le hle with hlt | rfl
    · rw [deadZoneDF_of_lt m hlt, abs_zero, mul_zero]
      positivity
    · rw [deadZoneDF_self m hX₁.ne', abs_zero, mul_zero]
      positivity
  · have hcont_on : ContinuousOn (deadZoneDF m X₁) (Set.Icc X₁ X) :=
      (continuous_deadZoneDF m hX₁).continuousOn
    have hderiv_on : ∀ c ∈ Set.Ioo X₁ X,
        HasDerivAt (deadZoneDF m X₁) (deriv (deadZoneDF m X₁) c) c :=
      fun c hc ↦ (hasDerivAt_deadZoneDF m hX₁ hc.1).deriv ▸ hasDerivAt_deadZoneDF m hX₁ hc.1
    obtain ⟨c, ⟨hc1, hc2⟩, hMVT⟩ :=
      exists_hasDerivAt_eq_slope (deadZoneDF m X₁) (deriv (deadZoneDF m X₁)) hgt
        hcont_on hderiv_on
    rw [deadZoneDF_self m hX₁.ne', sub_zero, eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hMVT
    have h_slope : |X - X₁|⁻¹ * |deadZoneDF m X₁ X| = |deriv (deadZoneDF m X₁) c| := by
      rw [← hMVT, abs_mul, abs_of_pos (sub_pos.mpr hgt),
        mul_comm |deriv (deadZoneDF m X₁) c|, inv_mul_cancel_left₀ (sub_pos.mpr hgt).ne']
    rw [h_slope, deriv_deadZoneDF_eq_sqrt m hX₁ hc1]
    have hc_pos : 0 < c := lt_trans hX₁ hc1
    have hc_diff : 0 ≤ c ^ 2 - X₁ ^ 2 := by nlinarith
    have hX_diff : c ^ 2 - X₁ ^ 2 ≤ |X ^ 2 - X₁ ^ 2| :=
      le_trans (by nlinarith) (le_abs_self _)
    have h_num : |4 * m * X₁ * Real.sqrt (c ^ 2 - X₁ ^ 2)| ≤
        4 * |m| * X₁ * Real.sqrt |X ^ 2 - X₁ ^ 2| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos hX₁, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hX_diff) (by positivity)
    have h_den : Real.pi * X₁ ^ 3 ≤ |Real.pi * c ^ 3| := by
      rw [abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hX₁.le hc1.le 3) hpi_pos.le
    rw [abs_div]
    calc |4 * m * X₁ * Real.sqrt (c ^ 2 - X₁ ^ 2)| / |Real.pi * c ^ 3|
      _ ≤ (4 * |m| * X₁ * Real.sqrt |X ^ 2 - X₁ ^ 2|) / (Real.pi * X₁ ^ 3) :=
        div_le_div₀ (by positivity) h_num (by positivity) h_den
      _ = B X := by dsimp only [B]; ring

@[simp, grind =]
theorem deriv_deadZoneDF_self (m : ℝ) {X₁ : ℝ} (hX₁ : 0 < X₁) :
    deriv (deadZoneDF m X₁) X₁ = 0 :=
  (hasDerivAt_deadZoneDF_self m hX₁).deriv

/-- For $m > 0$ and $X_1 > 0$, the dead-zone describing function $F_d(m, X_1, \cdot)$ is strictly
increasing on $[X_1, \infty)$. -/
theorem strictMonoOn_deadZoneDF {m X₁ : ℝ} (hm : 0 < m) (hX₁ : 0 < X₁) :
    StrictMonoOn (deadZoneDF m X₁) (Set.Ici X₁) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici X₁)
  · exact (continuous_deadZoneDF m hX₁).continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    exact deriv_deadZoneDF_pos hm hX₁ hx

/-- The kernel $\Phi(u)$ satisfies $0 \le \Phi(u) < 1$ for all $u \ge 1$. -/
theorem phiKernel_nonneg {u : ℝ} (hu : 1 ≤ u) : 0 ≤ phiKernel u := by
  have hmono := strictMonoOn_deadZoneDF (m := 1) (X₁ := 1) zero_lt_one zero_lt_one
  have hle : deadZoneDF 1 1 1 ≤ deadZoneDF 1 1 u :=
    hmono.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simpa [deadZoneDF_of_ge 1 hu] using hle

theorem phiKernel_lt_one {u : ℝ} (hu : 1 ≤ u) : phiKernel u < 1 := by
  unfold phiKernel
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hinv_pos : 0 < 1 / u := one_div_pos.mpr hu_pos
  have harcsin_pos : 0 < Real.arcsin (1 / u) := Real.arcsin_pos.mpr hinv_pos
  have hprod_nonneg : 0 ≤ (1 / u) * Real.sqrt (1 - (1 / u) ^ 2) :=
    mul_nonneg hinv_pos.le (Real.sqrt_nonneg _)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsub_pos : 0 < (2 / Real.pi) *
      (Real.arcsin (1 / u) + (1 / u) * Real.sqrt (1 - (1 / u) ^ 2)) :=
    mul_pos (div_pos two_pos hpi_pos) (add_pos_of_pos_of_nonneg harcsin_pos hprod_nonneg)
  linarith

/-- For $m \ge 0$ and $X_1 > 0$, the dead-zone describing function is non-negative for all $X$. -/
theorem deadZoneDF_nonneg {m X₁ : ℝ} (hm : 0 ≤ m) (hX₁ : 0 < X₁) (X : ℝ) :
    0 ≤ deadZoneDF m X₁ X := by
  by_cases hlt : X < X₁
  · rw [deadZoneDF_of_lt m hlt]
  · have hge : X₁ ≤ X := not_lt.mp hlt
    rw [deadZoneDF_of_ge m hge]
    exact mul_nonneg hm (phiKernel_nonneg ((le_div_iff₀ hX₁).mpr (by linarith)))

/-- For $m > 0$ and $X_1 > 0$, the dead-zone describing function is strictly bounded above by the
asymptotic slope $m$ for all $X \in \mathbb{R}$. -/
theorem deadZoneDF_lt_slope {m X₁ : ℝ} (hm : 0 < m) (hX₁ : 0 < X₁) (X : ℝ) :
    deadZoneDF m X₁ X < m := by
  by_cases hlt : X < X₁
  · rw [deadZoneDF_of_lt m hlt]
    exact hm
  · have hge : X₁ ≤ X := not_lt.mp hlt
    rw [deadZoneDF_of_ge m hge]
    have hphi : phiKernel (X / X₁) < 1 :=
      phiKernel_lt_one ((le_div_iff₀ hX₁).mpr (by linarith))
    nlinarith

/-- Asymptotic limit of the dead-zone kernel: $\lim_{u \to \infty} \Phi(u) = 1$. -/
theorem tendsto_phiKernel_atTop :
    Tendsto phiKernel atTop (nhds 1) := by
  let h : ℝ → ℝ := fun z ↦
    1 - (2 / Real.pi) * (Real.arcsin z + z * Real.sqrt (1 - z ^ 2))
  have hh_cont : Continuous h :=
    continuous_const.sub (continuous_const.mul
      (Real.continuous_arcsin.add
        (continuous_id.mul (Real.continuous_sqrt.comp
          (continuous_const.sub (continuous_id.pow 2))))))
  have hh_lim : Tendsto h (nhds 0) (nhds 1) := by
    simpa [h] using hh_cont.tendsto 0
  have h_inv : Tendsto (fun u : ℝ ↦ 1 / u) atTop (nhds 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  exact hh_lim.comp h_inv

/-- Asymptotic limit of the dead-zone describing function:
$\lim_{X \to \infty} F_d(m, X_1, X) = m$ for $X_1 > 0$. -/
theorem tendsto_deadZoneDF_atTop (m : ℝ) {X₁ : ℝ} (hX₁ : 0 < X₁) :
    Tendsto (deadZoneDF m X₁) atTop (nhds m) := by
  have h_div : Tendsto (fun X : ℝ ↦ X / X₁) atTop atTop :=
    Tendsto.atTop_div_const hX₁ tendsto_id
  have h_branch : Tendsto (fun X : ℝ ↦ m * phiKernel (X / X₁)) atTop (nhds m) := by
    simpa using (tendsto_phiKernel_atTop.comp h_div).const_mul m
  refine h_branch.congr' ?_
  filter_upwards [eventually_ge_atTop X₁] with X hX
  exact (deadZoneDF_of_ge m hX).symm

end Papers.arxiv_2602_08435
