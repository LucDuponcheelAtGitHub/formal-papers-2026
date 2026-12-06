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
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Relay-with-Threshold and Origin-Discontinuous Describing Functions

This module formalizes Section II.2 (Equations (7)–(8) and Figure 3) and the ideal origin-relay
component used in Sections III and IV of Davide Tebaldi and Roberto Zanasi, *An Approach for the
Qualitative Graphical Representation of the Describing Function in Nonlinear Systems Stability
Analysis* (`arXiv:2602.08435v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_08435.relayNonlinearity`: Odd relay-with-threshold nonlinearity
  $y_r(Y_1, X_1, x)$.
* `Papers.arxiv_2602_08435.psiKernel`: Relay describing-function kernel $\Psi(X_1, X)$.
* `Papers.arxiv_2602_08435.relayDF`, `Papers.arxiv_2602_08435.relayPeakAmp`,
  `Papers.arxiv_2602_08435.relayPeakVal`: Closed-form describing function $F_r(Y_1, X_1, X)$,
  peak amplitude $X_r^* = \sqrt{2} X_1$, and peak value $F_r^* = \frac{2 Y_1}{\pi X_1}$.
* `Papers.arxiv_2602_08435.describingFunction_relayNonlinearity`,
  `Papers.arxiv_2602_08435.hasDerivAt_relayDF`,
  `Papers.arxiv_2602_08435.tendsto_deriv_relayDF_nhdsGT`,
  `Papers.arxiv_2602_08435.relayDF_relayPeakAmp`,
  `Papers.arxiv_2602_08435.relayDF_le_relayPeakVal`,
  `Papers.arxiv_2602_08435.continuous_relayDF`,
  `Papers.arxiv_2602_08435.tendsto_relayDF_atTop`.
* `Papers.arxiv_2602_08435.originRelayNonlinearity`,
  `Papers.arxiv_2602_08435.originDiscontinuousNonlinearity`,
  `Papers.arxiv_2602_08435.describingFunction_originRelayNonlinearity`,
  `Papers.arxiv_2602_08435.describingFunction_originDiscontinuousNonlinearity`: Ideal odd relay
  at the origin ($X_1 = 0$) and its affine sum $Y_0 \mathrm{sgn}(x) + m_0 x$.

## Source correspondence

* Section II.2 (Eqs. (7)–(8), Fig. 3): `relayNonlinearity`, `psiKernel`, `relayDF`,
  `describingFunction_relayNonlinearity`, `hasDerivAt_relayDF`, `tendsto_deriv_relayDF_nhdsGT`,
  `relayPeakAmp`, `relayPeakVal`, `relayDF_relayPeakAmp`, `relayDF_le_relayPeakVal`,
  `continuous_relayDF`, `tendsto_relayDF_atTop`.
* Section IV Rule 2: `originRelayNonlinearity`,
  `originDiscontinuousNonlinearity`, `describingFunction_originRelayNonlinearity`,
  `describingFunction_originDiscontinuousNonlinearity`,
  `tendsto_firstHarmonic_originDiscontinuous_nhdsGT`,
  `tendsto_describingFunction_originDiscontinuous_nhdsGT`.
-/

public section

namespace Papers.arxiv_2602_08435

open MeasureTheory intervalIntegral Filter Topology

/-! ### Section II.2: Relay with Threshold and Describing Function -/

/-- Odd relay-with-threshold nonlinearity $y_r(Y_1, X_1, x)$ with output amplitude $Y_1$ and
threshold $X_1$: $Y_1$ for $x \ge X_1$, $-Y_1$ for $x \le -X_1$, and $0$ for $|x| < X_1$. -/
noncomputable def relayNonlinearity (Y₁ X₁ x : ℝ) : ℝ :=
  if x ≥ X₁ then Y₁ else if x ≤ -X₁ then -Y₁ else 0

theorem relayNonlinearity_def (Y₁ X₁ x : ℝ) :
    relayNonlinearity Y₁ X₁ x =
      if x ≥ X₁ then Y₁ else if x ≤ -X₁ then -Y₁ else 0 := by rfl

@[simp, grind =]
theorem relayNonlinearity_zero_left (X₁ x : ℝ) :
    relayNonlinearity 0 X₁ x = 0 := by
  rw [relayNonlinearity_def]
  split_ifs <;> ring

@[simp, grind =]
theorem relayNonlinearity_of_ge (Y₁ : ℝ) {X₁ x : ℝ} (hx : X₁ ≤ x) :
    relayNonlinearity Y₁ X₁ x = Y₁ := by
  unfold relayNonlinearity; split_ifs with h1 <;> [rfl; linarith]

@[simp, grind =]
theorem relayNonlinearity_of_abs_lt (Y₁ : ℝ) {X₁ x : ℝ} (hx : |x| < X₁) :
    relayNonlinearity Y₁ X₁ x = 0 := by
  have hbounds := abs_lt.mp hx
  unfold relayNonlinearity; split_ifs with h1 h2 <;> [linarith; linarith; rfl]

theorem relayNonlinearity_of_le_neg (Y₁ : ℝ) {X₁ x : ℝ} (hX₁ : 0 < X₁) (hx : x ≤ -X₁) :
    relayNonlinearity Y₁ X₁ x = -Y₁ := by
  unfold relayNonlinearity; split_ifs with h1 <;> [linarith; rfl]

/-- For $X_1 > 0$, the relay-with-threshold nonlinearity is odd (`IsSymmetricNonlinearity`). -/
theorem relayNonlinearity_odd (Y₁ : ℝ) {X₁ : ℝ} (hX₁ : 0 < X₁) :
    IsSymmetricNonlinearity (relayNonlinearity Y₁ X₁) := by
  rw [isSymmetricNonlinearity_iff]
  intro x; unfold relayNonlinearity; split_ifs <;> linarith

/-- Relay describing-function kernel
$\Psi(X_1, X) = \frac{4}{\pi X} \sqrt{1 - \left(\frac{X_1}{X}\right)^2}$. -/
noncomputable def psiKernel (X₁ X : ℝ) : ℝ :=
  (4 / (Real.pi * X)) * Real.sqrt (1 - (X₁ / X) ^ 2)

theorem psiKernel_def (X₁ X : ℝ) :
    psiKernel X₁ X = (4 / (Real.pi * X)) * Real.sqrt (1 - (X₁ / X) ^ 2) := by rfl

@[simp, grind =]
theorem psiKernel_self (X₁ : ℝ) : psiKernel X₁ X₁ = 0 := by
  unfold psiKernel; by_cases hX₁ : X₁ = 0 <;> [simp [hX₁]; simp [div_self hX₁]]

/-- Closed-form describing function $F_r(Y_1, X_1, X)$ of the relay-with-threshold nonlinearity:
$0$ if $X < X_1$, and $Y_1 \, \Psi(X_1, X)$ if $X \ge X_1$. -/
noncomputable def relayDF (Y₁ X₁ X : ℝ) : ℝ :=
  if X < X₁ then 0 else Y₁ * psiKernel X₁ X

theorem relayDF_def (Y₁ X₁ X : ℝ) :
    relayDF Y₁ X₁ X = if X < X₁ then 0 else Y₁ * psiKernel X₁ X := by rfl

@[simp, grind =]
theorem relayDF_zero_left (X₁ X : ℝ) :
    relayDF 0 X₁ X = 0 := by
  rw [relayDF_def]
  split_ifs <;> ring

@[simp, grind =]
theorem relayDF_of_lt (Y₁ : ℝ) {X₁ X : ℝ} (h : X < X₁) :
    relayDF Y₁ X₁ X = 0 := by
  unfold relayDF; split_ifs; rfl

theorem relayDF_of_ge (Y₁ : ℝ) {X₁ X : ℝ} (h : X₁ ≤ X) :
    relayDF Y₁ X₁ X = Y₁ * psiKernel X₁ X := by
  unfold relayDF; split_ifs with hlt <;> [linarith; rfl]

@[simp, grind =]
theorem relayDF_self (Y₁ X₁ : ℝ) :
    relayDF Y₁ X₁ X₁ = 0 := by
  rw [relayDF_of_ge Y₁ le_rfl, psiKernel_self, mul_zero]

/-- For $X \le X_1$, the relay-with-threshold describing function vanishes. -/
theorem relayDF_of_le (Y₁ : ℝ) {X₁ X : ℝ} (h : X ≤ X₁) :
    relayDF Y₁ X₁ X = 0 := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact relayDF_of_lt Y₁ hlt
  · exact relayDF_self Y₁ X

private theorem abs_mul_sin_lt_of_lt {X₁ X : ℝ} (hX : 0 < X) (hlt : X < X₁) (θ : ℝ) :
    |X * Real.sin θ| < X₁ := by
  calc |X * Real.sin θ|
    _ = X * |Real.sin θ| := by rw [abs_mul, abs_of_pos hX]
    _ ≤ X * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hX.le
    _ < X₁ := by linarith

/-- Interval integrability of the relay describing-function integrand on $[0, \pi/2]$ for
$X_1 > 0$ and $X > 0$. -/
theorem intervalIntegrable_relayNonlinearity (Y₁ : ℝ) {X₁ X : ℝ}
    (hX₁ : 0 < X₁) (hX : 0 < X) :
    IntervalIntegrable (fun θ ↦ relayNonlinearity Y₁ X₁ (X * Real.sin θ) * Real.sin θ)
      volume 0 (Real.pi / 2) := by
  by_cases hlt : X < X₁
  · refine IntervalIntegrable.zero.congr fun θ _ ↦ ?_
    simp [relayNonlinearity_of_abs_lt Y₁ (abs_mul_sin_lt_of_lt hX hlt θ)]
  · have hle : X₁ ≤ X := not_lt.mp hlt
    set g : ℝ → ℝ := fun θ ↦ relayNonlinearity Y₁ X₁ (X * Real.sin θ) * Real.sin θ
    set θ₁ : ℝ := Real.arcsin (X₁ / X)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hθ₁_nonneg : 0 ≤ θ₁ := Real.arcsin_nonneg.mpr (div_pos hX₁ hX).le
    have hθ₁_le : θ₁ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two (X₁ / X)
    have hsin_θ₁ : Real.sin θ₁ = X₁ / X :=
      Real.sin_arcsin (by linarith [div_pos hX₁ hX]) ((div_le_one hX).mpr hle)
    have h_ae_ne : ∀ᵐ θ ∂volume, θ ≠ θ₁ := by rw [ae_iff]; simp
    have hInt1 : IntervalIntegrable g volume 0 θ₁ := by
      apply IntervalIntegrable.zero.congr_ae
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      refine h_ae_ne.mono fun θ hne hθ ↦ ?_
      rw [Set.uIoc_of_le hθ₁_nonneg] at hθ
      have hsin_nonneg : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2])
      have hsin_lt : Real.sin θ < Real.sin θ₁ :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1]) hθ₁_le
          (lt_of_le_of_ne hθ.2 hne)
      have habs : |X * Real.sin θ| < X₁ := by
        rw [abs_of_nonneg (mul_nonneg hX.le hsin_nonneg)]
        calc X * Real.sin θ
          _ < X * Real.sin θ₁ := mul_lt_mul_of_pos_left hsin_lt hX
          _ = X₁ := by rw [hsin_θ₁, mul_div_cancel₀ X₁ hX.ne']
      simp [g, relayNonlinearity_of_abs_lt Y₁ habs]
    have hInt_sin : IntervalIntegrable (fun θ ↦ Y₁ * Real.sin θ) volume θ₁ (Real.pi / 2) :=
      (continuous_const.mul Real.continuous_sin).intervalIntegrable θ₁ (Real.pi / 2)
    have hInt2 : IntervalIntegrable g volume θ₁ (Real.pi / 2) := by
      refine hInt_sin.congr fun θ hθ ↦ ?_
      have hθ' := Set.uIoc_subset_uIcc hθ
      rw [Set.uIcc_of_le hθ₁_le] at hθ'
      have hsin_ge : Real.sin θ₁ ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ'.1]) hθ'.2 hθ'.1
      have hXsin : X₁ ≤ X * Real.sin θ := by
        calc X₁
          _ = X * Real.sin θ₁ := by rw [hsin_θ₁, mul_div_cancel₀ X₁ hX.ne']
          _ ≤ X * Real.sin θ := mul_le_mul_of_nonneg_left hsin_ge hX.le
      simp [g, relayNonlinearity_of_ge Y₁ hXsin]
    exact hInt1.trans hInt2

/-- Fundamental Integral Theorem for the Relay with Threshold: for $X_1 > 0$ and $X > 0$, the
quarter-period describing function of `relayNonlinearity Y₁ X₁` equals `relayDF Y₁ X₁ X`. -/
theorem describingFunction_relayNonlinearity (Y₁ : ℝ) {X₁ X : ℝ}
    (hX₁ : 0 < X₁) (hX : 0 < X) :
    describingFunction (relayNonlinearity Y₁ X₁) X = relayDF Y₁ X₁ X := by
  by_cases hlt : X < X₁
  · rw [relayDF_of_lt Y₁ hlt, describingFunction_def]
    have hzero : ∀ θ : ℝ, relayNonlinearity Y₁ X₁ (X * Real.sin θ) * Real.sin θ = 0 := fun θ ↦ by
      rw [relayNonlinearity_of_abs_lt Y₁ (abs_mul_sin_lt_of_lt hX hlt θ), zero_mul]
    simp_rw [hzero, intervalIntegral.integral_zero, mul_zero]
  · have hle : X₁ ≤ X := not_lt.mp hlt
    rw [relayDF_of_ge Y₁ hle, describingFunction_def]
    set g : ℝ → ℝ := fun θ ↦ relayNonlinearity Y₁ X₁ (X * Real.sin θ) * Real.sin θ
    set θ₁ : ℝ := Real.arcsin (X₁ / X)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hq_pos : 0 < X₁ / X := div_pos hX₁ hX
    have hq_le : X₁ / X ≤ 1 := (div_le_one hX).mpr hle
    have hθ₁_nonneg : 0 ≤ θ₁ := Real.arcsin_nonneg.mpr hq_pos.le
    have hθ₁_le : θ₁ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two (X₁ / X)
    have hsin_θ₁ : Real.sin θ₁ = X₁ / X := Real.sin_arcsin (by linarith) hq_le
    have hcos_θ₁ : Real.cos θ₁ = Real.sqrt (1 - (X₁ / X) ^ 2) := Real.cos_arcsin (X₁ / X)
    have h_ae_ne : ∀ᵐ θ ∂volume, θ ≠ θ₁ := by rw [ae_iff]; simp
    have hg_zero_on : ∀ θ, 0 ≤ θ → θ < θ₁ → g θ = 0 := by
      intro θ hθ0 hθ1
      have hsin_nonneg : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
      have hsin_lt : Real.sin θ < Real.sin θ₁ :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hθ₁_le hθ1
      have habs : |X * Real.sin θ| < X₁ := by
        rw [abs_of_nonneg (mul_nonneg hX.le hsin_nonneg)]
        calc X * Real.sin θ
          _ < X * Real.sin θ₁ := mul_lt_mul_of_pos_left hsin_lt hX
          _ = X₁ := by rw [hsin_θ₁, mul_div_cancel₀ X₁ hX.ne']
      simp [g, relayNonlinearity_of_abs_lt Y₁ habs]
    have hg_eq_on2 : ∀ θ ∈ Set.uIcc θ₁ (Real.pi / 2), g θ = Y₁ * Real.sin θ := by
      intro θ hθ
      rw [Set.uIcc_of_le hθ₁_le] at hθ
      have hsin_ge : Real.sin θ₁ ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1]) hθ.2 hθ.1
      have hXsin : X₁ ≤ X * Real.sin θ := by
        calc X₁
          _ = X * Real.sin θ₁ := by rw [hsin_θ₁, mul_div_cancel₀ X₁ hX.ne']
          _ ≤ X * Real.sin θ := mul_le_mul_of_nonneg_left hsin_ge hX.le
      simp [g, relayNonlinearity_of_ge Y₁ hXsin]
    have hInt1 : IntervalIntegrable g volume 0 θ₁ := by
      apply IntervalIntegrable.zero.congr_ae
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      refine h_ae_ne.mono fun θ hne hθ ↦ ?_
      rw [Set.uIoc_of_le hθ₁_nonneg] at hθ
      exact (hg_zero_on θ hθ.1.le (lt_of_le_of_ne hθ.2 hne)).symm
    have hInt_sin : IntervalIntegrable (fun θ ↦ Y₁ * Real.sin θ) volume θ₁ (Real.pi / 2) :=
      (continuous_const.mul Real.continuous_sin).intervalIntegrable θ₁ (Real.pi / 2)
    have hInt2 : IntervalIntegrable g volume θ₁ (Real.pi / 2) :=
      hInt_sin.congr fun θ hθ ↦ (hg_eq_on2 θ (Set.uIoc_subset_uIcc hθ)).symm
    have hsplit : ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ =
        (∫ θ in (0 : ℝ)..θ₁, g θ) + ∫ θ in θ₁..(Real.pi / 2), g θ :=
      (intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2).symm
    have hint1 : ∫ θ in (0 : ℝ)..θ₁, g θ = 0 := by
      have hcongr : ∫ θ in (0 : ℝ)..θ₁, g θ = ∫ _ in (0 : ℝ)..θ₁, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        refine h_ae_ne.mono fun θ hne hθ ↦ ?_
        rw [Set.uIoc_of_le hθ₁_nonneg] at hθ
        exact hg_zero_on θ hθ.1.le (lt_of_le_of_ne hθ.2 hne)
      rw [hcongr, intervalIntegral.integral_zero]
    have hint2 : ∫ θ in θ₁..(Real.pi / 2), g θ = Y₁ * Real.cos θ₁ := by
      have hcongr : ∫ θ in θ₁..(Real.pi / 2), g θ =
          ∫ θ in θ₁..(Real.pi / 2), Y₁ * Real.sin θ :=
        intervalIntegral.integral_congr hg_eq_on2
      have hderiv : ∀ θ ∈ Set.uIcc θ₁ (Real.pi / 2),
          HasDerivAt (fun t ↦ -Y₁ * Real.cos t) (Y₁ * Real.sin θ) θ := fun θ _ ↦ by
        convert (Real.hasDerivAt_cos θ).const_mul (-Y₁) using 1; ring
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt_sin,
        Real.cos_pi_div_two]
      ring
    change (4 / (Real.pi * X)) * ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ =
      Y₁ * psiKernel X₁ X
    rw [hsplit, hint1, zero_add, hint2, hcos_θ₁]
    unfold psiKernel
    ring

private theorem sqrt_sq_sub_sq_eq {X₁ X : ℝ} (hX : 0 < X) :
    Real.sqrt (X ^ 2 - X₁ ^ 2) = X * Real.sqrt (1 - (X₁ / X) ^ 2) := by
  have h : X ^ 2 - X₁ ^ 2 = X ^ 2 * (1 - (X₁ / X) ^ 2) := by
    have hX_ne : X ≠ 0 := hX.ne'
    field_simp
  rw [h, Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX.le]

/-- Derivative of the relay-with-threshold describing function $F_r(Y_1, X_1, X)$ with respect to
$X$ for $X > X_1 > 0$:
$\frac{d F_r(X)}{dX} = \frac{4 Y_1 (2 X_1^2 - X^2)}{\pi X^3 \sqrt{X^2 - X_1^2}}$. -/
theorem hasDerivAt_relayDF (Y₁ : ℝ) {X₁ X : ℝ} (hX₁ : 0 < X₁) (hX : X₁ < X) :
    HasDerivAt (relayDF Y₁ X₁)
      (4 * Y₁ * (2 * X₁ ^ 2 - X ^ 2) / (Real.pi * X ^ 3 * Real.sqrt (X ^ 2 - X₁ ^ 2))) X := by
  have hX_pos : 0 < X := lt_trans hX₁ hX
  have hdiff_pos : 0 < X ^ 2 - X₁ ^ 2 := by nlinarith
  have h_sq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * X) X := by
    have h0 := HasDerivAt.pow (hasDerivAt_id' X) 2
    convert h0 using 1
    ring
  have h_sub : HasDerivAt (fun y : ℝ ↦ y ^ 2 - X₁ ^ 2) (2 * X) X :=
    h_sq.sub_const (X₁ ^ 2)
  have h_sqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ 2 - X₁ ^ 2))
      ((2 * X) / (2 * Real.sqrt (X ^ 2 - X₁ ^ 2))) X :=
    HasDerivAt.sqrt h_sub hdiff_pos.ne'
  have h_quot : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ 2 - X₁ ^ 2) / y ^ 2)
      (((2 * X) / (2 * Real.sqrt (X ^ 2 - X₁ ^ 2)) * X ^ 2 -
        Real.sqrt (X ^ 2 - X₁ ^ 2) * (2 * X)) / (X ^ 2) ^ 2) X :=
    h_sqrt.div h_sq (pow_ne_zero 2 hX_pos.ne')
  let G : ℝ → ℝ := fun y ↦ (4 * Y₁ / Real.pi) * (Real.sqrt (y ^ 2 - X₁ ^ 2) / y ^ 2)
  have hG_raw : HasDerivAt G
      ((4 * Y₁ / Real.pi) *
        (((2 * X) / (2 * Real.sqrt (X ^ 2 - X₁ ^ 2)) * X ^ 2 -
          Real.sqrt (X ^ 2 - X₁ ^ 2) * (2 * X)) / (X ^ 2) ^ 2)) X :=
    h_quot.const_mul (4 * Y₁ / Real.pi)
  have hG : HasDerivAt G
      (4 * Y₁ * (2 * X₁ ^ 2 - X ^ 2) / (Real.pi * X ^ 3 * Real.sqrt (X ^ 2 - X₁ ^ 2))) X := by
    convert hG_raw using 1
    set S : ℝ := Real.sqrt (X ^ 2 - X₁ ^ 2)
    have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hdiff_pos).ne'
    have hS_sq : S ^ 2 = X ^ 2 - X₁ ^ 2 := Real.sq_sqrt hdiff_pos.le
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hX_ne : X ≠ 0 := hX_pos.ne'
    field_simp
    rw [hS_sq]
    ring
  apply hG.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hX] with y hy
  have hy_pos : 0 < y := lt_trans hX₁ hy
  rw [relayDF_of_ge Y₁ (le_of_lt hy)]
  unfold psiKernel G
  rw [sqrt_sq_sub_sq_eq hy_pos]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hy_ne : y ≠ 0 := hy_pos.ne'
  field_simp

theorem deriv_relayDF (Y₁ : ℝ) {X₁ X : ℝ} (hX₁ : 0 < X₁) (hX : X₁ < X) :
    deriv (relayDF Y₁ X₁) X =
      4 * Y₁ * (2 * X₁ ^ 2 - X ^ 2) / (Real.pi * X ^ 3 * Real.sqrt (X ^ 2 - X₁ ^ 2)) :=
  (hasDerivAt_relayDF Y₁ hX₁ hX).deriv

/-- For $Y_1 > 0$ and $X_1 > 0$, the right-hand derivative of the relay describing function tends
to $+\infty$ as $X \to X_1^+$ (vertical tangent at $X = X_1$). -/
theorem tendsto_deriv_relayDF_nhdsGT {Y₁ X₁ : ℝ} (hY₁ : 0 < Y₁) (hX₁ : 0 < X₁) :
    Tendsto (deriv (relayDF Y₁ X₁)) (nhdsWithin X₁ (Set.Ioi X₁)) atTop := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let f : ℝ → ℝ := fun X ↦ 4 * Y₁ * (2 * X₁ ^ 2 - X ^ 2) / (Real.pi * X ^ 3)
  have hf_cont : ContinuousAt f X₁ := by
    refine ((continuous_const.mul
      (continuous_const.sub (continuous_id.pow 2))).continuousAt).div
      ((continuous_const.mul (continuous_id.pow 3)).continuousAt) ?_
    positivity
  have hf_val : f X₁ = 4 * Y₁ / (Real.pi * X₁) := by
    dsimp only [f]
    have hX₁_ne : X₁ ≠ 0 := hX₁.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hf_pos : 0 < f X₁ := by
    rw [hf_val]
    positivity
  have hf_lim : Tendsto f (nhdsWithin X₁ (Set.Ioi X₁)) (nhds (f X₁)) :=
    hf_cont.tendsto.mono_left nhdsWithin_le_nhds
  let s : ℝ → ℝ := fun X ↦ Real.sqrt (X ^ 2 - X₁ ^ 2)
  have hs_cont : Continuous s :=
    Real.continuous_sqrt.comp ((continuous_id.pow 2).sub continuous_const)
  have hs_zero : s X₁ = 0 := by simp [s]
  have hs_lim : Tendsto s (nhdsWithin X₁ (Set.Ioi X₁)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · rw [← hs_zero]
      exact (hs_cont.tendsto X₁).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with X (hX : X₁ < X)
      exact Real.sqrt_pos.mpr (by nlinarith)
  have hinv_lim : Tendsto (fun X ↦ (s X)⁻¹) (nhdsWithin X₁ (Set.Ioi X₁)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hs_lim
  have hprod_lim : Tendsto (fun X ↦ f X * (s X)⁻¹) (nhdsWithin X₁ (Set.Ioi X₁)) atTop :=
    Filter.Tendsto.pos_mul_atTop hf_pos hf_lim hinv_lim
  refine hprod_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with X (hX : X₁ < X)
  rw [deriv_relayDF Y₁ hX₁ hX]; dsimp only [f, s]; ring

/-- Amplitude $X_r^* = \sqrt{2} X_1$ at which the relay describing function attains its maximum. -/
noncomputable def relayPeakAmp (X₁ : ℝ) : ℝ :=
  Real.sqrt 2 * X₁

theorem relayPeakAmp_def (X₁ : ℝ) :
    relayPeakAmp X₁ = Real.sqrt 2 * X₁ := by rfl

/-- Maximum value $F_r^* = \frac{2 Y_1}{\pi X_1}$ of the relay describing function. -/
noncomputable def relayPeakVal (Y₁ X₁ : ℝ) : ℝ :=
  2 * Y₁ / (Real.pi * X₁)

theorem relayPeakVal_def (Y₁ X₁ : ℝ) :
    relayPeakVal Y₁ X₁ = 2 * Y₁ / (Real.pi * X₁) := by rfl

theorem lt_relayPeakAmp {X₁ : ℝ} (hX₁ : 0 < X₁) : X₁ < relayPeakAmp X₁ := by
  unfold relayPeakAmp
  have hsqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- Evaluation of the relay describing function at the peak amplitude $X_r^* = \sqrt{2} X_1$ gives
$F_r(X_r^*) = F_r^* = \frac{2 Y_1}{\pi X_1}$. -/
@[simp, grind =]
theorem relayDF_relayPeakAmp (Y₁ : ℝ) {X₁ : ℝ} (hX₁ : 0 < X₁) :
    relayDF Y₁ X₁ (relayPeakAmp X₁) = relayPeakVal Y₁ X₁ := by
  rw [relayDF_of_ge Y₁ (lt_relayPeakAmp hX₁).le]
  unfold psiKernel relayPeakAmp relayPeakVal
  have hX₁_ne : X₁ ≠ 0 := hX₁.ne'
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_ratio : X₁ / (Real.sqrt 2 * X₁) = 1 / Real.sqrt 2 := by field_simp
  have h_rad : 1 - (X₁ / (Real.sqrt 2 * X₁)) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    rw [h_ratio]; field_simp; nlinarith [hsqrt2_sq]
  rw [h_rad, Real.sqrt_sq (by positivity)]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; rw [hsqrt2_sq]; ring

/-- The derivative of the relay describing function vanishes at the peak amplitude
$X_r^* = \sqrt{2} X_1$. -/
@[simp, grind =]
theorem deriv_relayDF_relayPeakAmp (Y₁ : ℝ) {X₁ : ℝ} (hX₁ : 0 < X₁) :
    deriv (relayDF Y₁ X₁) (relayPeakAmp X₁) = 0 := by
  rw [deriv_relayDF Y₁ hX₁ (lt_relayPeakAmp hX₁)]
  unfold relayPeakAmp
  have h_num : 2 * X₁ ^ 2 - (Real.sqrt 2 * X₁) ^ 2 = 0 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), sub_self]
  rw [h_num, mul_zero, zero_div]

/-- For $Y_1 > 0$ and $X_1 < X < \sqrt{2} X_1$, the derivative of the relay describing function is
strictly positive. -/
theorem deriv_relayDF_pos {Y₁ X₁ X : ℝ} (hY₁ : 0 < Y₁) (hX₁ : 0 < X₁)
    (h1 : X₁ < X) (h2 : X < relayPeakAmp X₁) :
    0 < deriv (relayDF Y₁ X₁) X := by
  rw [deriv_relayDF Y₁ hX₁ h1]
  unfold relayPeakAmp at h2
  have hX_pos : 0 < X := lt_trans hX₁ h1
  have hsqrt_pos : 0 < Real.sqrt (X ^ 2 - X₁ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have h_peak_sq : X ^ 2 < (Real.sqrt 2 * X₁) ^ 2 := by nlinarith
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at h_peak_sq
  have hnum_pos : 0 < 2 * X₁ ^ 2 - X ^ 2 := sub_pos.mpr h_peak_sq
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  positivity

/-- For $Y_1 > 0$, $X_1 > 0$, and $X > \sqrt{2} X_1$, the derivative of the relay describing
function is strictly negative. -/
theorem deriv_relayDF_neg {Y₁ X₁ X : ℝ} (hY₁ : 0 < Y₁) (hX₁ : 0 < X₁)
    (h : relayPeakAmp X₁ < X) :
    deriv (relayDF Y₁ X₁) X < 0 := by
  have h1 : X₁ < X := lt_trans (lt_relayPeakAmp hX₁) h
  rw [deriv_relayDF Y₁ hX₁ h1]
  unfold relayPeakAmp at h
  have hX_pos : 0 < X := lt_trans hX₁ h1
  have hsqrt_pos : 0 < Real.sqrt (X ^ 2 - X₁ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hpeak_pos : 0 < Real.sqrt 2 * X₁ := mul_pos (Real.sqrt_pos.mpr two_pos) hX₁
  have h_peak_sq : (Real.sqrt 2 * X₁) ^ 2 < X ^ 2 := by nlinarith
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at h_peak_sq
  have hnum_neg : 4 * Y₁ * (2 * X₁ ^ 2 - X ^ 2) < 0 := by nlinarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  exact div_neg_of_neg_of_pos hnum_neg (by positivity)

/-- Global maximum bound for the relay describing function: for $Y_1 \ge 0$ and $X_1 > 0$,
$F_r(Y_1, X_1, X) \le F_r^* = \frac{2 Y_1}{\pi X_1}$ for all $X \in \mathbb{R}$. -/
theorem relayDF_le_relayPeakVal {Y₁ X₁ : ℝ} (hY₁ : 0 ≤ Y₁) (hX₁ : 0 < X₁) (X : ℝ) :
    relayDF Y₁ X₁ X ≤ relayPeakVal Y₁ X₁ := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  by_cases hlt : X < X₁
  · rw [relayDF_of_lt Y₁ hlt]; unfold relayPeakVal; positivity
  · have hge : X₁ ≤ X := not_lt.mp hlt
    have hX_pos : 0 < X := lt_of_lt_of_le hX₁ hge
    rw [relayDF_of_ge Y₁ hge]
    unfold psiKernel relayPeakVal
    set u : ℝ := X₁ / X
    set v : ℝ := Real.sqrt (1 - u ^ 2)
    have hu_le : u ≤ 1 := (div_le_one hX_pos).mpr hge
    have hu_pos : 0 < u := div_pos hX₁ hX_pos
    have hv_sq : v ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith)
    have huv_le : 2 * u * v ≤ 1 := by nlinarith [sq_nonneg (u - v), hv_sq]
    have h_factor : Y₁ * ((4 / (Real.pi * X)) * v) =
        (2 * Y₁ / (Real.pi * X₁)) * (2 * u * v) := by
      dsimp only [u]
      have hX_ne : X ≠ 0 := hX_pos.ne'
      have hX₁_ne : X₁ ≠ 0 := hX₁.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp; ring
    rw [h_factor]
    nlinarith [div_nonneg (mul_nonneg zero_le_two hY₁) (mul_pos hpi_pos hX₁).le]

/-- For $Y_1 \ge 0$ and $X_1 > 0$, the relay describing function is non-negative for all $X$. -/
theorem relayDF_nonneg {Y₁ X₁ : ℝ} (hY₁ : 0 ≤ Y₁) (hX₁ : 0 < X₁) (X : ℝ) :
    0 ≤ relayDF Y₁ X₁ X := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  by_cases hlt : X < X₁
  · rw [relayDF_of_lt Y₁ hlt]
  · have hge : X₁ ≤ X := not_lt.mp hlt
    have hX_pos : 0 < X := lt_of_lt_of_le hX₁ hge
    rw [relayDF_of_ge Y₁ hge]
    unfold psiKernel
    exact mul_nonneg hY₁ (mul_nonneg
      (div_nonneg (by norm_num) (mul_pos hpi_pos hX_pos).le)
      (Real.sqrt_nonneg _))

private theorem continuous_if_lt_zero {g : ℝ → ℝ} {X₁ : ℝ}
    (hg_zero : g X₁ = 0) (hg_cont : ∀ x ≥ X₁, ContinuousAt g x) :
    Continuous (fun x ↦ if x < X₁ then (0 : ℝ) else g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x X₁ with hlt | rfl | hgt
  · have h_ev : (fun y ↦ if y < X₁ then (0 : ℝ) else g y) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with y (hy : y < X₁)
      split_ifs; rfl
    exact continuousAt_const.congr h_ev.symm
  · have hval : (if x < x then (0 : ℝ) else g x) = 0 := by
      split_ifs with h <;> [rfl; exact hg_zero]
    rw [ContinuousAt, hval]
    have h_abs : Tendsto (fun y ↦ |if y < x then (0 : ℝ) else g y|) (nhds x) (nhds 0) := by
      have hg_abs : Tendsto (fun y ↦ |g y|) (nhds x) (nhds 0) := by
        simpa [hg_zero] using (hg_cont x le_rfl).norm.tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_abs
        (fun y ↦ abs_nonneg _) (fun y ↦ ?_)
      split_ifs <;> [simp; exact le_rfl]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr h_abs
  · have h_ev : (fun y ↦ if y < X₁ then (0 : ℝ) else g y) =ᶠ[nhds x] g := by
      filter_upwards [Ioi_mem_nhds hgt] with y (hy : X₁ < y)
      split_ifs with h <;> [linarith; rfl]
    exact (hg_cont x (le_of_lt hgt)).congr h_ev.symm

/-- The relay-with-threshold describing function $F_r(Y_1, X_1, \cdot)$ is continuous on all of
$\mathbb{R}$ for $X_1 > 0$. -/
theorem continuous_relayDF (Y₁ : ℝ) {X₁ : ℝ} (hX₁ : 0 < X₁) :
    Continuous (relayDF Y₁ X₁) := by
  unfold relayDF
  apply continuous_if_lt_zero
  · rw [psiKernel_self, mul_zero]
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hX₁ hx
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    unfold psiKernel
    refine continuousAt_const.mul ((continuousAt_const.div
      (continuousAt_const.mul continuousAt_id) (mul_pos hpi_pos hx_pos).ne').mul ?_)
    have h_rad : ContinuousAt (fun y : ℝ ↦ 1 - (X₁ / y) ^ 2) x :=
      continuousAt_const.sub ((continuousAt_const.div continuousAt_id hx_pos.ne').pow 2)
    exact (Real.continuous_sqrt.continuousAt).comp h_rad

/-- Asymptotic decay of the relay describing function:
$\lim_{X \to \infty} F_r(Y_1, X_1, X) = 0$. -/
theorem tendsto_relayDF_atTop (Y₁ X₁ : ℝ) :
    Tendsto (relayDF Y₁ X₁) atTop (nhds 0) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let B : ℝ → ℝ := fun X ↦ (4 * |Y₁| / Real.pi) * (1 / X)
  have hB_lim : Tendsto B atTop (nhds 0) := by
    have h_inv : Tendsto (fun X : ℝ ↦ 1 / X) atTop (nhds 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero
    simpa [B] using h_inv.const_mul (4 * |Y₁| / Real.pi)
  have h_abs : Tendsto (fun X ↦ |relayDF Y₁ X₁ X|) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_lim
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    unfold relayDF psiKernel
    split_ifs with hlt
    · rw [abs_zero]
      dsimp only [B]
      positivity
    · have hsqrt_le : Real.sqrt (1 - (X₁ / X) ^ 2) ≤ 1 :=
        Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg _))
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (mul_pos hpi_pos hX), abs_of_nonneg (Real.sqrt_nonneg _)]
      calc |Y₁| * (4 / (Real.pi * X) * Real.sqrt (1 - (X₁ / X) ^ 2))
        _ ≤ |Y₁| * (4 / (Real.pi * X) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (abs_nonneg Y₁)
        _ = B X := by dsimp only [B]; ring
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h_abs

/-! ### Ideal Origin Relay and Origin-Discontinuous Nonlinearity -/

/-- Ideal odd relay nonlinearity at the origin ($X_1 = 0$) with jump amplitude $Y_0$:
$Y_0$ for $x > 0$, $-Y_0$ for $x < 0$, and $0$ at $x = 0$. -/
noncomputable def originRelayNonlinearity (Y₀ x : ℝ) : ℝ :=
  if x > 0 then Y₀ else if x < 0 then -Y₀ else 0

theorem originRelayNonlinearity_def (Y₀ x : ℝ) :
    originRelayNonlinearity Y₀ x =
      if x > 0 then Y₀ else if x < 0 then -Y₀ else 0 := by rfl

@[simp, grind =]
theorem originRelayNonlinearity_zero_left (x : ℝ) :
    originRelayNonlinearity 0 x = 0 := by
  unfold originRelayNonlinearity; split_ifs <;> ring

@[simp, grind =]
theorem originRelayNonlinearity_of_pos (Y₀ : ℝ) {x : ℝ} (hx : 0 < x) :
    originRelayNonlinearity Y₀ x = Y₀ := by
  unfold originRelayNonlinearity; split_ifs with h <;> [rfl; linarith]

@[simp, grind =]
theorem originRelayNonlinearity_of_neg (Y₀ : ℝ) {x : ℝ} (hx : x < 0) :
    originRelayNonlinearity Y₀ x = -Y₀ := by
  unfold originRelayNonlinearity; split_ifs with h1 <;> [linarith; rfl]

@[simp, grind =]
theorem originRelayNonlinearity_zero (Y₀ : ℝ) :
    originRelayNonlinearity Y₀ 0 = 0 := by
  simp [originRelayNonlinearity]

/-- `originRelayNonlinearity Y₀` is an odd static nonlinearity. -/
theorem originRelayNonlinearity_odd (Y₀ : ℝ) :
    IsSymmetricNonlinearity (originRelayNonlinearity Y₀) := by
  rw [isSymmetricNonlinearity_iff]
  intro x; unfold originRelayNonlinearity; split_ifs <;> linarith

private theorem originRelayNonlinearity_ae_eq (Y₀ : ℝ) {X : ℝ} (hX : 0 < X) :
    ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (Real.pi / 2) →
      originRelayNonlinearity Y₀ (X * Real.sin θ) * Real.sin θ = Y₀ * Real.sin θ := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h_ae : ∀ᵐ θ ∂volume, θ ≠ (0 : ℝ) := by rw [ae_iff]; simp
  refine h_ae.mono fun θ _ hθ ↦ ?_
  rw [Set.uIoc_of_le (by linarith)] at hθ
  have hXsin : 0 < X * Real.sin θ :=
    mul_pos hX (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2]))
  rw [originRelayNonlinearity_of_pos Y₀ hXsin]

/-- Interval integrability of the ideal origin-relay describing-function integrand on
$[0, \pi/2]$ for $X > 0$. -/
theorem intervalIntegrable_originRelayNonlinearity (Y₀ : ℝ) {X : ℝ} (hX : 0 < X) :
    IntervalIntegrable (fun θ ↦ originRelayNonlinearity Y₀ (X * Real.sin θ) * Real.sin θ)
      volume 0 (Real.pi / 2) := by
  have hInt_sin : IntervalIntegrable (fun θ ↦ Y₀ * Real.sin θ) volume 0 (Real.pi / 2) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable 0 (Real.pi / 2)
  exact hInt_sin.congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mpr
    ((originRelayNonlinearity_ae_eq Y₀ hX).mono fun _ h hm ↦ (h hm).symm))

/-- Exact quarter-period describing function of the ideal origin relay:
$F(X) = \frac{4 Y_0}{\pi X}$ for $X > 0$. -/
theorem describingFunction_originRelayNonlinearity (Y₀ : ℝ) {X : ℝ} (hX : 0 < X) :
    describingFunction (originRelayNonlinearity Y₀) X = 4 * Y₀ / (Real.pi * X) := by
  rw [describingFunction_def]
  have hcongr :
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        originRelayNonlinearity Y₀ (X * Real.sin θ) * Real.sin θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Y₀ * Real.sin θ :=
    intervalIntegral.integral_congr_ae (originRelayNonlinearity_ae_eq Y₀ hX)
  have hInt1 : IntervalIntegrable (fun θ ↦ Y₀ * Real.sin θ) volume 0 (Real.pi / 2) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable 0 (Real.pi / 2)
  have hint_sin : ∫ θ in (0 : ℝ)..(Real.pi / 2), Y₀ * Real.sin θ = Y₀ := by
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t ↦ -Y₀ * Real.cos t) (Y₀ * Real.sin θ) θ := fun θ _ ↦ by
      convert (Real.hasDerivAt_cos θ).const_mul (-Y₀) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt1,
      Real.cos_pi_div_two, Real.cos_zero]; ring
  rw [hcongr, hint_sin]
  ring

/-- Odd nonlinearity with a discontinuity of amplitude $Y_0$ at $x = 0$ and slope $m_0$:
$y(x) = Y_0 + m_0 x$ for $x > 0$, $-Y_0 + m_0 x$ for $x < 0$, and $0$ at $x = 0$. -/
noncomputable def originDiscontinuousNonlinearity (Y₀ m₀ x : ℝ) : ℝ :=
  if x > 0 then Y₀ + m₀ * x else if x < 0 then -Y₀ + m₀ * x else 0

theorem originDiscontinuousNonlinearity_def (Y₀ m₀ x : ℝ) :
    originDiscontinuousNonlinearity Y₀ m₀ x =
      if x > 0 then Y₀ + m₀ * x else if x < 0 then -Y₀ + m₀ * x else 0 := by rfl

theorem originDiscontinuousNonlinearity_eq_add (Y₀ m₀ x : ℝ) :
    originDiscontinuousNonlinearity Y₀ m₀ x = originRelayNonlinearity Y₀ x + m₀ * x := by
  unfold originDiscontinuousNonlinearity originRelayNonlinearity
  split_ifs with h1 h2
  · rfl
  · rfl
  · have hx : x = 0 := by linarith
    rw [hx]; ring

/-- `originDiscontinuousNonlinearity` is an odd static nonlinearity. -/
theorem originDiscontinuousNonlinearity_odd (Y₀ m₀ : ℝ) :
    IsSymmetricNonlinearity (originDiscontinuousNonlinearity Y₀ m₀) := by
  rw [isSymmetricNonlinearity_iff]; intro x; unfold originDiscontinuousNonlinearity
  split_ifs <;> linarith

/-- Exact quarter-period describing function of `originDiscontinuousNonlinearity Y₀ m₀` for $X > 0$:
$F(X) = \frac{4 Y_0}{\pi X} + m_0$. -/
theorem describingFunction_originDiscontinuousNonlinearity (Y₀ m₀ : ℝ) {X : ℝ} (hX : 0 < X) :
    describingFunction (originDiscontinuousNonlinearity Y₀ m₀) X =
      4 * Y₀ / (Real.pi * X) + m₀ := by
  have hfun : originDiscontinuousNonlinearity Y₀ m₀ =
      fun x ↦ originRelayNonlinearity Y₀ x + m₀ * x :=
    funext (originDiscontinuousNonlinearity_eq_add Y₀ m₀)
  have hInt_lin : IntervalIntegrable (fun θ ↦ m₀ * (X * Real.sin θ) * Real.sin θ)
      volume 0 (Real.pi / 2) :=
    (((continuous_const.mul (continuous_const.mul Real.continuous_sin)).mul
      Real.continuous_sin)).intervalIntegrable 0 (Real.pi / 2)
  rw [hfun, describingFunction_add X (intervalIntegrable_originRelayNonlinearity Y₀ hX) hInt_lin,
    describingFunction_originRelayNonlinearity Y₀ hX, describingFunction_linear m₀ hX.ne']

/-- First-harmonic amplitude limit at an origin discontinuity: when $y(x)$ has jump amplitude $Y_0$
at $x = 0$, the fundamental harmonic amplitude $X\,F(X)$ tends to $\frac{4 Y_0}{\pi}$ as
$X \to 0^+$. -/
theorem tendsto_firstHarmonic_originDiscontinuous_nhdsGT (Y₀ m₀ : ℝ) :
    Tendsto (fun X ↦ X * describingFunction (originDiscontinuousNonlinearity Y₀ m₀) X)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Y₀ / Real.pi)) := by
  have h_cont : Continuous (fun X : ℝ ↦ 4 * Y₀ / Real.pi + m₀ * X) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have h_lim : Tendsto (fun X : ℝ ↦ 4 * Y₀ / Real.pi + m₀ * X)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Y₀ / Real.pi)) := by
    simpa using (h_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine h_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with X (hX : 0 < X)
  rw [describingFunction_originDiscontinuousNonlinearity Y₀ m₀ hX]
  have hX_ne : X ≠ 0 := hX.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Divergence at an origin discontinuity: when $Y_0 > 0$, the describing function $F(X)$ tends to
$+\infty$ as $X \to 0^+$. -/
theorem tendsto_describingFunction_originDiscontinuous_nhdsGT {Y₀ : ℝ} (hY₀ : 0 < Y₀) (m₀ : ℝ) :
    Tendsto (describingFunction (originDiscontinuousNonlinearity Y₀ m₀))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hc_pos : 0 < 4 * Y₀ / Real.pi := div_pos (by linarith) Real.pi_pos
  have h_inv : Tendsto (fun X : ℝ ↦ (4 * Y₀ / Real.pi) * X⁻¹ + m₀)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hc_pos).atTop_add (tendsto_const_nhds (x := m₀))
  refine h_inv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with X (hX : 0 < X)
  rw [describingFunction_originDiscontinuousNonlinearity Y₀ m₀ hX]; ring

end Papers.arxiv_2602_08435
