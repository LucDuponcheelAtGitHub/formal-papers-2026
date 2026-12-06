module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, "Non-Hydrodynamic
   Solutions to the linear Density-dependent BGK equation", arXiv:2601.15259v1,
   https://arxiv.org/abs/2601.15259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15259.LaplaceSolution

/-!
# Exponential Quotients $Q_1, Q_2$ and Asymptotics of $W_1, W_2$

Exponentially weighted quotients $Q_1, Q_2$ and branches $Q_j^\pm$, sharp horizontal-strip and
off-real-axis asymptotic expansions of $W_1, W_2$, and explicit counterexamples refuting the
subleading order remarks in `arXiv:2601.15259v1` eq. 451.

## Main declarations

* `Papers.arxiv_2601_15259.bgkQ1BranchPos`, `Papers.arxiv_2601_15259.bgkQ2BranchPos`,
  `Papers.arxiv_2601_15259.bgkQ1BranchNeg`, `Papers.arxiv_2601_15259.bgkQ2BranchNeg`,
  `Papers.arxiv_2601_15259.bgkQ1`, `Papers.arxiv_2601_15259.bgkQ2`,
  `Papers.arxiv_2601_15259.norm_bgkQ_exp_factor`: exponentially weighted quotients
  $Q_j, Q_j^\pm$.
* `Papers.arxiv_2601_15259.isBigO_bgkW1BranchPos_strip`,
  `Papers.arxiv_2601_15259.isBigO_bgkW2BranchPos_strip`,
  `Papers.arxiv_2601_15259.isBigO_bgkW1_add`, `Papers.arxiv_2601_15259.isBigO_bgkW2_add`,
  `Papers.arxiv_2601_15259.not_isBigO_bgkW1_add_inv_pow_four`,
  `Papers.arxiv_2601_15259.not_isBigO_bgkW2_add_inv_pow_three`: strip and off-real-axis
  asymptotics of $W_1, W_2$ and sharp subleading counterexamples.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 4.2
  (`\label{asympW}`, lines 449--463).

## Formalization Notes

* **Subleading asymptotic orders (`arXiv:2601.15259v1`, Section 4.2, eq. 451)**: eq. 451 writes
  $W_1(\zeta) \sim -(\mathrm{i}|k_0|\tau)^{-1}\zeta^{-2} + \mathcal{O}(\zeta^{-4})$ and
  $W_2(\zeta) \sim -(\mathrm{i}|k_0|\tau)^{-1}\zeta^{-1} + \mathcal{O}(\zeta^{-3})$. In fact,
  with $\beta = \tau|k_0| > 0$, $\zeta^3(W_1(\zeta) + (\mathrm{i}\beta\zeta^2)^{-1}) \to
  -\beta^{-2} \neq 0$ and $\zeta^2(W_2(\zeta) + (\mathrm{i}\beta\zeta)^{-1}) \to
  -\beta^{-2} \neq 0$ along $\zeta = x + \mathrm{i}$ ($x \to +\infty$), so the sharp error
  orders are $\mathcal{O}(\zeta^{-3})$ and $\mathcal{O}(\zeta^{-2})$ respectively (proved in
  `not_isBigO_bgkW1_add_inv_pow_four` and `not_isBigO_bgkW2_add_inv_pow_three`).
* **Missing $\tau$ in exponential modulus (`arXiv:2601.15259v1`, Section 4.2, eq. 460)**: eq. 460
  writes $|Q_i(\zeta)| \sim |W_j(\zeta)| \exp((k\,\mathrm{Im}\,\zeta - 1)t/\tau)$ (also writing
  $Q_i$ for $Q_j$ in eq. 456 and eq. 460), omitting the factor $\tau$ multiplying
  $|k_0|\,\mathrm{Im}\,\zeta$ in eq. 456; the exact modulus factor is
  $\exp((\tau |k_0|\,\mathrm{Im}\,\zeta - 1)t/\tau)$ (`norm_bgkQ_exp_factor`).
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2601_15259

/-! ### 1. Exponential Quotients $Q_1, Q_2$, Branches $Q_j^\pm$, and Modulus Identities -/

/-- Upper-half-plane branch $Q_1^+(r, \tau, t, \zeta) =
W_1^+(\tau r, \zeta)\exp(-(\tau r \zeta \mathrm{i} + 1) t / \tau)$. -/
def bgkQ1BranchPos (r τ t : ℝ) (ζ : ℂ) : ℂ :=
  bgkW1BranchPos (τ * r) ζ *
    Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ))
theorem bgkQ1BranchPos_def : bgkQ1BranchPos = fun (r τ t : ℝ) (ζ : ℂ) ↦
    bgkW1BranchPos (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) := (rfl)
theorem bgkQ1BranchPos_apply (r τ t : ℝ) (ζ : ℂ) :
    bgkQ1BranchPos r τ t ζ = bgkW1BranchPos (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) := (rfl)

/-- Upper-half-plane branch $Q_2^+(r, \tau, t, \zeta) =
W_2^+(\tau r, \zeta)\exp(-(\tau r \zeta \mathrm{i} + 1) t / \tau)$. -/
def bgkQ2BranchPos (r τ t : ℝ) (ζ : ℂ) : ℂ :=
  bgkW2BranchPos (τ * r) ζ *
    Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ))
theorem bgkQ2BranchPos_def : bgkQ2BranchPos = fun (r τ t : ℝ) (ζ : ℂ) ↦
    bgkW2BranchPos (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) := (rfl)
theorem bgkQ2BranchPos_apply (r τ t : ℝ) (ζ : ℂ) :
    bgkQ2BranchPos r τ t ζ = bgkW2BranchPos (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) := (rfl)

/-- Lower-half-plane branch $Q_1^-(r, \tau, t, \zeta) =
W_1^-(\tau r, \zeta)\exp(-(\tau r \zeta \mathrm{i} + 1) t / \tau)$. -/
def bgkQ1BranchNeg (r τ t : ℝ) (ζ : ℂ) : ℂ :=
  bgkW1BranchNeg (τ * r) ζ *
    Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ))
theorem bgkQ1BranchNeg_def : bgkQ1BranchNeg = fun (r τ t : ℝ) (ζ : ℂ) ↦
    bgkW1BranchNeg (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) := (rfl)
theorem bgkQ1BranchNeg_apply (r τ t : ℝ) (ζ : ℂ) :
    bgkQ1BranchNeg r τ t ζ = bgkW1BranchNeg (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) := (rfl)

/-- Lower-half-plane branch $Q_2^-(r, \tau, t, \zeta) =
W_2^-(\tau r, \zeta)\exp(-(\tau r \zeta \mathrm{i} + 1) t / \tau)$. -/
def bgkQ2BranchNeg (r τ t : ℝ) (ζ : ℂ) : ℂ :=
  bgkW2BranchNeg (τ * r) ζ *
    Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ))
theorem bgkQ2BranchNeg_def : bgkQ2BranchNeg = fun (r τ t : ℝ) (ζ : ℂ) ↦
    bgkW2BranchNeg (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) := (rfl)
theorem bgkQ2BranchNeg_apply (r τ t : ℝ) (ζ : ℂ) :
    bgkQ2BranchNeg r τ t ζ = bgkW2BranchNeg (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) := (rfl)

/-- Principal exponential quotient $Q_1(r, \tau, t, \zeta) =
W_1(\tau r, \zeta)\exp(-(\tau r \zeta \mathrm{i} + 1) t / \tau)$. -/
def bgkQ1 (r τ t : ℝ) (ζ : ℂ) : ℂ :=
  bgkW1 (τ * r) ζ *
    Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ))
theorem bgkQ1_def : bgkQ1 = fun (r τ t : ℝ) (ζ : ℂ) ↦
    bgkW1 (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) := (rfl)
theorem bgkQ1_apply (r τ t : ℝ) (ζ : ℂ) :
    bgkQ1 r τ t ζ = bgkW1 (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) := (rfl)

/-- Principal exponential quotient $Q_2(r, \tau, t, \zeta) =
W_2(\tau r, \zeta)\exp(-(\tau r \zeta \mathrm{i} + 1) t / \tau)$. -/
def bgkQ2 (r τ t : ℝ) (ζ : ℂ) : ℂ :=
  bgkW2 (τ * r) ζ *
    Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ))
theorem bgkQ2_def : bgkQ2 = fun (r τ t : ℝ) (ζ : ℂ) ↦
    bgkW2 (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) := (rfl)
theorem bgkQ2_apply (r τ t : ℝ) (ζ : ℂ) :
    bgkQ2 r τ t ζ = bgkW2 (τ * r) ζ *
      Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ)) := (rfl)

@[simp] theorem bgkQ1_of_im_pos (r τ t : ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    bgkQ1 r τ t ζ = bgkQ1BranchPos r τ t ζ := by
  rw [bgkQ1_apply, bgkQ1BranchPos_apply, bgkW1_of_im_pos _ hζ]

@[simp] theorem bgkQ2_of_im_pos (r τ t : ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    bgkQ2 r τ t ζ = bgkQ2BranchPos r τ t ζ := by
  rw [bgkQ2_apply, bgkQ2BranchPos_apply, bgkW2_of_im_pos _ hζ]

@[simp] theorem bgkQ1_of_im_neg (r τ t : ℝ) {ζ : ℂ} (hζ : ζ.im < 0) :
    bgkQ1 r τ t ζ = bgkQ1BranchNeg r τ t ζ := by
  rw [bgkQ1_apply, bgkQ1BranchNeg_apply, bgkW1_of_im_neg _ hζ]

@[simp] theorem bgkQ2_of_im_neg (r τ t : ℝ) {ζ : ℂ} (hζ : ζ.im < 0) :
    bgkQ2 r τ t ζ = bgkQ2BranchNeg r τ t ζ := by
  rw [bgkQ2_apply, bgkQ2BranchNeg_apply, bgkW2_of_im_neg _ hζ]

/-- Exact modulus of the exponential factor in $Q_j$, correcting the missing $\tau$ factor in
`arXiv:2601.15259v1` eq. 460. -/
theorem norm_bgkQ_exp_factor (r τ t : ℝ) (ζ : ℂ) :
    ‖Complex.exp (-(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ))‖ =
      Real.exp ((τ * r * ζ.im - 1) * t / τ) := by
  rw [Complex.norm_exp]; congr 1
  by_cases hτ : τ = 0
  · subst hτ; simp
  · have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
    rw [show -(((τ * r : ℝ) : ℂ) * ζ * Complex.I + 1) * (t : ℂ) / (τ : ℂ) =
      (((τ * r * ζ.im - 1) * t / τ : ℝ) : ℂ) +
        (((-(τ * r * ζ.re * t / τ) : ℝ) : ℂ) * Complex.I) by
      push_cast; field_simp [hτc]
      apply Complex.ext <;> simp <;> ring]
    simp

theorem norm_bgkQ1BranchPos_eq (r τ t : ℝ) (ζ : ℂ) :
    ‖bgkQ1BranchPos r τ t ζ‖ =
      ‖bgkW1BranchPos (τ * r) ζ‖ * Real.exp ((τ * r * ζ.im - 1) * t / τ) := by
  rw [bgkQ1BranchPos_apply, norm_mul, norm_bgkQ_exp_factor]

theorem norm_bgkQ2BranchPos_eq (r τ t : ℝ) (ζ : ℂ) :
    ‖bgkQ2BranchPos r τ t ζ‖ =
      ‖bgkW2BranchPos (τ * r) ζ‖ * Real.exp ((τ * r * ζ.im - 1) * t / τ) := by
  rw [bgkQ2BranchPos_apply, norm_mul, norm_bgkQ_exp_factor]

theorem norm_bgkQ1_eq (r τ t : ℝ) (ζ : ℂ) :
    ‖bgkQ1 r τ t ζ‖ = ‖bgkW1 (τ * r) ζ‖ * Real.exp ((τ * r * ζ.im - 1) * t / τ) := by
  rw [bgkQ1_apply, norm_mul, norm_bgkQ_exp_factor]

theorem norm_bgkQ2_eq (r τ t : ℝ) (ζ : ℂ) :
    ‖bgkQ2 r τ t ζ‖ = ‖bgkW2 (τ * r) ζ‖ * Real.exp ((τ * r * ζ.im - 1) * t / τ) := by
  rw [bgkQ2_apply, norm_mul, norm_bgkQ_exp_factor]

/-! ### 2. Asymptotics of $W_1, W_2$ and Sharp Subleading-Order Counterexamples -/

private lemma bgkW_denom_lower {β C₀ : ℝ} (hβ : 0 < β) (hC₀ : 0 ≤ C₀) {ζ Z : ℂ}
    (hζR : 2 * C₀ / β ≤ ‖ζ‖) (hζ0 : ζ ≠ 0) (hZ : ‖Z‖ ≤ C₀ * ‖ζ‖⁻¹) :
    β / 2 ≤ ‖Complex.I * (β : ℂ) - Z‖ := by
  have h1 : ‖Complex.I * (β : ℂ)‖ = β := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
  have hZ_half : ‖Z‖ ≤ β / 2 := by
    refine hZ.trans ?_
    rcases eq_or_lt_of_le hC₀ with rfl | hCpos
    · simp; linarith
    · rw [← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.mpr hζ0)]
      have hmul := mul_le_mul_of_nonneg_left hζR hβ.le
      rw [mul_div_cancel₀ _ hβ.ne'] at hmul; linarith
  linarith [norm_sub_norm_le (Complex.I * (β : ℂ)) Z]

private lemma bgkW1_quotient_bound {β C₀ C₁ C₂ : ℝ} (hβ : 0 < β) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {ζ Z : ℂ} (hζ0 : ζ ≠ 0) (hζ1 : 1 ≤ ‖ζ‖)
    (hζR : 2 * C₀ / β ≤ ‖ζ‖) (hZ0 : ‖Z‖ ≤ C₀ * ‖ζ‖⁻¹)
    (hZ1 : ‖Z + 1 / ζ‖ ≤ C₁ * ‖ζ‖⁻¹ ^ 3)
    (hZ2 : ‖Z + 1 / ζ + 1 / ζ ^ 3‖ ≤ C₂ * ‖ζ‖⁻¹ ^ 5) :
    ‖(ζ * Z + 1) / (Complex.I * (β : ℂ) - Z)‖ ≤ (2 * C₁ / β) * ‖ζ‖⁻¹ ^ 2 ∧
    ‖(ζ * Z + 1) / (Complex.I * (β : ℂ) - Z) + 1 / (Complex.I * (β : ℂ) * ζ ^ 2)‖ ≤
      (2 * (β * C₂ + C₀) / β ^ 2) * ‖ζ‖⁻¹ ^ 3 ∧
    ‖(ζ * Z + 1) / (Complex.I * (β : ℂ) - Z) + 1 / (Complex.I * (β : ℂ) * ζ ^ 2) +
        1 / ((β : ℂ) ^ 2 * ζ ^ 3)‖ ≤
      (2 * (β ^ 2 * C₂ + β * C₁ + C₀) / β ^ 3) * ‖ζ‖⁻¹ ^ 4 := by
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  have hinv_le : ‖ζ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hζ1
  have hden : β / 2 ≤ ‖Complex.I * (β : ℂ) - Z‖ := bgkW_denom_lower hβ hC₀ hζR hζ0 hZ0
  have hden_ne : Complex.I * (β : ℂ) - Z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hIβ : Complex.I * (β : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hβc
  have hnorm_Iβ : ‖Complex.I * (β : ℂ)‖ = β := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
  have hζZ1 : ‖ζ * Z + 1‖ ≤ C₁ * ‖ζ‖⁻¹ ^ 2 := by
    rw [show ζ * Z + 1 = ζ * (Z + 1 / ζ) by field_simp [hζ0], norm_mul]
    calc ‖ζ‖ * ‖Z + 1 / ζ‖ ≤ ‖ζ‖ * (C₁ * ‖ζ‖⁻¹ ^ 3) := by gcongr
      _ = C₁ * ‖ζ‖⁻¹ ^ 2 := by simp only [inv_pow]; field_simp [hζn.ne']
  have hζZ3 : ‖ζ ^ 3 * (Z + 1 / ζ + 1 / ζ ^ 3)‖ ≤ C₂ * ‖ζ‖⁻¹ ^ 2 := by
    rw [norm_mul, norm_pow]
    calc ‖ζ‖ ^ 3 * ‖Z + 1 / ζ + 1 / ζ ^ 3‖ ≤ ‖ζ‖ ^ 3 * (C₂ * ‖ζ‖⁻¹ ^ 5) := by gcongr
      _ = C₂ * ‖ζ‖⁻¹ ^ 2 := by simp only [inv_pow]; field_simp [hζn.ne']
  have hb1 : ‖(ζ * Z + 1) / (Complex.I * (β : ℂ) - Z)‖ ≤ (2 * C₁ / β) * ‖ζ‖⁻¹ ^ 2 := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    calc ‖ζ * Z + 1‖ ≤ C₁ * ‖ζ‖⁻¹ ^ 2 := hζZ1
      _ = (2 * C₁ / β) * ‖ζ‖⁻¹ ^ 2 * (β / 2) := by field_simp [hβ.ne']
      _ ≤ (2 * C₁ / β) * ‖ζ‖⁻¹ ^ 2 * ‖Complex.I * (β : ℂ) - Z‖ := by gcongr
  have hb2 : ‖(ζ * Z + 1) / (Complex.I * (β : ℂ) - Z) + 1 / (Complex.I * (β : ℂ) * ζ ^ 2)‖ ≤
      (2 * (β * C₂ + C₀) / β ^ 2) * ‖ζ‖⁻¹ ^ 3 := by
    rw [show (ζ * Z + 1) / (Complex.I * (β : ℂ) - Z) + 1 / (Complex.I * (β : ℂ) * ζ ^ 2) =
        (Complex.I * (β : ℂ) * (ζ ^ 3 * (Z + 1 / ζ + 1 / ζ ^ 3)) - Z) /
          ((Complex.I * (β : ℂ) - Z) * (Complex.I * (β : ℂ) * ζ ^ 2)) by
      field_simp [hden_ne, hIβ, hζ0, hβc]; ring,
      norm_div, norm_mul, norm_mul, norm_pow, hnorm_Iβ]
    have hnum : ‖Complex.I * (β : ℂ) * (ζ ^ 3 * (Z + 1 / ζ + 1 / ζ ^ 3)) - Z‖ ≤
        (β * C₂ + C₀) * ‖ζ‖⁻¹ := by
      calc ‖_ - _‖ ≤ ‖Complex.I * (β : ℂ) * (ζ ^ 3 * (Z + 1 / ζ + 1 / ζ ^ 3))‖ + ‖Z‖ :=
            norm_sub_le _ _
        _ ≤ β * (C₂ * ‖ζ‖⁻¹ ^ 2) + C₀ * ‖ζ‖⁻¹ := by rw [norm_mul, hnorm_Iβ]; gcongr
        _ ≤ β * (C₂ * (‖ζ‖⁻¹ * 1)) + C₀ * ‖ζ‖⁻¹ := by
            gcongr; rw [sq]; exact mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr hζn.le)
        _ = (β * C₂ + C₀) * ‖ζ‖⁻¹ := by ring
    have hlow : (β / 2) * (β * ‖ζ‖ ^ 2) ≤ ‖Complex.I * (β : ℂ) - Z‖ * (β * ‖ζ‖ ^ 2) := by
      gcongr
    rw [div_le_iff₀ (by positivity)]
    calc ‖Complex.I * (β : ℂ) * (ζ ^ 3 * (Z + 1 / ζ + 1 / ζ ^ 3)) - Z‖
        ≤ (β * C₂ + C₀) * ‖ζ‖⁻¹ := hnum
      _ = (2 * (β * C₂ + C₀) / β ^ 2) * ‖ζ‖⁻¹ ^ 3 * ((β / 2) * (β * ‖ζ‖ ^ 2)) := by
          field_simp [hβ.ne', hζn.ne']
      _ ≤ (2 * (β * C₂ + C₀) / β ^ 2) * ‖ζ‖⁻¹ ^ 3 *
            (‖Complex.I * (β : ℂ) - Z‖ * (β * ‖ζ‖ ^ 2)) := by gcongr
  have hb3 : ‖(ζ * Z + 1) / (Complex.I * (β : ℂ) - Z) + 1 / (Complex.I * (β : ℂ) * ζ ^ 2) +
        1 / ((β : ℂ) ^ 2 * ζ ^ 3)‖ ≤
      (2 * (β ^ 2 * C₂ + β * C₁ + C₀) / β ^ 3) * ‖ζ‖⁻¹ ^ 4 := by
    rw [show (ζ * Z + 1) / (Complex.I * (β : ℂ) - Z) + 1 / (Complex.I * (β : ℂ) * ζ ^ 2) +
          1 / ((β : ℂ) ^ 2 * ζ ^ 3) =
        ((Complex.I * (β : ℂ)) ^ 2 * (ζ * (ζ ^ 3 * (Z + 1 / ζ + 1 / ζ ^ 3))) -
            Complex.I * (β : ℂ) * (ζ * Z + 1) + Z) /
          ((Complex.I * (β : ℂ) - Z) * ((Complex.I * (β : ℂ)) ^ 2 * ζ ^ 3)) by
      have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      field_simp [hden_ne, hIβ, hζ0, hβc]; ring_nf; rw [hI3, Complex.I_sq]; ring]
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, hnorm_Iβ]
    have hnum : ‖(Complex.I * (β : ℂ)) ^ 2 * (ζ * (ζ ^ 3 * (Z + 1 / ζ + 1 / ζ ^ 3))) -
          Complex.I * (β : ℂ) * (ζ * Z + 1) + Z‖ ≤ (β ^ 2 * C₂ + β * C₁ + C₀) * ‖ζ‖⁻¹ := by
      have hterm1 : ‖(Complex.I * (β : ℂ)) ^ 2 * (ζ * (ζ ^ 3 * (Z + 1 / ζ + 1 / ζ ^ 3)))‖ ≤
          β ^ 2 * (C₂ * ‖ζ‖⁻¹) := by
        rw [norm_mul, norm_pow, hnorm_Iβ, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
        calc ‖ζ‖ * ‖ζ ^ 3 * (Z + 1 / ζ + 1 / ζ ^ 3)‖ ≤ ‖ζ‖ * (C₂ * ‖ζ‖⁻¹ ^ 2) := by gcongr
          _ = C₂ * ‖ζ‖⁻¹ := by simp only [inv_pow]; field_simp [hζn.ne']
      have hterm2 : ‖Complex.I * (β : ℂ) * (ζ * Z + 1)‖ ≤ β * (C₁ * ‖ζ‖⁻¹) := by
        rw [norm_mul, hnorm_Iβ]
        calc β * ‖ζ * Z + 1‖ ≤ β * (C₁ * ‖ζ‖⁻¹ ^ 2) := by gcongr
          _ ≤ β * (C₁ * (‖ζ‖⁻¹ * 1)) := by
              gcongr; rw [sq]; exact mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr hζn.le)
          _ = β * (C₁ * ‖ζ‖⁻¹) := by ring
      calc ‖_ - _ + Z‖ ≤ ‖(Complex.I * (β : ℂ)) ^ 2 * (ζ * (ζ ^ 3 * (Z + 1 / ζ + 1 / ζ ^ 3))) -
            Complex.I * (β : ℂ) * (ζ * Z + 1)‖ + ‖Z‖ := norm_add_le _ _
        _ ≤ ‖(Complex.I * (β : ℂ)) ^ 2 * (ζ * (ζ ^ 3 * (Z + 1 / ζ + 1 / ζ ^ 3)))‖ +
            ‖Complex.I * (β : ℂ) * (ζ * Z + 1)‖ + ‖Z‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ β ^ 2 * (C₂ * ‖ζ‖⁻¹) + β * (C₁ * ‖ζ‖⁻¹) + C₀ * ‖ζ‖⁻¹ := add_le_add
            (add_le_add hterm1 hterm2) hZ0
        _ = (β ^ 2 * C₂ + β * C₁ + C₀) * ‖ζ‖⁻¹ := by ring
    have hlow : (β / 2) * (β ^ 2 * ‖ζ‖ ^ 3) ≤
        ‖Complex.I * (β : ℂ) - Z‖ * (β ^ 2 * ‖ζ‖ ^ 3) := by gcongr
    rw [div_le_iff₀ (by positivity)]
    calc ‖_ - _ + Z‖ ≤ (β ^ 2 * C₂ + β * C₁ + C₀) * ‖ζ‖⁻¹ := hnum
      _ = (2 * (β ^ 2 * C₂ + β * C₁ + C₀) / β ^ 3) * ‖ζ‖⁻¹ ^ 4 *
            ((β / 2) * (β ^ 2 * ‖ζ‖ ^ 3)) := by field_simp [hβ.ne', hζn.ne']
      _ ≤ (2 * (β ^ 2 * C₂ + β * C₁ + C₀) / β ^ 3) * ‖ζ‖⁻¹ ^ 4 *
            (‖Complex.I * (β : ℂ) - Z‖ * (β ^ 2 * ‖ζ‖ ^ 3)) := by gcongr
  exact ⟨hb1, hb2, hb3⟩

private lemma bgkW2_quotient_bound {β C₀ C₁ : ℝ} (hβ : 0 < β) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {ζ Z : ℂ} (hζ0 : ζ ≠ 0) (hζ1 : 1 ≤ ‖ζ‖) (hζR : 2 * C₀ / β ≤ ‖ζ‖)
    (hZ0 : ‖Z‖ ≤ C₀ * ‖ζ‖⁻¹) (hZ1 : ‖Z + 1 / ζ‖ ≤ C₁ * ‖ζ‖⁻¹ ^ 3) :
    ‖Z / (Complex.I * (β : ℂ) - Z)‖ ≤ (2 * C₀ / β) * ‖ζ‖⁻¹ ∧
    ‖Z / (Complex.I * (β : ℂ) - Z) + 1 / (Complex.I * (β : ℂ) * ζ)‖ ≤
      (2 * (β * C₁ + C₀) / β ^ 2) * ‖ζ‖⁻¹ ^ 2 ∧
    ‖Z / (Complex.I * (β : ℂ) - Z) + 1 / (Complex.I * (β : ℂ) * ζ) +
        1 / ((β : ℂ) ^ 2 * ζ ^ 2)‖ ≤
      (2 * (β ^ 2 * C₁ + β * C₁ + C₀) / β ^ 3) * ‖ζ‖⁻¹ ^ 3 := by
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  have hinv_le : ‖ζ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hζ1
  have hden : β / 2 ≤ ‖Complex.I * (β : ℂ) - Z‖ := bgkW_denom_lower hβ hC₀ hζR hζ0 hZ0
  have hden_ne : Complex.I * (β : ℂ) - Z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hIβ : Complex.I * (β : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hβc
  have hnorm_Iβ : ‖Complex.I * (β : ℂ)‖ = β := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
  have hζZ1 : ‖ζ * Z + 1‖ ≤ C₁ * ‖ζ‖⁻¹ ^ 2 := by
    rw [show ζ * Z + 1 = ζ * (Z + 1 / ζ) by field_simp [hζ0], norm_mul]
    calc ‖ζ‖ * ‖Z + 1 / ζ‖ ≤ ‖ζ‖ * (C₁ * ‖ζ‖⁻¹ ^ 3) := by gcongr
      _ = C₁ * ‖ζ‖⁻¹ ^ 2 := by simp only [inv_pow]; field_simp [hζn.ne']
  have hb1 : ‖Z / (Complex.I * (β : ℂ) - Z)‖ ≤ (2 * C₀ / β) * ‖ζ‖⁻¹ := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    calc ‖Z‖ ≤ C₀ * ‖ζ‖⁻¹ := hZ0
      _ = (2 * C₀ / β) * ‖ζ‖⁻¹ * (β / 2) := by field_simp [hβ.ne']
      _ ≤ (2 * C₀ / β) * ‖ζ‖⁻¹ * ‖Complex.I * (β : ℂ) - Z‖ := by gcongr
  have hb2 : ‖Z / (Complex.I * (β : ℂ) - Z) + 1 / (Complex.I * (β : ℂ) * ζ)‖ ≤
      (2 * (β * C₁ + C₀) / β ^ 2) * ‖ζ‖⁻¹ ^ 2 := by
    rw [show Z / (Complex.I * (β : ℂ) - Z) + 1 / (Complex.I * (β : ℂ) * ζ) =
        (Complex.I * (β : ℂ) * (ζ * Z + 1) - Z) /
          ((Complex.I * (β : ℂ) - Z) * (Complex.I * (β : ℂ) * ζ)) by
      field_simp [hden_ne, hIβ, hζ0, hβc]; ring,
      norm_div, norm_mul, norm_mul, hnorm_Iβ]
    have hnum : ‖Complex.I * (β : ℂ) * (ζ * Z + 1) - Z‖ ≤ (β * C₁ + C₀) * ‖ζ‖⁻¹ := by
      calc ‖_ - _‖ ≤ ‖Complex.I * (β : ℂ) * (ζ * Z + 1)‖ + ‖Z‖ := norm_sub_le _ _
        _ ≤ β * (C₁ * ‖ζ‖⁻¹ ^ 2) + C₀ * ‖ζ‖⁻¹ := by rw [norm_mul, hnorm_Iβ]; gcongr
        _ ≤ β * (C₁ * (‖ζ‖⁻¹ * 1)) + C₀ * ‖ζ‖⁻¹ := by
            gcongr; rw [sq]; exact mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr hζn.le)
        _ = (β * C₁ + C₀) * ‖ζ‖⁻¹ := by ring
    have hlow : (β / 2) * (β * ‖ζ‖) ≤ ‖Complex.I * (β : ℂ) - Z‖ * (β * ‖ζ‖) := by gcongr
    rw [div_le_iff₀ (by positivity)]
    calc ‖Complex.I * (β : ℂ) * (ζ * Z + 1) - Z‖ ≤ (β * C₁ + C₀) * ‖ζ‖⁻¹ := hnum
      _ = (2 * (β * C₁ + C₀) / β ^ 2) * ‖ζ‖⁻¹ ^ 2 * ((β / 2) * (β * ‖ζ‖)) := by
          field_simp [hβ.ne', hζn.ne']
      _ ≤ (2 * (β * C₁ + C₀) / β ^ 2) * ‖ζ‖⁻¹ ^ 2 *
            (‖Complex.I * (β : ℂ) - Z‖ * (β * ‖ζ‖)) := by gcongr
  have hb3 : ‖Z / (Complex.I * (β : ℂ) - Z) + 1 / (Complex.I * (β : ℂ) * ζ) +
        1 / ((β : ℂ) ^ 2 * ζ ^ 2)‖ ≤
      (2 * (β ^ 2 * C₁ + β * C₁ + C₀) / β ^ 3) * ‖ζ‖⁻¹ ^ 3 := by
    rw [show Z / (Complex.I * (β : ℂ) - Z) + 1 / (Complex.I * (β : ℂ) * ζ) +
          1 / ((β : ℂ) ^ 2 * ζ ^ 2) =
        ((Complex.I * (β : ℂ)) ^ 2 * (ζ * (ζ * Z + 1)) -
            Complex.I * (β : ℂ) * (ζ * Z + 1) + Z) /
          ((Complex.I * (β : ℂ) - Z) * ((Complex.I * (β : ℂ)) ^ 2 * ζ ^ 2)) by
      have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      field_simp [hden_ne, hIβ, hζ0, hβc]; ring_nf; rw [hI3, Complex.I_sq]; ring]
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, hnorm_Iβ]
    have hnum : ‖(Complex.I * (β : ℂ)) ^ 2 * (ζ * (ζ * Z + 1)) -
          Complex.I * (β : ℂ) * (ζ * Z + 1) + Z‖ ≤ (β ^ 2 * C₁ + β * C₁ + C₀) * ‖ζ‖⁻¹ := by
      have hterm1 : ‖(Complex.I * (β : ℂ)) ^ 2 * (ζ * (ζ * Z + 1))‖ ≤ β ^ 2 * (C₁ * ‖ζ‖⁻¹) := by
        rw [norm_mul, norm_pow, hnorm_Iβ, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
        calc ‖ζ‖ * ‖ζ * Z + 1‖ ≤ ‖ζ‖ * (C₁ * ‖ζ‖⁻¹ ^ 2) := by gcongr
          _ = C₁ * ‖ζ‖⁻¹ := by simp only [inv_pow]; field_simp [hζn.ne']
      have hterm2 : ‖Complex.I * (β : ℂ) * (ζ * Z + 1)‖ ≤ β * (C₁ * ‖ζ‖⁻¹) := by
        rw [norm_mul, hnorm_Iβ]
        calc β * ‖ζ * Z + 1‖ ≤ β * (C₁ * ‖ζ‖⁻¹ ^ 2) := by gcongr
          _ ≤ β * (C₁ * (‖ζ‖⁻¹ * 1)) := by
              gcongr; rw [sq]; exact mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr hζn.le)
          _ = β * (C₁ * ‖ζ‖⁻¹) := by ring
      calc ‖_ - _ + Z‖ ≤ ‖(Complex.I * (β : ℂ)) ^ 2 * (ζ * (ζ * Z + 1)) -
            Complex.I * (β : ℂ) * (ζ * Z + 1)‖ + ‖Z‖ := norm_add_le _ _
        _ ≤ ‖(Complex.I * (β : ℂ)) ^ 2 * (ζ * (ζ * Z + 1))‖ +
            ‖Complex.I * (β : ℂ) * (ζ * Z + 1)‖ + ‖Z‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ β ^ 2 * (C₁ * ‖ζ‖⁻¹) + β * (C₁ * ‖ζ‖⁻¹) + C₀ * ‖ζ‖⁻¹ := add_le_add
            (add_le_add hterm1 hterm2) hZ0
        _ = (β ^ 2 * C₁ + β * C₁ + C₀) * ‖ζ‖⁻¹ := by ring
    have hlow : (β / 2) * (β ^ 2 * ‖ζ‖ ^ 2) ≤
        ‖Complex.I * (β : ℂ) - Z‖ * (β ^ 2 * ‖ζ‖ ^ 2) := by gcongr
    rw [div_le_iff₀ (by positivity)]
    calc ‖_ - _ + Z‖ ≤ (β ^ 2 * C₁ + β * C₁ + C₀) * ‖ζ‖⁻¹ := hnum
      _ = (2 * (β ^ 2 * C₁ + β * C₁ + C₀) / β ^ 3) * ‖ζ‖⁻¹ ^ 3 *
            ((β / 2) * (β ^ 2 * ‖ζ‖ ^ 2)) := by field_simp [hβ.ne', hζn.ne']
      _ ≤ (2 * (β ^ 2 * C₁ + β * C₁ + C₀) / β ^ 3) * ‖ζ‖⁻¹ ^ 3 *
            (‖Complex.I * (β : ℂ) - Z‖ * (β ^ 2 * ‖ζ‖ ^ 2)) := by gcongr
  exact ⟨hb1, hb2, hb3⟩

theorem norm_bgkW1BranchPos_strip_bounds {β : ℝ} (hβ : 0 < β) (Y : ℝ) :
    ∃ R > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∀ ζ : ℂ, R ≤ ‖ζ‖ → |ζ.im| ≤ Y →
      ‖bgkW1BranchPos β ζ‖ ≤ C₁ * ‖ζ‖⁻¹ ^ 2 ∧
      ‖bgkW1BranchPos β ζ + 1 / (Complex.I * (β : ℂ) * ζ ^ 2)‖ ≤ C₂ * ‖ζ‖⁻¹ ^ 3 ∧
      ‖bgkW1BranchPos β ζ + 1 / (Complex.I * (β : ℂ) * ζ ^ 2) +
          1 / ((β : ℂ) ^ 2 * ζ ^ 3)‖ ≤ C₃ * ‖ζ‖⁻¹ ^ 4 := by
  obtain ⟨K₀, hK₀, hZ₀⟩ := norm_plasmaDispersionBranchPos_le_of_strip Y
  obtain ⟨K₁, hK₁, hZ₁⟩ := norm_plasmaDispersionBranchPos_add_inv_le_of_strip Y
  obtain ⟨K₂, hK₂, hZ₂⟩ := norm_plasmaDispersionBranchPos_add_inv_add_inv_cube_le_of_strip Y
  refine ⟨max 1 (2 * K₀ / β), by positivity, 2 * K₁ / β, by positivity,
    2 * (β * K₂ + K₀) / β ^ 2, by positivity,
    2 * (β ^ 2 * K₂ + β * K₁ + K₀) / β ^ 3, by positivity, fun ζ hζR hζY ↦ ?_⟩
  have hζ1 : 1 ≤ ‖ζ‖ := (le_max_left _ _).trans hζR
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  simpa only [bgkW1BranchPos_apply] using bgkW1_quotient_bound hβ hK₀.le hK₁.le hK₂.le hζ0 hζ1
    ((le_max_right _ _).trans hζR) (hZ₀ ζ hζ0 hζY) (hZ₁ ζ hζ0 hζY) (hZ₂ ζ hζ0 hζY)

theorem norm_bgkW2BranchPos_strip_bounds {β : ℝ} (hβ : 0 < β) (Y : ℝ) :
    ∃ R > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∀ ζ : ℂ, R ≤ ‖ζ‖ → |ζ.im| ≤ Y →
      ‖bgkW2BranchPos β ζ‖ ≤ C₁ * ‖ζ‖⁻¹ ∧
      ‖bgkW2BranchPos β ζ + 1 / (Complex.I * (β : ℂ) * ζ)‖ ≤ C₂ * ‖ζ‖⁻¹ ^ 2 ∧
      ‖bgkW2BranchPos β ζ + 1 / (Complex.I * (β : ℂ) * ζ) +
          1 / ((β : ℂ) ^ 2 * ζ ^ 2)‖ ≤ C₃ * ‖ζ‖⁻¹ ^ 3 := by
  obtain ⟨K₀, hK₀, hZ₀⟩ := norm_plasmaDispersionBranchPos_le_of_strip Y
  obtain ⟨K₁, hK₁, hZ₁⟩ := norm_plasmaDispersionBranchPos_add_inv_le_of_strip Y
  refine ⟨max 1 (2 * K₀ / β), by positivity, 2 * K₀ / β, by positivity,
    2 * (β * K₁ + K₀) / β ^ 2, by positivity,
    2 * (β ^ 2 * K₁ + β * K₁ + K₀) / β ^ 3, by positivity, fun ζ hζR hζY ↦ ?_⟩
  have hζ1 : 1 ≤ ‖ζ‖ := (le_max_left _ _).trans hζR
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  simpa only [bgkW2BranchPos_apply] using bgkW2_quotient_bound hβ hK₀.le hK₁.le hζ0 hζ1
    ((le_max_right _ _).trans hζR) (hZ₀ ζ hζ0 hζY) (hZ₁ ζ hζ0 hζY)

theorem isBigO_bgkW1BranchPos_strip {β : ℝ} (hβ : 0 < β) (Y : ℝ) :
    (fun ζ : ℂ ↦ bgkW1BranchPos β ζ + 1 / (Complex.I * (β : ℂ) * ζ ^ 2)) =O[
      Bornology.cobounded ℂ ⊓ 𝓟 {ζ : ℂ | |ζ.im| ≤ Y}] (fun ζ : ℂ ↦ ‖ζ‖⁻¹ ^ 3) := by
  obtain ⟨R, _, _, _, C₂, _, _, _, hbd⟩ := norm_bgkW1BranchPos_strip_bounds hβ Y
  refine IsBigO.of_bound C₂ ?_; rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop R] with ζ hζR hζY
  rw [Real.norm_of_nonneg (by positivity)]
  exact (hbd ζ hζR hζY).2.1

theorem isBigO_bgkW2BranchPos_strip {β : ℝ} (hβ : 0 < β) (Y : ℝ) :
    (fun ζ : ℂ ↦ bgkW2BranchPos β ζ + 1 / (Complex.I * (β : ℂ) * ζ)) =O[
      Bornology.cobounded ℂ ⊓ 𝓟 {ζ : ℂ | |ζ.im| ≤ Y}] (fun ζ : ℂ ↦ ‖ζ‖⁻¹ ^ 2) := by
  obtain ⟨R, _, _, _, C₂, _, _, _, hbd⟩ := norm_bgkW2BranchPos_strip_bounds hβ Y
  refine IsBigO.of_bound C₂ ?_; rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop R] with ζ hζR hζY
  rw [Real.norm_of_nonneg (by positivity)]
  exact (hbd ζ hζR hζY).2.1

theorem isBigO_bgkW1_add {β : ℝ} (hβ : 0 < β) :
    (fun ζ : ℂ ↦ bgkW1 β ζ + 1 / (Complex.I * (β : ℂ) * ζ ^ 2) +
        1 / ((β : ℂ) ^ 2 * ζ ^ 3)) =O[
      Bornology.cobounded ℂ ⊓ 𝓟 {ζ : ℂ | ζ.im ≠ 0}] (fun ζ : ℂ ↦ ‖ζ‖⁻¹ ^ 4) := by
  let R : ℝ := max 1 (4 / β)
  let C : ℝ := 2 * (β ^ 2 * 46 + β * 6 + 2) / β ^ 3
  refine IsBigO.of_bound C ?_; rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop R] with ζ hζR hζim
  have hζ1 : 1 ≤ ‖ζ‖ := (le_max_left _ _).trans hζR
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  rw [Real.norm_of_nonneg (by positivity), bgkW1_apply]
  have hbd := bgkW1_quotient_bound hβ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 6)
    (by norm_num : (0 : ℝ) ≤ 46) hζ0 hζ1 (by linarith [(le_max_right (1 : ℝ) (4 / β)).trans hζR])
    (norm_plasmaDispersion_le_of_im_ne_zero hζim)
    (norm_plasmaDispersion_add_inv_le_of_im_ne_zero hζim)
    (norm_plasmaDispersion_add_inv_add_inv_cube_le_of_im_ne_zero hζim)
  exact hbd.2.2

theorem isBigO_bgkW2_add {β : ℝ} (hβ : 0 < β) :
    (fun ζ : ℂ ↦ bgkW2 β ζ + 1 / (Complex.I * (β : ℂ) * ζ) +
        1 / ((β : ℂ) ^ 2 * ζ ^ 2)) =O[
      Bornology.cobounded ℂ ⊓ 𝓟 {ζ : ℂ | ζ.im ≠ 0}] (fun ζ : ℂ ↦ ‖ζ‖⁻¹ ^ 3) := by
  let R : ℝ := max 1 (4 / β)
  let C : ℝ := 2 * (β ^ 2 * 6 + β * 6 + 2) / β ^ 3
  refine IsBigO.of_bound C ?_; rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop R] with ζ hζR hζim
  have hζ1 : 1 ≤ ‖ζ‖ := (le_max_left _ _).trans hζR
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  rw [Real.norm_of_nonneg (by positivity), bgkW2_apply]
  have hbd := bgkW2_quotient_bound hβ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 6)
    hζ0 hζ1 (by linarith [(le_max_right (1 : ℝ) (4 / β)).trans hζR])
    (norm_plasmaDispersion_le_of_im_ne_zero hζim)
    (norm_plasmaDispersion_add_inv_le_of_im_ne_zero hζim)
  exact hbd.2.2

private lemma tendsto_pow_mul_strip_tail {k : ℕ} {C R : ℝ} (hC : 0 ≤ C) {g : ℂ → ℂ}
    (hb : ∀ ζ : ℂ, R ≤ ‖ζ‖ → |ζ.im| ≤ 1 → ‖g ζ‖ ≤ C * ‖ζ‖⁻¹ ^ (k + 1)) :
    Tendsto (fun x : ℝ ↦ ((x : ℂ) + Complex.I) ^ k * g ((x : ℂ) + Complex.I))
      atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hge : ∀ x : ℝ, |x| ≤ ‖(x : ℂ) + Complex.I‖ := fun x ↦ by
    simpa using Complex.abs_re_le_norm ((x : ℂ) + Complex.I)
  have hinv : Tendsto (fun x : ℝ ↦ C * ‖(x : ℂ) + Complex.I‖⁻¹) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_inv_atTop_zero.const_mul C)
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ hx (by simpa [abs_of_pos hx] using hge x)) hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (max R 1)] with x hx
  have hxpos : 0 < x := by linarith [(le_max_right R 1).trans hx]
  have hxnorm : x ≤ ‖(x : ℂ) + Complex.I‖ := by
    simpa [abs_of_pos hxpos] using hge x
  have hR : R ≤ ‖(x : ℂ) + Complex.I‖ := ((le_max_left _ _).trans hx).trans hxnorm
  have hpos : 0 < ‖(x : ℂ) + Complex.I‖ := by linarith
  rw [norm_mul, norm_pow]
  calc ‖(x : ℂ) + Complex.I‖ ^ k * ‖g ((x : ℂ) + Complex.I)‖
      ≤ ‖(x : ℂ) + Complex.I‖ ^ k * (C * ‖(x : ℂ) + Complex.I‖⁻¹ ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left (hb _ hR (by simp)) (by positivity)
    _ = C * ‖(x : ℂ) + Complex.I‖⁻¹ := by
        simp only [inv_pow, pow_succ]; field_simp [hpos.ne']

private lemma not_isBigO_of_tendsto_pow_mul {k : ℕ} {f : ℂ → ℂ} {L : ℂ} (hL : L ≠ 0)
    (hlim : Tendsto (fun x : ℝ ↦ ((x : ℂ) + Complex.I) ^ k * f ((x : ℂ) + Complex.I))
      atTop (𝓝 L)) :
    ¬ (f =O[Bornology.cobounded ℂ ⊓ 𝓟 {ζ : ℂ | ζ.im ≠ 0}]
        (fun ζ : ℂ ↦ ‖ζ‖⁻¹ ^ (k + 1))) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  have hlim_cob : Tendsto (fun x : ℝ ↦ (x : ℂ) + Complex.I) atTop
      (Bornology.cobounded ℂ ⊓ 𝓟 {ζ : ℂ | ζ.im ≠ 0}) := by
    refine tendsto_inf.mpr ⟨tendsto_norm_atTop_iff_cobounded.mp ?_,
      tendsto_principal.mpr (Eventually.of_forall fun x ↦ by simp)⟩
    exact tendsto_atTop_mono (fun x ↦ by
      simpa using (Complex.abs_re_le_norm ((x : ℂ) + Complex.I))) tendsto_abs_atTop_atTop
  have hbd : ∀ᶠ x : ℝ in atTop,
      ‖((x : ℂ) + Complex.I) ^ k * f ((x : ℂ) + Complex.I)‖ ≤
        |C| * ‖(x : ℂ) + Complex.I‖⁻¹ := by
    filter_upwards [hC.filter_mono hlim_cob, eventually_gt_atTop (0 : ℝ)] with x hbound hx
    have hxnorm : x ≤ ‖(x : ℂ) + Complex.I‖ := by
      simpa [abs_of_pos hx] using Complex.abs_re_le_norm ((x : ℂ) + Complex.I)
    have hpos : 0 < ‖(x : ℂ) + Complex.I‖ := by linarith
    have hbound' : ‖f ((x : ℂ) + Complex.I)‖ ≤ C * ‖(x : ℂ) + Complex.I‖⁻¹ ^ (k + 1) := by
      simpa [Real.norm_of_nonneg (by positivity : 0 ≤ ‖(x : ℂ) + Complex.I‖⁻¹ ^ (k + 1))]
        using hbound
    rw [norm_mul, norm_pow]
    calc ‖(x : ℂ) + Complex.I‖ ^ k * ‖f ((x : ℂ) + Complex.I)‖
        ≤ ‖(x : ℂ) + Complex.I‖ ^ k * (C * ‖(x : ℂ) + Complex.I‖⁻¹ ^ (k + 1)) := by
          gcongr
      _ = C * ‖(x : ℂ) + Complex.I‖⁻¹ := by
          simp only [inv_pow, pow_succ]; field_simp [hpos.ne']
      _ ≤ |C| * ‖(x : ℂ) + Complex.I‖⁻¹ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hzero : Tendsto (fun x : ℝ ↦ |C| * ‖(x : ℂ) + Complex.I‖⁻¹) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_inv_atTop_zero.const_mul |C|)
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hx (by
      simpa [abs_of_pos hx] using Complex.abs_re_le_norm ((x : ℂ) + Complex.I))) (abs_nonneg C)
  have hle := le_of_tendsto_of_tendsto hlim.norm hzero hbd
  exact (norm_pos_iff.mpr hL).not_ge hle

/-- Subleading limit along $\zeta = x + \mathrm{i}$ ($x \to +\infty$) showing the sharp next term
of $W_1(\beta, \zeta)$ is $-\beta^{-2} \zeta^{-3}$, refuting the $\mathcal{O}(\zeta^{-4})$
claim in `arXiv:2601.15259v1` eq. 451. -/
theorem tendsto_mul_cube_bgkW1_add_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ ↦ ((x : ℂ) + Complex.I) ^ 3 *
      (bgkW1 β ((x : ℂ) + Complex.I) +
        1 / (Complex.I * (β : ℂ) * ((x : ℂ) + Complex.I) ^ 2)))
      atTop (𝓝 (-((β : ℂ) ^ 2)⁻¹)) := by
  obtain ⟨R, _, _, _, _, _, C₃, hC₃, hbd⟩ := norm_bgkW1BranchPos_strip_bounds hβ 1
  have htail := tendsto_pow_mul_strip_tail hC₃.le (fun ζ hR hY ↦ (hbd ζ hR hY).2.2)
  have h0 : Tendsto (fun x : ℝ ↦ -((β : ℂ) ^ 2)⁻¹ +
      ((x : ℂ) + Complex.I) ^ 3 * (bgkW1BranchPos β ((x : ℂ) + Complex.I) +
        1 / (Complex.I * (β : ℂ) * ((x : ℂ) + Complex.I) ^ 2) +
        1 / ((β : ℂ) ^ 2 * ((x : ℂ) + Complex.I) ^ 3)))
      atTop (𝓝 (-((β : ℂ) ^ 2)⁻¹)) := by
    simpa using (tendsto_const_nhds (x := -((β : ℂ) ^ 2)⁻¹)).add htail
  refine h0.congr' ?_
  filter_upwards with x
  have hx : (x : ℂ) + Complex.I ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  rw [bgkW1_of_im_pos _ (by simp : 0 < ((x : ℂ) + Complex.I).im)]
  field_simp [hx, hβc]; ring

/-- Subleading limit along $\zeta = x + \mathrm{i}$ ($x \to +\infty$) showing the sharp next term
of $W_2(\beta, \zeta)$ is $-\beta^{-2} \zeta^{-2}$, refuting the $\mathcal{O}(\zeta^{-3})$
claim in `arXiv:2601.15259v1` eq. 451. -/
theorem tendsto_mul_sq_bgkW2_add_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ ↦ ((x : ℂ) + Complex.I) ^ 2 *
      (bgkW2 β ((x : ℂ) + Complex.I) +
        1 / (Complex.I * (β : ℂ) * ((x : ℂ) + Complex.I))))
      atTop (𝓝 (-((β : ℂ) ^ 2)⁻¹)) := by
  obtain ⟨R, _, _, _, _, _, C₃, hC₃, hbd⟩ := norm_bgkW2BranchPos_strip_bounds hβ 1
  have htail := tendsto_pow_mul_strip_tail hC₃.le (fun ζ hR hY ↦ (hbd ζ hR hY).2.2)
  have h0 : Tendsto (fun x : ℝ ↦ -((β : ℂ) ^ 2)⁻¹ +
      ((x : ℂ) + Complex.I) ^ 2 * (bgkW2BranchPos β ((x : ℂ) + Complex.I) +
        1 / (Complex.I * (β : ℂ) * ((x : ℂ) + Complex.I)) +
        1 / ((β : ℂ) ^ 2 * ((x : ℂ) + Complex.I) ^ 2)))
      atTop (𝓝 (-((β : ℂ) ^ 2)⁻¹)) := by
    simpa using (tendsto_const_nhds (x := -((β : ℂ) ^ 2)⁻¹)).add htail
  refine h0.congr' ?_
  filter_upwards with x
  have hx : (x : ℂ) + Complex.I ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  rw [bgkW2_of_im_pos _ (by simp : 0 < ((x : ℂ) + Complex.I).im)]
  field_simp [hx, hβc]; ring

/-- Explicit disproof of
`W_1(\beta, \zeta) + (\mathrm{i}\beta\zeta^2)^{-1} = \mathcal{O}(\zeta^{-4})`
(`arXiv:2601.15259v1` eq. 451). -/
theorem not_isBigO_bgkW1_add_inv_pow_four {β : ℝ} (hβ : 0 < β) :
    ¬ ((fun ζ : ℂ ↦ bgkW1 β ζ + 1 / (Complex.I * (β : ℂ) * ζ ^ 2)) =O[
        Bornology.cobounded ℂ ⊓ 𝓟 {ζ : ℂ | ζ.im ≠ 0}] (fun ζ : ℂ ↦ ‖ζ‖⁻¹ ^ 4)) :=
  not_isBigO_of_tendsto_pow_mul (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2
    (Complex.ofReal_ne_zero.mpr hβ.ne')))) (tendsto_mul_cube_bgkW1_add_atTop hβ)

/-- Explicit disproof of
`W_2(\beta, \zeta) + (\mathrm{i}\beta\zeta)^{-1} = \mathcal{O}(\zeta^{-3})`
(`arXiv:2601.15259v1` eq. 451). -/
theorem not_isBigO_bgkW2_add_inv_pow_three {β : ℝ} (hβ : 0 < β) :
    ¬ ((fun ζ : ℂ ↦ bgkW2 β ζ + 1 / (Complex.I * (β : ℂ) * ζ)) =O[
        Bornology.cobounded ℂ ⊓ 𝓟 {ζ : ℂ | ζ.im ≠ 0}] (fun ζ : ℂ ↦ ‖ζ‖⁻¹ ^ 3)) :=
  not_isBigO_of_tendsto_pow_mul (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2
    (Complex.ofReal_ne_zero.mpr hβ.ne')))) (tendsto_mul_sq_bgkW2_add_atTop hβ)

end Papers.arxiv_2601_15259
end
end
