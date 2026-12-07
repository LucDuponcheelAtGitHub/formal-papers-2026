module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Werner Schürmann, Valery Serov, "On
   hyperbolic and rational solutions of the cubically nonlinear Schrödinger equation",
   arXiv:2604.13838 (v2), https://arxiv.org/abs/2604.13838v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13838.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Rational Peregrine Breather Solutions under Condition `(C₂^*)`

Formalization of the rational `(C₂^*)` Peregrine breather family for the cubically nonlinear
Schrödinger equation (Section 5 of `arXiv:2604.13838`), together with a counterexample showing
that the hyperbolic `(C₃)` initial profile `f0Sol` is incompatible with `(C₂^*)` (Section 5,
line 510).

## Main declarations

- `Papers.arxiv_2604_13838.rationalHSol_zero`, `rationalHSol_bounds`,
  `hasDerivAt_rationalHSol`, `deriv_sq_rationalHSol_eq_r1Eval`
- `Papers.arxiv_2604_13838.rationalDSol_sq_eq`, `hasDerivAt_rationalDSol`,
  `deriv_rationalDSol_eq_two_r2Delta`, `hasDerivAt_rationalPhiSol`, `deriv_rationalPhiSol`
- `Papers.arxiv_2604_13838.rationalFSol_ode_t`,
  `repairedEq5Residual_rationalFSol_eq_zero`, `psiAnsatz_rationalFSol_eq_rationalPsiSol`,
  `rationalPsiSol_isNLSSolution`
- `Papers.arxiv_2604_13838.condC2Star_hyperbolic_f0Sol_r2_ne_zero`

## Source correspondence

- Section 5, lines 494–509 (`(C₂^*)`, triple root `4 c₂ / c₁`, rational solution `h(z)`):
  `rationalHSol_zero`, `rationalHSol_bounds`, `hasDerivAt_rationalHSol`,
  `deriv_sq_rationalHSol_eq_r1Eval`, `rationalDSol_sq_eq`, `hasDerivAt_rationalDSol`,
  `deriv_rationalDSol_eq_two_r2Delta`, `hasDerivAt_rationalPhiSol`, `rationalFSol_ode_t`,
  `repairedEq5Residual_rationalFSol_eq_zero`, `psiAnsatz_rationalFSol_eq_rationalPsiSol`,
  `rationalPsiSol_isNLSSolution`.
- Section 5, line 510 slip (`{(C₁), (C₂^*), (C₃)}`):
  `condC2Star_hyperbolic_f0Sol_r2_ne_zero`.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_13838

open Real Complex

/-! ### Parameter positivity and denominator helpers under `(C₂^*)` -/

private lemma condC2Star_c2_pos {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) (hc₁ : 0 < c₁) :
    0 < c₂ :=
  pos_of_mul_pos_right (condC2Star_c1_mul_c2_pos hC) hc₁.le

private lemma condC2Star_a_mul_four_c2_div_c1 {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) :
    a * (4 * c₂ / c₁) = c₁ / 3 := by
  obtain ⟨ha, _, _⟩ := condC2Star_iff.mp hC
  have hc₁ := condC2Star_c1_ne_zero hC
  have hc₂ := condC2Star_c2_ne_zero hC
  rw [ha]
  field_simp
  norm_num

private lemma rational_hDenom_pos (c₁ z : ℝ) : 0 < 9 + 4 * c₁ ^ 2 * z ^ 2 := by positivity

private lemma rational_w_pos (c₁ z : ℝ) : 0 < 1 + 4 * (c₁ / 3) ^ 2 * z ^ 2 := by positivity

private lemma rational_denom_pos {c₁ : ℝ} (hc₁ : 0 < c₁) (t z : ℝ) :
    0 < 1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 := by positivity

/-! ### Rational squared imaginary amplitude `rationalHSol` -/

/-- Vanishing of the rational squared imaginary amplitude at `z = 0`. -/
theorem rationalHSol_zero (c₁ c₂ : ℝ) : rationalHSol c₁ c₂ 0 = 0 := by
  rw [rationalHSol_def]
  simp

/-- Satisfaction of the initial condition at `z = 0` for `rationalHSol`. -/
theorem condC1_rationalHSol_zero (c₁ c₂ : ℝ) : CondC1 (rationalHSol c₁ c₂ 0) :=
  condC1_iff.mpr (rationalHSol_zero c₁ c₂)

/-- Global nonnegativity and strict upper bound `h(z) < 4 c₂ / c₁` under `(C₂^*)`. -/
theorem rationalHSol_bounds {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) (z : ℝ) :
    0 ≤ rationalHSol c₁ c₂ z ∧ rationalHSol c₁ c₂ z < 4 * c₂ / c₁ := by
  rw [rationalHSol_def]
  have hmul : 0 < c₁ * c₂ := condC2Star_c1_mul_c2_pos hC
  have hc₁ : c₁ ≠ 0 := condC2Star_c1_ne_zero hC
  have hden : 0 < 9 + 4 * c₁ ^ 2 * z ^ 2 := rational_hDenom_pos c₁ z
  have hnum : 0 ≤ 16 * c₁ * c₂ * z ^ 2 := by
    rw [mul_assoc 16 c₁ c₂]
    exact mul_nonneg (mul_nonneg (by norm_num) hmul.le) (sq_nonneg z)
  refine ⟨div_nonneg hnum hden.le, ?_⟩
  rw [← sub_pos, show 4 * c₂ / c₁ - 16 * c₁ * c₂ * z ^ 2 / (9 + 4 * c₁ ^ 2 * z ^ 2) =
      36 * (c₁ * c₂) / (c₁ ^ 2 * (9 + 4 * c₁ ^ 2 * z ^ 2)) by field_simp; ring]
  exact div_pos (mul_pos (by norm_num) hmul) (mul_pos (sq_pos_of_ne_zero hc₁) hden)

/-- Pointwise derivative of `rationalHSol` on `ℝ`. -/
theorem hasDerivAt_rationalHSol (c₁ c₂ z : ℝ) :
    HasDerivAt (rationalHSol c₁ c₂)
      (288 * c₁ * c₂ * z / (9 + 4 * c₁ ^ 2 * z ^ 2) ^ 2) z := by
  have hfun : rationalHSol c₁ c₂ =
      fun s ↦ 16 * c₁ * c₂ * s ^ 2 / (9 + 4 * c₁ ^ 2 * s ^ 2) :=
    funext fun s ↦ rationalHSol_def c₁ c₂ s
  rw [hfun]
  have hN : HasDerivAt (fun s ↦ 16 * c₁ * c₂ * s ^ 2) (16 * c₁ * c₂ * (2 * z)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_mul (16 * c₁ * c₂))
  have hD : HasDerivAt (fun s ↦ 9 + 4 * c₁ ^ 2 * s ^ 2) (4 * c₁ ^ 2 * (2 * z)) z := by
    simpa using (((hasDerivAt_pow 2 z).const_mul (4 * c₁ ^ 2)).const_add 9)
  have hden : 9 + 4 * c₁ ^ 2 * z ^ 2 ≠ 0 := (rational_hDenom_pos c₁ z).ne'
  refine (hN.div hD hden).congr_deriv ?_
  field_simp; ring

private lemma r1Eval_condC2Star {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) (h : ℝ) :
    r1Eval a c₁ c₂ c₃ h = -16 * a ^ 2 * h * (h - 4 * c₂ / c₁) ^ 3 := by
  obtain ⟨ha, hc₃, _⟩ := condC2Star_iff.mp hC
  have hc₁ := condC2Star_c1_ne_zero hC
  have hc₂ := condC2Star_c2_ne_zero hC
  rw [r1Eval_def, r1Alpha_apply, r1Beta_apply, r1Gamma_apply, r1Delta_apply, ha, hc₃]
  field_simp; ring

/-- Verification that `rationalHSol` solves the quartic ODE `(h')² = R₁(h)` for all `z : ℝ`. -/
theorem deriv_sq_rationalHSol_eq_r1Eval {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) (z : ℝ) :
    (deriv (rationalHSol c₁ c₂) z) ^ 2 = r1Eval a c₁ c₂ c₃ (rationalHSol c₁ c₂ z) := by
  obtain ⟨ha, _, _⟩ := condC2Star_iff.mp hC
  have hc₁ := condC2Star_c1_ne_zero hC
  have hc₂ := condC2Star_c2_ne_zero hC
  have hden : 9 + 4 * c₁ ^ 2 * z ^ 2 ≠ 0 := (rational_hDenom_pos c₁ z).ne'
  rw [(hasDerivAt_rationalHSol c₁ c₂ z).deriv, r1Eval_condC2Star hC, rationalHSol_def, ha]
  field_simp; ring

/-! ### Imaginary amplitude `rationalDSol` and phase `rationalPhiSol` -/

/-- Exact square and signed square-root identities relating `rationalDSol` and `rationalHSol`. -/
theorem rationalDSol_sq_eq {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) (hc₁ : 0 < c₁) (z : ℝ) :
    (rationalDSol c₁ c₂ z) ^ 2 = rationalHSol c₁ c₂ z ∧
      rationalDSol c₁ c₂ z = -Real.sign z * Real.sqrt (rationalHSol c₁ c₂ z) := by
  have hc₂ : 0 < c₂ := condC2Star_c2_pos hC hc₁
  have hw : 0 < 1 + 4 * (c₁ / 3) ^ 2 * z ^ 2 := rational_w_pos c₁ z
  have hamp : 0 ≤ 4 * c₂ / c₁ := div_nonneg (by positivity) hc₁.le
  have hsq : (rationalDSol c₁ c₂ z) ^ 2 = rationalHSol c₁ c₂ z := by
    rw [rationalDSol_def, rationalHSol_def, div_pow, mul_pow, mul_pow, neg_sq,
      Real.sq_sqrt hamp, Real.sq_sqrt hw.le]
    field_simp [hc₁.ne']; ring
  refine ⟨hsq, ?_⟩
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hd_nonneg : 0 ≤ rationalDSol c₁ c₂ z := by
      rw [rationalDSol_def]
      refine div_nonneg ?_ (Real.sqrt_nonneg _)
      have hmul : 0 ≤ -(2 * (c₁ / 3) * z) := by nlinarith
      simpa [neg_mul, mul_assoc] using mul_nonneg (Real.sqrt_nonneg (4 * c₂ / c₁)) hmul
    rw [Real.sign_of_neg hz, neg_neg, one_mul, ← hsq, Real.sqrt_sq hd_nonneg]
  · simp [rationalDSol_def, rationalHSol_def]
  · have hnd_nonneg : 0 ≤ -rationalDSol c₁ c₂ z := by
      rw [rationalDSol_def, neg_mul, neg_div, neg_neg]
      exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
    rw [Real.sign_of_pos hz, neg_one_mul, ← hsq, ← neg_sq (rationalDSol c₁ c₂ z),
      Real.sqrt_sq hnd_nonneg, neg_neg]

/-- Pointwise derivative of `rationalDSol` on `ℝ`. -/
theorem hasDerivAt_rationalDSol (c₁ c₂ z : ℝ) :
    HasDerivAt (rationalDSol c₁ c₂)
      (-(2 * (c₁ / 3) * Real.sqrt (4 * c₂ / c₁)) /
        ((1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) *
          Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2))) z := by
  have hfun : rationalDSol c₁ c₂ =
      fun s ↦ -Real.sqrt (4 * c₂ / c₁) * (2 * (c₁ / 3) * s) /
        Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * s ^ 2) :=
    funext fun s ↦ rationalDSol_def c₁ c₂ s
  rw [hfun]
  have hw : 0 < 1 + 4 * (c₁ / 3) ^ 2 * z ^ 2 := rational_w_pos c₁ z
  have hsw : Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hN : HasDerivAt (fun s ↦ -Real.sqrt (4 * c₂ / c₁) * (2 * (c₁ / 3) * s))
      (-Real.sqrt (4 * c₂ / c₁) * (2 * (c₁ / 3) * 1)) z :=
    ((hasDerivAt_id z).const_mul (2 * (c₁ / 3))).const_mul (-Real.sqrt (4 * c₂ / c₁))
  have hW : HasDerivAt (fun s ↦ 1 + 4 * (c₁ / 3) ^ 2 * s ^ 2)
      (4 * (c₁ / 3) ^ 2 * (2 * z)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_mul (4 * (c₁ / 3) ^ 2)).const_add 1
  have hD := (Real.hasDerivAt_sqrt hw.ne').comp z hW
  refine (hN.div hD hsw).congr_deriv ?_
  dsimp only [Function.comp_def]
  generalize hS_def : Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) = S
  have hsq : S ^ 2 = 1 + 4 * (c₁ / 3) ^ 2 * z ^ 2 := by rw [← hS_def, Real.sq_sqrt hw.le]
  have hS0 : S ≠ 0 := by rw [← hS_def]; exact hsw
  field_simp [hS0]; rw [hsq]; ring

private lemma r2Radicand_condC2Star {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) (h : ℝ) :
    r2Radicand a c₁ c₂ c₃ h = 4 * a ^ 2 * (4 * c₂ / c₁ - h) ^ 3 := by
  obtain ⟨ha, hc₃, _⟩ := condC2Star_iff.mp hC
  have hc₁ := condC2Star_c1_ne_zero hC
  have hc₂ := condC2Star_c2_ne_zero hC
  rw [r2Radicand_def, ha, hc₃]; field_simp; ring

private lemma r2Radicand_rational_sq (c₁ c₂ z A S : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hS0 : S ≠ 0) (hden9 : 9 + 4 * c₁ ^ 2 * z ^ 2 ≠ 0) (hA2 : A ^ 2 = 4 * c₂ / c₁)
    (hS2 : S ^ 2 = 1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) :
    4 * (c₁ ^ 2 / (12 * c₂)) ^ 2 *
        (4 * c₂ / c₁ - 16 * c₁ * c₂ * z ^ 2 / (9 + 4 * c₁ ^ 2 * z ^ 2)) ^ 3 =
      (2 * (c₁ / 3) * A / ((1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) * S)) ^ 2 := by
  field_simp [hc₁, hc₂, hS0, hden9]; ring_nf; simp only [hA2, hS2]; field_simp [hc₁]; ring

private lemma sqrt_r2Radicand_rationalHSol {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃)
    (hc₁ : 0 < c₁) (z : ℝ) :
    Real.sqrt (r2Radicand a c₁ c₂ c₃ (rationalHSol c₁ c₂ z)) =
      2 * (c₁ / 3) * Real.sqrt (4 * c₂ / c₁) /
        ((1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) * Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2)) := by
  obtain ⟨ha, _, _⟩ := condC2Star_iff.mp hC
  have hc₂ : 0 < c₂ := condC2Star_c2_pos hC hc₁
  have hw : 0 < 1 + 4 * (c₁ / 3) ^ 2 * z ^ 2 := rational_w_pos c₁ z
  have hpos : 0 ≤ 2 * (c₁ / 3) * Real.sqrt (4 * c₂ / c₁) /
      ((1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) * Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2)) := by
    positivity
  have hsq : r2Radicand a c₁ c₂ c₃ (rationalHSol c₁ c₂ z) =
      (2 * (c₁ / 3) * Real.sqrt (4 * c₂ / c₁) /
        ((1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) * Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2))) ^ 2 := by
    rw [r2Radicand_condC2Star hC, rationalHSol_def, ha]
    exact r2Radicand_rational_sq c₁ c₂ z _ _ hc₁.ne' hc₂.ne'
      (Real.sqrt_pos.mpr hw).ne' (rational_hDenom_pos c₁ z).ne'
      (Real.sq_sqrt (div_nonneg (by positivity) hc₁.le)) (Real.sq_sqrt hw.le)
  rw [hsq, Real.sqrt_sq hpos]

/-- Compatibility identity `d'(z) = 2 δ₂(z)` for the rational Peregrine profile. -/
theorem deriv_rationalDSol_eq_two_r2Delta {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃)
    (hc₁ : 0 < c₁) (z : ℝ) :
    deriv (rationalDSol c₁ c₂) z = 2 * r2Delta a c₁ c₂ c₃ (rationalHSol c₁ c₂ z) := by
  rw [(hasDerivAt_rationalDSol c₁ c₂ z).deriv, r2Delta_def,
    sqrt_r2Radicand_rationalHSol hC hc₁ z]
  ring

/-- Pointwise derivative of the phase `rationalPhiSol` in terms of `rationalHSol`. -/
theorem hasDerivAt_rationalPhiSol {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) (z : ℝ) :
    HasDerivAt (rationalPhiSol c₁) (c₁ - 2 * a * rationalHSol c₁ c₂ z) z := by
  have hfun : rationalPhiSol c₁ = fun s ↦ c₁ * s / 3 + Real.arctan (2 * c₁ * s / 3) :=
    funext fun s ↦ rationalPhiSol_def c₁ s
  rw [hfun]
  have h1 : HasDerivAt (fun s ↦ c₁ * s / 3) (c₁ / 3) z := by
    simpa [mul_div_assoc] using ((hasDerivAt_id z).const_mul c₁).div_const 3
  have h2 : HasDerivAt (fun s ↦ 2 * c₁ * s / 3) (2 * c₁ / 3) z := by
    simpa [mul_div_assoc] using ((hasDerivAt_id z).const_mul (2 * c₁)).div_const 3
  have hat := (Real.hasDerivAt_arctan (2 * c₁ * z / 3)).comp z h2
  obtain ⟨ha, _, _⟩ := condC2Star_iff.mp hC
  have hc₂ := condC2Star_c2_ne_zero hC
  have hden : 9 + 4 * c₁ ^ 2 * z ^ 2 ≠ 0 := (rational_hDenom_pos c₁ z).ne'
  refine (h1.add hat).congr_deriv ?_
  rw [rationalHSol_def, ha]; field_simp; ring

/-- Derivative formula `φ'(z) = c₁ - 2 a h(z)` for `rationalPhiSol`. -/
theorem deriv_rationalPhiSol {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) (z : ℝ) :
    deriv (rationalPhiSol c₁) z = c₁ - 2 * a * rationalHSol c₁ c₂ z :=
  (hasDerivAt_rationalPhiSol hC z).deriv

/-! ### Real profile `rationalFSol`, compatibility residual, and NLSE verification -/

private lemma hasDerivAt_rationalFSol_t (c₁ c₂ t z : ℝ) (hc₁ : 0 < c₁) :
    HasDerivAt (fun s ↦ rationalFSol c₁ c₂ s z)
      (16 * (c₁ / 3) * Real.sqrt (4 * c₂ / c₁) *
        Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) * t /
        (1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2) ^ 2) t := by
  have hfun : (fun s ↦ rationalFSol c₁ c₂ s z) =
      fun s ↦ Real.sqrt (4 * c₂ / c₁) *
        (2 * (c₁ / 3) * s ^ 2 - 12 * (c₁ / 3) ^ 2 * z ^ 2 - 3) /
        (Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) *
          (1 + 2 * (c₁ / 3) * s ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2)) :=
    funext fun s ↦ rationalFSol_def c₁ c₂ s z
  rw [hfun]
  have hw : 0 < 1 + 4 * (c₁ / 3) ^ 2 * z ^ 2 := rational_w_pos c₁ z
  have hsw : Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hD0 : 1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 ≠ 0 :=
    (rational_denom_pos hc₁ t z).ne'
  have hN : HasDerivAt
      (fun s ↦ Real.sqrt (4 * c₂ / c₁) *
        (2 * (c₁ / 3) * s ^ 2 - 12 * (c₁ / 3) ^ 2 * z ^ 2 - 3))
      (Real.sqrt (4 * c₂ / c₁) * (2 * (c₁ / 3) * (2 * t))) t := by
    simpa using ((((hasDerivAt_pow 2 t).const_mul (2 * (c₁ / 3))).sub_const
      (12 * (c₁ / 3) ^ 2 * z ^ 2)).sub_const 3).const_mul (Real.sqrt (4 * c₂ / c₁))
  have hD : HasDerivAt
      (fun s ↦ Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) *
        (1 + 2 * (c₁ / 3) * s ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2))
      (Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) * (2 * (c₁ / 3) * (2 * t))) t := by
    simpa using (((((hasDerivAt_pow 2 t).const_mul (2 * (c₁ / 3))).const_add 1).add_const
      (4 * (c₁ / 3) ^ 2 * z ^ 2)).const_mul (Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2)))
  refine (hN.div hD (mul_ne_zero hsw hD0)).congr_deriv ?_
  generalize hS_def : Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) = S
  have hS0 : S ≠ 0 := by rw [← hS_def]; exact hsw
  have hsq : S ^ 2 = 1 + 4 * (c₁ / 3) ^ 2 * z ^ 2 := by rw [← hS_def, Real.sq_sqrt hw.le]
  field_simp [hS0, hD0]; rw [hsq]; ring

private lemma condC2Star_a_eq_beta_div {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃)
    (hc₁ : 0 < c₁) :
    a = (c₁ / 3) / Real.sqrt (4 * c₂ / c₁) ^ 2 := by
  have hc₂ : 0 < c₂ := condC2Star_c2_pos hC hc₁
  have hamp : 0 < 4 * c₂ / c₁ := div_pos (by positivity) hc₁
  rw [Real.sq_sqrt hamp.le]
  obtain ⟨ha, _, _⟩ := condC2Star_iff.mp hC
  rw [ha]; field_simp [hc₁.ne', hc₂.ne']; ring

private lemma rationalFSol_eq_sub (c₁ c₂ t z : ℝ) :
    rationalFSol c₁ c₂ t z =
      Real.sqrt (4 * c₂ / c₁) *
          ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2) -
            4 * (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2)) /
        (Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) *
          (1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2)) := by
  rw [rationalFSol_def]; ring

private lemma rationalFSol_ode_t_core (β A S w D t z : ℝ) (hA0 : A ≠ 0) (hS0 : S ≠ 0)
    (hw0 : w ≠ 0) (hD0 : D ≠ 0) (hw : w = 1 + 4 * β ^ 2 * z ^ 2)
    (hD : D = 1 + 2 * β * t ^ 2 + 4 * β ^ 2 * z ^ 2) (hS2 : S ^ 2 = w) :
    (16 * β * A * S * t / D ^ 2) ^ 2 =
      -(β / A ^ 2) / 2 * (A * (D - 4 * w) / (S * D)) ^ 4 +
        (3 * β / w) * (A * (D - 4 * w) / (S * D)) ^ 2 +
        (-4 * β * A / (w * S)) * (A * (D - 4 * w) / (S * D)) + 3 / 2 * β * A ^ 2 / w ^ 2 := by
  let y := (D - 4 * w) / D
  have hf : A * (D - 4 * w) / (S * D) = A * y / S := by
    dsimp only [y]; field_simp [hS0, hD0]
  have hr2 : -(β / A ^ 2) / 2 * (A * y / S) ^ 4 + (3 * β / w) * (A * y / S) ^ 2 +
      (-4 * β * A / (w * S)) * (A * y / S) + 3 / 2 * β * A ^ 2 / w ^ 2 =
      (β * A ^ 2 / (2 * w ^ 2)) * (-(y - 1) ^ 3 * (y + 3)) := by
    field_simp [hA0, hS0, hw0]; rw [← hS2]; ring
  have hy1 : y - 1 = -4 * w / D := by dsimp only [y]; field_simp [hD0]; ring
  have hy3 : y + 3 = 8 * β * t ^ 2 / D := by
    dsimp only [y]; field_simp [hD0]; rw [hD, hw]; ring
  rw [hf, hr2, hy1, hy3]; field_simp [hw0, hD0]; rw [hS2]; ring

/-- Verification of the temporal quartic ODE `(f_t)² = R₂(f, z)` for `rationalFSol`. -/
theorem rationalFSol_ode_t {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) (hc₁ : 0 < c₁)
    (t z : ℝ) :
    (deriv (fun s ↦ rationalFSol c₁ c₂ s z) t) ^ 2 =
      r2Eval a c₁ c₂ c₃ (rationalHSol c₁ c₂ z) (rationalFSol c₁ c₂ t z) := by
  obtain ⟨ha, _, _⟩ := condC2Star_iff.mp hC
  have hc₂ : 0 < c₂ := condC2Star_c2_pos hC hc₁
  have hw : 0 < 1 + 4 * (c₁ / 3) ^ 2 * z ^ 2 := rational_w_pos c₁ z
  have hsw : Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hD0 : 1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 ≠ 0 :=
    (rational_denom_pos hc₁ t z).ne'
  have hden9 : 9 + 4 * c₁ ^ 2 * z ^ 2 ≠ 0 := (rational_hDenom_pos c₁ z).ne'
  have hamp : 0 < 4 * c₂ / c₁ := div_pos (by positivity) hc₁
  have hA0 : Real.sqrt (4 * c₂ / c₁) ≠ 0 := (Real.sqrt_pos.mpr hamp).ne'
  have hA2 : Real.sqrt (4 * c₂ / c₁) ^ 2 = 4 * c₂ / c₁ := Real.sq_sqrt hamp.le
  have hgam : 6 * ((c₁ - 3 * a * rationalHSol c₁ c₂ z) / 6) =
      3 * (c₁ / 3) / (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) := by
    rw [rationalHSol_def, ha]; field_simp [hc₁.ne', hc₂.ne', hw.ne', hden9]; ring
  have heps : 2 * c₂ - c₁ * rationalHSol c₁ c₂ z +
      3 / 2 * a * rationalHSol c₁ c₂ z ^ 2 =
      3 / 2 * (c₁ / 3) * Real.sqrt (4 * c₂ / c₁) ^ 2 /
        (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) ^ 2 := by
    rw [rationalHSol_def, ha, hA2]; field_simp [hc₁.ne', hc₂.ne', hw.ne', hden9]; ring
  rw [(hasDerivAt_rationalFSol_t c₁ c₂ t z hc₁).deriv, r2Eval_def, r2Alpha_apply, r2Gamma_apply,
    r2Delta_def, r2Epsilon_apply, sqrt_r2Radicand_rationalHSol hC hc₁ z, hgam, heps,
    rationalFSol_eq_sub, condC2Star_a_eq_beta_div hC hc₁]
  rw [show 4 * (-(1 / 2) * (2 * (c₁ / 3) * Real.sqrt (4 * c₂ / c₁) /
      ((1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) * Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2)))) =
      -4 * (c₁ / 3) * Real.sqrt (4 * c₂ / c₁) /
        ((1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) * Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2)) by ring]
  exact rationalFSol_ode_t_core (c₁ / 3) (Real.sqrt (4 * c₂ / c₁))
    (Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2)) _ _ t z hA0 hsw hw.ne' hD0 rfl rfl
    (Real.sq_sqrt hw.le)

private lemma hasDerivAt_rationalFSol_z (c₁ c₂ t z : ℝ) (hc₁ : 0 < c₁) :
    HasDerivAt (fun s ↦ rationalFSol c₁ c₂ t s)
      (-4 * Real.sqrt (4 * c₂ / c₁) * (c₁ / 3) ^ 2 * z *
        ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2) ^ 2 +
          4 * (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) *
            (1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2) -
          8 * (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) ^ 2) /
        ((1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) * Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) *
          (1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2) ^ 2)) z := by
  have hfun : (fun s ↦ rationalFSol c₁ c₂ t s) =
      fun s ↦ Real.sqrt (4 * c₂ / c₁) *
        (2 * (c₁ / 3) * t ^ 2 - 12 * (c₁ / 3) ^ 2 * s ^ 2 - 3) /
        (Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * s ^ 2) *
          (1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * s ^ 2)) :=
    funext fun s ↦ rationalFSol_def c₁ c₂ t s
  rw [hfun]
  have hw : 0 < 1 + 4 * (c₁ / 3) ^ 2 * z ^ 2 := rational_w_pos c₁ z
  have hsw : Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hD0 : 1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 ≠ 0 :=
    (rational_denom_pos hc₁ t z).ne'
  have hN : HasDerivAt
      (fun s ↦ Real.sqrt (4 * c₂ / c₁) *
        (2 * (c₁ / 3) * t ^ 2 - 12 * (c₁ / 3) ^ 2 * s ^ 2 - 3))
      (Real.sqrt (4 * c₂ / c₁) * (-12 * (c₁ / 3) ^ 2 * (2 * z))) z := by
    have hsub := ((hasDerivAt_pow 2 z).const_mul (12 * (c₁ / 3) ^ 2)).const_sub
      (2 * (c₁ / 3) * t ^ 2)
    simpa [neg_mul] using (hsub.sub_const 3).const_mul (Real.sqrt (4 * c₂ / c₁))
  have hW : HasDerivAt (fun s ↦ 1 + 4 * (c₁ / 3) ^ 2 * s ^ 2)
      (4 * (c₁ / 3) ^ 2 * (2 * z)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_mul (4 * (c₁ / 3) ^ 2)).const_add 1
  have hsqrtW := (Real.hasDerivAt_sqrt hw.ne').comp z hW
  have hDz : HasDerivAt (fun s ↦ 1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * s ^ 2)
      (4 * (c₁ / 3) ^ 2 * (2 * z)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_mul (4 * (c₁ / 3) ^ 2)).const_add
      (1 + 2 * (c₁ / 3) * t ^ 2)
  have hD := hsqrtW.mul hDz
  refine (hN.div hD (mul_ne_zero hsw hD0)).congr_deriv ?_
  dsimp only [Pi.mul_apply, Function.comp_def]
  generalize hS_def : Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) = S
  have hS0 : S ≠ 0 := by rw [← hS_def]; exact hsw
  have hS2 : S ^ 2 = 1 + 4 * (c₁ / 3) ^ 2 * z ^ 2 := by rw [← hS_def, Real.sq_sqrt hw.le]
  field_simp [hS0, hD0]
  rw [hS2]
  ring

private lemma repairedEq5_core (β A S w D z : ℝ) (hA0 : A ≠ 0) (hS0 : S ≠ 0)
    (hw0 : w ≠ 0) (hD0 : D ≠ 0) (hS2 : S ^ 2 = w) :
    -4 * A * β ^ 2 * z * (D ^ 2 + 4 * w * D - 8 * w ^ 2) / (w * S * D ^ 2) +
      (2 * β * A * z / S) * (3 * β / w - (β / A ^ 2) * (A * (D - 4 * w) / (S * D)) ^ 2) =
      0 := by
  field_simp [hA0, hS0, hw0, hD0]
  rw [hS2]
  ring

/-- Vanishing of the sign-repaired compatibility residual `T_corr` everywhere on `ℝ × ℝ`. -/
theorem repairedEq5Residual_rationalFSol_eq_zero {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃)
    (hc₁ : 0 < c₁) (t z : ℝ) :
    repairedEq5Residual a c₁ (rationalFSol c₁ c₂) (rationalHSol c₁ c₂) t z = 0 := by
  have hc₂ : 0 < c₂ := condC2Star_c2_pos hC hc₁
  have hw : 0 < 1 + 4 * (c₁ / 3) ^ 2 * z ^ 2 := rational_w_pos c₁ z
  have hsw : Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hD0 : 1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 ≠ 0 :=
    (rational_denom_pos hc₁ t z).ne'
  have hamp : 0 < 4 * c₂ / c₁ := div_pos (by positivity) hc₁
  have hA0 : Real.sqrt (4 * c₂ / c₁) ≠ 0 := (Real.sqrt_pos.mpr hamp).ne'
  have h3ah : c₁ - 3 * a * rationalHSol c₁ c₂ z =
      3 * (c₁ / 3) / (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) := by
    rw [rationalHSol_def]
    obtain ⟨ha, _, _⟩ := condC2Star_iff.mp hC
    rw [ha]; field_simp [hc₁.ne', hc₂.ne', hw.ne', (rational_hDenom_pos c₁ z).ne']; ring
  have hsign : Real.sign z * Real.sqrt (rationalHSol c₁ c₂ z) = -rationalDSol c₁ c₂ z := by
    linarith [(rationalDSol_sq_eq hC hc₁ z).2]
  rw [repairedEq5Residual_def, (hasDerivAt_rationalFSol_z c₁ c₂ t z hc₁).deriv, hsign,
    rationalDSol_def, h3ah, rationalFSol_eq_sub, condC2Star_a_eq_beta_div hC hc₁,
    show -(-Real.sqrt (4 * c₂ / c₁) * (2 * (c₁ / 3) * z) /
      Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2)) =
      2 * (c₁ / 3) * Real.sqrt (4 * c₂ / c₁) * z /
        Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) by ring]
  exact repairedEq5_core (c₁ / 3) (Real.sqrt (4 * c₂ / c₁))
    (Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2)) _ _ z hA0 hsw hw.ne' hD0 (Real.sq_sqrt hw.le)

private lemma psiAnsatz_algebra (A S D v : ℂ) (hS0 : S ≠ 0) (hD0 : D ≠ 0)
    (hS2 : S ^ 2 = 1 + v ^ 2) :
    (A * (D - 4 * S ^ 2) / (S * D) + Complex.I * (-A * v / S)) *
      ((1 + Complex.I * v) / S) =
      A * (1 - 4 * (1 + Complex.I * v) / D) := by
  field_simp [hS0, hD0]; rw [hS2]; ring_nf; simp only [Complex.I_sq]; ring

/-- Equivalence of the ansatz `(f + i d) exp(i φ)` with the simplified `rationalPsiSol`. -/
theorem psiAnsatz_rationalFSol_eq_rationalPsiSol {c₁ : ℝ} (hc₁ : 0 < c₁) (c₂ t z : ℝ) :
    psiAnsatz (rationalFSol c₁ c₂) (rationalDSol c₁ c₂) (rationalPhiSol c₁) t z =
      rationalPsiSol c₁ c₂ t z := by
  have hw : 0 < 1 + 4 * (c₁ / 3) ^ 2 * z ^ 2 := rational_w_pos c₁ z
  have hsw : Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hD0 : 1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 ≠ 0 :=
    (rational_denom_pos hc₁ t z).ne'
  have harg : (1 + (2 * c₁ * z / 3) ^ 2) = 1 + 4 * (c₁ / 3) ^ 2 * z ^ 2 := by ring
  have harctan : Complex.exp (Complex.I * (Real.arctan (2 * c₁ * z / 3) : ℂ)) =
      ((1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) /
        (Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) : ℂ)) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arctan, Real.sin_arctan, harg]
    push_cast; ring
  let A : ℂ := (Real.sqrt (4 * c₂ / c₁) : ℂ)
  let S : ℂ := (Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) : ℂ)
  let D : ℂ := ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ)
  let v : ℂ := ((2 * ((c₁ / 3) * z) : ℝ) : ℂ)
  have hswC : S ≠ 0 := Complex.ofReal_ne_zero.mpr hsw
  have hDC : D ≠ 0 := Complex.ofReal_ne_zero.mpr hD0
  have hS2 : S ^ 2 = 1 + v ^ 2 := by
    dsimp only [S, v]; rw [← Complex.ofReal_pow, Real.sq_sqrt hw.le]; push_cast; ring
  have hnum : ((2 * (c₁ / 3) * t ^ 2 - 12 * (c₁ / 3) ^ 2 * z ^ 2 - 3 : ℝ) : ℂ) =
      D - 4 * S ^ 2 := by
    dsimp only [D, S]; rw [← Complex.ofReal_pow, Real.sq_sqrt hw.le]; push_cast; ring
  have hf_eq :
      ((Real.sqrt (4 * c₂ / c₁) * (2 * (c₁ / 3) * t ^ 2 - 12 * (c₁ / 3) ^ 2 * z ^ 2 - 3) /
          (Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) *
            (1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2)) : ℝ) : ℂ) =
        A * (D - 4 * S ^ 2) / (S * D) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, hnum]
  have hd_eq :
      ((-Real.sqrt (4 * c₂ / c₁) * (2 * (c₁ / 3) * z) /
          Real.sqrt (1 + 4 * (c₁ / 3) ^ 2 * z ^ 2) : ℝ) : ℂ) = -A * v / S := by
    dsimp only [A, S, v]; push_cast; ring
  have hv_eq : 1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ) = 1 + Complex.I * v := by
    dsimp only [v]; push_cast; ring
  have hphase : Complex.I * ((c₁ * z / 3 : ℝ) : ℂ) = Complex.I * (((c₁ / 3) * z : ℝ) : ℂ) := by
    push_cast; ring
  rw [psiAnsatz_def, rationalPhiSol_def, Complex.ofReal_add, mul_add, Complex.exp_add, harctan,
    rationalFSol_def, rationalDSol_def, rationalPsiSol_def, hf_eq, hd_eq, hv_eq, hphase]
  calc
    (A * (D - 4 * S ^ 2) / (S * D) + Complex.I * (-A * v / S)) *
        (Complex.exp (Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) * ((1 + Complex.I * v) / S)) =
        (A * (D - 4 * S ^ 2) / (S * D) + Complex.I * (-A * v / S)) *
          ((1 + Complex.I * v) / S) *
          Complex.exp (Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) := by ring
    _ = A * (1 - 4 * (1 + Complex.I * v) / D) *
          Complex.exp (Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) := by
        rw [psiAnsatz_algebra A S D v hswC hDC hS2]

private lemma contDiff_rationalPsiSol_t {c₁ : ℝ} (hc₁ : 0 < c₁) (c₂ z : ℝ) :
    ContDiff ℝ 2 (fun t ↦ rationalPsiSol c₁ c₂ t z) := by
  have hfun : (fun t ↦ rationalPsiSol c₁ c₂ t z) =
      fun t ↦ (Real.sqrt (4 * c₂ / c₁) : ℂ) *
        (1 - 4 * (1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) /
          ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) :=
    funext fun t ↦ rationalPsiSol_def c₁ c₂ t z
  rw [hfun]
  have hD : ContDiff ℝ 2 (fun t : ℝ ↦
      1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2) :=
    ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).add contDiff_const)
  have hinv : ContDiff ℝ 2 (fun t : ℝ ↦
      ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ)⁻¹) := by
    simpa only [Function.comp_def, Pi.inv_apply, Complex.ofRealCLM_apply,
        Complex.ofReal_inv] using
      Complex.ofRealCLM.contDiff.comp (hD.inv fun t ↦ (rational_denom_pos hc₁ t z).ne')
  simpa only [div_eq_mul_inv] using
    ((contDiff_const.mul (contDiff_const.sub (contDiff_const.mul hinv))).mul contDiff_const)

private lemma hasDerivAt_denom_t (β t z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 + 2 * β * s ^ 2 + 4 * β ^ 2 * z ^ 2) (4 * β * t) t := by
  have hp := (((hasDerivAt_pow 2 t).const_mul (2 * β)).const_add 1).add_const (4 * β ^ 2 * z ^ 2)
  exact hp.congr_deriv (by ring)

private lemma hasDerivAt_rationalPsiSol_t {c₁ : ℝ} (hc₁ : 0 < c₁) (c₂ t z : ℝ) :
    HasDerivAt (fun s ↦ rationalPsiSol c₁ c₂ s z)
      ((Real.sqrt (4 * c₂ / c₁) : ℂ) *
        (4 * (1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) *
          ((4 * (c₁ / 3) * t : ℝ) : ℂ) /
          ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) ^ 2) *
        Complex.exp (Complex.I * (((c₁ / 3) * z : ℝ) : ℂ))) t := by
  have hfun : (fun s ↦ rationalPsiSol c₁ c₂ s z) =
      fun s ↦ (Real.sqrt (4 * c₂ / c₁) : ℂ) *
        (1 - 4 * (1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) /
          ((1 + 2 * (c₁ / 3) * s ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) :=
    funext fun s ↦ rationalPsiSol_def c₁ c₂ s z
  rw [hfun]
  have hD : HasDerivAt (fun s : ℝ ↦
      ((1 + 2 * (c₁ / 3) * s ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ))
      ((4 * (c₁ / 3) * t : ℝ) : ℂ) t := (hasDerivAt_denom_t (c₁ / 3) t z).ofReal_comp
  have hD0 : ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (rational_denom_pos hc₁ t z).ne'
  have hquot := ((hasDerivAt_const t (4 * (1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)))).div
    hD hD0).const_sub 1
  exact ((hquot.const_mul _).mul_const _).congr_deriv (by ring)

private lemma iteratedDeriv_two_rationalPsiSol_t {c₁ : ℝ} (hc₁ : 0 < c₁) (c₂ t z : ℝ) :
    iteratedDeriv 2 (fun s ↦ rationalPsiSol c₁ c₂ s z) t =
      (Real.sqrt (4 * c₂ / c₁) : ℂ) *
        (16 * ((c₁ / 3 : ℝ) : ℂ) * (1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) *
          ((1 - 6 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) /
          ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) ^ 3) *
        Complex.exp (Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun s ↦ rationalPsiSol c₁ c₂ s z) =
      fun s : ℝ ↦ (Real.sqrt (4 * c₂ / c₁) : ℂ) *
        (16 * ((c₁ / 3 : ℝ) : ℂ) * (1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ))) *
        ((s : ℂ) / ((1 + 2 * (c₁ / 3) * s ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) ^ 2) *
        Complex.exp (Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) := by
    ext s; rw [(hasDerivAt_rationalPsiSol_t hc₁ c₂ s z).deriv]; push_cast; ring
  rw [hd1]
  have hD : HasDerivAt (fun s : ℝ ↦
      ((1 + 2 * (c₁ / 3) * s ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) ^ 2)
      (2 * ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) *
        ((4 * (c₁ / 3) * t : ℝ) : ℂ)) t := by
    have hDr2 : HasDerivAt
        (fun s : ℝ ↦ (1 + 2 * (c₁ / 3) * s ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2) ^ 2)
        ((2 * (1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2)) * (4 * (c₁ / 3) * t)) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_pow 2 (1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2)).comp t
          (hasDerivAt_denom_t (c₁ / 3) t z)
    simpa only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      hDr2.ofReal_comp
  have hD0 : ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (rational_denom_pos hc₁ t z).ne'
  have hq : HasDerivAt (fun s : ℝ ↦
      (s : ℂ) / ((1 + 2 * (c₁ / 3) * s ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) ^ 2)
      (((1 - 6 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) /
        ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) ^ 3) t := by
    refine ((hasDerivAt_id t).ofReal_comp.div hD (pow_ne_zero 2 hD0)).congr_deriv ?_
    dsimp only [id_eq]; push_cast; field_simp [hD0]; ring
  exact (((hq.const_mul _).mul_const _).congr_deriv (by ring)).deriv

private lemma hasDerivAt_rationalPsiSol_z {c₁ : ℝ} (hc₁ : 0 < c₁) (c₂ t z : ℝ) :
    HasDerivAt (fun s ↦ rationalPsiSol c₁ c₂ t s)
      ((Real.sqrt (4 * c₂ / c₁) : ℂ) *
        ((-4 * (2 * Complex.I * ((c₁ / 3 : ℝ) : ℂ) *
            ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) -
            (1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) *
              ((8 * (c₁ / 3) ^ 2 * z : ℝ) : ℂ)) /
          ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) ^ 2) +
        (1 - 4 * (1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) /
          ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ)) *
          (Complex.I * ((c₁ / 3 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (((c₁ / 3) * z : ℝ) : ℂ))) z := by
  have hfun : (fun s ↦ rationalPsiSol c₁ c₂ t s) =
      fun s ↦ (Real.sqrt (4 * c₂ / c₁) : ℂ) *
        (1 - 4 * (1 + 2 * Complex.I * (((c₁ / 3) * s : ℝ) : ℂ)) /
          ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * s ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((c₁ / 3) * s : ℝ) : ℂ)) :=
    funext fun s ↦ rationalPsiSol_def c₁ c₂ t s
  rw [hfun]
  have hD0 : ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (rational_denom_pos hc₁ t z).ne'
  have hr : HasDerivAt (fun s : ℝ ↦ (c₁ / 3) * s) (c₁ / 3) z := by
    simpa using (hasDerivAt_id z).const_mul (c₁ / 3)
  have hN : HasDerivAt (fun s : ℝ ↦ 1 + 2 * Complex.I * (((c₁ / 3) * s : ℝ) : ℂ))
      (2 * Complex.I * ((c₁ / 3 : ℝ) : ℂ)) z := by
    simpa using (hr.ofReal_comp.const_mul (2 * Complex.I)).const_add 1
  have hD : HasDerivAt (fun s : ℝ ↦
      ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * s ^ 2 : ℝ) : ℂ))
      ((8 * (c₁ / 3) ^ 2 * z : ℝ) : ℂ) z := by
    have hp := ((hasDerivAt_pow 2 z).const_mul (4 * (c₁ / 3) ^ 2)).const_add
      (1 + 2 * (c₁ / 3) * t ^ 2)
    exact (hp.congr_deriv (by ring)).ofReal_comp
  have hM := ((hN.const_mul 4).div hD hD0).const_sub 1
  have hE := (Complex.hasDerivAt_exp _).comp z (hr.ofReal_comp.const_mul Complex.I)
  refine (((hM.const_mul (Real.sqrt (4 * c₂ / c₁) : ℂ)).mul hE).congr_deriv ?_)
  simp only [Pi.div_apply, Function.comp_apply]; push_cast; ring

private lemma peregrine_pde_algebra (β t z : ℂ)
    (hD : 1 + 2 * β * t ^ 2 + 4 * β ^ 2 * z ^ 2 ≠ 0) :
    let D := 1 + 2 * β * t ^ 2 + 4 * β ^ 2 * z ^ 2
    Complex.I * ((-4 * (2 * Complex.I * β * D -
        (1 + 2 * Complex.I * (β * z)) * (8 * β ^ 2 * z)) / D ^ 2) +
      (1 - 4 * (1 + 2 * Complex.I * (β * z)) / D) * (Complex.I * β)) +
    16 * β * (1 + 2 * Complex.I * (β * z)) *
      (1 - 6 * β * t ^ 2 + 4 * β ^ 2 * z ^ 2) / D ^ 3 +
    (β * ((D - 4) ^ 2 + 64 * β ^ 2 * z ^ 2) / D ^ 2) *
      (1 - 4 * (1 + 2 * Complex.I * (β * z)) / D) = 0 := by
  intro D
  have hD' : D ≠ 0 := hD
  field_simp [hD']; ring_nf
  simp only [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring,
    Complex.I_sq]
  ring

/-- Global classical NLS solution theorem `i Ψ_z + Ψ_{tt} + a |Ψ|² Ψ = 0` for
`rationalPsiSol`. -/
theorem rationalPsiSol_isNLSSolution {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃)
    (hc₁ : 0 < c₁) :
    PaperLib.PDE.IsNLSSolution a id (fun z t ↦ rationalPsiSol c₁ c₂ t z) := by
  rw [PaperLib.PDE.isNLSSolution_def]
  refine ⟨fun z t ↦ (hasDerivAt_rationalPsiSol_z hc₁ c₂ t z).differentiableAt,
    fun z ↦ contDiff_rationalPsiSol_t hc₁ c₂ z, fun z t ↦ ?_⟩
  have hc₂ : 0 < c₂ := condC2Star_c2_pos hC hc₁
  have hD0 : 1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 ≠ 0 :=
    (rational_denom_pos hc₁ t z).ne'
  have hDC : ((1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hD0
  let D : ℝ := 1 + 2 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2
  let M : ℂ := 1 - 4 * (1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) / (D : ℂ)
  have hDC' : (D : ℂ) ≠ 0 := hDC
  have hnorm_E : ‖Complex.exp (Complex.I * (((c₁ / 3) * z : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I ((c₁ / 3) * z)
  have hnorm_A : ‖(Real.sqrt (4 * c₂ / c₁) : ℂ)‖ ^ 2 = 4 * c₂ / c₁ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (div_nonneg (by positivity) hc₁.le)]
  have hnorm_M : ‖M‖ ^ 2 =
      ((D - 4) ^ 2 + 64 * (c₁ / 3) ^ 2 * z ^ 2) / D ^ 2 := by
    have hM_eq : M =
        (((D - 4 : ℝ) : ℂ) + ((-8 * ((c₁ / 3) * z) : ℝ) : ℂ) * Complex.I) / (D : ℂ) := by
      dsimp only [M]; field_simp [hDC']; push_cast; ring
    rw [hM_eq, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnum : ‖((D - 4 : ℝ) : ℂ) + ((-8 * ((c₁ / 3) * z) : ℝ) : ℂ) * Complex.I‖ ^ 2 =
        (D - 4) ^ 2 + 64 * (c₁ / 3) ^ 2 * z ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hnum]
  have hnorm_u : ‖rationalPsiSol c₁ c₂ t z‖ ^ 2 = (4 * c₂ / c₁) * ‖M‖ ^ 2 := by
    rw [rationalPsiSol_def]
    change ‖(Real.sqrt (4 * c₂ / c₁) : ℂ) * M *
      Complex.exp (Complex.I * (((c₁ / 3) * z : ℝ) : ℂ))‖ ^ 2 = _
    rw [norm_mul, norm_mul, hnorm_E, mul_one, mul_pow, hnorm_A]
  have ha_mul : ((a * id (‖rationalPsiSol c₁ c₂ t z‖ ^ 2) : ℝ) : ℂ) =
      (((c₁ / 3) * ((D - 4) ^ 2 + 64 * (c₁ / 3) ^ 2 * z ^ 2) / D ^ 2 : ℝ) : ℂ) := by
    rw [id_eq, hnorm_u, hnorm_M]
    have hcoeffC : (a : ℂ) * (4 * (c₂ : ℂ) / (c₁ : ℂ)) = ((c₁ / 3 : ℝ) : ℂ) := by
      exact_mod_cast condC2Star_a_mul_four_c2_div_c1 hC
    push_cast; rw [← mul_assoc (a : ℂ), hcoeffC]; push_cast; ring
  have hinner :
      Complex.I * ((-4 * (2 * Complex.I * ((c₁ / 3 : ℝ) : ℂ) * (D : ℂ) -
          (1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) * ((8 * (c₁ / 3) ^ 2 * z : ℝ) : ℂ)) /
          (D : ℂ) ^ 2) +
        (1 - 4 * (1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) / (D : ℂ)) *
          (Complex.I * ((c₁ / 3 : ℝ) : ℂ))) +
      16 * ((c₁ / 3 : ℝ) : ℂ) * (1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) *
        ((1 - 6 * (c₁ / 3) * t ^ 2 + 4 * (c₁ / 3) ^ 2 * z ^ 2 : ℝ) : ℂ) / (D : ℂ) ^ 3 +
      (((c₁ / 3) * ((D - 4) ^ 2 + 64 * (c₁ / 3) ^ 2 * z ^ 2) / D ^ 2 : ℝ) : ℂ) *
        (1 - 4 * (1 + 2 * Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) / (D : ℂ)) = 0 := by
    dsimp only [D]; push_cast at hDC ⊢
    exact peregrine_pde_algebra ((c₁ : ℂ) / 3) (t : ℂ) (z : ℂ) hDC
  dsimp only [D] at ha_mul hinner
  rw [(hasDerivAt_rationalPsiSol_z hc₁ c₂ t z).deriv,
    iteratedDeriv_two_rationalPsiSol_t hc₁ c₂ t z, ha_mul, rationalPsiSol_def]
  linear_combination
    (Real.sqrt (4 * c₂ / c₁) : ℂ) * Complex.exp (Complex.I * (((c₁ / 3) * z : ℝ) : ℂ)) * hinner

/-! ### Counterexample to hyperbolic `(C₃)` compatibility under `(C₂^*)` -/

/-- Counterexample showing that the hyperbolic `(C₃)` initial profile `f0Sol` does not in general
satisfy `R₂(f₀(0), 0) = 0` under `(C₂^*)`. -/
theorem condC2Star_hyperbolic_f0Sol_r2_ne_zero :
    CondC2Star 1 3 (3 / 4) 4 ∧
      r2Eval 1 3 (3 / 4) 4 (rationalHSol 3 (3 / 4) 0) (f0Sol 3 (3 / 4) 0) ≠ 0 := by
  refine ⟨by rw [condC2Star_iff]; norm_num, ?_⟩
  rw [rationalHSol_zero, f0Sol_def]
  have hnot : ¬ ((3 : ℝ) < 0) := by norm_num
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  have hsqrt4 : Real.sqrt ((3 / 4 : ℝ) / 3) = 1 / 2 := by
    rw [show (3 / 4 : ℝ) / 3 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hf0 : -2 * Real.sqrt ((3 / 4 : ℝ) / 3) *
      ((Real.sqrt (1 + Real.cosh (3 * 0)) + 2) / Real.sqrt (Real.cosh (3 * 0))) =
      -(Real.sqrt 2 + 2) := by
    rw [hsqrt4]
    simp only [mul_zero, Real.cosh_zero, Real.sqrt_one, div_one, one_add_one_eq_two]
    ring
  rw [hf0, r2Eval_def, r2Alpha_apply, r2Gamma_apply, r2Delta_def, r2Radicand_def, r2Epsilon_apply]
  have hrad : (4 - (3 ^ 2 + 4 * 1 * (3 / 4)) * 0 + 4 * 1 * 3 * 0 ^ 2 -
      4 * 1 ^ 2 * 0 ^ 3 : ℝ) = 2 ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by norm_num)]
  have hval : (-1 / 2 : ℝ) * (-(Real.sqrt 2 + 2)) ^ 4 +
      6 * ((3 - 3 * 1 * 0) / 6) * (-(Real.sqrt 2 + 2)) ^ 2 +
      4 * (-(1 / 2) * 2) * (-(Real.sqrt 2 + 2)) +
      (2 * (3 / 4) - 3 * 0 + (3 / 2) * 1 * 0 ^ 2) =
      -(13 / 2 : ℝ) - 8 * Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs2]
    have hs4 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num
    ring_nf; rw [hs2, hs3, hs4]; ring
  rw [hval]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end Papers.arxiv_2604_13838

end
end
