module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie C. Blackwood, Katerina Nik, Simon
   Nik, "Dynamics of Coral-Macroalgae Interactions under Crowding", arXiv:2606.14955,
   https://arxiv.org/abs/2606.14955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Bendixson
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Dynamics.Flow.InvariantSubmanifold
public import Papers.arxiv_2606_14955.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Nullclines and Local Stability of Boundary Equilibria

This module formalizes Section 3 of Blackwood, Nik, and Nik
(`arXiv:2606.14955`):

- **Subsection 3.1**: Smoothness and monotonicity of the macroalgal
  nullcline `y = M(x)` (Eq. (3.1)) and coral nullcline `x = K(y)` (Eq. (3.5)), boundary
  intercepts `y_A, x_B, y_C, x_D` (Eqs. (3.2)--(3.7)), strict monotonicity
  (Eq. (3.4), Eq. (3.8)), `C¹` extension of `K` to `[0, y_C]` when `δ ≥ 1`, and
  partial derivative signs (Eq. (3.9)).
- **Lemma 3.1**: Classification of boundary equilibria on
  `\partial\Omega = \overline{\Omega} \setminus \Omega` into `O = (0, 0)`, `B = (x_B, 0)`, and
  `C = (0, y_C)`.
- **Lemma 3.2**: Unconditional instability of `O = (0, 0)` as an unstable
  node under `(GA)`.
- **Theorem 3.3**: Local stability switching of `B = (x_B, 0)` across
  `g₁ = γ(a + m₀)/(a + b) - n` (Eq. (3.11)).
- **Theorem 3.5**: Local stability switching of `C = (0, y_C)` across
  `g₀ = (1 - y_C)(γ - n + (a - γ) y_C)` (Eq. (3.12)).
- **Lemma 3.7**: Strict threshold ordering `0 < g₀ < g₁ < γ - n` under
  `(GA)`.
- **Remark 3.8**: Monotonicity of critical eigenvalues in `g`,
  bistability of `B` and `C` on `(g₀, g₁)`, and geometric intercept equivalences
  `g > g₀ ↔ y_C > y_A` and `g < g₁ ↔ x_D < x_B`.
-/

public section

open Filter Matrix Set Topology
open scoped ContDiff

namespace Papers.arxiv_2606_14955

noncomputable section

/-! ### 1. Nullcline Properties and Partial Derivatives (Subsection 3.1) -/

private def macroRadicand (p : ModelParams) (x : ℝ) : ℝ :=
  (p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a)

private lemma macroRadicand_pos {p : ModelParams} (h : GeneralAssumptions p) (x : ℝ) :
    0 < macroRadicand p x := by
  have h1 : 0 ≤ (p.γ * x + p.n - p.a) ^ 2 := sq_nonneg _
  have h2 : 0 < 4 * p.g * (p.γ - p.a) := mul_pos (mul_pos (by norm_num) h.g_pos) h.γ_sub_a_pos
  dsimp [macroRadicand]
  linarith

private lemma abs_lt_sqrt_macroRadicand {p : ModelParams} (h : GeneralAssumptions p) (x : ℝ) :
    |p.γ * x + p.n - p.a| < Real.sqrt (macroRadicand p x) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  have h2 : 0 < 4 * p.g * (p.γ - p.a) := mul_pos (mul_pos (by norm_num) h.g_pos) h.γ_sub_a_pos
  dsimp [macroRadicand]
  linarith

/-- The macroalgal nullcline `M` is `C^∞`-smooth on `ℝ` (and hence on `[0, ∞)`, line 319). -/
theorem contDiff_macroNullcline {p : ModelParams} (h : GeneralAssumptions p) :
    ContDiff ℝ ∞ (macroNullcline p) := by
  have hrad : ContDiff ℝ ∞ (macroRadicand p) :=
    (((contDiff_const.mul contDiff_id).add contDiff_const).sub contDiff_const).pow 2 |>.add
      contDiff_const
  have hsqrt : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.sqrt (macroRadicand p x)) := by
    have hfun : (fun t : ℝ ↦ Real.sqrt (macroRadicand p t)) =
        fun t : ℝ ↦ (macroRadicand p t) ^ (1 / 2 : ℝ) :=
      funext fun t ↦ Real.sqrt_eq_rpow (macroRadicand p t)
    rw [hfun, contDiff_infty]
    intro n
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (Real.contDiffAt_rpow_const (Or.inl (macroRadicand_pos h x).ne')).comp x
      (hrad.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hlin : ContDiff ℝ ∞ (fun x : ℝ ↦ 2 * p.γ - p.a - p.n - p.γ * x) :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  exact (hlin.sub hsqrt).div_const (2 * (p.γ - p.a))

/-- The macroalgal nullcline branch `M(x)` lies strictly below `1` for all `x ∈ ℝ` (Eq. (3.1)). -/
theorem macroNullcline_lt_one {p : ModelParams} (h : GeneralAssumptions p) (x : ℝ) :
    macroNullcline p x < 1 := by
  have hγa : 0 < 2 * (p.γ - p.a) := mul_pos two_pos h.γ_sub_a_pos
  rw [macroNullcline_apply, div_lt_one hγa]
  have habs := abs_lt_sqrt_macroRadicand h x
  dsimp [macroRadicand] at habs
  have hle : -(p.γ * x + p.n - p.a) ≤ |p.γ * x + p.n - p.a| := neg_le_abs _
  linarith

/-- For `y < 1`, the macroalgal per-capita growth factor `F(x, y)` vanishes if and only if
`y = M(x)` (Eq. (3.1)). -/
theorem macroFactor_eq_zero_iff {p : ModelParams} (h : GeneralAssumptions p) (x : ℝ) {y : ℝ}
    (hy : y < 1) :
    macroFactor p x y = 0 ↔ y = macroNullcline p x := by
  have h1y : 0 < 1 - y := sub_pos.mpr hy
  have hγa : 0 < p.γ - p.a := h.γ_sub_a_pos
  have h2γa : 0 < 2 * (p.γ - p.a) := mul_pos two_pos hγa
  set R : ℝ := macroRadicand p x
  set S : ℝ := Real.sqrt R
  have hR_pos : 0 < R := macroRadicand_pos h x
  have hS_sq : S ^ 2 = R := Real.sq_sqrt hR_pos.le
  have hS_gt : |p.γ * x + p.n - p.a| < S := abs_lt_sqrt_macroRadicand h x
  set y₁ : ℝ := (2 * p.γ - p.a - p.n - p.γ * x - S) / (2 * (p.γ - p.a))
  set y₂ : ℝ := (2 * p.γ - p.a - p.n - p.γ * x + S) / (2 * (p.γ - p.a))
  have hy₁_eq : y₁ = macroNullcline p x := rfl
  have hy₂_gt_one : 1 < y₂ := by
    rw [one_lt_div h2γa]
    have hle : p.γ * x + p.n - p.a ≤ |p.γ * x + p.n - p.a| := le_abs_self _
    linarith
  have hquad : macroFactor p x y * (1 - y) = (p.γ - p.a) * ((y - y₁) * (y - y₂)) := by
    rw [macroFactor_apply, sub_mul, div_mul_cancel₀ _ h1y.ne']
    have hprod : (y - y₁) * (y - y₂) =
        y ^ 2 - (2 * p.γ - p.a - p.n - p.γ * x) / (p.γ - p.a) * y +
          ((2 * p.γ - p.a - p.n - p.γ * x) ^ 2 - S ^ 2) / (4 * (p.γ - p.a) ^ 2) := by
      dsimp [y₁, y₂]
      field_simp [hγa.ne']
      ring
    rw [hprod, hS_sq]
    dsimp [R, macroRadicand]
    field_simp [hγa.ne']
    ring
  rw [← hy₁_eq]
  constructor
  · intro hF
    have h0 : (p.γ - p.a) * ((y - y₁) * (y - y₂)) = 0 := by
      rw [← hquad, hF, zero_mul]
    rcases mul_eq_zero.mp h0 with hγa0 | hroots
    · exact False.elim (hγa.ne' hγa0)
    · rcases mul_eq_zero.mp hroots with h1 | h2
      · exact sub_eq_zero.mp h1
      · exact False.elim (by linarith [sub_eq_zero.mp h2])
  · rintro rfl
    have h0 : macroFactor p x y₁ * (1 - y₁) = 0 := by
      rw [hquad, sub_self, zero_mul, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr (macroNullcline_lt_one h x).ne')

/-- Under `(GA)`, the `y`-intercept `y_A = M(0)` lies in `(0, 1)` (Eq. (3.2)). -/
theorem yA_mem_Ioo {p : ModelParams} (h : GeneralAssumptions p) : yA p ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [yA_def, macroNullcline_apply]
    have h2γa : 0 < 2 * (p.γ - p.a) := mul_pos two_pos h.γ_sub_a_pos
    apply div_pos _ h2γa
    have hdiff : 0 < 2 * p.γ - p.a - p.n := by
      linarith [h.a_lt_γ, h.n_lt_γ_sub_g, h.g_pos]
    have hsq_lt : (p.γ * 0 + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a) <
        (2 * p.γ - p.a - p.n) ^ 2 := by
      have hfactor : (2 * p.γ - p.a - p.n) ^ 2 -
          ((p.γ * 0 + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a)) =
          4 * (p.γ - p.a) * (p.γ - p.n - p.g) := by ring
      have hpos : 0 < 4 * (p.γ - p.a) * (p.γ - p.n - p.g) :=
        mul_pos (mul_pos (by norm_num) h.γ_sub_a_pos) (by linarith [h.n_lt_γ_sub_g])
      linarith
    have hnn : 0 ≤ (p.γ * 0 + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a) := by
      nlinarith [sq_nonneg (p.γ * 0 + p.n - p.a), h.g_pos, h.γ_sub_a_pos]
    have hsqrt_lt : Real.sqrt ((p.γ * 0 + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a)) <
        2 * p.γ - p.a - p.n := by
      rw [← Real.sqrt_sq hdiff.le]
      exact Real.sqrt_lt_sqrt hnn hsq_lt
    linarith
  · rw [yA_def]
    exact macroNullcline_lt_one h 0

theorem yA_pos {p : ModelParams} (h : GeneralAssumptions p) : 0 < yA p :=
  (yA_mem_Ioo h).1

theorem yA_lt_one {p : ModelParams} (h : GeneralAssumptions p) : yA p < 1 :=
  (yA_mem_Ioo h).2

/-- Under `(GA)`, the `x`-intercept `x_B = 1 - (g + n)/γ` lies in `(0, 1)` (Eq. (3.3)). -/
theorem xB_mem_Ioo {p : ModelParams} (h : GeneralAssumptions p) : xB p ∈ Ioo (0 : ℝ) 1 := by
  rw [xB_def, mem_Ioo]
  refine ⟨?_, ?_⟩
  · rw [sub_pos, div_lt_one h.γ_pos]
    exact h.g_add_n_lt_γ
  · rw [sub_lt_self_iff]
    exact div_pos (add_pos h.g_pos h.n_pos) h.γ_pos

theorem xB_pos {p : ModelParams} (h : GeneralAssumptions p) : 0 < xB p :=
  (xB_mem_Ioo h).1

theorem xB_lt_one {p : ModelParams} (h : GeneralAssumptions p) : xB p < 1 :=
  (xB_mem_Ioo h).2

/-- The macroalgal nullcline vanishes at `x = x_B`: `M(x_B) = 0` (Eq. (3.3)). -/
theorem macroNullcline_xB_eq_zero {p : ModelParams} (h : GeneralAssumptions p) :
    macroNullcline p (xB p) = 0 := by
  symm
  rw [← macroFactor_eq_zero_iff h (xB p) zero_lt_one, macroFactor_apply, xB_def]
  field_simp [h.γ_pos.ne']
  ring

/-- Derivative formula Eq. (3.4) for the macroalgal nullcline `M(x)` on `ℝ`. -/
theorem hasDerivAt_macroNullcline {p : ModelParams} (h : GeneralAssumptions p) (x : ℝ) :
    HasDerivAt (macroNullcline p)
      (-(p.γ / (2 * (p.γ - p.a))) *
        (1 + (p.γ * x + p.n - p.a) /
          Real.sqrt ((p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a)))) x := by
  have hγa : 2 * (p.γ - p.a) ≠ 0 := (mul_pos two_pos h.γ_sub_a_pos).ne'
  have hR_ne : (p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a) ≠ 0 :=
    (macroRadicand_pos h x).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ p.γ * t + p.n - p.a) p.γ x := by
    simpa using (((hasDerivAt_id x).const_mul p.γ).add_const p.n).sub_const p.a
  have hsq : HasDerivAt (fun t : ℝ ↦ (p.γ * t + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a))
      (2 * (p.γ * x + p.n - p.a) * p.γ) x := by
    simpa using (hlin.pow 2).add_const (4 * p.g * (p.γ - p.a))
  have hsqrt : HasDerivAt
      (fun t : ℝ ↦ Real.sqrt ((p.γ * t + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a)))
      ((2 * (p.γ * x + p.n - p.a) * p.γ) /
        (2 * Real.sqrt ((p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a)))) x :=
    hsq.sqrt hR_ne
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * p.γ - p.a - p.n - p.γ * t) (-p.γ) x := by
    simpa using
      (hasDerivAt_const x (2 * p.γ - p.a - p.n)).fun_sub ((hasDerivAt_id x).const_mul p.γ)
  have hfull : HasDerivAt (macroNullcline p)
      ((-p.γ - (2 * (p.γ * x + p.n - p.a) * p.γ) /
        (2 * Real.sqrt ((p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a)))) /
        (2 * (p.γ - p.a))) x := by
    change HasDerivAt (fun t : ℝ ↦
      (2 * p.γ - p.a - p.n - p.γ * t -
        Real.sqrt ((p.γ * t + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a))) /
        (2 * (p.γ - p.a))) _ x
    exact (hnum.fun_sub hsqrt).div_const (2 * (p.γ - p.a))
  refine hfull.congr_deriv ?_
  have hS_ne : Real.sqrt ((p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a)) ≠ 0 :=
    (Real.sqrt_pos.mpr (macroRadicand_pos h x)).ne'
  field_simp [hγa, hS_ne]
  ring

theorem deriv_macroNullcline_eq {p : ModelParams} (h : GeneralAssumptions p) (x : ℝ) :
    deriv (macroNullcline p) x =
      -(p.γ / (2 * (p.γ - p.a))) *
        (1 + (p.γ * x + p.n - p.a) /
          Real.sqrt ((p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a))) :=
  (hasDerivAt_macroNullcline h x).deriv

/-- Strict negativity of `M'(x)` on `ℝ` (Eq. (3.4)). -/
theorem deriv_macroNullcline_neg {p : ModelParams} (h : GeneralAssumptions p) (x : ℝ) :
    deriv (macroNullcline p) x < 0 := by
  rw [deriv_macroNullcline_eq h x]
  have hS_pos : 0 < Real.sqrt ((p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a)) :=
    Real.sqrt_pos.mpr (macroRadicand_pos h x)
  have habs : |p.γ * x + p.n - p.a| <
      Real.sqrt ((p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a)) :=
    abs_lt_sqrt_macroRadicand h x
  have hnum : 0 < Real.sqrt ((p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a)) +
      (p.γ * x + p.n - p.a) := by
    linarith [neg_le_abs (p.γ * x + p.n - p.a)]
  have hbracket : 0 < 1 + (p.γ * x + p.n - p.a) /
      Real.sqrt ((p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a)) := by
    rw [one_add_div hS_pos.ne']
    exact div_pos hnum hS_pos
  have hpref : 0 < p.γ / (2 * (p.γ - p.a)) :=
    div_pos h.γ_pos (mul_pos two_pos h.γ_sub_a_pos)
  nlinarith

/-- The macroalgal nullcline `M` is strictly decreasing on `ℝ` (Eq. (3.4)). -/
theorem strictAnti_macroNullcline {p : ModelParams} (h : GeneralAssumptions p) :
    StrictAnti (macroNullcline p) :=
  strictAnti_of_deriv_neg (deriv_macroNullcline_neg h)

/-- For `x ∈ (0, x_B)`, the macroalgal nullcline value `M(x)` lies in `(0, 1)`. -/
theorem macroNullcline_mem_Ioo {p : ModelParams} (h : GeneralAssumptions p) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (xB p)) :
    macroNullcline p x ∈ Ioo (0 : ℝ) 1 := by
  have hanti := strictAnti_macroNullcline h
  refine ⟨?_, ?_⟩
  · rw [← macroNullcline_xB_eq_zero h]
    exact hanti hx.2
  · exact (hanti hx.1).trans (by rw [← yA_def]; exact yA_lt_one h)

/-- The coral per-capita growth factor `G(x, y)` vanishes if and only if `x = K(y)`
(Eq. (3.5)). -/
theorem coralFactor_eq_zero_iff {p : ModelParams} (h : GeneralAssumptions p) (x y : ℝ) :
    coralFactor p x y = 0 ↔ x = coralNullcline p y := by
  have hab : p.a + p.b ≠ 0 := h.a_add_b_pos.ne'
  rw [coralFactor_apply, coralNullcline_apply]
  constructor
  · intro hG
    rw [eq_div_iff hab]
    linarith
  · rintro rfl
    rw [mul_div_cancel₀ _ hab]
    ring

/-- Under `(GA)`, the `x`-intercept `x_D = K(0) = (b - m₀)/(a + b)` lies in `(0, 1)`
(Eq. (3.7)). -/
theorem xD_mem_Ioo {p : ModelParams} (h : GeneralAssumptions p) : xD p ∈ Ioo (0 : ℝ) 1 := by
  rw [xD_def, coralNullcline_apply, Real.zero_rpow h.δ_pos.ne', mem_Ioo]
  refine ⟨?_, ?_⟩
  · apply div_pos _ h.a_add_b_pos
    linarith [h.b_sub_m₀_pos]
  · rw [div_lt_one h.a_add_b_pos]
    linarith [h.a_pos, h.m₀_pos]

theorem xD_pos {p : ModelParams} (h : GeneralAssumptions p) : 0 < xD p :=
  (xD_mem_Ioo h).1

theorem xD_lt_one {p : ModelParams} (h : GeneralAssumptions p) : xD p < 1 :=
  (xD_mem_Ioo h).2

/-- The coral nullcline vanishes at `y = y_C`: `K(y_C) = 0` (Eq. (3.6)). -/
theorem coralNullcline_yC_eq_zero {p : ModelParams} (h : GeneralAssumptions p) :
    coralNullcline p (yC p) = 0 := by
  rw [coralNullcline_apply]
  have hspec := yC_spec h
  simp only [coralSlopeAux_apply] at hspec
  have hnum : p.b - p.m₀ - p.b * yC p - p.d * yC p ^ p.δ = 0 := by linarith
  rw [hnum, zero_div]

/-- Derivative formula Eq. (3.8) for the coral nullcline `K(y)` on `(0, ∞)`. -/
theorem hasDerivAt_coralNullcline {p : ModelParams} (h : GeneralAssumptions p) {y : ℝ}
    (hy : 0 < y) :
    HasDerivAt (coralNullcline p) (-(p.b + p.δ * p.d * y ^ (p.δ - 1)) / (p.a + p.b)) y := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ p.δ) (p.δ * y ^ (p.δ - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  have hlin : HasDerivAt (fun t : ℝ ↦ p.b - p.m₀ - p.b * t) (-p.b) y := by
    simpa using (hasDerivAt_const y (p.b - p.m₀)).fun_sub ((hasDerivAt_id y).const_mul p.b)
  have hnum : HasDerivAt (fun t : ℝ ↦ p.b - p.m₀ - p.b * t - p.d * t ^ p.δ)
      (-p.b - p.d * (p.δ * y ^ (p.δ - 1))) y :=
    hlin.fun_sub (hrpow.const_mul p.d)
  change HasDerivAt (fun t : ℝ ↦ (p.b - p.m₀ - p.b * t - p.d * t ^ p.δ) / (p.a + p.b)) _ y
  refine (hnum.div_const (p.a + p.b)).congr_deriv ?_
  have hab : p.a + p.b ≠ 0 := h.a_add_b_pos.ne'
  field_simp [hab]
  ring

theorem deriv_coralNullcline_eq {p : ModelParams} (h : GeneralAssumptions p) {y : ℝ}
    (hy : 0 < y) :
    deriv (coralNullcline p) y = -(p.b + p.δ * p.d * y ^ (p.δ - 1)) / (p.a + p.b) :=
  (hasDerivAt_coralNullcline h hy).deriv

/-- Strict negativity of `K'(y)` for `y > 0` (Eq. (3.8)). -/
theorem deriv_coralNullcline_neg {p : ModelParams} (h : GeneralAssumptions p) {y : ℝ}
    (hy : 0 < y) :
    deriv (coralNullcline p) y < 0 := by
  rw [deriv_coralNullcline_eq h hy]
  apply div_neg_of_neg_of_pos _ h.a_add_b_pos
  have hpow : 0 < y ^ (p.δ - 1) := Real.rpow_pos_of_pos hy _
  have hterm : 0 < p.δ * p.d * y ^ (p.δ - 1) := mul_pos (mul_pos h.δ_pos h.d_pos) hpow
  linarith [h.b_pos]

/-- The coral nullcline `K` is strictly decreasing on `[0, ∞)` (Eq. (3.8)). -/
theorem strictAntiOn_coralNullcline {p : ModelParams} (h : GeneralAssumptions p) :
    StrictAntiOn (coralNullcline p) (Ici (0 : ℝ)) := by
  have hcont : ContinuousOn (coralNullcline p) (Ici (0 : ℝ)) :=
    (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr h.δ_pos.le).continuousOn)).div_const _)
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun y hy ↦ ?_
  rw [interior_Ici] at hy
  exact deriv_coralNullcline_neg h hy

/-- The coral nullcline `K` is `C^∞`-smooth on `(0, y_C]` (`june.tex`, line 352). -/
theorem contDiffOn_coralNullcline_Ioc (p : ModelParams) :
    ContDiffOn ℝ ∞ (coralNullcline p) (Ioc (0 : ℝ) (yC p)) := by
  rw [contDiffOn_infty]
  intro n y hy
  have hlin : ContDiffAt ℝ n (fun t : ℝ ↦ p.b - p.m₀ - p.b * t) y :=
    (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffAt
  have hrpow : ContDiffAt ℝ n (fun t : ℝ ↦ p.d * t ^ p.δ) y :=
    contDiffAt_const.mul (Real.contDiffAt_rpow_const (Or.inl hy.1.ne'))
  exact ((hlin.sub hrpow).div_const (p.a + p.b)).contDiffWithinAt

/-- For `y ∈ (0, y_C)`, the coral nullcline value `K(y)` lies in `(0, 1)`. -/
theorem coralNullcline_mem_Ioo {p : ModelParams} (h : GeneralAssumptions p) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) (yC p)) :
    coralNullcline p y ∈ Ioo (0 : ℝ) 1 := by
  have hanti := strictAntiOn_coralNullcline h
  refine ⟨?_, ?_⟩
  · rw [← coralNullcline_yC_eq_zero h]
    exact hanti hy.1.le (yC_pos h).le hy.2
  · exact (hanti le_rfl hy.1.le hy.1).trans (by rw [← xD_def]; exact xD_lt_one h)

/-- Partial derivative `∂_y F(x, y) = (a - γ) - g / (1 - y)^2` for `y ≠ 1` (Eq. (3.9)). -/
theorem hasDerivAt_macroFactor_snd (p : ModelParams) (x : ℝ) {y : ℝ} (hy : y ≠ 1) :
    HasDerivAt (fun t : ℝ ↦ macroFactor p x t) (p.a - p.γ - p.g / (1 - y) ^ 2) y := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hlin : HasDerivAt (fun t : ℝ ↦ p.γ * (1 - x) - p.n + (p.a - p.γ) * t) (p.a - p.γ) y := by
    simpa using (hasDerivAt_const y (p.γ * (1 - x) - p.n)).fun_add
      ((hasDerivAt_id y).const_mul (p.a - p.γ))
  have hden : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) y := by
    simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
  have hfrac : HasDerivAt (fun t : ℝ ↦ p.g / (1 - t))
      ((0 * (1 - y) - p.g * (-1)) / (1 - y) ^ 2) y :=
    (hasDerivAt_const y p.g).fun_div hden h1y
  change HasDerivAt (fun t : ℝ ↦ p.γ * (1 - x) - p.n + (p.a - p.γ) * t - p.g / (1 - t)) _ y
  refine (hlin.fun_sub hfrac).congr_deriv ?_
  field_simp [h1y]
  ring

/-- Strict negativity `∂_y F(x, y) < 0` for `y < 1` (Eq. (3.9)). -/
theorem deriv_macroFactor_snd_neg {p : ModelParams} (h : GeneralAssumptions p) (x : ℝ) {y : ℝ}
    (hy : y < 1) :
    deriv (fun t : ℝ ↦ macroFactor p x t) y < 0 := by
  rw [(hasDerivAt_macroFactor_snd p x hy.ne).deriv]
  have hsq : 0 < (1 - y) ^ 2 := sq_pos_of_pos (sub_pos.mpr hy)
  have hfrac : 0 < p.g / (1 - y) ^ 2 := div_pos h.g_pos hsq
  linarith [h.γ_sub_a_pos]

/-- Partial derivative `∂_y G(x, y) = -(b + δ d y^{δ - 1})` for `y > 0` (Eq. (3.9)). -/
theorem hasDerivAt_coralFactor_snd (p : ModelParams) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ coralFactor p x t) (-(p.b + p.δ * p.d * y ^ (p.δ - 1))) y := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ p.δ) (p.δ * y ^ (p.δ - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  have hlin : HasDerivAt (fun t : ℝ ↦ p.b - p.m₀ - (p.a + p.b) * x - p.b * t) (-p.b) y := by
    simpa using (hasDerivAt_const y (p.b - p.m₀ - (p.a + p.b) * x)).fun_sub
      ((hasDerivAt_id y).const_mul p.b)
  change HasDerivAt (fun t : ℝ ↦ p.b - p.m₀ - (p.a + p.b) * x - p.b * t - p.d * t ^ p.δ) _ y
  refine (hlin.fun_sub (hrpow.const_mul p.d)).congr_deriv ?_
  ring

/-- Strict negativity `∂_y G(x, y) < 0` for `y > 0` (Eq. (3.9)). -/
theorem deriv_coralFactor_snd_neg {p : ModelParams} (h : GeneralAssumptions p) (x : ℝ) {y : ℝ}
    (hy : 0 < y) :
    deriv (fun t : ℝ ↦ coralFactor p x t) y < 0 := by
  rw [(hasDerivAt_coralFactor_snd p x hy).deriv]
  have hpow : 0 < y ^ (p.δ - 1) := Real.rpow_pos_of_pos hy _
  have hterm : 0 < p.δ * p.d * y ^ (p.δ - 1) := mul_pos (mul_pos h.δ_pos h.d_pos) hpow
  linarith [h.b_pos]

/-! ### 2. Differentiability, `C¹` Nullcline Extension, and Jacobian Linearization -/

private lemma hasDerivAt_mul_rpow_self {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * t ^ δ) ((1 + δ) * y ^ δ) y := by
  by_cases hy : y = 0
  · subst hy
    rw [Real.zero_rpow hδ.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous (fun t : ℝ ↦ t ^ δ) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hδ.le
    have hlim : Tendsto (fun t : ℝ ↦ t ^ δ) (𝓝[≠] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ δ)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow hδ.ne'] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp [smul_eq_mul, ht]
  · have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ δ) (δ * y ^ (δ - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy)
    refine ((hasDerivAt_id y).fun_mul hrpow).congr_deriv ?_
    rw [Real.rpow_sub_one hy δ]
    simp only [id_eq]
    field_simp [hy]

private lemma contDiff_mul_rpow_self {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ t * t ^ δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_mul_rpow_self hδ y).differentiableAt, ?_⟩
  have hderiv_eq : deriv (fun t : ℝ ↦ t * t ^ δ) = fun y ↦ (1 + δ) * y ^ δ :=
    funext fun y ↦ (hasDerivAt_mul_rpow_self hδ y).deriv
  rw [hderiv_eq]
  exact continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hδ.le)

/-- When `δ ≥ 1`, the coral nullcline `K` extends as a curve of class `C¹` to `[0, y_C]`
(`june.tex`, line 352). -/
theorem contDiffOn_coralNullcline_Icc_of_one_le (p : ModelParams) (hδ : 1 ≤ p.δ) :
    ContDiffOn ℝ 1 (coralNullcline p) (Icc (0 : ℝ) (yC p)) := by
  rcases eq_or_lt_of_le hδ with hδ_eq | hδ_gt
  · have hfun : coralNullcline p = fun y : ℝ ↦ (p.b - p.m₀ - p.b * y - p.d * y) / (p.a + p.b) := by
      ext y
      simp [coralNullcline_apply, ← hδ_eq]
    rw [hfun]
    exact (((contDiff_const.sub (contDiff_const.mul contDiff_id)).sub
      (contDiff_const.mul contDiff_id)).div_const _).contDiffOn
  · have hsmooth : ContDiff ℝ 1
        (fun y : ℝ ↦ (p.b - p.m₀ - p.b * y - p.d * (y * y ^ (p.δ - 1))) / (p.a + p.b)) :=
      (((contDiff_const.sub (contDiff_const.mul contDiff_id)).sub
        (contDiff_const.mul (contDiff_mul_rpow_self (sub_pos.mpr hδ_gt)))).div_const _)
    refine hsmooth.contDiffOn.congr fun y hy ↦ ?_
    simp only [coralNullcline_apply]
    by_cases hy0 : y = 0
    · subst hy0
      rw [Real.zero_rpow (by linarith : p.δ ≠ 0), zero_mul]
    · rw [Real.rpow_sub_one hy0 p.δ, mul_div_cancel₀ _ hy0]

/-- Fréchet derivative `Df(x, y) = J(x, y)` of `planarField p` at any `(x, y)` with `y ≠ 1`
(Eq. (3.10)). -/
theorem hasFDerivAt_planarField {p : ModelParams} (hδ : 0 < p.δ) {x y : ℝ} (hy : y ≠ 1) :
    HasFDerivAt (planarField p) (ODE.prodMatrixCLM (planarJacobian p x y)) (x, y) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hF : HasFDerivAt (fun q : ℝ × ℝ ↦ macroFactor p q.1 q.2)
      ((-p.γ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.a - p.γ - p.g / (1 - y) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ p.γ * (1 - q.1) - p.n + (p.a - p.γ) * q.2)
        ((-p.γ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (p.a - p.γ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (x, y) := by
      have ha := ((hasFDerivAt_const (1 : ℝ) (x, y)).fun_sub hfst).const_mul p.γ
      have hb := (ha.sub_const p.n).fun_add (hsnd.const_mul (p.a - p.γ))
      refine hb.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
      simp
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ p.g / (1 - q.2))
        ((p.g / (1 - y) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
      have hden : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) y := by
        simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
      have h1d : HasDerivAt (fun t : ℝ ↦ p.g / (1 - t)) (p.g / (1 - y) ^ 2) y := by
        refine ((hasDerivAt_const y p.g).fun_div hden h1y).congr_deriv ?_
        field_simp [h1y]
        ring
      simpa only [Function.comp_def] using h1d.comp_hasFDerivAt (x, y) hsnd
    refine (h1.fun_sub h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp
    ring
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * macroFactor p q.1 q.2)
      ((macroFactor p x y - p.γ * x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (x * (p.a - p.γ - p.g / (1 - y) ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    refine (hfst.fun_mul hF).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp
    ring
  have hpow_comp : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 * q.2 ^ p.δ)
      (((1 + p.δ) * y ^ p.δ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    simpa only [Function.comp_def] using
      (hasDerivAt_mul_rpow_self hδ y).comp_hasFDerivAt (x, y) hsnd
  have hf2_eq : (fun q : ℝ × ℝ ↦ q.2 * coralFactor p q.1 q.2) =
      fun q : ℝ × ℝ ↦ (p.b - p.m₀) * q.2 - (p.a + p.b) * (q.1 * q.2) -
        p.b * q.2 ^ 2 - p.d * (q.2 * q.2 ^ p.δ) := by
    ext q
    simp only [coralFactor_apply]
    ring
  have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 * coralFactor p q.1 q.2)
      ((-(p.a + p.b) * y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (coralFactor p x y - y * (p.b + p.δ * p.d * y ^ (p.δ - 1))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    rw [hf2_eq]
    have ha := hsnd.const_mul (p.b - p.m₀)
    have hb := (hfst.fun_mul hsnd).const_mul (p.a + p.b)
    have hc := (hsnd.pow 2).const_mul p.b
    have hd := hpow_comp.const_mul p.d
    refine (((ha.fun_sub hb).fun_sub hc).fun_sub hd).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_snd', add_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, coralFactor_apply]
    by_cases hy0 : y = 0
    · subst hy0
      rw [Real.zero_rpow hδ.ne']
      ring
    · rw [Real.rpow_sub_one hy0 p.δ]
      field_simp [hy0]
      ring
  have hprod := hf1.prodMk hf2
  refine hprod.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  ext <;> simp [planarJacobian_def]

/-- `C¹` regularity of `planarField p` at any `(x, y)` with `y ≠ 1`. -/
theorem contDiffAt_planarField {p : ModelParams} (hδ : 0 < p.δ) {x y : ℝ} (hy : y ≠ 1) :
    ContDiffAt ℝ 1 (planarField p) (x, y) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hF : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ macroFactor p q.1 q.2) (x, y) := by
    have hlin : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ p.γ * (1 - q.1) - p.n + (p.a - p.γ) * q.2) :=
      ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).sub contDiff_const).add
        (contDiff_const.mul contDiff_snd)
    have hfrac : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ p.g / (1 - q.2)) (x, y) :=
      contDiffAt_const.div (contDiff_const.sub contDiff_snd).contDiffAt h1y
    exact hlin.contDiffAt.sub hfrac
  have hf1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ q.1 * macroFactor p q.1 q.2) (x, y) :=
    contDiff_fst.contDiffAt.mul hF
  have hf2_eq : (fun q : ℝ × ℝ ↦ q.2 * coralFactor p q.1 q.2) =
      fun q : ℝ × ℝ ↦ (p.b - p.m₀) * q.2 - (p.a + p.b) * (q.1 * q.2) -
        p.b * q.2 ^ 2 - p.d * (q.2 * q.2 ^ p.δ) := by
    ext q
    simp only [coralFactor_apply]
    ring
  have hf2 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ q.2 * coralFactor p q.1 q.2) := by
    rw [hf2_eq]
    exact (((contDiff_const.mul contDiff_snd).sub
      (contDiff_const.mul (contDiff_fst.mul contDiff_snd))).sub
      (contDiff_const.mul (contDiff_snd.pow 2))).sub
      (contDiff_const.mul ((contDiff_mul_rpow_self hδ).comp contDiff_snd))
  exact hf1.prodMk hf2.contDiffAt

/-- Spectral bridge: any equilibrium `q` (`q.2 ≠ 1`, `δ > 0`) satisfying `IsNonhyperbolic p q`
(`det J(q) = 0`) has `0` in the complexified spectrum of `df_q`, and hence fails
`Dynamics.IsHyperbolicSingularity (planarField p) q`. -/
theorem not_isHyperbolicSingularity_of_isNonhyperbolic {p : ModelParams} (hδ : 0 < p.δ)
    {q : ℝ × ℝ} (hy : q.2 ≠ 1) (hnh : IsNonhyperbolic p q) :
    ¬ Dynamics.IsHyperbolicSingularity (planarField p) q := by
  intro hhyp
  rcases q with ⟨x, y⟩
  have hy' : y ≠ 1 := hy
  have hf := (hasFDerivAt_planarField (x := x) hδ hy').fderiv
  set J := planarJacobian p x y
  have hdet : J 0 0 * J 1 1 - J 0 1 * J 1 0 = 0 := by
    simpa [J, Matrix.det_fin_two] using hnh.2
  obtain ⟨w, hw_ne, hJw⟩ : ∃ w : ℝ × ℝ, w ≠ 0 ∧ ODE.prodMatrixCLM J w = 0 := by
    by_cases hrow0 : J 0 0 ≠ 0 ∨ J 0 1 ≠ 0
    · refine ⟨(-J 0 1, J 0 0), ?_, ?_⟩
      · intro h0
        rcases hrow0 with h00 | h01
        · exact h00 (congrArg Prod.snd h0)
        · exact h01 (neg_eq_zero.mp (congrArg Prod.fst h0))
      · ext <;> simp only [ODE.prodMatrixCLM_apply, Prod.fst_zero, Prod.snd_zero]
        · ring
        · linarith [hdet]
    · push Not at hrow0
      by_cases hrow1 : J 1 0 ≠ 0 ∨ J 1 1 ≠ 0
      · refine ⟨(-J 1 1, J 1 0), ?_, ?_⟩
        · intro h0
          rcases hrow1 with h10 | h11
          · exact h10 (congrArg Prod.snd h0)
          · exact h11 (neg_eq_zero.mp (congrArg Prod.fst h0))
        · ext <;> simp only [ODE.prodMatrixCLM_apply, hrow0.1, hrow0.2, Prod.fst_zero,
            Prod.snd_zero] <;> ring
      · push Not at hrow1
        refine ⟨(1, 0), by simp, ?_⟩
        ext <;> simp [ODE.prodMatrixCLM_apply, hrow0.1, hrow0.2, hrow1.1, hrow1.2]
  have hmem : (0 : ℂ) ∈
      Dynamics.complexifiedSpectrum (fderiv ℝ (planarField p) (x, y)).toLinearMap := by
    refine Dynamics.zero_mem_complexifiedSpectrum_of_ker_ne_bot hw_ne ?_
    rw [hf]
    exact hJw
  exact hhyp.2.2 0 hmem Complex.zero_re

/-! ### 3. Classification of Boundary Equilibria (Lemma 3.1) -/

/-- `O = (0, 0)` lies on the topological boundary `closedBioRegion \ bioRegion`. -/
theorem eqO_mem_frontier_bioRegion : eqO ∈ closedBioRegion \ bioRegion := by
  simp [eqO_def, mem_closedBioRegion_iff, mem_bioRegion_iff]

/-- `B = (x_B, 0)` lies on `closedBioRegion \ bioRegion` under `(GA)`. -/
theorem eqB_mem_frontier_bioRegion {p : ModelParams} (h : GeneralAssumptions p) :
    eqB p ∈ closedBioRegion \ bioRegion := by
  have hxB := xB_mem_Ioo h
  simp [eqB_def, mem_closedBioRegion_iff, mem_bioRegion_iff, hxB.1.le, hxB.2.le]

/-- `C = (0, y_C)` lies on `closedBioRegion \ bioRegion` under `(GA)`. -/
theorem eqC_mem_frontier_bioRegion {p : ModelParams} (h : GeneralAssumptions p) :
    eqC p ∈ closedBioRegion \ bioRegion := by
  have hyC := yC_mem_Ioo h
  simp [eqC_def, mem_closedBioRegion_iff, mem_bioRegion_iff, hyC.1.le, hyC.2.le]

/-- `O = (0, 0)` is an equilibrium of Eq. (2.5). -/
theorem isEquilibrium_eqO (p : ModelParams) : IsEquilibrium p eqO := by
  simp [isEquilibrium_iff, eqO_def, planarField_apply]

/-- `B = (x_B, 0)` is an equilibrium of Eq. (2.5) under `(GA)`. -/
theorem isEquilibrium_eqB {p : ModelParams} (h : GeneralAssumptions p) :
    IsEquilibrium p (eqB p) := by
  rw [isEquilibrium_iff, eqB_def, planarField_apply, Prod.mk_eq_zero]
  refine ⟨mul_eq_zero_of_right _ ?_, zero_mul _⟩
  rw [macroFactor_eq_zero_iff h (xB p) zero_lt_one]
  exact (macroNullcline_xB_eq_zero h).symm

/-- `C = (0, y_C)` is an equilibrium of Eq. (2.5) under `(GA)`. -/
theorem isEquilibrium_eqC {p : ModelParams} (h : GeneralAssumptions p) :
    IsEquilibrium p (eqC p) := by
  rw [isEquilibrium_iff, eqC_def, planarField_apply, Prod.mk_eq_zero]
  refine ⟨zero_mul _, mul_eq_zero_of_right _ ?_⟩
  rw [coralFactor_eq_zero_iff h 0 (yC p)]
  exact (coralNullcline_yC_eq_zero h).symm

/-- The three boundary equilibria `O`, `B`, `C` are pairwise distinct under `(GA)`. -/
theorem eqO_ne_eqB {p : ModelParams} (h : GeneralAssumptions p) : eqO ≠ eqB p := by
  intro heq
  have := congrArg Prod.fst heq
  simp only [eqO_def, eqB_def] at this
  linarith [xB_pos h]

theorem eqO_ne_eqC {p : ModelParams} (h : GeneralAssumptions p) : eqO ≠ eqC p := by
  intro heq
  have := congrArg Prod.snd heq
  simp only [eqO_def, eqC_def] at this
  linarith [yC_pos h]

theorem eqB_ne_eqC {p : ModelParams} (h : GeneralAssumptions p) : eqB p ≠ eqC p := by
  intro heq
  have := congrArg Prod.fst heq
  simp only [eqB_def, eqC_def] at this
  linarith [xB_pos h]

/-- **Lemma 3.1**: Under `(GA)`, the equilibria on
`\overline{\Omega} \setminus \Omega` are precisely `O = (0, 0)`, `B = (x_B, 0)`, and
`C = (0, y_C)`. -/
theorem boundary_equilibria_iff {p : ModelParams} (h : GeneralAssumptions p) {q : ℝ × ℝ}
    (hq : q ∈ closedBioRegion \ bioRegion) :
    IsEquilibrium p q ↔ q = eqO ∨ q = eqB p ∨ q = eqC p := by
  constructor
  · rintro heq
    rcases q with ⟨x, y⟩
    obtain ⟨⟨hx0, hy0, hxy1⟩, hnot⟩ := hq
    rw [isEquilibrium_iff, planarField_apply, Prod.mk_eq_zero] at heq
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · rcases eq_or_lt_of_le hy0 with rfl | hypos
      · exact Or.inl rfl
      · right; right
        have hG : coralFactor p 0 y = 0 := (mul_eq_zero.mp heq.2).resolve_left hypos.ne'
        have hy_lt : y < 1 := by
          by_contra hge
          push Not at hge
          have hy1 : y = 1 := le_antisymm (by linarith) hge
          subst hy1
          simp only [coralFactor_apply, mul_zero, sub_zero, mul_one, Real.one_rpow] at hG
          linarith [h.m₀_pos, h.d_pos]
        have hspec : coralSlopeAux p y = p.b - p.m₀ := by
          simp only [coralFactor_apply, mul_zero, sub_zero] at hG
          simp only [coralSlopeAux_apply]
          linarith
        rw [eqC_def, Prod.mk.injEq]
        exact ⟨rfl, yC_eq_of_spec h hypos hy_lt hspec⟩
    · rcases eq_or_lt_of_le hy0 with rfl | hypos
      · right; left
        have hF : macroFactor p x 0 = 0 := (mul_eq_zero.mp heq.1).resolve_left hxpos.ne'
        rw [macroFactor_eq_zero_iff h x zero_lt_one, macroNullcline_apply] at hF
        have h2γa : 0 < 2 * (p.γ - p.a) := mul_pos two_pos h.γ_sub_a_pos
        rw [eq_div_iff h2γa.ne', zero_mul] at hF
        have hsqrt_eq : Real.sqrt ((p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a)) =
            2 * p.γ - p.a - p.n - p.γ * x := by linarith
        have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hsqrt_eq
        have hRnn : 0 ≤ (p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a) := by
          have hR := macroRadicand_pos h x
          dsimp [macroRadicand] at hR
          exact hR.le
        rw [Real.sq_sqrt hRnn] at hsq
        have hfactor : (2 * p.γ - p.a - p.n - p.γ * x) ^ 2 -
            ((p.γ * x + p.n - p.a) ^ 2 + 4 * p.g * (p.γ - p.a)) =
            4 * (p.γ - p.a) * (p.γ - p.γ * x - p.g - p.n) := by ring
        have hzero : 4 * (p.γ - p.a) * (p.γ - p.γ * x - p.g - p.n) = 0 := by linarith
        have hlin : p.γ - p.γ * x - p.g - p.n = 0 :=
          (mul_eq_zero.mp hzero).resolve_left (mul_pos (by norm_num) h.γ_sub_a_pos).ne'
        rw [eqB_def, Prod.mk.injEq]
        refine ⟨?_, rfl⟩
        rw [xB_def]
        field_simp [h.γ_pos.ne']
        linarith
      · exfalso
        have hxy_eq : x + y = 1 := by
          by_contra hne
          exact hnot ⟨hxpos, hypos, lt_of_le_of_ne hxy1 hne⟩
        have hy_eq : y = 1 - x := by linarith
        have hG : coralFactor p x y = 0 := (mul_eq_zero.mp heq.2).resolve_left hypos.ne'
        rw [hy_eq, coralFactor_apply] at hG
        have hpow : 0 < (1 - x) ^ p.δ := Real.rpow_pos_of_pos (by linarith) _
        have hpos : 0 < p.m₀ + p.a * x + p.d * (1 - x) ^ p.δ :=
          add_pos (add_pos h.m₀_pos (mul_pos h.a_pos hxpos)) (mul_pos h.d_pos hpow)
        linarith
  · rintro (rfl | rfl | rfl)
    · exact isEquilibrium_eqO p
    · exact isEquilibrium_eqB h
    · exact isEquilibrium_eqC h

/-- **Lemma 3.1 (topological `frontier` form)**: Equilibria on
`frontier bioRegion` (`∂Ω`) are precisely `O`, `B`, and `C`. -/
theorem boundary_equilibria_frontier_iff {p : ModelParams} (h : GeneralAssumptions p) {q : ℝ × ℝ}
    (hq : q ∈ frontier bioRegion) :
    IsEquilibrium p q ↔ q = eqO ∨ q = eqB p ∨ q = eqC p := by
  rw [frontier_bioRegion_eq] at hq
  exact boundary_equilibria_iff h hq

/-! ### 4. Stability of the Trivial Equilibrium `O = (0, 0)` (Lemma 3.2) -/

/-- Jacobian matrix `J(0, 0) = diag(γ - n - g, b - m₀)` at `O = (0, 0)`. -/
theorem planarJacobian_eqO {p : ModelParams} (h : GeneralAssumptions p) :
    planarJacobian p 0 0 = !![p.γ - p.n - p.g, 0; 0, p.b - p.m₀] := by
  rw [planarJacobian_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [macroFactor_apply, coralFactor_apply, Real.zero_rpow h.δ_pos.ne']

/-- Trace of `J(0, 0)` at `O = (0, 0)`. -/
theorem planarJacobian_eqO_trace {p : ModelParams} (h : GeneralAssumptions p) :
    (planarJacobian p 0 0).trace = p.γ - p.n - p.g + (p.b - p.m₀) := by
  rw [planarJacobian_eqO h, Matrix.trace_fin_two]
  simp

/-- Determinant of `J(0, 0)` at `O = (0, 0)`. -/
theorem planarJacobian_eqO_det {p : ModelParams} (h : GeneralAssumptions p) :
    (planarJacobian p 0 0).det = (p.γ - p.n - p.g) * (p.b - p.m₀) := by
  rw [planarJacobian_eqO h, Matrix.det_fin_two]
  simp

/-- All eigenvalues of `J(0, 0)` have strictly positive real part under `(GA)`. -/
theorem planarJacobian_eqO_charpoly_re_pos {p : ModelParams} (h : GeneralAssumptions p) :
    ∀ μ : ℂ, ((planarJacobian p 0 0).map Complex.ofReal).charpoly.eval μ = 0 → 0 < μ.re := by
  rw [ODE.forall_re_pos_of_charpoly_finTwo_iff, planarJacobian_eqO_trace h,
    planarJacobian_eqO_det h]
  exact ⟨add_pos (by linarith [h.n_lt_γ_sub_g]) h.b_sub_m₀_pos,
    mul_pos (by linarith [h.n_lt_γ_sub_g]) h.b_sub_m₀_pos⟩

/-- **Lemma 3.2 (eigenvalue classification)**: Under `(GA)`, `O = (0, 0)` is an
unstable node (`IsEquilibrium`, `tr J > 0`, `det J > 0`, `tr J ^ 2 - 4 det J ≥ 0`). -/
theorem isUnstableNode_eqO {p : ModelParams} (h : GeneralAssumptions p) :
    IsUnstableNode p eqO := by
  rw [isUnstableNode_iff]
  refine ⟨isEquilibrium_eqO p, ?_⟩
  rw [eqO_def, planarJacobian_eqO_trace h, planarJacobian_eqO_det h]
  have h1 : 0 < p.γ - p.n - p.g := by linarith [h.n_lt_γ_sub_g]
  have h2 : 0 < p.b - p.m₀ := h.b_sub_m₀_pos
  have hdisc : ((p.γ - p.n - p.g) + (p.b - p.m₀)) ^ 2 -
      4 * ((p.γ - p.n - p.g) * (p.b - p.m₀)) =
      ((p.γ - p.n - p.g) - (p.b - p.m₀)) ^ 2 := by ring
  refine ⟨add_pos h1 h2, mul_pos h1 h2, ?_⟩
  rw [hdisc]
  exact sq_nonneg _

/-- **Lemma 3.2 (Lyapunov instability)**: Under `(GA)`, `O = (0, 0)` is not
Lyapunov stable for Eq. (2.5). -/
theorem not_isLyapunovStable_eqO {p : ModelParams} (h : GeneralAssumptions p) :
    ¬ ODE.IsLyapunovStable (planarField p) eqO := by
  intro hstab
  set r : ℝ := p.γ - p.n - p.g
  set K : ℝ := xB p
  have hr : 0 < r := by dsimp [r]; linarith [h.n_lt_γ_sub_g]
  have hK : 0 < K := xB_pos h
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 (K / 2) (half_pos hK)
  set s : ℝ := min (δ / 2) (K / 2)
  have hs : 0 < s := lt_min (half_pos hδ) (half_pos hK)
  have hsK : s < K := (min_le_right _ _).trans_lt (half_lt_self hK)
  let N : ℝ → ℝ := fun t ↦ K * s / (s + (K - s) * Real.exp (-r * t))
  have hD_pos : ∀ t : ℝ, 0 < s + (K - s) * Real.exp (-r * t) := fun t ↦
    add_pos hs (mul_pos (sub_pos.mpr hsK) (Real.exp_pos _))
  have hN0 : N 0 = s := by
    dsimp [N]
    rw [neg_mul, mul_zero, neg_zero, Real.exp_zero, mul_one, add_sub_cancel,
      mul_div_cancel_left₀ s hK.ne']
  have hN_deriv : ∀ t ≥ 0, HasDerivWithinAt N (r * N t * (1 - N t / K)) (Ici 0) t := by
    intro t _
    set E : ℝ := Real.exp (-r * t)
    set D : ℝ := s + (K - s) * E
    have hDne : D ≠ 0 := (hD_pos t).ne'
    have hE_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-r * u)) (-r * E) t := by
      simpa [mul_comm, E] using ((hasDerivAt_id t).const_mul (-r)).exp
    have hD_d : HasDerivAt (fun u : ℝ ↦ s + (K - s) * Real.exp (-r * u)) ((K - s) * (-r * E)) t :=
      (hE_d.const_mul (K - s)).const_add s
    refine (((hasDerivAt_const t (K * s)).div hD_d hDne).congr_deriv ?_).hasDerivWithinAt
    change (0 * D - K * s * ((K - s) * (-r * E))) / D ^ 2 =
      r * (K * s / D) * (1 - (K * s / D) / K)
    field_simp [hDne, hK.ne']
    dsimp [D]
    ring
  obtain ⟨_, _, hN_lim⟩ := ODE.eq_logistic_of_hasDerivWithinAt hr hK (hN0 ▸ hs) hN_deriv
  let sol : ℝ → ℝ × ℝ := fun t ↦ (N t, 0)
  have hsol : ODE.IsGlobalForwardODESol (planarField p) univ (sol 0) sol := by
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hcomp : HasDerivWithinAt sol (r * N t * (1 - N t / K), 0) (Ici 0) t :=
      (hN_deriv t ht).prodMk (hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ))
    refine hcomp.congr_deriv ?_
    simp only [sol, planarField_apply, zero_mul, Prod.mk.injEq, and_true]
    rw [macroFactor_apply]
    have hK_eq : K = 1 - (p.g + p.n) / p.γ := xB_def p
    have hr_eq : r = p.γ - p.n - p.g := rfl
    have hrne : p.γ - (p.g + p.n) ≠ 0 := by linarith [h.n_lt_γ_sub_g]
    rw [hK_eq, hr_eq]
    field_simp [h.γ_pos.ne', hrne]
    ring
  have hinit : ‖sol 0 - eqO‖ < δ := by
    have hnorm : ‖sol 0 - eqO‖ = s := by
      simp [sol, eqO_def, hN0, Real.norm_eq_abs, abs_of_pos hs, hs.le]
    rw [hnorm]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hbound : ∀ t ≥ 0, N t ≤ K / 2 := by
    intro t ht
    have hlt := hδ_stab t ht sol (hsol.restrict_Icc ht) hinit t ⟨ht, le_rfl⟩
    have hle : |N t| ≤ ‖sol t - eqO‖ := by
      simp [sol, eqO_def, Real.norm_eq_abs]
    exact (le_abs_self (N t)).trans (hle.trans hlt.le)
  have hlim_le : K ≤ K / 2 :=
    le_of_tendsto hN_lim
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hbound t ht)
  linarith

/-! ### 5. Stability Switching of `B = (x_B, 0)` (Theorem 3.3) -/

/-- Under `(GA)`, the upper grazing threshold `g₁` satisfies `0 < g₁ < γ - n` (Eq. (3.11)). -/
theorem g1_mem_Ioo {p : ModelParams} (h : GeneralAssumptions p) :
    0 < g1 p ∧ g1 p < p.γ - p.n := by
  refine ⟨sub_pos.mpr h.n_lt_threshold, ?_⟩
  rw [g1_apply]
  have hfrac : p.γ * (p.a + p.m₀) / (p.a + p.b) < p.γ := by
    rw [div_lt_iff₀ h.a_add_b_pos]
    nlinarith [h.γ_pos, h.m₀_lt_b]
  linarith

/-- Upper triangular Jacobian `J(x_B, 0)` at `B = (x_B, 0)` (Eq. (3.10)). -/
theorem planarJacobian_eqB {p : ModelParams} (h : GeneralAssumptions p) :
    planarJacobian p (xB p) 0 =
      !![-(p.γ - p.g - p.n), xB p * (p.a - p.γ - p.g);
         0, (p.a + p.b) / p.γ * (p.g - g1 p)] := by
  rw [planarJacobian_def]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [macroFactor_apply, xB_def]
    field_simp [h.γ_pos.ne']
    ring
  · simp [xB_def]
  · simp
  · simp [coralFactor_apply, g1_apply, xB_def, Real.zero_rpow h.δ_pos.ne']
    field_simp [h.γ_pos.ne', h.a_add_b_pos.ne']
    ring

/-- **Theorem 3.3 (parametric form in `g'`)**: Under `(GA)`,
`0 < g₁ < γ - n`, and for any grazing rate `g' ∈ (0, γ - n)` (setting `p' := p.withGrazing g'`):
- if `g' < g₁`, `B(p')` is a stable node and locally asymptotically stable;
- if `g₁ < g'`, `B(p')` is a saddle and not Lyapunov stable;
- if `g' = g₁`, `B(p')` is nonhyperbolic (`¬ Dynamics.IsHyperbolicSingularity`). -/
theorem thm_stabB {p : ModelParams} (h : GeneralAssumptions p) {g' : ℝ}
    (hg' : g' ∈ Ioo (0 : ℝ) (p.γ - p.n)) :
    let p' := p.withGrazing g'
    (g' < g1 p →
      IsStableNode p' (eqB p') ∧
        ODE.IsLocallyAsymptoticallyStable (planarField p') (eqB p')) ∧
    (g1 p < g' →
      IsSaddle p' (eqB p') ∧ ¬ ODE.IsLyapunovStable (planarField p') (eqB p')) ∧
    (g' = g1 p →
      IsNonhyperbolic p' (eqB p') ∧
        ¬ Dynamics.IsHyperbolicSingularity (planarField p') (eqB p')) := by
  intro p'
  have hp' : GeneralAssumptions p' := h.withGrazing hg'.1 (by linarith [hg'.2])
  have hJ := planarJacobian_eqB hp'
  simp only [p', ModelParams.withGrazing_a, ModelParams.withGrazing_b, ModelParams.withGrazing_γ,
    ModelParams.withGrazing_g, ModelParams.withGrazing_n, g1_withGrazing] at hJ
  have hlam1 : -(p.γ - g' - p.n) < 0 := by linarith [hg'.2]
  have habγ : 0 < (p.a + p.b) / p.γ := div_pos h.a_add_b_pos h.γ_pos
  have htr : (planarJacobian p' (xB p') 0).trace =
      -(p.γ - g' - p.n) + (p.a + p.b) / p.γ * (g' - g1 p) := by
    rw [hJ, Matrix.trace_fin_two]
    simp
  have hdet : (planarJacobian p' (xB p') 0).det =
      -(p.γ - g' - p.n) * ((p.a + p.b) / p.γ * (g' - g1 p)) := by
    rw [hJ, Matrix.det_fin_two]
    simp
  have heq0 : IsEquilibrium p' (eqB p') := isEquilibrium_eqB hp'
  have hfderiv : HasFDerivAt (planarField p')
      (ODE.prodMatrixCLM (planarJacobian p' (eqB p').1 (eqB p').2)) (eqB p') := by
    simpa [eqB_def] using hasFDerivAt_planarField hp'.δ_pos (zero_ne_one : (0 : ℝ) ≠ 1)
  have hc1 : ContDiffAt ℝ 1 (planarField p') (eqB p') := by
    simpa [eqB_def] using contDiffAt_planarField hp'.δ_pos (zero_ne_one : (0 : ℝ) ≠ 1)
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_, fun heq ↦ ?_⟩
  · have hlam2 : (p.a + p.b) / p.γ * (g' - g1 p) < 0 :=
      mul_neg_of_pos_of_neg habγ (sub_neg.mpr hlt)
    have htr_neg : (planarJacobian p' (eqB p').1 (eqB p').2).trace < 0 := by
      simp only [eqB_def]; linarith
    have hdet_pos : 0 < (planarJacobian p' (eqB p').1 (eqB p').2).det := by
      simp only [eqB_def]; rw [hdet]; exact mul_pos_of_neg_of_neg hlam1 hlam2
    refine ⟨?_,
      ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz heq0 hfderiv htr_neg hdet_pos⟩
    rw [isStableNode_iff]
    refine ⟨heq0, htr_neg, hdet_pos, ?_⟩
    simp only [eqB_def]
    rw [htr, hdet]
    have hdisc : (-(p.γ - g' - p.n) + (p.a + p.b) / p.γ * (g' - g1 p)) ^ 2 -
        4 * (-(p.γ - g' - p.n) * ((p.a + p.b) / p.γ * (g' - g1 p))) =
        (-(p.γ - g' - p.n) - (p.a + p.b) / p.γ * (g' - g1 p)) ^ 2 := by ring
    rw [hdisc]
    exact sq_nonneg _
  · have hlam2 : 0 < (p.a + p.b) / p.γ * (g' - g1 p) := mul_pos habγ (sub_pos.mpr hgt)
    have hdet_neg : (planarJacobian p' (eqB p').1 (eqB p').2).det < 0 := by
      simp only [eqB_def]; rw [hdet]; exact mul_neg_of_neg_of_pos hlam1 hlam2
    exact ⟨⟨heq0, hdet_neg⟩,
      ODE.not_isLyapunovStable_of_contDiffAt_det_neg heq0 hc1 hfderiv hdet_neg⟩
  · have hnh : IsNonhyperbolic p' (eqB p') := by
      rw [isNonhyperbolic_iff]
      refine ⟨heq0, ?_⟩
      simp only [eqB_def]
      rw [hdet, heq, sub_self, mul_zero, mul_zero]
    exact ⟨hnh, not_isHyperbolicSingularity_of_isNonhyperbolic hp'.δ_pos
      (by simp [eqB_def]) hnh⟩

/-- **Theorem 3.3 (direct specialization at `p.g`)**: Threshold bounds
`0 < g₁ < γ - n` and stability regime of `B = (x_B, 0)` for `p` itself. -/
theorem thm_stabB_self {p : ModelParams} (h : GeneralAssumptions p) :
    (0 < g1 p ∧ g1 p < p.γ - p.n) ∧
    (p.g < g1 p →
      IsStableNode p (eqB p) ∧
        ODE.IsLocallyAsymptoticallyStable (planarField p) (eqB p)) ∧
    (g1 p < p.g →
      IsSaddle p (eqB p) ∧ ¬ ODE.IsLyapunovStable (planarField p) (eqB p)) ∧
    (p.g = g1 p →
      IsNonhyperbolic p (eqB p) ∧
        ¬ Dynamics.IsHyperbolicSingularity (planarField p) (eqB p)) := by
  have hg_mem : p.g ∈ Ioo (0 : ℝ) (p.γ - p.n) := ⟨h.g_pos, by linarith [h.n_lt_γ_sub_g]⟩
  have hp_eq : p.withGrazing p.g = p := rfl
  have hres := thm_stabB h hg_mem
  dsimp only at hres
  rw [hp_eq] at hres
  exact ⟨g1_mem_Ioo h, hres⟩

/-! ### 6. Stability Switching of `C = (0, y_C)` (Theorem 3.5) -/

/-- Under `(GA)`, the lower grazing threshold `g₀` is strictly positive (Eq. (3.12)). -/
theorem g0_pos {p : ModelParams} (h : GeneralAssumptions p) : 0 < g0 p := by
  rw [g0_apply]
  have hyC := yC_mem_Ioo h
  have h1 : 0 < 1 - yC p := sub_pos.mpr hyC.2
  have h2 : 0 < p.γ - p.n + (p.a - p.γ) * yC p := by
    have hlin : p.γ - p.n + (p.a - p.γ) * yC p = (p.a - p.n) + (p.γ - p.a) * (1 - yC p) := by
      ring
    rw [hlin]
    exact add_pos h.a_sub_n_pos (mul_pos h.γ_sub_a_pos h1)
  exact mul_pos h1 h2

/-- Lower triangular Jacobian `J(0, y_C)` at `C = (0, y_C)` (Eq. (3.10)). -/
theorem planarJacobian_eqC {p : ModelParams} (h : GeneralAssumptions p) :
    planarJacobian p 0 (yC p) =
      !![(g0 p - p.g) / (1 - yC p), 0;
         -(p.a + p.b) * yC p, -(p.b * yC p + p.δ * p.d * yC p ^ p.δ)] := by
  have hyC := yC_mem_Ioo h
  have h1y : 1 - yC p ≠ 0 := (sub_pos.mpr hyC.2).ne'
  have hy0 : yC p ≠ 0 := hyC.1.ne'
  have hspec := yC_spec h
  simp only [coralSlopeAux_apply] at hspec
  rw [planarJacobian_def]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [macroFactor_apply, g0_apply]
    field_simp [h1y]
  · simp
  · simp
  · suffices -(p.b * yC p + p.δ * p.d * yC p ^ p.δ) =
        coralFactor p 0 (yC p) - yC p * (p.b + p.δ * p.d * yC p ^ (p.δ - 1)) by
      simpa using this.symm
    rw [coralFactor_apply, Real.rpow_sub_one hy0 p.δ]
    field_simp [hy0]
    linarith

/-- **Theorem 3.5 (parametric form in `g'`)**: Under `(GA)`, for any
grazing rate `g' ∈ (0, γ - n)` (setting `p' := p.withGrazing g'`):
- if `g₀ < g'`, `C(p')` is a stable node and locally asymptotically stable;
- if `g' < g₀`, `C(p')` is a saddle and not Lyapunov stable;
- if `g' = g₀`, `C(p')` is nonhyperbolic (`¬ Dynamics.IsHyperbolicSingularity`). -/
theorem thm_stabC {p : ModelParams} (h : GeneralAssumptions p) {g' : ℝ}
    (hg' : g' ∈ Ioo (0 : ℝ) (p.γ - p.n)) :
    let p' := p.withGrazing g'
    (g0 p < g' →
      IsStableNode p' (eqC p') ∧
        ODE.IsLocallyAsymptoticallyStable (planarField p') (eqC p')) ∧
    (g' < g0 p →
      IsSaddle p' (eqC p') ∧ ¬ ODE.IsLyapunovStable (planarField p') (eqC p')) ∧
    (g' = g0 p →
      IsNonhyperbolic p' (eqC p') ∧
        ¬ Dynamics.IsHyperbolicSingularity (planarField p') (eqC p')) := by
  intro p'
  have hg'₀ : 0 < g' := hg'.1
  have hg'₁ : p.n < p.γ - g' := by linarith [hg'.2]
  have hp' : GeneralAssumptions p' := h.withGrazing hg'₀ hg'₁
  have hJ := planarJacobian_eqC hp'
  have hyC_eq : yC p' = yC p := yC_withGrazing h hg'₀ hg'₁
  have hg0_eq : g0 p' = g0 p := g0_withGrazing h hg'₀ hg'₁
  rw [hyC_eq, hg0_eq] at hJ
  simp only [p', ModelParams.withGrazing_a, ModelParams.withGrazing_b, ModelParams.withGrazing_g,
    ModelParams.withGrazing_d, ModelParams.withGrazing_δ] at hJ
  have heq0 : IsEquilibrium p' (eqC p') := isEquilibrium_eqC hp'
  have hyC := yC_mem_Ioo h
  have hyC_ne1 : (eqC p').2 ≠ 1 := by
    rw [eqC_def, hyC_eq]
    exact hyC.2.ne
  have hfderiv : HasFDerivAt (planarField p')
      (ODE.prodMatrixCLM (planarJacobian p' (eqC p').1 (eqC p').2)) (eqC p') := by
    rw [eqC_def, hyC_eq]
    exact hasFDerivAt_planarField hp'.δ_pos hyC.2.ne
  have hc1 : ContDiffAt ℝ 1 (planarField p') (eqC p') := by
    rw [eqC_def, hyC_eq]
    exact contDiffAt_planarField hp'.δ_pos hyC.2.ne
  have htr_eq : (planarJacobian p' (eqC p').1 (eqC p').2).trace =
      (g0 p - g') / (1 - yC p) + -(p.b * yC p + p.δ * p.d * yC p ^ p.δ) := by
    rw [eqC_def, hyC_eq, hJ, Matrix.trace_fin_two]
    simp
  have hdet_eq : (planarJacobian p' (eqC p').1 (eqC p').2).det =
      (g0 p - g') / (1 - yC p) * -(p.b * yC p + p.δ * p.d * yC p ^ p.δ) := by
    rw [eqC_def, hyC_eq, hJ, Matrix.det_fin_two]
    simp
  generalize hyc : yC p = yc at hyC htr_eq hdet_eq ⊢
  generalize hg0c : g0 p = g0v at htr_eq hdet_eq ⊢
  have h1y : 0 < 1 - yc := sub_pos.mpr hyC.2
  have hmu2 : -(p.b * yc + p.δ * p.d * yc ^ p.δ) < 0 := by
    have hpow : 0 < yc ^ p.δ := Real.rpow_pos_of_pos hyC.1 _
    have hterm : 0 < p.δ * p.d * yc ^ p.δ := mul_pos (mul_pos h.δ_pos h.d_pos) hpow
    have hterm1 : 0 < p.b * yc := mul_pos h.b_pos hyC.1
    linarith
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · have hmu1 : (g0v - g') / (1 - yc) < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hgt) h1y
    have htr_neg : (planarJacobian p' (eqC p').1 (eqC p').2).trace < 0 := by
      rw [htr_eq]; linarith
    have hdet_pos : 0 < (planarJacobian p' (eqC p').1 (eqC p').2).det := by
      rw [hdet_eq]; exact mul_pos_of_neg_of_neg hmu1 hmu2
    refine ⟨?_,
      ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz heq0 hfderiv htr_neg hdet_pos⟩
    rw [isStableNode_iff]
    refine ⟨heq0, htr_neg, hdet_pos, ?_⟩
    rw [htr_eq, hdet_eq]
    have hdisc : ((g0v - g') / (1 - yc) + -(p.b * yc + p.δ * p.d * yc ^ p.δ)) ^ 2 -
        4 * ((g0v - g') / (1 - yc) * -(p.b * yc + p.δ * p.d * yc ^ p.δ)) =
        ((g0v - g') / (1 - yc) - -(p.b * yc + p.δ * p.d * yc ^ p.δ)) ^ 2 := by ring
    rw [hdisc]
    exact sq_nonneg _
  · have hmu1 : 0 < (g0v - g') / (1 - yc) := div_pos (sub_pos.mpr hlt) h1y
    have hdet_neg : (planarJacobian p' (eqC p').1 (eqC p').2).det < 0 := by
      rw [hdet_eq]; exact mul_neg_of_pos_of_neg hmu1 hmu2
    exact ⟨⟨heq0, hdet_neg⟩,
      ODE.not_isLyapunovStable_of_contDiffAt_det_neg heq0 hc1 hfderiv hdet_neg⟩
  · have hnh : IsNonhyperbolic p' (eqC p') := by
      rw [isNonhyperbolic_iff]
      refine ⟨heq0, ?_⟩
      rw [hdet_eq, heq, sub_self, zero_div, zero_mul]
    exact ⟨hnh, not_isHyperbolicSingularity_of_isNonhyperbolic hp'.δ_pos hyC_ne1 hnh⟩

/-- **Theorem 3.5 (direct specialization at `p.g`)**: Positivity `g₀ > 0` and
stability regime of `C = (0, y_C)` for `p` itself. -/
theorem thm_stabC_self {p : ModelParams} (h : GeneralAssumptions p) :
    0 < g0 p ∧
    (g0 p < p.g →
      IsStableNode p (eqC p) ∧
        ODE.IsLocallyAsymptoticallyStable (planarField p) (eqC p)) ∧
    (p.g < g0 p →
      IsSaddle p (eqC p) ∧ ¬ ODE.IsLyapunovStable (planarField p) (eqC p)) ∧
    (p.g = g0 p →
      IsNonhyperbolic p (eqC p) ∧
        ¬ Dynamics.IsHyperbolicSingularity (planarField p) (eqC p)) := by
  have hg_mem : p.g ∈ Ioo (0 : ℝ) (p.γ - p.n) := ⟨h.g_pos, by linarith [h.n_lt_γ_sub_g]⟩
  have hp_eq : p.withGrazing p.g = p := rfl
  have hres := thm_stabC h hg_mem
  dsimp only at hres
  rw [hp_eq] at hres
  exact ⟨g0_pos h, hres⟩

/-! ### 7. Threshold Ordering and Regime Equivalences (Lemma 3.7 and Remark 3.8) -/

/-- Strict ordering `g₀ < g₁` under `(GA)`. -/
theorem g0_lt_g1 {p : ModelParams} (h : GeneralAssumptions p) : g0 p < g1 p := by
  have hyC := yC_mem_Ioo h
  have hspec := yC_spec h
  simp only [coralSlopeAux_apply] at hspec
  have hyC_pow_lt : yC p ^ p.δ < 1 := Real.rpow_lt_one hyC.1.le hyC.2 h.δ_pos
  have h1y_lt : 1 - yC p < (p.m₀ + p.d) / p.b := by
    rw [lt_div_iff₀ h.b_pos]
    have hmul : p.d * yC p ^ p.δ < p.d * 1 := mul_lt_mul_of_pos_left hyC_pow_lt h.d_pos
    linarith
  have h1y_pos : 0 < 1 - yC p := sub_pos.mpr hyC.2
  have hfac_lt : p.γ - p.n + (p.a - p.γ) * yC p <
      (p.a - p.n) + (p.γ - p.a) * ((p.m₀ + p.d) / p.b) := by
    have hmul := mul_lt_mul_of_pos_left h1y_lt h.γ_sub_a_pos
    linarith
  have hfac_pos : 0 < p.γ - p.n + (p.a - p.γ) * yC p := by
    have hlin : p.γ - p.n + (p.a - p.γ) * yC p = (p.a - p.n) + (p.γ - p.a) * (1 - yC p) := by
      ring
    rw [hlin]
    exact add_pos h.a_sub_n_pos (mul_pos h.γ_sub_a_pos h1y_pos)
  have hg0_bound : g0 p <
      (p.a - p.n) * (p.m₀ + p.d) / p.b + (p.γ - p.a) * (p.m₀ + p.d) ^ 2 / p.b ^ 2 := by
    rw [g0_apply]
    have hmul := mul_lt_mul'' h1y_lt hfac_lt h1y_pos.le hfac_pos.le
    convert hmul using 1
    field_simp [h.b_pos.ne']
  have hterm1 : (p.a - p.n) * (p.m₀ + p.d) / p.b < g1 p / 2 := by
    have hlin := h.m₀_add_d_lt_lin
    rw [← g1_apply] at hlin
    rw [div_lt_div_iff₀ h.b_pos two_pos]
    rw [div_mul_eq_mul_div, lt_div_iff₀ (mul_pos two_pos h.a_sub_n_pos)] at hlin
    linarith
  have hterm2 : (p.γ - p.a) * (p.m₀ + p.d) ^ 2 / p.b ^ 2 < g1 p / 2 := by
    have hsqrt := h.m₀_add_d_lt_sqrt
    rw [← g1_apply] at hsqrt
    have hg1_pos : 0 < g1 p := (g1_mem_Ioo h).1
    have h2γa_pos : 0 < 2 * (p.γ - p.a) := mul_pos two_pos h.γ_sub_a_pos
    have hsq := sq_lt_sq' (by linarith [h.m₀_add_d_pos]) hsqrt
    rw [mul_pow, div_pow, Real.sq_sqrt h2γa_pos.le, Real.sq_sqrt hg1_pos.le] at hsq
    rw [div_lt_iff₀ (sq_pos_of_pos h.b_pos)]
    have hmul : (p.γ - p.a) * (p.m₀ + p.d) ^ 2 <
        (p.γ - p.a) * (p.b ^ 2 / (2 * (p.γ - p.a)) * g1 p) :=
      mul_lt_mul_of_pos_left hsq h.γ_sub_a_pos
    have hsimp : (p.γ - p.a) * (p.b ^ 2 / (2 * (p.γ - p.a)) * g1 p) =
        g1 p / 2 * p.b ^ 2 := by
      field_simp [h2γa_pos.ne', h.γ_sub_a_pos.ne']
    linarith
  linarith

/-- **Lemma 3.7**: Under `(GA)`, the grazing thresholds satisfy
`0 < g₀ < g₁ < γ - n`. -/
theorem thresholds_ordering {p : ModelParams} (h : GeneralAssumptions p) :
    0 < g0 p ∧ g0 p < g1 p ∧ g1 p < p.γ - p.n :=
  ⟨g0_pos h, g0_lt_g1 h, (g1_mem_Ioo h).2⟩

/-- **Remark 3.8 (eigenvalue derivative at `B`)**:
`∂_g λ₂(g') = (a + b)/γ > 0`. -/
theorem deriv_eigenvalue_eqB_pos {p : ModelParams} (h : GeneralAssumptions p) (g' : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (p.a + p.b) / p.γ * (s - g1 p)) ((p.a + p.b) / p.γ) g' ∧
      0 < deriv (fun s : ℝ ↦ (p.a + p.b) / p.γ * (s - g1 p)) g' := by
  have hd : HasDerivAt (fun s : ℝ ↦ (p.a + p.b) / p.γ * (s - g1 p)) ((p.a + p.b) / p.γ) g' := by
    simpa using ((hasDerivAt_id g').sub_const (g1 p)).const_mul ((p.a + p.b) / p.γ)
  exact ⟨hd, by rw [hd.deriv]; exact div_pos h.a_add_b_pos h.γ_pos⟩

/-- **Remark 3.8 (eigenvalue derivative at `C`)**:
`∂_g μ₁(g') = -1 / (1 - y_C) < 0`. -/
theorem deriv_eigenvalue_eqC_neg {p : ModelParams} (h : GeneralAssumptions p) (g' : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (g0 p - s) / (1 - yC p)) (-(1 / (1 - yC p))) g' ∧
      deriv (fun s : ℝ ↦ (g0 p - s) / (1 - yC p)) g' < 0 := by
  have h1y : 0 < 1 - yC p := sub_pos.mpr (yC_lt_one h)
  have hd : HasDerivAt (fun s : ℝ ↦ (g0 p - s) / (1 - yC p)) (-(1 / (1 - yC p))) g' := by
    refine (((hasDerivAt_const g' (g0 p)).fun_sub (hasDerivAt_id g')).div_const
      (1 - yC p)).congr_deriv ?_
    ring
  exact ⟨hd, by rw [hd.deriv]; exact neg_lt_zero.mpr (one_div_pos.mpr h1y)⟩

/-- **Remark 3.8 (boundary bistability)**: When `g₀ < g < g₁`, both
boundary equilibria `B` and `C` are simultaneously locally asymptotically stable. -/
theorem bistable_boundary_of_between_thresholds {p : ModelParams} (h : GeneralAssumptions p)
    (hg0 : g0 p < p.g) (hg1 : p.g < g1 p) :
    ODE.IsLocallyAsymptoticallyStable (planarField p) (eqB p) ∧
      ODE.IsLocallyAsymptoticallyStable (planarField p) (eqC p) := by
  have hg_mem : p.g ∈ Ioo (0 : ℝ) (p.γ - p.n) := ⟨h.g_pos, by linarith [h.n_lt_γ_sub_g]⟩
  have hB := (thm_stabB h hg_mem).1 hg1
  have hC := (thm_stabC h hg_mem).1 hg0
  have hp_eq : p.withGrazing p.g = p := rfl
  rw [hp_eq] at hB hC
  exact ⟨hB.2, hC.2⟩

/-- **Remark 3.8 (`y`-axis intercept ordering)**: Under `(GA)`,
`g > g₀` if and only if `y_C > y_A`. -/
theorem gt_g0_iff_yC_gt_yA {p : ModelParams} (h : GeneralAssumptions p) :
    g0 p < p.g ↔ yA p < yC p := by
  have hyA := yA_mem_Ioo h
  have hyC := yC_mem_Ioo h
  have h1yC : 0 < 1 - yC p := sub_pos.mpr hyC.2
  have hcont : ContinuousOn (fun y : ℝ ↦ macroFactor p 0 y) (Iio (1 : ℝ)) := by
    intro y hy
    have h1y : 1 - y ≠ 0 := (sub_pos.mpr hy).ne'
    exact (((continuousAt_const.mul (continuousAt_const.sub continuousAt_const)).sub
      continuousAt_const).add ((continuousAt_const.sub continuousAt_const).mul continuousAt_id)
      |>.sub (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        h1y)).continuousWithinAt
  have hanti : StrictAntiOn (fun y : ℝ ↦ macroFactor p 0 y) (Iio (1 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Iio 1) hcont fun y hy ↦ ?_
    rw [interior_Iio] at hy
    exact deriv_macroFactor_snd_neg h 0 hy
  have hFyA : macroFactor p 0 (yA p) = 0 :=
    (macroFactor_eq_zero_iff h 0 hyA.2).mpr rfl
  have hFyC : macroFactor p 0 (yC p) = (g0 p - p.g) / (1 - yC p) := by
    simp only [macroFactor_apply, g0_apply, sub_zero, mul_one]
    field_simp [h1yC.ne']
  have hlt_iff : macroFactor p 0 (yC p) < macroFactor p 0 (yA p) ↔ yA p < yC p :=
    ⟨fun hlt ↦ by
      rcases lt_trichotomy (yA p) (yC p) with h1 | heq | h2
      · exact h1
      · rw [heq] at hlt; exact False.elim (lt_irrefl _ hlt)
      · exact False.elim (lt_asymm hlt (hanti hyC.2 hyA.2 h2)),
     fun hlt ↦ hanti hyA.2 hyC.2 hlt⟩
  rw [← hlt_iff, hFyA, hFyC, div_lt_iff₀ h1yC]
  exact ⟨fun hg ↦ by linarith, fun hsub ↦ by linarith⟩

/-- **Remark 3.8 (`x`-axis intercept ordering)**: Under `(GA)`,
`g < g₁` if and only if `x_D < x_B`. -/
theorem lt_g1_iff_xD_lt_xB {p : ModelParams} (h : GeneralAssumptions p) :
    p.g < g1 p ↔ xD p < xB p := by
  have hdiff : xB p - xD p = (g1 p - p.g) / p.γ := by
    rw [xB_def, xD_def, coralNullcline_apply, Real.zero_rpow h.δ_pos.ne', g1_apply]
    field_simp [h.γ_pos.ne', h.a_add_b_pos.ne']
    ring
  rw [← sub_pos (a := xB p) (b := xD p), hdiff, div_pos_iff]
  constructor
  · intro hg
    exact Or.inl ⟨sub_pos.mpr hg, h.γ_pos⟩
  · rintro (⟨hpos, _⟩ | ⟨_, hneg⟩)
    · exact sub_pos.mp hpos
    · linarith [h.γ_pos]

end

end Papers.arxiv_2606_14955
