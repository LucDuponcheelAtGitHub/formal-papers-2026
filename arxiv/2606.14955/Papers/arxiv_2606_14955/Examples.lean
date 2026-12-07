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

public import Papers.arxiv_2606_14955.Bifurcation
public import Papers.arxiv_2606_14955.NonConcave
public import Papers.arxiv_2606_14955.SaddleNode

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Special Cases of the Crowding Exponent and Tristability Witness

This module formalizes Section 6.1 of Blackwood, Nik, and Nik
(`arXiv:2606.14955`):

- **Linear crowding (`δ = 1`)**: explicit linear coral nullcline `K(y)`, `y_C`, `g₀`, negative
  second derivative `L''(y) = -2g / (1 - y)³ < 0`, unconditional strict concavity of `L` on
  `(0, y_C]`, transcritical nondegeneracy specializations Eq. (5.4) and Eq. (5.5),
  quadratic profile `g̃(y)`, maximizer `ŷ = yHatLinear p`, and `g⋆ = g̃(ŷ)` when `g⋆ > g₁`.
- **Quadratic crowding (`δ = 2`)**: explicit parabolic coral nullcline `K(y)`, `y_C`,
  `L''(y) = 2γd/(a + b) - 2g/(1 - y)³`, strict concavity of `L` on `(0, y_C]` under
  `g ≥ γ d / (a + b)`, transcritical nondegeneracy specializations Eq. (5.4) and Eq. (5.5),
  cubic profile `g̃(y)`, larger critical root `ŷ = yHatQuadratic p`, and `g⋆ = g̃(ŷ)` when
  `g⋆ > g₁`.
- **Intermediate crowding (`1 < δ < 2`)**: for `exampleParamsThreeInterior` (`δ = 1.8`), exact
  classification of all interior equilibria in `Ω` into three coexistence states `(K(y₁), y₁)`
  (saddle), `(K(y₂), y₂)` (locally asymptotically stable node), and `(K(y₃), y₃)` (saddle),
  together with reef tristability alongside the locally asymptotically stable boundary states `B`
  and `C`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2606_14955

noncomputable section

private theorem hasDerivAt_one_sub_ex (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
  simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)

/-! ### 1. Linear Crowding (`δ = 1`) -/

/-- Coral nullcline `K(y)` in the linear crowding case `δ = 1` (Section 6.1). -/
theorem coralNullcline_delta_one (p : ModelParams) (hδ : p.δ = 1) (y : ℝ) :
    coralNullcline p y = (p.b - p.m₀ - (p.b + p.d) * y) / (p.a + p.b) := by
  simp only [coralNullcline_apply, hδ, Real.rpow_one]
  ring

/-- Coral-only equilibrium cover `y_C` for `δ = 1` (Section 6.1). -/
theorem yC_delta_one {p : ModelParams} (h : GeneralAssumptions p) (hδ : p.δ = 1) :
    yC p = (p.b - p.m₀) / (p.b + p.d) := by
  have hbd : 0 < p.b + p.d := add_pos h.b_pos h.d_pos
  have hy0 : 0 < (p.b - p.m₀) / (p.b + p.d) := div_pos h.b_sub_m₀_pos hbd
  have hy1 : (p.b - p.m₀) / (p.b + p.d) < 1 :=
    (div_lt_one hbd).mpr (by linarith [h.m₀_pos, h.d_pos])
  have hspec : coralSlopeAux p ((p.b - p.m₀) / (p.b + p.d)) = p.b - p.m₀ := by
    simp only [coralSlopeAux_apply, hδ, Real.rpow_one]
    field_simp [hbd.ne']
  exact (yC_eq_of_spec h hy0 hy1 hspec).symm

/-- Lower grazing threshold `g₀` for `δ = 1` (Section 6.1). -/
theorem g0_delta_one {p : ModelParams} (h : GeneralAssumptions p) (hδ : p.δ = 1) :
    g0 p =
      (p.d + p.m₀) / (p.b + p.d) *
        (p.γ - p.n + (p.a - p.γ) * ((p.b - p.m₀) / (p.b + p.d))) := by
  have hbd : 0 < p.b + p.d := add_pos h.b_pos h.d_pos
  rw [g0_apply, yC_delta_one h hδ]
  congr 1
  field_simp [hbd.ne']
  ring

/-- Second derivative of `L` for `δ = 1`: `L''(y) = -2g / (1 - y)^3` (Section 6.1). -/
theorem reducedLSecondDeriv_delta_one (p : ModelParams) (hδ : p.δ = 1) (y : ℝ) :
    reducedLSecondDeriv p y = -2 * p.g / (1 - y) ^ 3 := by
  simp only [reducedLSecondDeriv_apply, hδ, sub_self, mul_zero, zero_mul, zero_div, zero_sub]
  ring

/-- Unconditional strict concavity of `L` on `(0, y_C]` for `δ = 1` (Section 6.1, line 919). -/
theorem strictConcaveOn_reducedL_delta_one {p : ModelParams} (h : GeneralAssumptions p)
    (hδ : p.δ = 1) :
    StrictConcaveOn ℝ (Ioc 0 (yC p)) (reducedL p) :=
  ((strictConcaveOn_reducedL_Icc_iff_Ioc h).mp
    (strictConcaveOn_reducedL_of_secondDeriv_neg h fun _ hy ↦
      reducedLSecondDeriv_neg_of_le_one h (by linarith) hy))

/-- Specialization of transcritical nondegeneracy Eq. (5.4) at `B` for `δ = 1`
(`june.tex`, line 921). -/
theorem nondegTranscritB_delta_one_iff (p : ModelParams) :
    nondegTranscritB p 1 ↔ g1 p ≠ p.a - p.γ + p.γ * (p.b + p.d) / (p.a + p.b) := by
  rw [nondegTranscritB_iff]
  simp only [ ↓reduceIte ]
  rw [show p.γ / (p.a + p.b) * (p.b + p.d) = p.γ * (p.b + p.d) / (p.a + p.b) by ring]

/-- Specialization of transcritical nondegeneracy Eq. (5.5) at `C` for `δ = 1`
(`june.tex`, line 922). -/
theorem nondegTranscritC_delta_one_iff (p : ModelParams) (hδ : p.δ = 1) :
    nondegTranscritC p ↔
      g0 p ≠ (1 - yC p) ^ 2 * (p.a - p.γ + p.γ * (p.b + p.d) / (p.a + p.b)) := by
  rw [nondegTranscritC_iff, hδ]
  simp only [sub_self, Real.rpow_zero, one_mul, mul_one]

/-- Grazing profile `g̃(y)` specialized to `δ = 1` (Section 6.1). -/
theorem tildeG_delta_one_eq (p : ModelParams) (hδ : p.δ = 1) (y : ℝ) :
    tildeG p y = (1 - y) * (g1 p + (p.γ * (p.b + p.d) / (p.a + p.b) + p.a - p.γ) * y) := by
  simp only [tildeG_apply, g1_apply, hδ, Real.rpow_one]
  ring

/-- Maximizer `ŷ` of `g̃` for linear crowding `δ = 1` (Section 6.1, line 926). -/
@[expose] def yHatLinear (p : ModelParams) : ℝ :=
  (1 - (p.a + p.b) * g1 p / (p.γ * p.d + p.a * (p.a + p.b - p.γ))) / 2

theorem yHatLinear_def (p : ModelParams) :
    yHatLinear p = (1 - (p.a + p.b) * g1 p / (p.γ * p.d + p.a * (p.a + p.b - p.γ))) / 2 :=
  rfl

theorem yHatLinear_apply (p : ModelParams) :
    yHatLinear p = (1 - (p.a + p.b) * g1 p / (p.γ * p.d + p.a * (p.a + p.b - p.γ))) / 2 :=
  rfl

theorem hasDerivAt_tildeG_delta_one (p : ModelParams) (hδ : p.δ = 1) (y : ℝ) :
    HasDerivAt (tildeG p)
      ((p.γ * (p.b + p.d) / (p.a + p.b) + p.a - p.γ) * (1 - 2 * y) - g1 p) y := by
  have hfun :
      tildeG p =
        fun t : ℝ ↦ (1 - t) * (g1 p + (p.γ * (p.b + p.d) / (p.a + p.b) + p.a - p.γ) * t) :=
    funext (tildeG_delta_one_eq p hδ)
  rw [hfun]
  have h2 :
      HasDerivAt (fun t : ℝ ↦ g1 p + (p.γ * (p.b + p.d) / (p.a + p.b) + p.a - p.γ) * t)
        (p.γ * (p.b + p.d) / (p.a + p.b) + p.a - p.γ) y := by
    have hmul :
        HasDerivAt (fun t : ℝ ↦ (p.γ * (p.b + p.d) / (p.a + p.b) + p.a - p.γ) * t)
          (p.γ * (p.b + p.d) / (p.a + p.b) + p.a - p.γ) y := by
      simpa using (hasDerivAt_id y).const_mul (p.γ * (p.b + p.d) / (p.a + p.b) + p.a - p.γ)
    convert (hasDerivAt_const y (g1 p)).fun_add hmul using 1
    ring
  convert (hasDerivAt_one_sub_ex y).fun_mul h2 using 1
  ring

/-- Critical-point condition `g̃'(ŷ) = 0` at `ŷ = yHatLinear p` for `δ = 1` (Section 6.1). -/
theorem deriv_tildeG_yHatLinear (p : ModelParams) (hδ : p.δ = 1) (hab : p.a + p.b ≠ 0)
    (hdenom : p.γ * p.d + p.a * (p.a + p.b - p.γ) ≠ 0) :
    deriv (tildeG p) (yHatLinear p) = 0 := by
  rw [(hasDerivAt_tildeG_delta_one p hδ (yHatLinear p)).deriv]
  simp only [yHatLinear_apply]
  field_simp [hab, hdenom]
  ring

/-- For linear crowding `δ = 1` with `g⋆ > g₁`, the global maximizer of `g̃` on `[0, y_C]` is
`ŷ = yHatLinear p ∈ (0, y_C)` and `g⋆ = g̃(yHatLinear p)` (`june.tex`, lines 926--928). -/
theorem gStar_delta_one_of_gt_g1 {p : ModelParams} (h : GeneralAssumptions p)
    (hδ : p.δ = 1) (hgStar : g1 p < gStar p) :
    yHatLinear p ∈ Ioo (0 : ℝ) (yC p) ∧ gStar p = tildeG p (yHatLinear p) := by
  have hg1_ord := g1_mem_Ioo h
  have hgStar_ord := gStar_mem_Ico h
  set pStar := p.withGrazing (gStar p)
  have hpStar : GeneralAssumptions pStar :=
    h.withGrazing (lt_trans hg1_ord.1 hgStar) (by linarith [hgStar_ord.2])
  have hyC_eq : yC pStar = yC p :=
    yC_withGrazing h (lt_trans hg1_ord.1 hgStar) (by linarith [hgStar_ord.2])
  have hconc : StrictConcaveOn ℝ (Ioc 0 (yC p)) (reducedL pStar) := by
    rw [← hyC_eq]
    exact strictConcaveOn_reducedL_delta_one hpStar hδ
  obtain ⟨y₃, ⟨hy₃, _, hL, hL', htilde_y₃, _⟩, _⟩ := existsUnique_y3_at_gStar h hgStar hconc
  have hy₃_lt1 : y₃ < 1 := lt_trans hy₃.2 (yC_lt_one h)
  have hd_zero : deriv (tildeG p) y₃ = 0 := by
    have hd := hasDerivAt_tildeG (p := pStar) hy₃.1 hy₃_lt1.ne
    have hfun : tildeG pStar = tildeG p := funext (tildeG_withGrazing p (gStar p))
    rw [hfun] at hd
    rw [hd.deriv, hL', hL, mul_zero, sub_zero]
  rw [(hasDerivAt_tildeG_delta_one p hδ y₃).deriv] at hd_zero
  have hab_ne : p.a + p.b ≠ 0 := h.a_add_b_pos.ne'
  have hA_eq :
      p.γ * (p.b + p.d) / (p.a + p.b) + p.a - p.γ =
        (p.γ * p.d + p.a * (p.a + p.b - p.γ)) / (p.a + p.b) := by
    field_simp [hab_ne]; ring
  rw [hA_eq] at hd_zero
  have hdenom_ne : p.γ * p.d + p.a * (p.a + p.b - p.γ) ≠ 0 := by
    intro h0
    rw [h0, zero_div, zero_mul, zero_sub] at hd_zero
    linarith [hg1_ord.1]
  have hy₃_eq : y₃ = yHatLinear p := by
    rw [yHatLinear_apply]
    field_simp [hab_ne, hdenom_ne] at hd_zero ⊢
    linarith
  rw [← hy₃_eq]
  exact ⟨hy₃, htilde_y₃.symm⟩

/-! ### 2. Quadratic Crowding (`δ = 2`) -/

/-- Coral nullcline `K(y)` in the quadratic crowding case `δ = 2` (Section 6.1). -/
theorem coralNullcline_delta_two (p : ModelParams) (hδ : p.δ = 2) (y : ℝ) :
    coralNullcline p y = (p.b - p.m₀ - p.b * y - p.d * y ^ 2) / (p.a + p.b) := by
  simp only [coralNullcline_apply, hδ, Real.rpow_two]

/-- Coral-only equilibrium cover `y_C` for `δ = 2` (Section 6.1). -/
theorem yC_delta_two {p : ModelParams} (h : GeneralAssumptions p) (hδ : p.δ = 2) :
    yC p = (-p.b + Real.sqrt (p.b ^ 2 + 4 * p.d * (p.b - p.m₀))) / (2 * p.d) := by
  set disc := p.b ^ 2 + 4 * p.d * (p.b - p.m₀)
  have hdisc_pos : 0 < disc := by
    have : 0 < 4 * p.d * (p.b - p.m₀) := mul_pos (mul_pos (by norm_num) h.d_pos) h.b_sub_m₀_pos
    nlinarith [sq_nonneg p.b]
  have h2d : 0 < 2 * p.d := mul_pos (by norm_num) h.d_pos
  have hb_lt_sqrt : p.b < Real.sqrt disc := by
    rw [← Real.sqrt_sq h.b_pos.le]
    apply Real.sqrt_lt_sqrt (sq_nonneg p.b)
    have : 0 < 4 * p.d * (p.b - p.m₀) := mul_pos (mul_pos (by norm_num) h.d_pos) h.b_sub_m₀_pos
    linarith
  have hy0 : 0 < (-p.b + Real.sqrt disc) / (2 * p.d) := div_pos (by linarith) h2d
  have hy1 : (-p.b + Real.sqrt disc) / (2 * p.d) < 1 := by
    rw [div_lt_one h2d]
    have hsqrt_lt : Real.sqrt disc < p.b + 2 * p.d := by
      rw [← Real.sqrt_sq (by linarith [h.b_pos, h.d_pos] : 0 ≤ p.b + 2 * p.d)]
      apply Real.sqrt_lt_sqrt hdisc_pos.le
      have hdm : 0 < p.d * p.m₀ := mul_pos h.d_pos h.m₀_pos
      have hd2 : 0 < p.d ^ 2 := sq_pos_of_pos h.d_pos
      dsimp only [disc]
      linarith [show (p.b + 2 * p.d) ^ 2 = p.b ^ 2 + 4 * p.d * p.b + 4 * p.d ^ 2 by ring]
    linarith
  have hspec : coralSlopeAux p ((-p.b + Real.sqrt disc) / (2 * p.d)) = p.b - p.m₀ := by
    simp only [coralSlopeAux_apply, hδ, Real.rpow_two]
    have hsq : (Real.sqrt disc) ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
    have hident :
        p.b * ((-p.b + Real.sqrt disc) / (2 * p.d)) +
          p.d * ((-p.b + Real.sqrt disc) / (2 * p.d)) ^ 2 =
          (p.d * (Real.sqrt disc) ^ 2 - p.d * p.b ^ 2) / (2 * p.d) ^ 2 := by
      field_simp [h2d.ne', h.d_pos.ne']
      ring
    rw [hident, hsq]
    dsimp only [disc]
    field_simp [h2d.ne', h.d_pos.ne']
    ring
  exact (yC_eq_of_spec h hy0 hy1 hspec).symm

/-- Second derivative of `L` for `δ = 2`: `L''(y) = 2γd/(a+b) - 2g/(1-y)^3` (Section 6.1). -/
theorem reducedLSecondDeriv_delta_two (p : ModelParams) (hδ : p.δ = 2) (y : ℝ) :
    reducedLSecondDeriv p y = 2 * p.γ * p.d / (p.a + p.b) - 2 * p.g / (1 - y) ^ 3 := by
  simp only [reducedLSecondDeriv_apply, hδ, sub_self, Real.rpow_zero]
  ring

/-- Strict concavity of `L` on `(0, y_C]` for `δ = 2` under Eq. (4.4), i.e.
`g ≥ γ d / (a + b)` (`june.tex`, line 935). -/
theorem strictConcaveOn_reducedL_delta_two {p : ModelParams} (h : GeneralAssumptions p)
    (hδ : p.δ = 2) (hg : p.γ * p.d / (p.a + p.b) ≤ p.g) :
    StrictConcaveOn ℝ (Ioc 0 (yC p)) (reducedL p) := by
  refine (strictConcaveOn_reducedL_Icc_iff_Ioc h).mp
    (strictConcaveOn_reducedL_of_secondDeriv_neg h fun y hy ↦ ?_)
  refine reducedLSecondDeriv_neg_of_ge_two h (by linarith) ?_ hy
  rw [hδ, sub_self, Real.rpow_zero, mul_one]
  have h2 : p.γ * 2 * (2 - 1) * p.d / (p.a + p.b) = 2 * (p.γ * p.d / (p.a + p.b)) := by ring
  linarith

/-- Specialization of transcritical nondegeneracy Eq. (5.4) at `B` for `δ = 2`
(`june.tex`, line 937). -/
theorem nondegTranscritB_delta_two_iff (p : ModelParams) :
    nondegTranscritB p 2 ↔ g1 p ≠ p.a - p.γ + p.γ * p.b / (p.a + p.b) := by
  rw [nondegTranscritB_iff]
  simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero]
  rw [show p.γ / (p.a + p.b) * p.b = p.γ * p.b / (p.a + p.b) by ring]

/-- Specialization of transcritical nondegeneracy Eq. (5.5) at `C` for `δ = 2`
(`june.tex`, line 938). -/
theorem nondegTranscritC_delta_two_iff (p : ModelParams) (hδ : p.δ = 2) :
    nondegTranscritC p ↔
      g0 p ≠ (1 - yC p) ^ 2 * (p.a - p.γ + p.γ * (p.b + 2 * p.d * yC p) / (p.a + p.b)) := by
  rw [nondegTranscritC_iff, hδ, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

/-- Grazing profile `g̃(y)` specialized to `δ = 2` (Section 6.1). -/
theorem tildeG_delta_two_eq (p : ModelParams) (hδ : p.δ = 2) (y : ℝ) :
    tildeG p y =
      (1 - y) *
        (g1 p + (p.γ * p.b / (p.a + p.b) + p.a - p.γ) * y + p.γ * p.d / (p.a + p.b) * y ^ 2) := by
  simp only [tildeG_apply, g1_apply, hδ, Real.rpow_two]
  ring

/-- Larger root `ŷ` of `g̃'(y) = 0` for quadratic crowding `δ = 2` (Section 6.1, line 942). -/
@[expose] def yHatQuadratic (p : ModelParams) : ℝ :=
  (p.a + p.b) / (3 * p.γ * p.d) *
    (-(p.γ * (p.b - p.d) / (p.a + p.b) + p.a - p.γ) +
      Real.sqrt
        ((p.γ * (p.b - p.d) / (p.a + p.b) + p.a - p.γ) ^ 2 -
          3 * p.γ * p.d / (p.a + p.b) * (g1 p - p.γ * p.b / (p.a + p.b) - p.a + p.γ)))

theorem yHatQuadratic_def (p : ModelParams) :
    yHatQuadratic p =
      (p.a + p.b) / (3 * p.γ * p.d) *
        (-(p.γ * (p.b - p.d) / (p.a + p.b) + p.a - p.γ) +
          Real.sqrt
            ((p.γ * (p.b - p.d) / (p.a + p.b) + p.a - p.γ) ^ 2 -
              3 * p.γ * p.d / (p.a + p.b) * (g1 p - p.γ * p.b / (p.a + p.b) - p.a + p.γ))) :=
  rfl

theorem yHatQuadratic_apply (p : ModelParams) :
    yHatQuadratic p =
      (p.a + p.b) / (3 * p.γ * p.d) *
        (-(p.γ * (p.b - p.d) / (p.a + p.b) + p.a - p.γ) +
          Real.sqrt
            ((p.γ * (p.b - p.d) / (p.a + p.b) + p.a - p.γ) ^ 2 -
              3 * p.γ * p.d / (p.a + p.b) * (g1 p - p.γ * p.b / (p.a + p.b) - p.a + p.γ))) :=
  rfl

theorem hasDerivAt_tildeG_delta_two (p : ModelParams) (hδ : p.δ = 2) (y : ℝ) :
    HasDerivAt (tildeG p)
      (-((3 * p.γ * p.d / (p.a + p.b)) * y ^ 2 +
          2 * (p.γ * (p.b - p.d) / (p.a + p.b) + p.a - p.γ) * y +
          (g1 p - p.γ * p.b / (p.a + p.b) - p.a + p.γ))) y := by
  have hfun :
      tildeG p =
        fun t : ℝ ↦
          (1 - t) *
            (g1 p + (p.γ * p.b / (p.a + p.b) + p.a - p.γ) * t +
              p.γ * p.d / (p.a + p.b) * t ^ 2) :=
    funext (tildeG_delta_two_eq p hδ)
  rw [hfun]
  have h2 :
      HasDerivAt
        (fun t : ℝ ↦
          g1 p + (p.γ * p.b / (p.a + p.b) + p.a - p.γ) * t +
            p.γ * p.d / (p.a + p.b) * t ^ 2)
        ((p.γ * p.b / (p.a + p.b) + p.a - p.γ) +
          p.γ * p.d / (p.a + p.b) * (2 * y)) y := by
    have hmul :
        HasDerivAt (fun t : ℝ ↦ (p.γ * p.b / (p.a + p.b) + p.a - p.γ) * t)
          (p.γ * p.b / (p.a + p.b) + p.a - p.γ) y := by
      simpa using (hasDerivAt_id y).const_mul (p.γ * p.b / (p.a + p.b) + p.a - p.γ)
    have ha :
        HasDerivAt (fun t : ℝ ↦ g1 p + (p.γ * p.b / (p.a + p.b) + p.a - p.γ) * t)
          (p.γ * p.b / (p.a + p.b) + p.a - p.γ) y := by
      convert (hasDerivAt_const y (g1 p)).fun_add hmul using 1
      ring
    have hsq_fun : (fun t : ℝ ↦ t ^ 2) = fun t ↦ t * t := funext fun t ↦ sq t
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
      rw [hsq_fun]
      simpa [two_mul] using (hasDerivAt_id y).fun_mul (hasDerivAt_id y)
    have hb :
        HasDerivAt (fun t : ℝ ↦ p.γ * p.d / (p.a + p.b) * t ^ 2)
          (p.γ * p.d / (p.a + p.b) * (2 * y)) y :=
      hsq.const_mul (p.γ * p.d / (p.a + p.b))
    exact ha.fun_add hb
  convert (hasDerivAt_one_sub_ex y).fun_mul h2 using 1
  ring

/-- Critical-point condition `g̃'(ŷ) = 0` at `ŷ = yHatQuadratic p` for `δ = 2` (Section 6.1). -/
theorem deriv_tildeG_yHatQuadratic (p : ModelParams) (hδ : p.δ = 2) (hab : p.a + p.b ≠ 0)
    (hγ : p.γ ≠ 0) (hd : p.d ≠ 0)
    (hdisc :
      0 ≤ (p.γ * (p.b - p.d) / (p.a + p.b) + p.a - p.γ) ^ 2 -
        3 * p.γ * p.d / (p.a + p.b) * (g1 p - p.γ * p.b / (p.a + p.b) - p.a + p.γ)) :
    deriv (tildeG p) (yHatQuadratic p) = 0 := by
  rw [(hasDerivAt_tildeG_delta_two p hδ (yHatQuadratic p)).deriv]
  set B := p.γ * (p.b - p.d) / (p.a + p.b) + p.a - p.γ
  set C := g1 p - p.γ * p.b / (p.a + p.b) - p.a + p.γ
  set D := B ^ 2 - 3 * p.γ * p.d / (p.a + p.b) * C
  have hsq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hdisc
  have hy : yHatQuadratic p = (p.a + p.b) / (3 * p.γ * p.d) * (-B + Real.sqrt D) := rfl
  rw [hy, neg_eq_zero]
  have h1 :
      (3 * p.γ * p.d / (p.a + p.b)) *
          ((p.a + p.b) / (3 * p.γ * p.d) * (-B + Real.sqrt D)) ^ 2 +
        2 * B * ((p.a + p.b) / (3 * p.γ * p.d) * (-B + Real.sqrt D)) + C =
      (p.a + p.b) / (3 * p.γ * p.d) * ((Real.sqrt D) ^ 2 - D) := by
    dsimp only [D]
    field_simp [hab, hγ, hd]
    ring
  rw [h1, hsq, sub_self, mul_zero]

/-- For quadratic crowding `δ = 2` with `g⋆ > g₁`, the global maximizer of `g̃` on `[0, y_C]` is
the larger critical root `ŷ = yHatQuadratic p ∈ (0, y_C)` and `g⋆ = g̃(yHatQuadratic p)`
(`june.tex`, lines 942--945). -/
theorem gStar_delta_two_of_gt_g1 {p : ModelParams} (h : GeneralAssumptions p)
    (hδ : p.δ = 2) (hgStar : g1 p < gStar p) :
    yHatQuadratic p ∈ Ioo (0 : ℝ) (yC p) ∧ gStar p = tildeG p (yHatQuadratic p) := by
  obtain ⟨yHat, hyHat_icc, hmax⟩ := exists_isMaxOn_tildeG h
  have hgStar_eq : gStar p = tildeG p yHat := gStar_eq_of_isMaxOn hyHat_icc hmax
  have hyHat_mem : yHat ∈ Ioo (0 : ℝ) (yC p) := by
    refine ⟨lt_of_le_of_ne hyHat_icc.1 ?_, lt_of_le_of_ne hyHat_icc.2 ?_⟩
    · rintro rfl; rw [tildeG_zero h] at hgStar_eq; linarith
    · rintro rfl; rw [tildeG_yC h] at hgStar_eq; linarith [(thresholds_ordering h).2.1]
  have hlocmax : IsLocalMax (tildeG p) yHat :=
    hmax.isLocalMax (Icc_mem_nhds hyHat_mem.1 hyHat_mem.2)
  set A := 3 * p.γ * p.d / (p.a + p.b)
  set B := p.γ * (p.b - p.d) / (p.a + p.b) + p.a - p.γ
  set C := g1 p - p.γ * p.b / (p.a + p.b) - p.a + p.γ
  have hA_pos : 0 < A :=
    div_pos (mul_pos (mul_pos (by norm_num) h.γ_pos) h.d_pos) h.a_add_b_pos
  have hcrit : A * yHat ^ 2 + 2 * B * yHat + C = 0 := by
    have hd0 := hlocmax.hasDerivAt_eq_zero (hasDerivAt_tildeG_delta_two p hδ yHat)
    linarith
  have hab_ne : p.a + p.b ≠ 0 := h.a_add_b_pos.ne'
  -- Evaluate at `yHat / 2 ∈ [0, y_C]` to verify `A * yHat + B ≥ 0`
  have hhalf_mem : yHat / 2 ∈ Icc (0 : ℝ) (yC p) :=
    ⟨by linarith [hyHat_mem.1], by linarith [hyHat_mem.1, hyHat_mem.2]⟩
  have hhalf_le : tildeG p (yHat / 2) ≤ tildeG p yHat := hmax hhalf_mem
  have hdiff_id :
      tildeG p (yHat / 2) - tildeG p yHat =
        (yHat / 2) * (A * yHat ^ 2 + 2 * B * yHat + C) -
          (A * yHat + B) * (yHat ^ 2 / 4) + (A / 3) * (yHat ^ 3 / 8) := by
    rw [tildeG_delta_two_eq p hδ (yHat / 2), tildeG_delta_two_eq p hδ yHat]
    dsimp only [A, B, C]
    field_simp [hab_ne]
    ring
  rw [hcrit, mul_zero, zero_sub] at hdiff_id
  have hAB_nonneg : 0 ≤ A * yHat + B := by
    have h1 : 0 < (A / 3) * (yHat ^ 3 / 8) :=
      mul_pos (div_pos hA_pos (by norm_num)) (div_pos (pow_pos hyHat_mem.1 3) (by norm_num))
    have h2 : 0 < yHat ^ 2 / 4 := div_pos (sq_pos_of_pos hyHat_mem.1) (by norm_num)
    have h3 : -(A * yHat + B) * (yHat ^ 2 / 4) + (A / 3) * (yHat ^ 3 / 8) ≤ 0 := by
      linarith [hhalf_le, hdiff_id]
    nlinarith
  have hdisc_eq : B ^ 2 - A * C = (A * yHat + B) ^ 2 := by
    linear_combination -A * hcrit
  have hsqrt_eq : Real.sqrt (B ^ 2 - A * C) = A * yHat + B := by
    rw [hdisc_eq, Real.sqrt_sq hAB_nonneg]
  have hyHat_eq : yHat = yHatQuadratic p := by
    rw [yHatQuadratic_apply]
    change yHat = (p.a + p.b) / (3 * p.γ * p.d) * (-B + Real.sqrt (B ^ 2 - A * C))
    rw [hsqrt_eq]
    have hinv : (p.a + p.b) / (3 * p.γ * p.d) = 1 / A := by
      dsimp only [A]
      field_simp [hab_ne, h.γ_pos.ne', h.d_pos.ne']
    rw [hinv]
    field_simp [hA_pos.ne']
    ring
  rw [← hyHat_eq]
  exact ⟨hyHat_mem, hgStar_eq⟩

/-! ### 3. Intermediate Crowding `1 < δ < 2` and Tristability Witness -/

private theorem ex_a : exampleParamsThreeInterior.a = 7 / 200 := rfl
private theorem ex_b : exampleParamsThreeInterior.b = 1 := rfl
private theorem ex_γ : exampleParamsThreeInterior.γ = 41 / 50 := rfl
private theorem ex_g : exampleParamsThreeInterior.g = 53 / 2500 := rfl
private theorem ex_n : exampleParamsThreeInterior.n = 3 / 100 := rfl
private theorem ex_m₀ : exampleParamsThreeInterior.m₀ = 3 / 100 := rfl
private theorem ex_d : exampleParamsThreeInterior.d = 3 / 40 := rfl
private theorem ex_δ : exampleParamsThreeInterior.δ = 9 / 5 := rfl

/-- The witness `exampleParamsThreeInterior` lies in the intermediate regime `1 < δ < 2`. -/
theorem exampleParamsThreeInterior_delta_mem_Ioo :
    1 < exampleParamsThreeInterior.δ ∧ exampleParamsThreeInterior.δ < 2 := by
  rw [ex_δ]
  constructor <;> norm_num

/-- For `exampleParamsThreeInterior`, the coral-only equilibrium satisfies `0.90 < y_C < 0.91`. -/
theorem yC_exampleParamsThreeInterior_mem_Ioo :
    yC exampleParamsThreeInterior ∈ Ioo (90 / 100 : ℝ) (91 / 100 : ℝ) := by
  set p := exampleParamsThreeInterior
  have hGA : GeneralAssumptions p := generalAssumptions_exampleParamsThreeInterior
  have hmono := strictMonoOn_coralSlopeAux hGA.b_pos hGA.d_pos hGA.δ_pos
  have hspec : coralSlopeAux p (yC p) = p.b - p.m₀ := yC_spec hGA
  have hlow : coralSlopeAux p (90 / 100) < p.b - p.m₀ := by
    have hrpow : ((90 / 100 : ℝ) ^ (9 / 5 : ℝ)) ≤ (90 / 100 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    rw [Real.rpow_one] at hrpow
    simp only [coralSlopeAux_apply, p, ex_b, ex_d, ex_δ, ex_m₀] at hrpow ⊢
    linarith
  have hhigh : p.b - p.m₀ < coralSlopeAux p (91 / 100) := by
    have hrpow : ((91 / 100 : ℝ) ^ (2 : ℝ)) ≤ (91 / 100 : ℝ) ^ (9 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    rw [Real.rpow_two] at hrpow
    simp only [coralSlopeAux_apply, p, ex_b, ex_d, ex_δ, ex_m₀] at hrpow ⊢
    linarith
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have := hmono.monotoneOn (yC_pos hGA).le (by norm_num) hle
    linarith
  · by_contra hle
    push Not at hle
    have := hmono.monotoneOn (by norm_num) (yC_pos hGA).le hle
    linarith

/-- Grazing rate ordering `g₀ < g < g₁` for `exampleParamsThreeInterior` (`june.tex`, line 957). -/
theorem g0_lt_g_lt_g1_exampleParamsThreeInterior :
    g0 exampleParamsThreeInterior < exampleParamsThreeInterior.g ∧
      exampleParamsThreeInterior.g < g1 exampleParamsThreeInterior := by
  set p := exampleParamsThreeInterior
  have hyC := yC_exampleParamsThreeInterior_mem_Ioo
  refine ⟨?_, ?_⟩
  · have h1y_pos : 0 < 1 - yC p := by linarith [hyC.2]
    have h1y_lt : 1 - yC p < 1 / 10 := by linarith [hyC.1]
    have hfac_pos : 0 < p.γ - p.n + (p.a - p.γ) * yC p := by
      simp only [p, ex_a, ex_γ, ex_n] at hyC ⊢
      linarith [hyC.2]
    have hfac_lt : p.γ - p.n + (p.a - p.γ) * yC p < 167 / 2000 := by
      simp only [p, ex_a, ex_γ, ex_n] at hyC ⊢
      linarith [hyC.1]
    have hg0_lt : g0 p < (1 / 10) * (167 / 2000) := by
      rw [g0_apply]
      exact mul_lt_mul'' h1y_lt hfac_lt h1y_pos.le hfac_pos.le
    have hg_val : p.g = 53 / 2500 := ex_g
    linarith
  · simp only [g1_apply, p, ex_a, ex_b, ex_γ, ex_g, ex_n, ex_m₀]
    norm_num

/-- Sign values of `L(y)` at `0`, `0.12`, `0.388`, and `y_C` for `exampleParamsThreeInterior`. -/
theorem reducedL_exampleParamsThreeInterior_signs :
    0 < reducedL exampleParamsThreeInterior 0 ∧
      reducedL exampleParamsThreeInterior (12 / 100) < 0 ∧
      0 < reducedL exampleParamsThreeInterior (388 / 1000) ∧
      reducedL exampleParamsThreeInterior (yC exampleParamsThreeInterior) < 0 := by
  set p := exampleParamsThreeInterior
  have hGA : GeneralAssumptions p := generalAssumptions_exampleParamsThreeInterior
  have hord := g0_lt_g_lt_g1_exampleParamsThreeInterior
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reducedL_zero hGA]
    linarith [hord.2]
  · have hrpow_lt : ((12 / 100 : ℝ) ^ (9 / 5 : ℝ)) < 1 / 40 := by
      have hpow9 : ((12 / 100 : ℝ) ^ (9 : ℕ)) < (1 / 40 : ℝ) ^ (5 : ℕ) := by norm_num
      have h1 :
          (((12 / 100 : ℝ) ^ (9 : ℕ)) : ℝ) ^ (1 / 5 : ℝ) <
            (((1 / 40 : ℝ) ^ (5 : ℕ)) : ℝ) ^ (1 / 5 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) hpow9 (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1 ⊢
      exact h1
    simp only [reducedL_apply, p, ex_a, ex_b, ex_γ, ex_g, ex_n, ex_m₀, ex_d, ex_δ]
    have hlin :
        (41 / 50 : ℝ) * (7 / 200 + 3 / 100 + 1 * (12 / 100) +
              3 / 40 * (12 / 100) ^ (9 / 5 : ℝ)) /
            (7 / 200 + 1) - 3 / 100 + (7 / 200 - 41 / 50) * (12 / 100) -
            53 / 2500 / (1 - 12 / 100) <
          (41 / 50 : ℝ) * (7 / 200 + 3 / 100 + 1 * (12 / 100) + 3 / 40 * (1 / 40)) /
            (7 / 200 + 1) - 3 / 100 + (7 / 200 - 41 / 50) * (12 / 100) -
            53 / 2500 / (1 - 12 / 100) := by
      gcongr
    have hrhs :
        (41 / 50 : ℝ) * (7 / 200 + 3 / 100 + 1 * (12 / 100) + 3 / 40 * (1 / 40)) /
            (7 / 200 + 1) - 3 / 100 + (7 / 200 - 41 / 50) * (12 / 100) -
            53 / 2500 / (1 - 12 / 100) = -233 / 990000 := by
      norm_num
    linarith [hlin, hrhs]
  · have hrpow_gt : (9 / 50 : ℝ) < ((388 / 1000 : ℝ) ^ (9 / 5 : ℝ)) := by
      have hpow5 : ((9 / 50 : ℝ) ^ (5 : ℕ)) < (388 / 1000 : ℝ) ^ (9 : ℕ) := by norm_num
      have h1 :
          (((9 / 50 : ℝ) ^ (5 : ℕ)) : ℝ) ^ (1 / 5 : ℝ) <
            (((388 / 1000 : ℝ) ^ (9 : ℕ)) : ℝ) ^ (1 / 5 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) hpow5 (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1 ⊢
      exact h1
    simp only [reducedL_apply, p, ex_a, ex_b, ex_γ, ex_g, ex_n, ex_m₀, ex_d, ex_δ]
    have hlin :
        (41 / 50 : ℝ) * (7 / 200 + 3 / 100 + 1 * (388 / 1000) + 3 / 40 * (9 / 50)) /
            (7 / 200 + 1) - 3 / 100 + (7 / 200 - 41 / 50) * (388 / 1000) -
            53 / 2500 / (1 - 388 / 1000) <
          (41 / 50 : ℝ) *
              (7 / 200 + 3 / 100 + 1 * (388 / 1000) + 3 / 40 * (388 / 1000) ^ (9 / 5 : ℝ)) /
            (7 / 200 + 1) - 3 / 100 + (7 / 200 - 41 / 50) * (388 / 1000) -
            53 / 2500 / (1 - 388 / 1000) := by
      gcongr
    have hlhs :
        (41 / 50 : ℝ) * (7 / 200 + 3 / 100 + 1 * (388 / 1000) + 3 / 40 * (9 / 50)) /
            (7 / 200 + 1) - 3 / 100 + (7 / 200 - 41 / 50) * (388 / 1000) -
            53 / 2500 / (1 - 388 / 1000) = 65749 / 175950000 := by
      norm_num
    linarith [hlin, hlhs]
  · rw [reducedL_yC hGA]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hord.1) (sub_pos.mpr (yC_lt_one hGA))

/-- If `0 < y₁ < y₂ < y₃ < 1` are three roots of `L` in the regime `1 < δ < 2`, then by Rolle's
theorem and `L''' < 0` on `(0, 1)`, `L'(y₁) < 0`, `L'(y₂) > 0`, and `L'(y₃) < 0`. -/
private lemma deriv_signs_of_three_roots {p : ModelParams} (h : GeneralAssumptions p)
    (hδ1 : 1 < p.δ) (hδ2 : p.δ < 2) {y₁ y₂ y₃ : ℝ}
    (hy₁ : 0 < y₁) (h12 : y₁ < y₂) (h23 : y₂ < y₃) (hy₃ : y₃ < 1)
    (hL₁ : reducedL p y₁ = 0) (hL₂ : reducedL p y₂ = 0) (hL₃ : reducedL p y₃ = 0) :
    reducedLDeriv p y₁ < 0 ∧ 0 < reducedLDeriv p y₂ ∧ reducedLDeriv p y₃ < 0 := by
  have hno_three_L' : ∀ a b c : ℝ, 0 < a → a < b → b < c → c < 1 →
      reducedLDeriv p a = 0 → reducedLDeriv p b = 0 → reducedLDeriv p c = 0 → False := by
    intro a b c ha hab hbc hc hda hdb hdc
    obtain ⟨u₁, hu₁, hu₁_eq⟩ := exists_hasDerivAt_eq_slope (reducedLDeriv p)
      (reducedLSecondDeriv p) hab
      (fun z hz ↦ (hasDerivAt_reducedLDeriv (by linarith [ha, hz.1])
        (by linarith [hz.2, hbc, hc])).continuousAt.continuousWithinAt)
      (fun z hz ↦ hasDerivAt_reducedLDeriv (by linarith [ha, hz.1])
        (by linarith [hz.2, hbc, hc]))
    obtain ⟨u₂, hu₂, hu₂_eq⟩ := exists_hasDerivAt_eq_slope (reducedLDeriv p)
      (reducedLSecondDeriv p) hbc
      (fun z hz ↦ (hasDerivAt_reducedLDeriv (by linarith [ha, hab, hz.1])
        (by linarith [hz.2, hc])).continuousAt.continuousWithinAt)
      (fun z hz ↦ hasDerivAt_reducedLDeriv (by linarith [ha, hab, hz.1])
        (by linarith [hz.2, hc]))
    have hdd1 : reducedLSecondDeriv p u₁ = 0 := by rw [hu₁_eq, hdb, hda, sub_self, zero_div]
    have hdd2 : reducedLSecondDeriv p u₂ = 0 := by rw [hu₂_eq, hdc, hdb, sub_self, zero_div]
    have hu12 : u₁ < u₂ := lt_trans hu₁.2 hu₂.1
    obtain ⟨w, hw, hw_eq⟩ := exists_hasDerivAt_eq_slope (reducedLSecondDeriv p)
      (reducedLThirdDeriv p) hu12
      (fun z hz ↦ (hasDerivAt_reducedLSecondDeriv (by linarith [ha, hu₁.1, hz.1])
        (by linarith [hz.2, hu₂.2, hc])).continuousAt.continuousWithinAt)
      (fun z hz ↦ hasDerivAt_reducedLSecondDeriv (by linarith [ha, hu₁.1, hz.1])
        (by linarith [hz.2, hu₂.2, hc]))
    have h3_zero : reducedLThirdDeriv p w = 0 := by rw [hw_eq, hdd2, hdd1, sub_self, zero_div]
    have h3_neg := reducedLThirdDeriv_neg_of_Ioo_one_two h hδ1 hδ2 (y := w)
      (by linarith [ha, hu₁.1, hw.1]) (by linarith [hw.2, hu₂.2, hc])
    linarith
  obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope (reducedL p) (reducedLDeriv p) h12
    (fun z hz ↦ (hasDerivAt_reducedL (by linarith [hy₁, hz.1])
      (by linarith [hz.2, h23, hy₃])).continuousAt.continuousWithinAt)
    (fun z hz ↦ hasDerivAt_reducedL (by linarith [hy₁, hz.1])
      (by linarith [hz.2, h23, hy₃]))
  obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope (reducedL p) (reducedLDeriv p) h23
    (fun z hz ↦ (hasDerivAt_reducedL (by linarith [hy₁, h12, hz.1])
      (by linarith [hz.2, hy₃])).continuousAt.continuousWithinAt)
    (fun z hz ↦ hasDerivAt_reducedL (by linarith [hy₁, h12, hz.1])
      (by linarith [hz.2, hy₃]))
  have hdc₁ : reducedLDeriv p c₁ = 0 := by rw [hc₁_eq, hL₂, hL₁, sub_self, zero_div]
  have hdc₂ : reducedLDeriv p c₂ = 0 := by rw [hc₂_eq, hL₃, hL₂, sub_self, zero_div]
  have hcont_L' : ContinuousOn (reducedLDeriv p) (Icc y₁ y₃) :=
    fun z hz ↦ (hasDerivAt_reducedLDeriv (by linarith [hy₁, hz.1])
      (by linarith [hz.2, hy₃])).continuousAt.continuousWithinAt
  have hd_y₁_ne : reducedLDeriv p y₁ ≠ 0 := fun h0 ↦
    hno_three_L' y₁ c₁ c₂ hy₁ hc₁.1 (lt_trans hc₁.2 hc₂.1) (lt_trans hc₂.2 hy₃) h0 hdc₁ hdc₂
  have hd_y₂_ne : reducedLDeriv p y₂ ≠ 0 := fun h0 ↦
    hno_three_L' c₁ y₂ c₂ (lt_trans hy₁ hc₁.1) hc₁.2 hc₂.1 (lt_trans hc₂.2 hy₃) hdc₁ h0 hdc₂
  have hd_y₃_ne : reducedLDeriv p y₃ ≠ 0 := fun h0 ↦
    hno_three_L' c₁ c₂ y₃ (lt_trans hy₁ hc₁.1) (lt_trans hc₁.2 hc₂.1) hc₂.2 hy₃ hdc₁ hdc₂ h0
  -- Since `L''' < 0` on `(0, 1)`, `L'` is strictly concave on `[y₁, y₃]`
  have hconc_L' : StrictConcaveOn ℝ (Icc y₁ y₃) (reducedLDeriv p) := by
    have hanti : StrictAntiOn (deriv (reducedLDeriv p)) (interior (Icc y₁ y₃)) := by
      rw [interior_Icc]
      intro u hu v hv huv
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (reducedLSecondDeriv p)
        (reducedLThirdDeriv p) huv
        (fun z hz ↦ (hasDerivAt_reducedLSecondDeriv (by linarith [hy₁, hu.1, hz.1])
          (by linarith [hz.2, hv.2, hy₃])).continuousAt.continuousWithinAt)
        (fun z hz ↦ hasDerivAt_reducedLSecondDeriv (by linarith [hy₁, hu.1, hz.1])
          (by linarith [hz.2, hv.2, hy₃]))
      have h3 := reducedLThirdDeriv_neg_of_Ioo_one_two h hδ1 hδ2 (y := ξ)
        (by linarith [hy₁, hu.1, hξ.1]) (by linarith [hξ.2, hv.2, hy₃])
      rw [hξ_eq, div_lt_iff₀ (sub_pos.mpr huv), zero_mul] at h3
      rw [(hasDerivAt_reducedLDeriv (lt_trans hy₁ hu.1) (lt_trans hu.2 hy₃).ne).deriv,
        (hasDerivAt_reducedLDeriv (lt_trans hy₁ hv.1) (lt_trans hv.2 hy₃).ne).deriv]
      linarith
    exact hanti.strictConcaveOn_of_deriv (convex_Icc y₁ y₃) hcont_L'
  -- Deduce signs at `y₁, y₂, y₃` from strict concavity of `L'` and `L'(c₁) = L'(c₂) = 0`
  refine ⟨?_, ?_, ?_⟩
  · let θ := (c₁ - y₁) / (c₂ - y₁)
    have hden : 0 < c₂ - y₁ := by linarith [hc₁.1, hc₁.2, hc₂.1]
    have hθ : 0 < θ := div_pos (sub_pos.mpr hc₁.1) hden
    have h1θ : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hden).mpr (by linarith [hc₁.2, hc₂.1]))
    have hcomb : (1 - θ) * y₁ + θ * c₂ = c₁ := by dsimp [θ]; field_simp [hden.ne']; ring
    have hineq := hconc_L'.2 ⟨le_rfl, by linarith⟩ ⟨by linarith [hc₁.1, hc₁.2, hc₂.1], hc₂.2.le⟩
      (lt_trans hc₁.1 (lt_trans hc₁.2 hc₂.1)).ne h1θ hθ (by ring)
    simp only [smul_eq_mul] at hineq
    rw [hcomb, hdc₁, hdc₂, mul_zero, add_zero] at hineq
    nlinarith [hineq, h1θ]
  · let θ := (y₂ - c₁) / (c₂ - c₁)
    have hden : 0 < c₂ - c₁ := by linarith [hc₁.2, hc₂.1]
    have hθ : 0 < θ := div_pos (sub_pos.mpr hc₁.2) hden
    have h1θ : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hden).mpr (by linarith [hc₂.1]))
    have hcomb : (1 - θ) * c₁ + θ * c₂ = y₂ := by dsimp [θ]; field_simp [hden.ne']; ring
    have hineq := hconc_L'.2 ⟨hc₁.1.le, by linarith [hc₁.2, h23]⟩
      ⟨by linarith [h12, hc₂.1], hc₂.2.le⟩ (lt_trans hc₁.2 hc₂.1).ne h1θ hθ (by ring)
    simp only [smul_eq_mul] at hineq
    rw [hcomb, hdc₁, hdc₂, mul_zero, mul_zero, add_zero] at hineq
    exact hineq
  · let θ := (c₂ - c₁) / (y₃ - c₁)
    have hden : 0 < y₃ - c₁ := by linarith [hc₁.2, h23]
    have hθ : 0 < θ := div_pos (by linarith [hc₁.2, hc₂.1]) hden
    have h1θ : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hden).mpr (by linarith [hc₂.2]))
    have hcomb : (1 - θ) * c₁ + θ * y₃ = c₂ := by dsimp [θ]; field_simp [hden.ne']; ring
    have hineq := hconc_L'.2 ⟨hc₁.1.le, by linarith [hc₁.2, h23]⟩ ⟨by linarith, le_rfl⟩
      (lt_trans hc₁.2 h23).ne h1θ hθ (by ring)
    simp only [smul_eq_mul] at hineq
    rw [hcomb, hdc₁, hdc₂, mul_zero, zero_add] at hineq
    nlinarith [hineq, hθ]

/-- **Section 6.1 three-interior-equilibria classification (`june.tex`, lines 960--963)**: For
`exampleParamsThreeInterior`, system Eq. (2.5) has **exact three** interior equilibria in `Ω`,
`(K(y₁), y₁)`, `(K(y₂), y₂)`, and `(K(y₃), y₃)` with `0 < y₁ < 0.12 < y₂ < 0.388 < y₃ < y_C`: a
hyperbolic saddle, a locally asymptotically stable node, and a hyperbolic saddle. -/
theorem exists_three_interior_equilibria_witness :
    let p := exampleParamsThreeInterior
    ∃ y₁ y₂ y₃ : ℝ,
      0 < y₁ ∧ y₁ < 12 / 100 ∧ 12 / 100 < y₂ ∧ y₂ < 388 / 1000 ∧
        388 / 1000 < y₃ ∧ y₃ < yC p ∧
        IsInteriorEquilibrium p (coralNullcline p y₁, y₁) ∧
        IsSaddle p (coralNullcline p y₁, y₁) ∧
        ¬ ODE.IsLyapunovStable (planarField p) (coralNullcline p y₁, y₁) ∧
        IsInteriorEquilibrium p (coralNullcline p y₂, y₂) ∧
        IsStableNode p (coralNullcline p y₂, y₂) ∧
        ODE.IsLocallyAsymptoticallyStable (planarField p) (coralNullcline p y₂, y₂) ∧
        IsInteriorEquilibrium p (coralNullcline p y₃, y₃) ∧
        IsSaddle p (coralNullcline p y₃, y₃) ∧
        ¬ ODE.IsLyapunovStable (planarField p) (coralNullcline p y₃, y₃) ∧
        ∀ q : ℝ × ℝ, IsInteriorEquilibrium p q ↔
          q = (coralNullcline p y₁, y₁) ∨
            q = (coralNullcline p y₂, y₂) ∨
            q = (coralNullcline p y₃, y₃) := by
  dsimp only
  set p := exampleParamsThreeInterior
  have hGA : GeneralAssumptions p := generalAssumptions_exampleParamsThreeInterior
  have hδ := exampleParamsThreeInterior_delta_mem_Ioo
  have hyC : yC p ∈ Ioo (90 / 100 : ℝ) (91 / 100 : ℝ) := yC_exampleParamsThreeInterior_mem_Ioo
  have hsigns := reducedL_exampleParamsThreeInterior_signs
  have hcont : ContinuousOn (reducedL p) (Icc 0 (yC p)) := continuousOn_reducedL_Icc hGA
  have hsub1 : Icc (0 : ℝ) (12 / 100) ⊆ Icc 0 (yC p) :=
    Icc_subset_Icc_right (by linarith [hyC.1])
  have hsub2 : Icc (12 / 100 : ℝ) (388 / 1000) ⊆ Icc 0 (yC p) :=
    Icc_subset_Icc (by norm_num) (by linarith [hyC.1])
  have hsub3 : Icc (388 / 1000 : ℝ) (yC p) ⊆ Icc 0 (yC p) :=
    Icc_subset_Icc_left (by norm_num)
  obtain ⟨y₁, hy₁_icc, hy₁_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 12 / 100) (hcont.mono hsub1)
      ⟨hsigns.2.1.le, hsigns.1.le⟩
  obtain ⟨y₂, hy₂_icc, hy₂_eq⟩ :=
    intermediate_value_Icc (by norm_num : (12 / 100 : ℝ) ≤ 388 / 1000) (hcont.mono hsub2)
      ⟨hsigns.2.1.le, hsigns.2.2.1.le⟩
  obtain ⟨y₃, hy₃_icc, hy₃_eq⟩ :=
    intermediate_value_Icc' (by linarith [hyC.1] : (388 / 1000 : ℝ) ≤ yC p) (hcont.mono hsub3)
      ⟨hsigns.2.2.2.le, hsigns.2.2.1.le⟩
  have hy₁_gt : 0 < y₁ :=
    lt_of_le_of_ne hy₁_icc.1 (by rintro rfl; linarith [hsigns.1, hy₁_eq])
  have hy₁_lt : y₁ < 12 / 100 :=
    lt_of_le_of_ne hy₁_icc.2 (by rintro rfl; linarith [hsigns.2.1, hy₁_eq])
  have hy₂_gt : 12 / 100 < y₂ :=
    lt_of_le_of_ne hy₂_icc.1 (by rintro rfl; linarith [hsigns.2.1, hy₂_eq])
  have hy₂_lt : y₂ < 388 / 1000 :=
    lt_of_le_of_ne hy₂_icc.2 (by rintro rfl; linarith [hsigns.2.2.1, hy₂_eq])
  have hy₃_gt : 388 / 1000 < y₃ :=
    lt_of_le_of_ne hy₃_icc.1 (by rintro rfl; linarith [hsigns.2.2.1, hy₃_eq])
  have hy₃_lt : y₃ < yC p :=
    lt_of_le_of_ne hy₃_icc.2 (by rintro rfl; linarith [hsigns.2.2.2, hy₃_eq])
  have hy₁_dom : y₁ ∈ Ioo (0 : ℝ) (yC p) := ⟨hy₁_gt, by linarith⟩
  have hy₂_dom : y₂ ∈ Ioo (0 : ℝ) (yC p) := ⟨by linarith, by linarith⟩
  have hy₃_dom : y₃ ∈ Ioo (0 : ℝ) (yC p) := ⟨by linarith, hy₃_lt⟩
  obtain ⟨hd₁, hd₂, hd₃⟩ := deriv_signs_of_three_roots hGA hδ.1 hδ.2 hy₁_gt
    (by linarith) (by linarith) (lt_trans hy₃_lt (yC_lt_one hGA)) hy₁_eq hy₂_eq hy₃_eq
  obtain ⟨hsad₁, hnotlyap₁⟩ := interior_saddle_of_reducedLDeriv_neg hGA hy₁_dom hy₁_eq hd₁
  obtain ⟨hnode₂, hlas₂⟩ := interior_stableNode_of_reducedLDeriv_pos hGA hy₂_dom hy₂_eq hd₂
  obtain ⟨hsad₃, hnotlyap₃⟩ := interior_saddle_of_reducedLDeriv_neg hGA hy₃_dom hy₃_eq hd₃
  have hint₁ := (isInteriorEquilibrium_iff_reducedL hGA _ _).mpr ⟨hy₁_dom, rfl, hy₁_eq⟩
  have hint₂ := (isInteriorEquilibrium_iff_reducedL hGA _ _).mpr ⟨hy₂_dom, rfl, hy₂_eq⟩
  have hint₃ := (isInteriorEquilibrium_iff_reducedL hGA _ _).mpr ⟨hy₃_dom, rfl, hy₃_eq⟩
  refine ⟨y₁, y₂, y₃, hy₁_gt, hy₁_lt, hy₂_gt, hy₂_lt, hy₃_gt, hy₃_lt,
    hint₁, hsad₁, hnotlyap₁, hint₂, hnode₂, hlas₂, hint₃, hsad₃, hnotlyap₃, fun q ↦ ?_⟩
  constructor
  · rcases q with ⟨x, y⟩
    intro hint
    obtain ⟨hy, rfl, hLy⟩ := (isInteriorEquilibrium_iff_reducedL hGA x y).mp hint
    have hatMost3 := (prop_nonconcave hGA hδ.1 hδ.2).1.1
    by_cases heq1 : y = y₁
    · exact Or.inl (by rw [heq1])
    · by_cases heq2 : y = y₂
      · exact Or.inr (Or.inl (by rw [heq2]))
      · by_cases heq3 : y = y₃
        · exact Or.inr (Or.inr (by rw [heq3]))
        · exfalso
          rcases lt_or_gt_of_ne heq1 with hlt1 | hgt1
          · exact hatMost3 y y₁ y₂ y₃ hy.1 hlt1 (by linarith) (by linarith) hy₃_lt
              hLy hy₁_eq hy₂_eq hy₃_eq
          · rcases lt_or_gt_of_ne heq2 with hlt2 | hgt2
            · exact hatMost3 y₁ y y₂ y₃ hy₁_gt hgt1 hlt2 (by linarith) hy₃_lt
                hy₁_eq hLy hy₂_eq hy₃_eq
            · rcases lt_or_gt_of_ne heq3 with hlt3 | hgt3
              · exact hatMost3 y₁ y₂ y y₃ hy₁_gt (by linarith) hgt2 hlt3 hy₃_lt
                  hy₁_eq hy₂_eq hLy hy₃_eq
              · exact hatMost3 y₁ y₂ y₃ y hy₁_gt (by linarith) (by linarith) hgt3 hy.2
                  hy₁_eq hy₂_eq hy₃_eq hLy
  · rintro (rfl | rfl | rfl)
    · exact hint₁
    · exact hint₂
    · exact hint₃

/-- **Reef tristability witness (`june.tex`, lines 963--964)**: For `exampleParamsThreeInterior`,
the macroalgae-only state `B`, the coral-only state `C`, and the interior coexistence state
`(K(y₂), y₂)` (`y₂ ∈ (0.12, 0.388)`) are all stable nodes and locally asymptotically stable. -/
theorem tristable_witness :
    let p := exampleParamsThreeInterior
    IsStableNode p (eqB p) ∧
      ODE.IsLocallyAsymptoticallyStable (planarField p) (eqB p) ∧
      IsStableNode p (eqC p) ∧
      ODE.IsLocallyAsymptoticallyStable (planarField p) (eqC p) ∧
      ∃ y₂ ∈ Ioo (12 / 100 : ℝ) (388 / 1000 : ℝ),
        IsInteriorEquilibrium p (coralNullcline p y₂, y₂) ∧
        IsStableNode p (coralNullcline p y₂, y₂) ∧
        ODE.IsLocallyAsymptoticallyStable (planarField p) (coralNullcline p y₂, y₂) := by
  dsimp only
  set p := exampleParamsThreeInterior
  have hGA : GeneralAssumptions p := generalAssumptions_exampleParamsThreeInterior
  have hord := g0_lt_g_lt_g1_exampleParamsThreeInterior
  have hg_mem : p.g ∈ Ioo (0 : ℝ) (p.γ - p.n) := ⟨hGA.g_pos, by linarith [hGA.n_lt_γ_sub_g]⟩
  have hp_eq : p.withGrazing p.g = p := rfl
  have hB := (thm_stabB hGA hg_mem).1 hord.2
  have hC := (thm_stabC hGA hg_mem).1 hord.1
  rw [hp_eq] at hB hC
  obtain ⟨_, y₂, _, _, _, hy₂_gt, hy₂_lt, _, _, _, _, _, hint₂, hnode₂, hlas₂, _, _, _, _⟩ :=
    exists_three_interior_equilibria_witness
  exact ⟨hB.1, hB.2, hC.1, hC.2, y₂, ⟨hy₂_gt, hy₂_lt⟩, hint₂, hnode₂, hlas₂⟩

end

end Papers.arxiv_2606_14955
