module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asadollah Aghajani, Juha Kinnunen, "New
   inequalities related to sums of $L^p$ functions in connection with Carbery's problems",
   arXiv:2601.21594 (2026-01-29), https://arxiv.org/abs/2601.21594. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2601_21594.Defs

import Papers.arxiv_2601_21594.ElementaryInequalities
import Papers.arxiv_2601_21594.MainTwoFunctionTheorem
import Papers.arxiv_2601_21594.ReverseLp
import Papers.arxiv_2601_21594.TwoFunctionApplications
import Papers.arxiv_2601_21594.TwoFunctionBounds

/-!
# Equality Characterization in Remark 2.4 and Example 2.5 (Mooney Comparison)

This module formalizes the equality characterization in Remark 2.4 and Example 2.5 of Aghajani and
Kinnunen (`arXiv:2601.21594`, Section 2):

1. **Equality characterization in Remark 2.4 (`pams.tex` lines 552--555)**:
   * For `1 < p`, `p ≠ 2`, and nonnegative `f, g ∈ Lᵖ(μ)` with `lpNorm g (ENNReal.ofReal p) μ ≠ 0`,
     `upperJ p μ f g = lowerJ p μ f g` holds if and only if either `f * g = 0` almost everywhere
     (disjoint supports) or there exist `α', β' > 0` such that `α' * f x = β' * g x` almost
     everywhere on `{x | g x ≠ 0}`.
2. **Example 2.5 (`pams.tex` lines 558--571)**:
   * On disjoint sets `A, B` with `f = α • A.indicator φ + B.indicator ψ₁` and
     `g = β • A.indicator φ + B.indicator ψ₂`:
     * For `2 < p`, when `ψ₂ = 0`, exact equality `lowerJ p μ f g = upperJ p μ f g` holds in
       Theorem 1.1 while `upperJ p μ f g * (‖f‖_p^p + ‖g‖_p^p) < mooneyBound p μ f g`, strictly
       improving on the Ivanisvili–Mooney upper bound; moreover, this strict improvement persists
       uniformly over all nonnegative `ψ₂` in a sufficiently small `L^p(B)` ball
       (`0 < ‖B.indicator ψ₂‖_p < δ`).
     * For `1 < p < 2`, when `ψ₂ = 0`, exact equality `lowerJ p μ f g = upperJ p μ f g` holds
       and `mooneyBound p μ f g < upperJ p μ f g * (‖f‖_p^p + ‖g‖_p^p)`, strictly improving on
       the reversed Ivanisvili–Mooney lower bound; this strict improvement likewise persists
       uniformly over a sufficiently small `L^p(B)` ball (`0 < ‖B.indicator ψ₂‖_p < δ`).

## Main declarations

* `Papers.arxiv_2601_21594.upperJ_eq_lowerJ_iff_disjoint_or_proportional`: equality criterion
  in Remark 2.4.
* `Papers.arxiv_2601_21594.example_eq_and_lt_mooneyBound_of_zero`: Example 2.5 (`2 < p`, `ψ₂ = 0`).
* `Papers.arxiv_2601_21594.example_lt_mooneyBound_eventually_small`: Example 2.5 (`2 < p`, uniform
  small `L^p(B)` ball).
* `Papers.arxiv_2601_21594.example_eq_and_mooneyBound_lt_of_zero`: Example 2.5 (`1 < p < 2`,
  `ψ₂ = 0`).
* `Papers.arxiv_2601_21594.example_mooneyBound_lt_eventually_small`: Example 2.5 (`1 < p < 2`,
  uniform small `L^p(B)` ball).

## Source correspondence

* `pams.tex` (`arXiv:2601.21594`):
  * Remark 2.4 (lines 552--555).
  * Example 2.5 (lines 558--571).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2601_21594

section Helpers

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma lpNorm_ae_eq {r : ℝ≥0∞} {f₁ f₂ : α → ℝ} (h : f₁ =ᵐ[μ] f₂) :
    lpNorm f₁ r μ = lpNorm f₂ r μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae h]

end Helpers

/-! ### Part 1: Equality characterization in Remark 2.4 -/

section EqualityCharacterization

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Equality characterization in Remark 2.4 (`1 < p`, `p ≠ 2`).**
For nonnegative `f, g ∈ Lᵖ(μ)` with `lpNorm g (ENNReal.ofReal p) μ ≠ 0`,
`upperJ p μ f g = lowerJ p μ f g` holds if and only if either `f * g = 0` a.e. or there exist
constants `α', β' > 0` such that `α' * f x = β' * g x` almost everywhere on `{x | g x ≠ 0}`. -/
theorem upperJ_eq_lowerJ_iff_disjoint_or_proportional {p : ℝ} (hp1 : 1 < p) (hp2 : p ≠ 2)
    {f g : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    upperJ p μ f g = lowerJ p μ f g ↔
      (∀ᵐ x ∂μ, f x * g x = 0) ∨
        ∃ α' > 0, ∃ β' > 0, ∀ᵐ x ∂μ, g x ≠ 0 → α' * f x = β' * g x := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
  have hq0 : 0 < conjExpReal p := conjExpReal_pos hp1
  have hg_pos : 0 < lpNorm g (ENNReal.ofReal p) μ := lt_of_le_of_ne lpNorm_nonneg hg_ne.symm
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  have hfg1_nn : ∀ᵐ x ∂μ, 0 ≤ f x * g x ^ (p - 1) := by
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    exact mul_nonneg hfx (Real.rpow_nonneg hgx _)
  have hfg1_int : Integrable (fun x ↦ f x * g x ^ (p - 1)) μ :=
    integrable_mul_rpow_sub_one hp1 hf hg hg_nn
  have hfg1_mem : MemLp (fun x ↦ f x * g x ^ (p - 1)) (ENNReal.ofReal 1) μ := by
    rw [← h1]; exact memLp_one_iff_integrable.2 hfg1_int
  have h_lnum : lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ = ∫ x, f x * g x ^ (p - 1) ∂μ := by
    have h := lpNorm_rpow_eq_integral_of_nonneg zero_lt_one hfg1_nn hfg1_mem
    simpa only [Real.rpow_one, ← h1] using h
  have h_gp : lpNorm g (ENNReal.ofReal p) μ ^ p = ∫ x, g x ^ p ∂μ :=
    lpNorm_rpow_eq_integral_of_nonneg hp0 hg_nn hg
  have hint_gp_pos : 0 < ∫ x, g x ^ p ∂μ := by
    rw [← h_gp]; exact Real.rpow_pos_of_pos hg_pos _
  have h_unum : lpNorm (fun x ↦ f x * g x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ =
      (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) :=
    lpNorm_mul_rpow_inv_sub_one_eq hp1 hf_nn hg_nn hf hg
  have h_uden : lpNorm (fun x ↦ g x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ =
      (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1)) := by
    rw [lpNorm_rpow_conj_sub_one hp1 hg_nn hg.aestronglyMeasurable, ← h_gp,
      ← Real.rpow_mul lpNorm_nonneg]
    congr 1; field_simp [hp1_pos.ne']
  rw [upperJ_eq_lowerJ_iff_ratio_eq hp1]
  constructor
  · intro hratio
    by_cases hzero : ∫ x, f x * g x ^ (p - 1) ∂μ = 0
    · left
      have hae0 : (fun x ↦ f x * g x ^ (p - 1)) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hfg1_nn hfg1_int).1 hzero
      filter_upwards [hg_nn, hae0] with x hgx hx
      dsimp only [Pi.zero_apply] at hx
      rcases mul_eq_zero.1 hx with hfx0 | hgpow0
      · rw [hfx0, zero_mul]
      · have hgx0 : g x = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hgx (Ne.symm hne)) _).ne' hgpow0
        rw [hgx0, mul_zero]
    · right
      have hint_fg1_pos : 0 < ∫ x, f x * g x ^ (p - 1) ∂μ :=
        lt_of_le_of_ne (integral_nonneg_of_ae hfg1_nn) (Ne.symm hzero)
      have hint_f1g_pos : 0 < ∫ x, f x ^ (p - 1) * g x ∂μ := by
        have hpos_r : 0 < lowerJRatio p μ f g := by
          rw [lowerJRatio_def, h_lnum, h_gp]
          exact div_pos hint_fg1_pos hint_gp_pos
        rw [← hratio, upperJRatio_def, h_unum, h_uden] at hpos_r
        have hnum_pos : 0 < (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) :=
          (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hint_gp_pos _)).1 hpos_r
        by_contra hle
        have h0 : ∫ x, f x ^ (p - 1) * g x ∂μ = 0 :=
          le_antisymm (not_lt.1 hle) (integral_nonneg_of_ae (by
            filter_upwards [hf_nn, hg_nn] with x hfx hgx
            exact mul_nonneg (Real.rpow_nonneg hfx _) hgx))
        rw [h0, Real.zero_rpow (one_div_ne_zero hp1_pos.ne')] at hnum_pos
        exact lt_irrefl 0 hnum_pos
      rcases lt_or_gt_of_ne hp2 with hp_lt2 | hp_gt2
      · have h2p_pos : 0 < 2 - p := sub_pos.2 hp_lt2
        let r : ℝ := 1 / (p - 1)
        let s : ℝ := 1 / (2 - p)
        have hrs : r.HolderConjugate s :=
          Real.holderConjugate_one_div hp1_pos h2p_pos (by ring)
        let U : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((f x * g x ^ (p - 1)) ^ (p - 1))
        let V : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((g x ^ p) ^ (2 - p))
        have hU_meas : AEMeasurable U μ :=
          ((hfg1_int.aemeasurable).pow_const _).ennreal_ofReal
        have hV_meas : AEMeasurable V μ :=
          ((hg.aemeasurable.pow_const _).pow_const _).ennreal_ofReal
        have hUr_eq : (fun x ↦ U x ^ r) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x * g x ^ (p - 1)) := by
          filter_upwards [hfg1_nn] with x hx
          dsimp only [U, r]
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx _) (one_div_nonneg.2 hp1_pos.le),
            ← Real.rpow_mul hx, mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
        have hVs_eq : (fun x ↦ V x ^ s) =ᵐ[μ] fun x ↦ ENNReal.ofReal (g x ^ p) := by
          filter_upwards [hg_nn] with x hgx
          dsimp only [V, s]
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hgx _) _)
              (one_div_nonneg.2 h2p_pos.le),
            ← Real.rpow_mul (Real.rpow_nonneg hgx _), mul_one_div_cancel h2p_pos.ne',
            Real.rpow_one]
        have hUV_eq : (fun x ↦ U x * V x) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x ^ (p - 1) * g x) := by
          filter_upwards [hf_nn, hg_nn] with x hfx hgx
          dsimp only [U, V]
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hfx (Real.rpow_nonneg hgx _)) _)]
          congr 1
          rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
          · rw [← hgx0]; simp [Real.zero_rpow hp1_pos.ne', Real.zero_rpow hp0.ne',
              Real.zero_rpow h2p_pos.ne']
          · rw [Real.mul_rpow hfx (Real.rpow_nonneg hgx_pos.le _), ← Real.rpow_mul hgx_pos.le,
              ← Real.rpow_mul hgx_pos.le, mul_assoc, ← Real.rpow_add hgx_pos]
            congr 1; ring_nf; rw [Real.rpow_one]
        have hU_lint : ∫⁻ x, U x ^ r ∂μ = ENNReal.ofReal (∫ x, f x * g x ^ (p - 1) ∂μ) := by
          rw [lintegral_congr_ae hUr_eq,
            ← ofReal_integral_eq_lintegral_ofReal hfg1_int hfg1_nn]
        have hV_lint : ∫⁻ x, V x ^ s ∂μ = ENNReal.ofReal (∫ x, g x ^ p ∂μ) := by
          have hint_gp : Integrable (fun x ↦ g x ^ p) μ := by
            have h2 := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
            rw [ENNReal.toReal_ofReal hp0.le] at h2
            exact h2.congr (hg_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
          rw [lintegral_congr_ae hVs_eq,
            ← ofReal_integral_eq_lintegral_ofReal hint_gp
              (hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)]
        have hUV_lint : ∫⁻ x, U x * V x ∂μ = ENNReal.ofReal (∫ x, f x ^ (p - 1) * g x ∂μ) := by
          rw [lintegral_congr_ae hUV_eq,
            ← ofReal_integral_eq_lintegral_ofReal
              (integrable_rpow_sub_one_mul hp1 hf hg hf_nn)
              (by filter_upwards [hf_nn, hg_nn] with x hfx hgx
                  exact mul_nonneg (Real.rpow_nonneg hfx _) hgx)]
        have heq_lint : ∫⁻ x, U x * V x ∂μ =
            (∫⁻ x, U x ^ r ∂μ) ^ (1 / r) * (∫⁻ x, V x ^ s ∂μ) ^ (1 / s) := by
          have h1r : 1 / r = p - 1 := by dsimp [r]; rw [one_div_one_div]
          have h1s : 1 / s = 2 - p := by dsimp [s]; rw [one_div_one_div]
          rw [hUV_lint, hU_lint, hV_lint, h1r, h1s,
            ENNReal.ofReal_rpow_of_nonneg hint_fg1_pos.le hp1_pos.le,
            ENNReal.ofReal_rpow_of_nonneg hint_gp_pos.le h2p_pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hint_fg1_pos.le _)]
          congr 1
          rw [upperJRatio_def, lowerJRatio_def, h_unum, h_uden, h_lnum, h_gp] at hratio
          have h_cross := (div_eq_div_iff (Real.rpow_pos_of_pos hint_gp_pos _).ne'
            hint_gp_pos.ne').1 hratio
          have h_pow := congrArg (fun t : ℝ ↦ t ^ (p - 1)) h_cross
          rw [Real.mul_rpow (Real.rpow_nonneg hint_f1g_pos.le _) hint_gp_pos.le,
            ← Real.rpow_mul hint_f1g_pos.le, one_div_mul_cancel hp1_pos.ne', Real.rpow_one,
            Real.mul_rpow hint_fg1_pos.le (Real.rpow_nonneg hint_gp_pos.le _),
            ← Real.rpow_mul hint_gp_pos.le, one_div_mul_cancel hp1_pos.ne', Real.rpow_one] at h_pow
          have hgp_split : ∫ x, g x ^ p ∂μ =
              (∫ x, g x ^ p ∂μ) ^ (2 - p) * (∫ x, g x ^ p ∂μ) ^ (p - 1) := by
            rw [← Real.rpow_add hint_gp_pos]; ring_nf; rw [Real.rpow_one]
          have hcancel : (∫ x, f x ^ (p - 1) * g x ∂μ) * (∫ x, g x ^ p ∂μ) ^ (p - 1) =
              ((∫ x, f x * g x ^ (p - 1) ∂μ) ^ (p - 1) * (∫ x, g x ^ p ∂μ) ^ (2 - p)) *
                (∫ x, g x ^ p ∂μ) ^ (p - 1) := by
            calc
              (∫ x, f x ^ (p - 1) * g x ∂μ) * (∫ x, g x ^ p ∂μ) ^ (p - 1)
                  = (∫ x, f x * g x ^ (p - 1) ∂μ) ^ (p - 1) * ∫ x, g x ^ p ∂μ := h_pow
              _ = ((∫ x, f x * g x ^ (p - 1) ∂μ) ^ (p - 1) * (∫ x, g x ^ p ∂μ) ^ (2 - p)) *
                    (∫ x, g x ^ p ∂μ) ^ (p - 1) := by
                  conv_lhs => rhs; rw [hgp_split]
                  ring
          exact mul_right_cancel₀ (Real.rpow_pos_of_pos hint_gp_pos _).ne' hcancel
        have hU_netop : ∫⁻ a, U a ^ r ∂μ ≠ ⊤ := by
          have h := hU_lint; change ∫⁻ a, U a ^ r ∂μ = _ at h
          rw [h]; exact ENNReal.ofReal_ne_top
        have hV_netop : ∫⁻ a, V a ^ s ∂μ ≠ ⊤ := by
          have h := hV_lint; change ∫⁻ a, V a ^ s ∂μ = _ at h
          rw [h]; exact ENNReal.ofReal_ne_top
        have hU_ne0 : ∫⁻ a, U a ^ r ∂μ ≠ 0 := by
          have h := hU_lint; change ∫⁻ a, U a ^ r ∂μ = _ at h
          rw [h]; exact (ENNReal.ofReal_pos.2 hint_fg1_pos).ne'
        have hV_ne0 : ∫⁻ a, V a ^ s ∂μ ≠ 0 := by
          have h := hV_lint; change ∫⁻ a, V a ^ s ∂μ = _ at h
          rw [h]; exact (ENNReal.ofReal_pos.2 hint_gp_pos).ne'
        have hae_norm :=
          (ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top hrs hU_meas hV_meas
            hU_netop hV_netop hU_ne0 hV_ne0).1 heq_lint
        let I₁ : ℝ := ∫ x, f x * g x ^ (p - 1) ∂μ
        let I₂ : ℝ := ∫ x, g x ^ p ∂μ
        let c : ℝ := I₁ / I₂
        have hc_pos : 0 < c := div_pos hint_fg1_pos hint_gp_pos
        refine ⟨1, zero_lt_one, c, hc_pos, ?_⟩
        filter_upwards [hfg1_nn, hg_nn, hUr_eq, hVs_eq, hae_norm] with
          x hfg1_x hgx hUr_x hVs_x hae_x
        intro hgx_ne
        have hgx_pos : 0 < g x := lt_of_le_of_ne hgx (Ne.symm hgx_ne)
        dsimp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul] at hae_x
        have hU_lint' : ∫⁻ a, U a ^ r ∂μ = ENNReal.ofReal I₁ := hU_lint
        have hV_lint' : ∫⁻ a, V a ^ s ∂μ = ENNReal.ofReal I₂ := hV_lint
        rw [hU_lint', hV_lint', hUr_x, hVs_x] at hae_x
        have h_mul_en : ENNReal.ofReal (I₂ * (f x * g x ^ (p - 1))) =
            ENNReal.ofReal (I₁ * g x ^ p) := by
          have h1 := congrArg (fun z : ℝ≥0∞ ↦ ENNReal.ofReal I₁ * (z * ENNReal.ofReal I₂)) hae_x
          have hI1_ne0 : ENNReal.ofReal I₁ ≠ 0 := (ENNReal.ofReal_pos.2 hint_fg1_pos).ne'
          have hI2_ne0 : ENNReal.ofReal I₂ ≠ 0 := (ENNReal.ofReal_pos.2 hint_gp_pos).ne'
          calc
            ENNReal.ofReal (I₂ * (f x * g x ^ (p - 1)))
                = ENNReal.ofReal (f x * g x ^ (p - 1)) * ENNReal.ofReal I₂ := by
                    rw [mul_comm I₂, ENNReal.ofReal_mul hfg1_x]
            _ = (ENNReal.ofReal I₁ * (ENNReal.ofReal I₁)⁻¹) *
                  (ENNReal.ofReal (f x * g x ^ (p - 1)) * ENNReal.ofReal I₂) := by
                    rw [ENNReal.mul_inv_cancel hI1_ne0 ENNReal.ofReal_ne_top, one_mul]
            _ = ENNReal.ofReal I₁ *
                  (((ENNReal.ofReal I₁)⁻¹ * ENNReal.ofReal (f x * g x ^ (p - 1))) *
                    ENNReal.ofReal I₂) := by ring
            _ = ENNReal.ofReal I₁ *
                  (((ENNReal.ofReal I₂)⁻¹ * ENNReal.ofReal (g x ^ p)) *
                    ENNReal.ofReal I₂) := h1
            _ = ENNReal.ofReal I₁ *
                  (ENNReal.ofReal (g x ^ p) * (ENNReal.ofReal I₂ * (ENNReal.ofReal I₂)⁻¹)) := by
                    ring
            _ = ENNReal.ofReal (I₁ * g x ^ p) := by
                    rw [ENNReal.mul_inv_cancel hI2_ne0 ENNReal.ofReal_ne_top, mul_one,
                      ENNReal.ofReal_mul hint_fg1_pos.le]
        have heq_real : f x * g x ^ (p - 1) = c * g x ^ p := by
          have h_r : I₂ * (f x * g x ^ (p - 1)) = I₁ * g x ^ p :=
            (ENNReal.ofReal_eq_ofReal_iff
              (mul_nonneg hint_gp_pos.le hfg1_x)
              (mul_nonneg hint_fg1_pos.le (Real.rpow_nonneg hgx _))).1 h_mul_en
          dsimp [c]; rw [div_mul_eq_mul_div, eq_div_iff hint_gp_pos.ne']; linarith
        have hgp_eq : g x ^ p = g x * g x ^ (p - 1) := by
          calc
            g x ^ p = g x ^ ((p - 1) + 1) := by ring_nf
            _ = g x ^ (p - 1) * g x := Real.rpow_add_one hgx_pos.ne' _
            _ = g x * g x ^ (p - 1) := mul_comm _ _
        rw [hgp_eq] at heq_real
        have hgp1_ne : g x ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hgx_pos _).ne'
        linarith [mul_right_cancel₀ hgp1_ne (by linarith : f x * g x ^ (p - 1) =
          (c * g x) * g x ^ (p - 1))]
      · have hp2_pos : 0 < p - 2 := sub_pos.2 hp_gt2
        let r : ℝ := p - 1
        let s : ℝ := (p - 1) / (p - 2)
        have hr1 : 1 < r := by dsimp [r]; linarith
        have hrs : r.HolderConjugate s := Real.holderConjugate_iff.2
          ⟨hr1, by dsimp [r, s]; field_simp [hp1_pos.ne', hp2_pos.ne']; ring⟩
        let U : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x * g x ^ (1 / (p - 1)))
        let V : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x ^ (p * (p - 2) / (p - 1)))
        have hU_meas : AEMeasurable U μ :=
          (memLp_mul_rpow_inv_sub_one hp1 hf hg hf_nn hg_nn).aemeasurable.ennreal_ofReal
        have hV_meas : AEMeasurable V μ :=
          (hg.aemeasurable.pow_const _).ennreal_ofReal
        have hUr_eq : (fun x ↦ U x ^ r) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x ^ (p - 1) * g x) := by
          filter_upwards [hf_nn, hg_nn] with x hfx hgx
          dsimp only [U, r]
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hfx (Real.rpow_nonneg hgx _)) hp1_pos.le]
          congr 1
          rw [Real.mul_rpow hfx (Real.rpow_nonneg hgx _), ← Real.rpow_mul hgx,
            one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
        have hVs_eq : (fun x ↦ V x ^ s) =ᵐ[μ] fun x ↦ ENNReal.ofReal (g x ^ p) := by
          filter_upwards [hg_nn] with x hgx
          dsimp only [V, s]
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hgx _)
              (div_nonneg hp1_pos.le hp2_pos.le)]
          congr 1
          rw [← Real.rpow_mul hgx]
          congr 1; field_simp [hp1_pos.ne', hp2_pos.ne']
        have hUV_eq : (fun x ↦ U x * V x) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x * g x ^ (p - 1)) := by
          filter_upwards [hf_nn, hg_nn] with x hfx hgx
          dsimp only [U, V]
          rw [← ENNReal.ofReal_mul (mul_nonneg hfx (Real.rpow_nonneg hgx _))]
          congr 1
          rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
          · rw [← hgx0, one_div]
            simp [Real.zero_rpow (inv_ne_zero hp1_pos.ne'),
              Real.zero_rpow (div_ne_zero (mul_ne_zero hp0.ne' hp2_pos.ne') hp1_pos.ne'),
              Real.zero_rpow hp1_pos.ne']
          · rw [mul_assoc, ← Real.rpow_add hgx_pos]
            congr 2; field_simp [hp1_pos.ne']; ring
        have hU_lint : ∫⁻ x, U x ^ r ∂μ = ENNReal.ofReal (∫ x, f x ^ (p - 1) * g x ∂μ) := by
          rw [lintegral_congr_ae hUr_eq,
            ← ofReal_integral_eq_lintegral_ofReal
              (integrable_rpow_sub_one_mul hp1 hf hg hf_nn)
              (by filter_upwards [hf_nn, hg_nn] with x hfx hgx
                  exact mul_nonneg (Real.rpow_nonneg hfx _) hgx)]
        have hV_lint : ∫⁻ x, V x ^ s ∂μ = ENNReal.ofReal (∫ x, g x ^ p ∂μ) := by
          have hint_gp : Integrable (fun x ↦ g x ^ p) μ := by
            have h2 := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
            rw [ENNReal.toReal_ofReal hp0.le] at h2
            exact h2.congr (hg_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
          rw [lintegral_congr_ae hVs_eq,
            ← ofReal_integral_eq_lintegral_ofReal hint_gp
              (hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)]
        have hUV_lint : ∫⁻ x, U x * V x ∂μ = ENNReal.ofReal (∫ x, f x * g x ^ (p - 1) ∂μ) := by
          rw [lintegral_congr_ae hUV_eq,
            ← ofReal_integral_eq_lintegral_ofReal hfg1_int hfg1_nn]
        have heq_lint : ∫⁻ x, U x * V x ∂μ =
            (∫⁻ x, U x ^ r ∂μ) ^ (1 / r) * (∫⁻ x, V x ^ s ∂μ) ^ (1 / s) := by
          have h1r : 1 / r = 1 / (p - 1) := rfl
          have h1s : 1 / s = 1 - 1 / (p - 1) := by
            dsimp [s]; field_simp [hp1_pos.ne', hp2_pos.ne']; ring
          have hexp2_pos : 0 < 1 - 1 / (p - 1) := by
            rw [← h1s]; exact one_div_pos.2 (div_pos hp1_pos hp2_pos)
          rw [hUV_lint, hU_lint, hV_lint, h1r, h1s,
            ENNReal.ofReal_rpow_of_nonneg hint_f1g_pos.le (one_div_nonneg.2 hp1_pos.le),
            ENNReal.ofReal_rpow_of_nonneg hint_gp_pos.le hexp2_pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hint_f1g_pos.le _)]
          congr 1
          change ∫ x, f x * g x ^ (p - 1) ∂μ =
            (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) *
              (∫ x, g x ^ p ∂μ) ^ (1 - 1 / (p - 1))
          rw [upperJRatio_def, lowerJRatio_def, h_unum, h_uden, h_lnum, h_gp] at hratio
          have h_cross := (div_eq_div_iff (Real.rpow_pos_of_pos hint_gp_pos _).ne'
            hint_gp_pos.ne').1 hratio
          have hgp_split : ∫ x, g x ^ p ∂μ =
              (∫ x, g x ^ p ∂μ) ^ (1 - 1 / (p - 1)) * (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1)) := by
            rw [← Real.rpow_add hint_gp_pos, sub_add_cancel, Real.rpow_one]
          have hcancel : (∫ x, f x * g x ^ (p - 1) ∂μ) * (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1)) =
              ((∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) *
                (∫ x, g x ^ p ∂μ) ^ (1 - 1 / (p - 1))) *
                (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1)) := by
            calc
              (∫ x, f x * g x ^ (p - 1) ∂μ) * (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1))
                  = (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) * ∫ x, g x ^ p ∂μ := h_cross.symm
              _ = ((∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) *
                    (∫ x, g x ^ p ∂μ) ^ (1 - 1 / (p - 1))) *
                    (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1)) := by
                  conv_lhs => rhs; rw [hgp_split]
                  ring
          exact mul_right_cancel₀ (Real.rpow_pos_of_pos hint_gp_pos _).ne' hcancel
        have hU_netop : ∫⁻ a, U a ^ r ∂μ ≠ ⊤ := by
          have h := hU_lint; change ∫⁻ a, U a ^ r ∂μ = _ at h
          rw [h]; exact ENNReal.ofReal_ne_top
        have hV_netop : ∫⁻ a, V a ^ s ∂μ ≠ ⊤ := by
          have h := hV_lint; change ∫⁻ a, V a ^ s ∂μ = _ at h
          rw [h]; exact ENNReal.ofReal_ne_top
        have hU_ne0 : ∫⁻ a, U a ^ r ∂μ ≠ 0 := by
          have h := hU_lint; change ∫⁻ a, U a ^ r ∂μ = _ at h
          rw [h]; exact (ENNReal.ofReal_pos.2 hint_f1g_pos).ne'
        have hV_ne0 : ∫⁻ a, V a ^ s ∂μ ≠ 0 := by
          have h := hV_lint; change ∫⁻ a, V a ^ s ∂μ = _ at h
          rw [h]; exact (ENNReal.ofReal_pos.2 hint_gp_pos).ne'
        have hae_norm :=
          (ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top hrs hU_meas hV_meas
            hU_netop hV_netop hU_ne0 hV_ne0).1 heq_lint
        let I₁ : ℝ := ∫ x, f x ^ (p - 1) * g x ∂μ
        let I₂ : ℝ := ∫ x, g x ^ p ∂μ
        let c : ℝ := I₁ / I₂
        have hc_pos : 0 < c := div_pos hint_f1g_pos hint_gp_pos
        refine ⟨1, zero_lt_one, c ^ (1 / (p - 1)), Real.rpow_pos_of_pos hc_pos _, ?_⟩
        filter_upwards [hf_nn, hg_nn, hUr_eq, hVs_eq, hae_norm] with x hfx hgx hUr_x hVs_x hae_x
        intro hgx_ne
        have hgx_pos : 0 < g x := lt_of_le_of_ne hgx (Ne.symm hgx_ne)
        dsimp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul] at hae_x
        have hU_lint' : ∫⁻ a, U a ^ r ∂μ = ENNReal.ofReal I₁ := hU_lint
        have hV_lint' : ∫⁻ a, V a ^ s ∂μ = ENNReal.ofReal I₂ := hV_lint
        rw [hU_lint', hV_lint', hUr_x, hVs_x] at hae_x
        have h_mul_en : ENNReal.ofReal (I₂ * (f x ^ (p - 1) * g x)) =
            ENNReal.ofReal (I₁ * g x ^ p) := by
          have h1 := congrArg (fun z : ℝ≥0∞ ↦ ENNReal.ofReal I₁ * (z * ENNReal.ofReal I₂)) hae_x
          have hI1_ne0 : ENNReal.ofReal I₁ ≠ 0 := (ENNReal.ofReal_pos.2 hint_f1g_pos).ne'
          have hI2_ne0 : ENNReal.ofReal I₂ ≠ 0 := (ENNReal.ofReal_pos.2 hint_gp_pos).ne'
          calc
            ENNReal.ofReal (I₂ * (f x ^ (p - 1) * g x))
                = ENNReal.ofReal (f x ^ (p - 1) * g x) * ENNReal.ofReal I₂ := by
                    rw [mul_comm I₂, ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hfx _) hgx)]
            _ = (ENNReal.ofReal I₁ * (ENNReal.ofReal I₁)⁻¹) *
                  (ENNReal.ofReal (f x ^ (p - 1) * g x) * ENNReal.ofReal I₂) := by
                    rw [ENNReal.mul_inv_cancel hI1_ne0 ENNReal.ofReal_ne_top, one_mul]
            _ = ENNReal.ofReal I₁ *
                  (((ENNReal.ofReal I₁)⁻¹ * ENNReal.ofReal (f x ^ (p - 1) * g x)) *
                    ENNReal.ofReal I₂) := by ring
            _ = ENNReal.ofReal I₁ *
                  (((ENNReal.ofReal I₂)⁻¹ * ENNReal.ofReal (g x ^ p)) *
                    ENNReal.ofReal I₂) := h1
            _ = ENNReal.ofReal I₁ *
                  (ENNReal.ofReal (g x ^ p) * (ENNReal.ofReal I₂ * (ENNReal.ofReal I₂)⁻¹)) := by
                    ring
            _ = ENNReal.ofReal (I₁ * g x ^ p) := by
                    rw [ENNReal.mul_inv_cancel hI2_ne0 ENNReal.ofReal_ne_top, mul_one,
                      ENNReal.ofReal_mul hint_f1g_pos.le]
        have heq_real : f x ^ (p - 1) * g x = c * g x ^ p := by
          have h_r : I₂ * (f x ^ (p - 1) * g x) = I₁ * g x ^ p :=
            (ENNReal.ofReal_eq_ofReal_iff
              (mul_nonneg hint_gp_pos.le (mul_nonneg (Real.rpow_nonneg hfx _) hgx))
              (mul_nonneg hint_f1g_pos.le (Real.rpow_nonneg hgx _))).1 h_mul_en
          dsimp [c]; rw [div_mul_eq_mul_div, eq_div_iff hint_gp_pos.ne']; linarith
        have hgp_eq : g x ^ p = g x ^ (p - 1) * g x := by
          calc
            g x ^ p = g x ^ ((p - 1) + 1) := by ring_nf
            _ = g x ^ (p - 1) * g x := Real.rpow_add_one hgx_pos.ne' _
        rw [hgp_eq] at heq_real
        have hfp_eq : f x ^ (p - 1) = c * g x ^ (p - 1) :=
          mul_right_cancel₀ hgx_pos.ne' (by linarith : f x ^ (p - 1) * g x =
            (c * g x ^ (p - 1)) * g x)
        have h_base := congrArg (fun t : ℝ ↦ t ^ (1 / (p - 1))) hfp_eq
        rw [← Real.rpow_mul hfx, mul_one_div_cancel hp1_pos.ne', Real.rpow_one,
          Real.mul_rpow hc_pos.le (Real.rpow_nonneg hgx _),
          ← Real.rpow_mul hgx, mul_one_div_cancel hp1_pos.ne', Real.rpow_one] at h_base
        linarith
  · rintro (hdisj | ⟨α', hα, β', hβ, hprop⟩)
    · rw [upperJRatio_eq_zero_of_mul_ae_eq_zero hdisj,
        lowerJRatio_eq_zero_of_mul_ae_eq_zero hp1.ne' hdisj]
    · let c : ℝ := β' / α'
      have hc_pos : 0 < c := div_pos hβ hα
      have hfg1_ae : (fun x ↦ f x * g x ^ (p - 1)) =ᵐ[μ] c • (fun x ↦ g x ^ p) := by
        filter_upwards [hg_nn, hprop] with x hgx hp_x
        dsimp only [Pi.smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
        · rw [← hgx0]; simp [Real.zero_rpow hp1_pos.ne', Real.zero_rpow hp0.ne']
        · have hfx_eq : f x = c * g x := by
            have h1 := hp_x hgx_pos.ne'
            dsimp [c]; field_simp [hα.ne']; linarith
          rw [hfx_eq, mul_assoc]
          congr 1
          conv_lhs => lhs; rw [← Real.rpow_one (g x)]
          rw [← Real.rpow_add hgx_pos, add_sub_cancel]
      have hfg2_ae : (fun x ↦ f x * g x ^ (1 / (p - 1))) =ᵐ[μ]
          c • (fun x ↦ g x ^ conjExpReal p) := by
        filter_upwards [hg_nn, hprop] with x hgx hp_x
        dsimp only [Pi.smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
        · rw [← hgx0, one_div]
          simp [Real.zero_rpow (inv_ne_zero hp1_pos.ne'), Real.zero_rpow hq0.ne']
        · have hfx_eq : f x = c * g x := by
            have h1 := hp_x hgx_pos.ne'
            dsimp [c]; field_simp [hα.ne']; linarith
          have hexp : (1 : ℝ) + 1 / (p - 1) = conjExpReal p := by
            rw [conjExpReal_def]; field_simp [hp1_pos.ne']; ring
          rw [hfx_eq, mul_assoc]
          congr 1
          conv_lhs => lhs; rw [← Real.rpow_one (g x)]
          rw [← Real.rpow_add hgx_pos, hexp]
      have hr1 : lowerJRatio p μ f g = c := by
        have hgp_mem : MemLp (fun x ↦ g x ^ p) (ENNReal.ofReal 1) μ := by
          have hint : Integrable (fun x ↦ g x ^ p) μ := by
            have h2 := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
            rw [ENNReal.toReal_ofReal hp0.le] at h2
            exact h2.congr (hg_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
          rw [← h1]; exact memLp_one_iff_integrable.2 hint
        rw [lowerJRatio_def, lpNorm_ae_eq hfg1_ae, lpNorm_const_smul,
          coe_nnNorm, Real.norm_of_nonneg hc_pos.le, h1,
          ← Real.rpow_one (lpNorm (fun x ↦ g x ^ p) (ENNReal.ofReal 1) μ),
          lpNorm_rpow_eq_integral_of_nonneg zero_lt_one
            (hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _) hgp_mem]
        simp only [Real.rpow_one]
        rw [h_gp]
        exact mul_div_cancel_right₀ _ hint_gp_pos.ne'
      have hr2 : upperJRatio p μ f g = c := by
        rw [upperJRatio_def, lpNorm_ae_eq hfg2_ae, lpNorm_const_smul,
          coe_nnNorm, Real.norm_of_nonneg hc_pos.le]
        have hb_ne : lpNorm (fun x ↦ g x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ ≠ 0 := by
          rw [lpNorm_rpow_conj_sub_one hp1 hg_nn hg.aestronglyMeasurable]
          exact (Real.rpow_pos_of_pos hg_pos _).ne'
        have h_conj_eq : (fun x ↦ g x ^ conjExpReal p) = fun x ↦ g x ^ (p / (p - 1)) := rfl
        rw [h_conj_eq]
        exact mul_div_cancel_right₀ _ hb_ne
      rw [hr1, hr2]

end EqualityCharacterization

/-! ### Part 2: Example 2.5 — Strict improvement over the Ivanisvili–Mooney upper bound -/

section Example25

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma disjoint_indicator_rpow_integral {p : ℝ} (hp : 0 < p) {A B : Set α}
    (hdisj : Disjoint A B) {u v : α → ℝ}
    (hu : MemLp (A.indicator u) (ENNReal.ofReal p) μ)
    (hv : MemLp (B.indicator v) (ENNReal.ofReal p) μ)
    (hu_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator u x) (hv_nn : ∀ᵐ x ∂μ, 0 ≤ B.indicator v x) :
    lpNorm (A.indicator u + B.indicator v) (ENNReal.ofReal p) μ ^ p =
      (∫ x, A.indicator u x ^ p ∂μ) + ∫ x, B.indicator v x ^ p ∂μ := by
  have huv_nn : ∀ᵐ x ∂μ, 0 ≤ (A.indicator u + B.indicator v) x := by
    filter_upwards [hu_nn, hv_nn] with x h1 h2; exact add_nonneg h1 h2
  have hae : (fun x ↦ (A.indicator u + B.indicator v) x ^ p) =ᵐ[μ]
      fun x ↦ A.indicator u x ^ p + B.indicator v x ^ p := by
    refine ae_of_all _ fun x ↦ ?_
    dsimp only [Pi.add_apply]
    by_cases hxA : x ∈ A
    · have hxB : x ∉ B := Set.disjoint_left.1 hdisj hxA
      simp [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB, Real.zero_rpow hp.ne']
    · simp [Set.indicator_of_notMem hxA, Real.zero_rpow hp.ne']
  have hint_u : Integrable (fun x ↦ A.indicator u x ^ p) μ := by
    have h1 := hu.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp.le] at h1
    exact h1.congr (hu_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
  have hint_v : Integrable (fun x ↦ B.indicator v x ^ p) μ := by
    have h1 := hv.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp.le] at h1
    exact h1.congr (hv_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
  rw [lpNorm_rpow_eq_integral_of_nonneg hp huv_nn (hu.add hv),
    integral_congr_ae hae, integral_add hint_u hint_v]

omit [MeasurableSpace α] in
private lemma smul_indicator_eq_indicator_smul (c : ℝ) (A : Set α) (φ : α → ℝ) :
    c • A.indicator φ = A.indicator (c • φ) := by
  ext x; by_cases hx : x ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]

/-- **Example 2.5 (exactness when `ψ₂ = 0` and strict improvement over Mooney's bound).**
For disjoint sets `A, B`, `α, β > 0`, `2 < p`, `φ 1_A ∈ Lᵖ(μ)` nonnegative with
`0 < ∫ x, (A.indicator φ x) ^ p ∂μ`, and `ψ₁ 1_B ∈ Lᵖ(μ)` nonnegative with
`0 < ∫ x, (B.indicator ψ₁ x) ^ p ∂μ`, setting `f = α • A.indicator φ + B.indicator ψ₁` and
`g = β • A.indicator φ`:
1. `lowerJ p μ f g = upperJ p μ f g`, so exact equality holds in both sides of Theorem 1.1;
2. `upperJ p μ f g * (‖f‖_p^p + ‖g‖_p^p) < mooneyBound p μ f g`. -/
theorem example_eq_and_lt_mooneyBound_of_zero {p α' β' : ℝ} (hp : 2 < p)
    (hα : 0 < α') (hβ : 0 < β') {A B : Set α} (hdisj : Disjoint A B)
    {φ ψ₁ : α → ℝ}
    (hφ : MemLp (A.indicator φ) (ENNReal.ofReal p) μ)
    (hψ₁ : MemLp (B.indicator ψ₁) (ENNReal.ofReal p) μ)
    (hφ_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator φ x)
    (hψ₁_nn : ∀ᵐ x ∂μ, 0 ≤ B.indicator ψ₁ x)
    (hX_pos : 0 < ∫ x, A.indicator φ x ^ p ∂μ)
    (hY_pos : 0 < ∫ x, B.indicator ψ₁ x ^ p ∂μ) :
    let f : α → ℝ := α' • A.indicator φ + B.indicator ψ₁
    let g : α → ℝ := β' • A.indicator φ
    lowerJ p μ f g = upperJ p μ f g ∧
      upperJ p μ f g * (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) =
        lpNorm (f + g) (ENNReal.ofReal p) μ ^ p ∧
      upperJ p μ f g * (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) <
        mooneyBound p μ f g := by
  intro f g
  have hp0 : 0 < p := by linarith
  have hf_mem : MemLp f (ENNReal.ofReal p) μ := (hφ.const_smul α').add hψ₁
  have hg_mem : MemLp g (ENNReal.ofReal p) μ := hφ.const_smul β'
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := by
    filter_upwards [hφ_nn, hψ₁_nn] with x h1 h2
    dsimp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hφ_nn] with x h1
    dsimp only [g, Pi.smul_apply, smul_eq_mul]; positivity
  have hφ_norm_pos : 0 < lpNorm (A.indicator φ) (ENNReal.ofReal p) μ := by
    by_contra hle
    have h0 : lpNorm (A.indicator φ) (ENNReal.ofReal p) μ = 0 :=
      le_antisymm (not_lt.1 hle) lpNorm_nonneg
    have h2 := lpNorm_rpow_eq_integral_of_nonneg hp0 hφ_nn hφ
    rw [h0, Real.zero_rpow hp0.ne'] at h2
    linarith
  have hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0 := by
    dsimp [g]
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hβ.le]
    exact mul_ne_zero hβ.ne' hφ_norm_pos.ne'
  have hprop : ∀ᵐ x ∂μ, g x ≠ 0 → β' * f x = α' * g x := by
    refine ae_of_all _ fun x hgx_ne ↦ ?_
    dsimp only [f, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgx_ne ⊢
    have hxA : x ∈ A := by
      by_contra hxA
      exact hgx_ne (by simp [Set.indicator_of_notMem hxA])
    have hxB : x ∉ B := Set.disjoint_left.1 hdisj hxA
    simp [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB]
    ring
  have hJ_eq : upperJ p μ f g = lowerJ p μ f g :=
    (upperJ_eq_lowerJ_iff_disjoint_or_proportional (by linarith) hp.ne' hf_mem hg_mem
      hf_nn hg_nn hg_ne).2 (Or.inr ⟨β', hβ, α', hα, hprop⟩)
  have hmain := main_ineq_of_two_le hp.le hf_mem hg_mem hf_nn hg_nn
    (by
      intro hf0
      have hpos : 0 < lpNorm f (ENNReal.ofReal p) μ ^ p := by
        have h_f_eq : f = A.indicator (α' • φ) + B.indicator ψ₁ := by
          dsimp [f]; rw [smul_indicator_eq_indicator_smul]
        have h_ind_mem : MemLp (A.indicator (α' • φ)) (ENNReal.ofReal p) μ := by
          rw [← smul_indicator_eq_indicator_smul]; exact hφ.const_smul α'
        have h_ind_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator (α' • φ) x := by
          rw [← smul_indicator_eq_indicator_smul]
          exact hφ_nn.mono fun _ h ↦ mul_nonneg hα.le h
        rw [h_f_eq, disjoint_indicator_rpow_integral hp0 hdisj h_ind_mem hψ₁ h_ind_nn hψ₁_nn]
        have h3 : (fun x ↦ A.indicator (α' • φ) x ^ p) =ᵐ[μ]
            fun x ↦ α' ^ p * A.indicator φ x ^ p := by
          rw [← smul_indicator_eq_indicator_smul]
          exact hφ_nn.mono fun _ hx ↦ Real.mul_rpow hα.le hx
        rw [integral_congr_ae h3, integral_const_mul]
        positivity
      rw [hf0, Real.zero_rpow hp0.ne'] at hpos
      exact lt_irrefl 0 hpos) hg_ne
  have hgp_pos : 0 < lpNorm g (ENNReal.ofReal p) μ ^ p :=
    Real.rpow_pos_of_pos (lt_of_le_of_ne lpNorm_nonneg hg_ne.symm) _
  have hfp_nn : 0 ≤ lpNorm f (ENNReal.ofReal p) μ ^ p := Real.rpow_nonneg lpNorm_nonneg _
  have hden_pos : 0 < lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p := by
    linarith
  have h_quot_eq : upperJ p μ f g =
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := by
    have h1 : lowerJ p μ f g ≤ max (lowerJ p μ f g) (lowerJ p μ g f) := le_max_left _ _
    have h2 : min (upperJ p μ f g) (upperJ p μ g f) ≤ upperJ p μ f g := min_le_left _ _
    linarith [hmain.1, hmain.2]
  have h_prod_eq : upperJ p μ f g *
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) =
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p := by
    rw [h_quot_eq, div_mul_cancel₀ _ hden_pos.ne']
  let X : ℝ := ∫ x, A.indicator φ x ^ p ∂μ
  let Y : ℝ := ∫ x, B.indicator ψ₁ x ^ p ∂μ
  have hf_pow : lpNorm f (ENNReal.ofReal p) μ ^ p = α' ^ p * X + Y := by
    have h_f_eq : f = A.indicator (α' • φ) + B.indicator ψ₁ := by
      dsimp [f]; rw [smul_indicator_eq_indicator_smul]
    have h_ind_mem : MemLp (A.indicator (α' • φ)) (ENNReal.ofReal p) μ := by
      rw [← smul_indicator_eq_indicator_smul]; exact hφ.const_smul α'
    have h_ind_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator (α' • φ) x := by
      rw [← smul_indicator_eq_indicator_smul]
      exact hφ_nn.mono fun _ h ↦ mul_nonneg hα.le h
    rw [h_f_eq, disjoint_indicator_rpow_integral hp0 hdisj h_ind_mem hψ₁ h_ind_nn hψ₁_nn]
    have h3 : (fun x ↦ A.indicator (α' • φ) x ^ p) =ᵐ[μ]
        fun x ↦ α' ^ p * A.indicator φ x ^ p := by
      rw [← smul_indicator_eq_indicator_smul]
      exact hφ_nn.mono fun _ hx ↦ Real.mul_rpow hα.le hx
    rw [integral_congr_ae h3, integral_const_mul]
  have hg_pow : lpNorm g (ENNReal.ofReal p) μ ^ p = β' ^ p * X := by
    dsimp [g, X]
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hβ.le,
      Real.mul_rpow hβ.le lpNorm_nonneg, lpNorm_rpow_eq_integral_of_nonneg hp0 hφ_nn hφ]
  have hfg_pow : lpNorm (f + g) (ENNReal.ofReal p) μ ^ p = (α' + β') ^ p * X + Y := by
    have h_fg_eq : f + g = A.indicator ((α' + β') • φ) + B.indicator ψ₁ := by
      ext x
      dsimp only [f, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hxA : x ∈ A
      · have hxB : x ∉ B := Set.disjoint_left.1 hdisj hxA
        simp [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB]; ring
      · simp [Set.indicator_of_notMem hxA]
    have hαβ_nn : 0 ≤ α' + β' := by positivity
    have h_ind_mem : MemLp (A.indicator ((α' + β') • φ)) (ENNReal.ofReal p) μ := by
      rw [← smul_indicator_eq_indicator_smul]; exact hφ.const_smul (α' + β')
    have h_ind_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator ((α' + β') • φ) x := by
      rw [← smul_indicator_eq_indicator_smul]
      exact hφ_nn.mono fun _ h ↦ mul_nonneg hαβ_nn h
    rw [h_fg_eq, disjoint_indicator_rpow_integral hp0 hdisj h_ind_mem hψ₁ h_ind_nn hψ₁_nn]
    have h3 : (fun x ↦ A.indicator ((α' + β') • φ) x ^ p) =ᵐ[μ]
        fun x ↦ (α' + β') ^ p * A.indicator φ x ^ p := by
      rw [← smul_indicator_eq_indicator_smul]
      exact hφ_nn.mono fun _ hx ↦ Real.mul_rpow hαβ_nn hx
    rw [integral_congr_ae h3, integral_const_mul]
  have hmooney_eq : mooneyBound p μ f g =
      mooneyScalarRHS p ((α' ^ p + β' ^ p) * X + Y) ((α' * β') ^ (p / 2) * X) := by
    have hprod_ae : (fun x ↦ f x * g x) =ᵐ[μ] (α' * β') • (fun x ↦ A.indicator φ x ^ 2) := by
      refine ae_of_all _ fun x ↦ ?_
      dsimp only [f, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hxA : x ∈ A
      · have hxB : x ∉ B := Set.disjoint_left.1 hdisj hxA
        simp [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB]; ring
      · simp [Set.indicator_of_notMem hxA]
    have h_half_pow : lpNorm (fun x ↦ f x * g x) (ENNReal.ofReal (p / 2)) μ ^ (p / 2) =
        (α' * β') ^ (p / 2) * X := by
      rw [lpNorm_ae_eq hprod_ae, lpNorm_const_smul, coe_nnNorm,
        Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) lpNorm_nonneg]
      congr 1
      have hsq_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator φ x ^ 2 := ae_of_all _ fun _ ↦ sq_nonneg _
      have hsq_mem : MemLp (fun x ↦ A.indicator φ x ^ 2) (ENNReal.ofReal (p / 2)) μ := by
        have h1 := hφ.norm_rpow_div (ENNReal.ofReal 2)
        rw [ENNReal.toReal_ofReal zero_le_two,
          ← ENNReal.ofReal_div_of_pos zero_lt_two] at h1
        refine h1.ae_eq (hφ_nn.mono fun x hx ↦ ?_)
        dsimp only; rw [Real.norm_of_nonneg hx, Real.rpow_two]
      rw [lpNorm_rpow_eq_integral_of_nonneg (by linarith : 0 < p / 2) hsq_nn hsq_mem]
      dsimp [X]
      refine integral_congr_ae (hφ_nn.mono fun x hx ↦ ?_)
      dsimp only
      rw [← Real.rpow_two, ← Real.rpow_mul hx, show (2 : ℝ) * (p / 2) = p by ring]
    rw [mooneyBound_def, mooneyGamma_def, mooneyScalarRHS_def, mooneyScalarCoeff_def,
      hf_pow, hg_pow, h_half_pow]
    have hsum_eq : α' ^ p * X + Y + β' ^ p * X = (α' ^ p + β' ^ p) * X + Y := by ring
    rw [hsum_eq]
  refine ⟨hJ_eq.symm, h_prod_eq, ?_⟩
  rw [h_prod_eq, hfg_pow, hmooney_eq]
  exact lt_mooneyScalarRHS_of_two_lt hp hα hβ hX_pos hY_pos

private noncomputable def exJFun (p α' β' X Y : ℝ) (t : ℝ × ℝ × ℝ) : ℝ :=
  (1 + ((1 + (α' ^ (p - 1) * β' * X + t.1) ^ (1 / (p - 1)) /
      (β' ^ p * X + t.2.1) ^ (1 / (p - 1))) ^ p - 1 -
    ((α' ^ (p - 1) * β' * X + t.1) ^ (1 / (p - 1)) /
      (β' ^ p * X + t.2.1) ^ (1 / (p - 1))) ^ p) /
    (1 + (α' ^ p * X + Y) / (β' ^ p * X + t.2.1))) *
    ((α' ^ p * X + Y) + (β' ^ p * X + t.2.1))

private noncomputable def exMFun (p α' β' X Y : ℝ) (t : ℝ × ℝ × ℝ) : ℝ :=
  (((1 + √(1 - ((2 * ((α' * β') ^ (p / 2) * X + t.2.2)) /
      ((α' ^ p * X + Y) + (β' ^ p * X + t.2.1))) ^ 2)) / 2) ^ (1 / p) +
    ((1 - √(1 - ((2 * ((α' * β') ^ (p / 2) * X + t.2.2)) /
      ((α' ^ p * X + Y) + (β' ^ p * X + t.2.1))) ^ 2)) / 2) ^ (1 / p)) ^ p *
    ((α' ^ p * X + Y) + (β' ^ p * X + t.2.1))

private lemma example_perturbation_identities {p α' β' : ℝ} (hp1 : 1 < p)
    (hα : 0 < α') (hβ : 0 < β') {A B : Set α} (hdisj : Disjoint A B)
    {φ ψ₁ ψ₂ : α → ℝ}
    (hφ : MemLp (A.indicator φ) (ENNReal.ofReal p) μ)
    (hψ₁ : MemLp (B.indicator ψ₁) (ENNReal.ofReal p) μ)
    (hψ₂ : MemLp (B.indicator ψ₂) (ENNReal.ofReal p) μ)
    (hφ_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator φ x)
    (hψ₁_nn : ∀ᵐ x ∂μ, 0 ≤ B.indicator ψ₁ x)
    (hψ₂_nn : ∀ᵐ x ∂μ, 0 ≤ B.indicator ψ₂ x)
    (hX_pos : 0 < ∫ x, A.indicator φ x ^ p ∂μ) :
    let X : ℝ := ∫ x, A.indicator φ x ^ p ∂μ
    let Y : ℝ := ∫ x, B.indicator ψ₁ x ^ p ∂μ
    let f : α → ℝ := α' • A.indicator φ + B.indicator ψ₁
    let g : α → ℝ := β' • A.indicator φ + B.indicator ψ₂
    let s₁ : ℝ := ∫ x, B.indicator ψ₁ x ^ (p - 1) * B.indicator ψ₂ x ∂μ
    let s₂ : ℝ := lpNorm (B.indicator ψ₂) (ENNReal.ofReal p) μ ^ p
    let s₃ : ℝ := ∫ x, (B.indicator ψ₁ x * B.indicator ψ₂ x) ^ (p / 2) ∂μ
    0 ≤ s₁ ∧ s₁ ≤ lpNorm (B.indicator ψ₂) (ENNReal.ofReal p) μ *
        lpNorm (B.indicator ψ₁) (ENNReal.ofReal p) μ ^ (p - 1) ∧
      0 ≤ s₂ ∧
      0 ≤ s₃ ∧ s₃ ≤ (lpNorm (B.indicator ψ₁) (ENNReal.ofReal p) μ *
        lpNorm (B.indicator ψ₂) (ENNReal.ofReal p) μ) ^ (p / 2) ∧
      lpNorm f (ENNReal.ofReal p) μ ^ p = α' ^ p * X + Y ∧
      lpNorm g (ENNReal.ofReal p) μ ^ p = β' ^ p * X + s₂ ∧
      lpNorm g (ENNReal.ofReal p) μ ≠ 0 ∧
      upperJ p μ f g *
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) =
        exJFun p α' β' X Y (s₁, s₂, s₃) ∧
      mooneyBound p μ f g = exMFun p α' β' X Y (s₁, s₂, s₃) := by
  intro X Y f g s₁ s₂ s₃
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
  have hp2_pos : 0 < p / 2 := by linarith
  have hf_mem : MemLp f (ENNReal.ofReal p) μ := (hφ.const_smul α').add hψ₁
  have hg_mem : MemLp g (ENNReal.ofReal p) μ := (hφ.const_smul β').add hψ₂
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := by
    filter_upwards [hφ_nn, hψ₁_nn] with x h1 h2
    dsimp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hφ_nn, hψ₂_nn] with x h1 h2
    dsimp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  have hs₁_nn : 0 ≤ s₁ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hψ₁_nn, hψ₂_nn] with x h1 h2
    exact mul_nonneg (Real.rpow_nonneg h1 _) h2
  have hs₁_le : s₁ ≤ lpNorm (B.indicator ψ₂) (ENNReal.ofReal p) μ *
      lpNorm (B.indicator ψ₁) (ENNReal.ofReal p) μ ^ (p - 1) := by
    have h1 := lpNorm_one_mul_rpow_sub_one_le hp1 hψ₂_nn hψ₁_nn hψ₂ hψ₁
    refine le_of_eq_of_le ?_ h1
    refine integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hs₂_nn : 0 ≤ s₂ := Real.rpow_nonneg lpNorm_nonneg _
  have hs₃_nn : 0 ≤ s₃ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hψ₁_nn, hψ₂_nn] with x h1 h2
    exact Real.rpow_nonneg (mul_nonneg h1 h2) _
  have hs₃_le : s₃ ≤ (lpNorm (B.indicator ψ₁) (ENNReal.ofReal p) μ *
      lpNorm (B.indicator ψ₂) (ENNReal.ofReal p) μ) ^ (p / 2) := by
    have heq := integral_mul_rpow_half_eq hp0 hψ₁_nn hψ₂_nn hψ₁ hψ₂
    have hle := lpNorm_rpow_half_mul_le hp0 hψ₁ hψ₂
    dsimp only [s₃]
    rw [heq]
    exact Real.rpow_le_rpow lpNorm_nonneg hle hp2_pos.le
  have hf_pow : lpNorm f (ENNReal.ofReal p) μ ^ p = α' ^ p * X + Y := by
    have h_f_eq : f = A.indicator (α' • φ) + B.indicator ψ₁ := by
      dsimp [f]; rw [smul_indicator_eq_indicator_smul]
    have h_ind_mem : MemLp (A.indicator (α' • φ)) (ENNReal.ofReal p) μ := by
      rw [← smul_indicator_eq_indicator_smul]; exact hφ.const_smul α'
    have h_ind_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator (α' • φ) x := by
      rw [← smul_indicator_eq_indicator_smul]
      exact hφ_nn.mono fun _ h ↦ mul_nonneg hα.le h
    rw [h_f_eq, disjoint_indicator_rpow_integral hp0 hdisj h_ind_mem hψ₁ h_ind_nn hψ₁_nn]
    have h3 : (fun x ↦ A.indicator (α' • φ) x ^ p) =ᵐ[μ]
        fun x ↦ α' ^ p * A.indicator φ x ^ p := by
      rw [← smul_indicator_eq_indicator_smul]
      exact hφ_nn.mono fun _ hx ↦ Real.mul_rpow hα.le hx
    rw [integral_congr_ae h3, integral_const_mul]
  have hg_pow : lpNorm g (ENNReal.ofReal p) μ ^ p = β' ^ p * X + s₂ := by
    have h_g_eq : g = A.indicator (β' • φ) + B.indicator ψ₂ := by
      dsimp [g]; rw [smul_indicator_eq_indicator_smul]
    have h_ind_mem : MemLp (A.indicator (β' • φ)) (ENNReal.ofReal p) μ := by
      rw [← smul_indicator_eq_indicator_smul]; exact hφ.const_smul β'
    have h_ind_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator (β' • φ) x := by
      rw [← smul_indicator_eq_indicator_smul]
      exact hφ_nn.mono fun _ h ↦ mul_nonneg hβ.le h
    rw [h_g_eq, disjoint_indicator_rpow_integral hp0 hdisj h_ind_mem hψ₂ h_ind_nn hψ₂_nn]
    have h3 : (fun x ↦ A.indicator (β' • φ) x ^ p) =ᵐ[μ]
        fun x ↦ β' ^ p * A.indicator φ x ^ p := by
      rw [← smul_indicator_eq_indicator_smul]
      exact hφ_nn.mono fun _ hx ↦ Real.mul_rpow hβ.le hx
    rw [integral_congr_ae h3, integral_const_mul,
      ← lpNorm_rpow_eq_integral_of_nonneg hp0 hψ₂_nn hψ₂]
  have hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0 := by
    intro h0
    have hpos : 0 < β' ^ p * X + s₂ := by positivity
    rw [h0, Real.zero_rpow hp0.ne'] at hg_pow
    linarith
  have h_num_eq : lpNorm (fun x ↦ f x * g x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ =
      (α' ^ (p - 1) * β' * X + s₁) ^ (1 / (p - 1)) := by
    let h : α → ℝ := fun x ↦ f x * g x ^ (1 / (p - 1))
    have hh_mem : MemLp h (ENNReal.ofReal (p - 1)) μ :=
      memLp_mul_rpow_inv_sub_one hp1 hf_mem hg_mem hf_nn hg_nn
    have hh_nn : ∀ᵐ x ∂μ, 0 ≤ h x := by
      filter_upwards [hf_nn, hg_nn] with x hfx hgx
      exact mul_nonneg hfx (Real.rpow_nonneg hgx _)
    have hae : (fun x ↦ h x ^ (p - 1)) =ᵐ[μ] fun x ↦
        (α' ^ (p - 1) * β') * A.indicator φ x ^ p +
          B.indicator ψ₁ x ^ (p - 1) * B.indicator ψ₂ x := by
      filter_upwards [hφ_nn, hψ₁_nn, hψ₂_nn] with x hφx hψ1x hψ2x
      dsimp only [h, f, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hxA : x ∈ A
      · have hxB : x ∉ B := Set.disjoint_left.1 hdisj hxA
        simp only [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB,
          add_zero, Real.zero_rpow hp1_pos.ne', zero_mul] at hφx ⊢
        rw [Real.mul_rpow (mul_nonneg hα.le hφx)
            (Real.rpow_nonneg (mul_nonneg hβ.le hφx) _),
          ← Real.rpow_mul (mul_nonneg hβ.le hφx),
          one_div_mul_cancel hp1_pos.ne', Real.rpow_one,
          Real.mul_rpow hα.le hφx]
        have hφ_pow : φ x ^ (p - 1) * φ x = φ x ^ p := by
          conv_lhs => rhs; rw [← Real.rpow_one (φ x)]
          rw [← Real.rpow_add' hφx (by linarith : (p - 1) + 1 ≠ 0)]
          ring_nf
        calc
          α' ^ (p - 1) * φ x ^ (p - 1) * (β' * φ x)
              = α' ^ (p - 1) * β' * (φ x ^ (p - 1) * φ x) := by ring
          _ = α' ^ (p - 1) * β' * φ x ^ p := by rw [hφ_pow]
      · by_cases hxB : x ∈ B
        · simp only [Set.indicator_of_notMem hxA, Set.indicator_of_mem hxB,
            mul_zero, zero_add, Real.zero_rpow hp0.ne'] at hψ1x hψ2x ⊢
          rw [Real.mul_rpow hψ1x (Real.rpow_nonneg hψ2x _),
            ← Real.rpow_mul hψ2x, one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
        · simp [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxB,
            Real.zero_rpow hp1_pos.ne', Real.zero_rpow hp0.ne']
    have hint1 : Integrable (fun x ↦ (α' ^ (p - 1) * β') * A.indicator φ x ^ p) μ := by
      have h1 := hφ.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      exact (h1.congr (hφ_nn.mono fun x hx ↦ by
        dsimp only; rw [Real.norm_of_nonneg hx])).const_mul _
    have hint2 : Integrable (fun x ↦ B.indicator ψ₁ x ^ (p - 1) * B.indicator ψ₂ x) μ :=
      integrable_rpow_sub_one_mul hp1 hψ₁ hψ₂ hψ₁_nn
    have hint_eq : ∫ x, h x ^ (p - 1) ∂μ = α' ^ (p - 1) * β' * X + s₁ := by
      rw [integral_congr_ae hae, integral_add hint1 hint2, integral_const_mul]
    calc
      lpNorm h (ENNReal.ofReal (p - 1)) μ
          = (lpNorm h (ENNReal.ofReal (p - 1)) μ ^ (p - 1)) ^ (1 / (p - 1)) := by
            rw [← Real.rpow_mul lpNorm_nonneg, mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
      _ = (∫ x, h x ^ (p - 1) ∂μ) ^ (1 / (p - 1)) := by
            rw [lpNorm_rpow_eq_integral_of_nonneg hp1_pos hh_nn hh_mem]
      _ = (α' ^ (p - 1) * β' * X + s₁) ^ (1 / (p - 1)) := by rw [hint_eq]
  have h_den_eq : lpNorm (fun x ↦ g x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ =
      (β' ^ p * X + s₂) ^ (1 / (p - 1)) := by
    rw [lpNorm_rpow_conj_sub_one hp1 hg_nn hg_mem.aestronglyMeasurable]
    calc
      lpNorm g (ENNReal.ofReal p) μ ^ (p / (p - 1))
          = ((lpNorm g (ENNReal.ofReal p) μ ^ p) ^ (1 / p)) ^ (p / (p - 1)) := by
            rw [← Real.rpow_mul lpNorm_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ = (β' ^ p * X + s₂) ^ (1 / (p - 1)) := by
            rw [hg_pow, ← Real.rpow_mul (by positivity),
              show 1 / p * (p / (p - 1)) = 1 / (p - 1) by field_simp [hp0.ne', hp1_pos.ne']]
  have h_ratio_eq : upperJRatio p μ f g =
      (α' ^ (p - 1) * β' * X + s₁) ^ (1 / (p - 1)) / (β' ^ p * X + s₂) ^ (1 / (p - 1)) := by
    rw [upperJRatio_def, h_num_eq, h_den_eq]
  have h_T_pow : (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p =
      (α' ^ p * X + Y) / (β' ^ p * X + s₂) := by
    rw [Real.div_rpow lpNorm_nonneg lpNorm_nonneg, hf_pow, hg_pow]
  have h_j_eq : upperJ p μ f g *
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) =
      exJFun p α' β' X Y (s₁, s₂, s₃) := by
    dsimp only [exJFun]
    rw [upperJ_def, h_ratio_eq, h_T_pow, hf_pow, hg_pow]
  have h_half_pow : lpNorm (fun x ↦ f x * g x) (ENNReal.ofReal (p / 2)) μ ^ (p / 2) =
      (α' * β') ^ (p / 2) * X + s₃ := by
    have hprod_mem : MemLp (fun x ↦ f x * g x) (ENNReal.ofReal (p / 2)) μ :=
      memLp_mul_half hp0 hf_mem hg_mem
    have hprod_nn : ∀ᵐ x ∂μ, 0 ≤ f x * g x := by
      filter_upwards [hf_nn, hg_nn] with x hfx hgx; exact mul_nonneg hfx hgx
    have hae : (fun x ↦ (f x * g x) ^ (p / 2)) =ᵐ[μ] fun x ↦
        (α' * β') ^ (p / 2) * A.indicator φ x ^ p +
          (B.indicator ψ₁ x * B.indicator ψ₂ x) ^ (p / 2) := by
      filter_upwards [hφ_nn, hψ₁_nn, hψ₂_nn] with x hφx hψ1x hψ2x
      dsimp only [f, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hxA : x ∈ A
      · have hxB : x ∉ B := Set.disjoint_left.1 hdisj hxA
        simp only [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB,
          add_zero, zero_mul, Real.zero_rpow hp2_pos.ne'] at hφx ⊢
        have h1 : α' * φ x * (β' * φ x) = (α' * β') * φ x ^ 2 := by ring
        rw [h1, Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_two,
          ← Real.rpow_mul hφx, show (2 : ℝ) * (p / 2) = p by ring]
      · by_cases hxB : x ∈ B
        · simp only [Set.indicator_of_notMem hxA, Set.indicator_of_mem hxB,
            mul_zero, zero_add, Real.zero_rpow hp0.ne']
        · simp [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxB,
            Real.zero_rpow hp2_pos.ne', Real.zero_rpow hp0.ne']
    have hint1 : Integrable (fun x ↦ (α' * β') ^ (p / 2) * A.indicator φ x ^ p) μ := by
      have h1 := hφ.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      exact (h1.congr (hφ_nn.mono fun x hx ↦ by
        dsimp only; rw [Real.norm_of_nonneg hx])).const_mul _
    have hint2 : Integrable (fun x ↦ (B.indicator ψ₁ x * B.indicator ψ₂ x) ^ (p / 2)) μ := by
      have h1 := (memLp_mul_half hp0 hψ₁ hψ₂).integrable_norm_rpow
        (ENNReal.ofReal_pos.2 hp2_pos).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp2_pos.le] at h1
      exact h1.congr (by
        filter_upwards [hψ₁_nn, hψ₂_nn] with x h1 h2
        rw [Real.norm_of_nonneg (mul_nonneg h1 h2)])
    rw [lpNorm_rpow_eq_integral_of_nonneg hp2_pos hprod_nn hprod_mem,
      integral_congr_ae hae, integral_add hint1 hint2, integral_const_mul]
  have h_mooney_eq : mooneyBound p μ f g = exMFun p α' β' X Y (s₁, s₂, s₃) := by
    dsimp only [exMFun]
    rw [mooneyBound_def, mooneyGamma_def, hf_pow, hg_pow, h_half_pow]
  exact ⟨hs₁_nn, hs₁_le, hs₂_nn, hs₃_nn, hs₃_le, hf_pow, hg_pow, hg_ne, h_j_eq, h_mooney_eq⟩

private lemma example_continuity_setup {p α' β' X Y : ℝ} (hp1 : 1 < p)
    (hα : 0 < α') (hβ : 0 < β') (hX_pos : 0 < X) (hY_pos : 0 < Y) :
    ContinuousAt (exJFun p α' β' X Y) 0 ∧ ContinuousAt (exMFun p α' β' X Y) 0 ∧
      exJFun p α' β' X Y 0 = (α' + β') ^ p * X + Y ∧
      exMFun p α' β' X Y 0 =
        mooneyScalarRHS p ((α' ^ p + β' ^ p) * X + Y) ((α' * β') ^ (p / 2) * X) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
  have hden0_pos : 0 < β' ^ p * X := by positivity
  have hsum0_pos : 0 < (α' ^ p * X + Y) + β' ^ p * X := by positivity
  have hnum0_pos : 0 < α' ^ (p - 1) * β' * X := by positivity
  have hcont_t1 : ContinuousAt (fun t : ℝ × ℝ × ℝ ↦ t.1) 0 := continuous_fst.continuousAt
  have hcont_t2 : ContinuousAt (fun t : ℝ × ℝ × ℝ ↦ t.2.1) 0 :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hcont_t3 : ContinuousAt (fun t : ℝ × ℝ × ℝ ↦ t.2.2) 0 :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hcont_ratio : ContinuousAt
      (fun t : ℝ × ℝ × ℝ ↦
        (α' ^ (p - 1) * β' * X + t.1) ^ (1 / (p - 1)) /
          (β' ^ p * X + t.2.1) ^ (1 / (p - 1))) 0 := by
    refine ContinuousAt.div ?_ ?_ (by simpa using (Real.rpow_pos_of_pos hden0_pos _).ne')
    · exact (continuousAt_const.add hcont_t1).rpow_const (Or.inl (by simpa using hnum0_pos.ne'))
    · exact (continuousAt_const.add hcont_t2).rpow_const (Or.inl (by simpa using hden0_pos.ne'))
  have hcont_j : ContinuousAt (exJFun p α' β' X Y) 0 := by
    unfold exJFun
    have hT : ContinuousAt
        (fun t : ℝ × ℝ × ℝ ↦ 1 + (α' ^ p * X + Y) / (β' ^ p * X + t.2.1)) 0 :=
      continuousAt_const.add
        (continuousAt_const.div (continuousAt_const.add hcont_t2) (by simpa using hden0_pos.ne'))
    have hT0_pos : 0 < 1 + (α' ^ p * X + Y) / (β' ^ p * X + (0 : ℝ × ℝ × ℝ).2.1) := by
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero]
      positivity
    have hnum_cont : ContinuousAt
        (fun t : ℝ × ℝ × ℝ ↦
          (1 + (α' ^ (p - 1) * β' * X + t.1) ^ (1 / (p - 1)) /
            (β' ^ p * X + t.2.1) ^ (1 / (p - 1))) ^ p - 1 -
          ((α' ^ (p - 1) * β' * X + t.1) ^ (1 / (p - 1)) /
            (β' ^ p * X + t.2.1) ^ (1 / (p - 1))) ^ p) 0 :=
      (((continuousAt_const.add hcont_ratio).rpow_const (Or.inr hp0.le)).sub
        continuousAt_const).sub (hcont_ratio.rpow_const (Or.inr hp0.le))
    refine (continuousAt_const.add (hnum_cont.div hT hT0_pos.ne')).mul
      (continuousAt_const.add (continuousAt_const.add hcont_t2))
  have hcont_m : ContinuousAt (exMFun p α' β' X Y) 0 := by
    unfold exMFun
    have hgamma_cont : ContinuousAt
        (fun t : ℝ × ℝ × ℝ ↦
          (2 * ((α' * β') ^ (p / 2) * X + t.2.2)) /
            ((α' ^ p * X + Y) + (β' ^ p * X + t.2.1))) 0 :=
      (continuousAt_const.mul (continuousAt_const.add hcont_t3)).div
        (continuousAt_const.add (continuousAt_const.add hcont_t2)) (by simpa using hsum0_pos.ne')
    have hsqrt_cont : ContinuousAt
        (fun t : ℝ × ℝ × ℝ ↦
          √(1 - ((2 * ((α' * β') ^ (p / 2) * X + t.2.2)) /
            ((α' ^ p * X + Y) + (β' ^ p * X + t.2.1))) ^ 2)) 0 :=
      (continuousAt_const.sub (hgamma_cont.pow 2)).sqrt
    have hc1 : ContinuousAt
        (fun t : ℝ × ℝ × ℝ ↦
          ((1 + √(1 - ((2 * ((α' * β') ^ (p / 2) * X + t.2.2)) /
            ((α' ^ p * X + Y) + (β' ^ p * X + t.2.1))) ^ 2)) / 2) ^ (1 / p)) 0 :=
      ((continuousAt_const.add hsqrt_cont).div_const 2).rpow_const
        (Or.inr (one_div_nonneg.2 hp0.le))
    have hc2 : ContinuousAt
        (fun t : ℝ × ℝ × ℝ ↦
          ((1 - √(1 - ((2 * ((α' * β') ^ (p / 2) * X + t.2.2)) /
            ((α' ^ p * X + Y) + (β' ^ p * X + t.2.1))) ^ 2)) / 2) ^ (1 / p)) 0 :=
      ((continuousAt_const.sub hsqrt_cont).div_const 2).rpow_const
        (Or.inr (one_div_nonneg.2 hp0.le))
    exact ((hc1.add hc2).rpow_const (Or.inr hp0.le)).mul
      (continuousAt_const.add (continuousAt_const.add hcont_t2))
  have hj0 : exJFun p α' β' X Y 0 = (α' + β') ^ p * X + Y := by
    dsimp only [exJFun]
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero]
    have hratio0 : (α' ^ (p - 1) * β' * X) ^ (1 / (p - 1)) / (β' ^ p * X) ^ (1 / (p - 1)) =
        α' / β' := by
      rw [← Real.div_rpow hnum0_pos.le hden0_pos.le]
      have hdiv : α' ^ (p - 1) * β' * X / (β' ^ p * X) = (α' / β') ^ (p - 1) := by
        have hbp : β' ^ p = β' ^ (p - 1) * β' := by
          conv_rhs => rhs; rw [← Real.rpow_one β']
          rw [← Real.rpow_add hβ]
          ring_nf
        rw [hbp, Real.div_rpow hα.le hβ.le]
        field_simp [hX_pos.ne', hβ.ne']
      rw [hdiv, ← Real.rpow_mul (div_nonneg hα.le hβ.le),
        mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
    rw [hratio0]
    have h1ab : (1 + α' / β') ^ p = (α' + β') ^ p / β' ^ p := by
      rw [← Real.div_rpow (by positivity) hβ.le]
      congr 1; field_simp [hβ.ne']; ring
    have hab_rpow : (α' / β') ^ p = α' ^ p / β' ^ p := Real.div_rpow hα.le hβ.le p
    rw [h1ab, hab_rpow]
    have hden_ne : (α' ^ p * X + Y) + β' ^ p * X ≠ 0 := hsum0_pos.ne'
    have hT_ne : 1 + (α' ^ p * X + Y) / (β' ^ p * X) ≠ 0 := by positivity
    field_simp [hβ.ne', hX_pos.ne', hden_ne, hT_ne]
    ring
  have hm0 : exMFun p α' β' X Y 0 =
      mooneyScalarRHS p ((α' ^ p + β' ^ p) * X + Y) ((α' * β') ^ (p / 2) * X) := by
    dsimp only [exMFun]
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero]
    rw [mooneyScalarRHS_def, mooneyScalarCoeff_def]
    have hsum : (α' ^ p * X + Y) + β' ^ p * X = (α' ^ p + β' ^ p) * X + Y := by ring
    rw [hsum]
  exact ⟨hcont_j, hcont_m, hj0, hm0⟩

private lemma delta_from_eta {p Y η : ℝ} (hp0 : 0 < p) (hη : 0 < η)
    (hY_nn : 0 ≤ Y) :
    ∃ δ > 0, ∀ r : ℝ, 0 ≤ r → r < δ →
      r * Y ^ ((p - 1) / p) < η ∧ r ^ p < η ∧ (Y ^ (1 / 2 : ℝ) * r ^ (p / 2)) < η := by
  let c₁ : ℝ := Y ^ ((p - 1) / p) + 1
  let c₃ : ℝ := Y ^ (1 / 2 : ℝ) + 1
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith [Real.rpow_nonneg hY_nn ((p - 1) / p)]
  have hc₃_pos : 0 < c₃ := by dsimp [c₃]; linarith [Real.rpow_nonneg hY_nn (1 / 2 : ℝ)]
  let d₁ : ℝ := η / c₁
  let d₂ : ℝ := (η / 2) ^ (1 / p)
  let d₃ : ℝ := (η / c₃) ^ (2 / p)
  have hd₁_pos : 0 < d₁ := div_pos hη hc₁_pos
  have hd₂_pos : 0 < d₂ := Real.rpow_pos_of_pos (by linarith) _
  have hd₃_pos : 0 < d₃ := Real.rpow_pos_of_pos (div_pos hη hc₃_pos) _
  refine ⟨min d₁ (min d₂ d₃), lt_min hd₁_pos (lt_min hd₂_pos hd₃_pos), fun r hr0 hrδ ↦ ?_⟩
  have hr1 : r < d₁ := hrδ.trans_le (min_le_left _ _)
  have hr2 : r < d₂ := hrδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : r < d₃ := hrδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (lt_div_iff₀ hc₁_pos).1 hr1
    have hle : Y ^ ((p - 1) / p) < c₁ := by dsimp [c₁]; linarith
    nlinarith
  · have hp2_lt : r ^ p < d₂ ^ p := Real.rpow_lt_rpow hr0 hr2 hp0
    have hd₂p : d₂ ^ p = η / 2 := by
      dsimp [d₂]
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hp0.ne', Real.rpow_one]
    linarith
  · have hp2_pos : 0 < p / 2 := by linarith
    have hrp2 : r ^ (p / 2) < d₃ ^ (p / 2) := Real.rpow_lt_rpow hr0 hr3 hp2_pos
    have hd₃p : d₃ ^ (p / 2) = η / c₃ := by
      dsimp [d₃]
      rw [← Real.rpow_mul (div_pos hη hc₃_pos).le,
        show (2 / p) * (p / 2) = 1 by field_simp [hp0.ne'], Real.rpow_one]
    have h1 : r ^ (p / 2) < η / c₃ := hrp2.trans_eq hd₃p
    have h2 : r ^ (p / 2) * c₃ < η := (lt_div_iff₀ hc₃_pos).1 h1
    have hle : Y ^ (1 / 2 : ℝ) < c₃ := by dsimp [c₃]; linarith
    nlinarith [Real.rpow_nonneg hr0 (p / 2)]

/-- **Example 2.5 (`2 < p`, uniform strict improvement on a small `L^p(B)` ball).** Under the
hypotheses of `example_eq_and_lt_mooneyBound_of_zero`, there exists `δ > 0` such that for EVERY
nonnegative `ψ₂` with `ψ₂ 1_B ∈ Lᵖ(μ)` and `0 < ‖ψ₂ 1_B‖_p < δ`, setting
`g = β • A.indicator φ + B.indicator ψ₂`, we have
`upperJ p μ f g * (‖f‖_p^p + ‖g‖_p^p) < mooneyBound p μ f g`. -/
theorem example_lt_mooneyBound_eventually_small {p α' β' : ℝ} (hp : 2 < p)
    (hα : 0 < α') (hβ : 0 < β') {A B : Set α} (hdisj : Disjoint A B)
    {φ ψ₁ : α → ℝ}
    (hφ : MemLp (A.indicator φ) (ENNReal.ofReal p) μ)
    (hψ₁ : MemLp (B.indicator ψ₁) (ENNReal.ofReal p) μ)
    (hφ_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator φ x)
    (hψ₁_nn : ∀ᵐ x ∂μ, 0 ≤ B.indicator ψ₁ x)
    (hX_pos : 0 < ∫ x, A.indicator φ x ^ p ∂μ)
    (hY_pos : 0 < ∫ x, B.indicator ψ₁ x ^ p ∂μ) :
    let f : α → ℝ := α' • A.indicator φ + B.indicator ψ₁
    ∃ δ > 0, ∀ ψ₂ : α → ℝ,
      MemLp (B.indicator ψ₂) (ENNReal.ofReal p) μ →
      (∀ᵐ x ∂μ, 0 ≤ B.indicator ψ₂ x) →
      0 < lpNorm (B.indicator ψ₂) (ENNReal.ofReal p) μ →
      lpNorm (B.indicator ψ₂) (ENNReal.ofReal p) μ < δ →
      let g : α → ℝ := β' • A.indicator φ + B.indicator ψ₂
      upperJ p μ f g *
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) <
        mooneyBound p μ f g := by
  intro f
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  let X : ℝ := ∫ x, A.indicator φ x ^ p ∂μ
  let Y : ℝ := ∫ x, B.indicator ψ₁ x ^ p ∂μ
  obtain ⟨hcont_j, hcont_m, hj0, hm0⟩ :=
    example_continuity_setup (X := X) (Y := Y) hp1 hα hβ hX_pos hY_pos
  have hlt0 := lt_mooneyScalarRHS_of_two_lt hp hα hβ hX_pos hY_pos
  rw [← hj0, ← hm0] at hlt0
  obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.1 (hcont_j.eventually_lt hcont_m hlt0)
  have hY_nn' : 0 ≤ Y := integral_nonneg_of_ae (hψ₁_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)
  obtain ⟨δ, hδ_pos, hδ⟩ := delta_from_eta (p := p) (Y := Y) hp0 hη_pos hY_nn'
  refine ⟨δ, hδ_pos, fun ψ₂ hψ₂ hψ₂_nn hψ₂_pos hψ₂_lt ↦ ?_⟩
  intro g
  obtain ⟨hs₁_nn, hs₁_le, hs₂_nn, hs₃_nn, hs₃_le, _, _, _, h_j_eq, h_mooney_eq⟩ :=
    example_perturbation_identities hp1 hα hβ hdisj hφ hψ₁ hψ₂ hφ_nn hψ₁_nn hψ₂_nn hX_pos
  set r : ℝ := lpNorm (B.indicator ψ₂) (ENNReal.ofReal p) μ
  obtain ⟨hr1, hr2, hr3⟩ := hδ r hψ₂_pos.le hψ₂_lt
  have hY_norm : lpNorm (B.indicator ψ₁) (ENNReal.ofReal p) μ = Y ^ (1 / p) := by
    calc
      lpNorm (B.indicator ψ₁) (ENNReal.ofReal p) μ
          = (lpNorm (B.indicator ψ₁) (ENNReal.ofReal p) μ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul lpNorm_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ = Y ^ (1 / p) := by rw [lpNorm_rpow_eq_integral_of_nonneg hp0 hψ₁_nn hψ₁]
  have hY_pow1 : lpNorm (B.indicator ψ₁) (ENNReal.ofReal p) μ ^ (p - 1) = Y ^ ((p - 1) / p) := by
    rw [hY_norm, ← Real.rpow_mul hY_nn', one_div_mul_eq_div]
  have hY_pow2 : lpNorm (B.indicator ψ₁) (ENNReal.ofReal p) μ ^ (p / 2) = Y ^ (1 / 2 : ℝ) := by
    rw [hY_norm, ← Real.rpow_mul hY_nn', show 1 / p * (p / 2) = 1 / 2 by field_simp [hp0.ne']]
  have hs₁_lt : ∫ x, B.indicator ψ₁ x ^ (p - 1) * B.indicator ψ₂ x ∂μ < η := by
    rw [hY_pow1] at hs₁_le; exact hs₁_le.trans_lt hr1
  have hs₃_lt : ∫ x, (B.indicator ψ₁ x * B.indicator ψ₂ x) ^ (p / 2) ∂μ < η := by
    rw [Real.mul_rpow lpNorm_nonneg hψ₂_pos.le, hY_pow2] at hs₃_le
    exact hs₃_le.trans_lt hr3
  have hball : (∫ x, B.indicator ψ₁ x ^ (p - 1) * B.indicator ψ₂ x ∂μ,
      r ^ p, ∫ x, (B.indicator ψ₁ x * B.indicator ψ₂ x) ^ (p / 2) ∂μ) ∈ Metric.ball 0 η := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    rw [abs_of_nonneg hs₁_nn, abs_of_nonneg hs₂_nn, abs_of_nonneg hs₃_nn]
    exact max_lt hs₁_lt (max_lt hr2 hs₃_lt)
  rw [h_j_eq, h_mooney_eq]
  exact hη hball

/-- **Example 2.5 (`1 < p < 2`, exactness when `ψ₂ = 0` and strict improvement over Mooney's
lower bound).** For disjoint sets `A, B`, `α, β > 0`, `1 < p < 2`, `φ 1_A ∈ Lᵖ(μ)` nonnegative
with `0 < ∫ x, (A.indicator φ x) ^ p ∂μ`, and `ψ₁ 1_B ∈ Lᵖ(μ)` nonnegative with
`0 < ∫ x, (B.indicator ψ₁ x) ^ p ∂μ`, setting `f = α • A.indicator φ + B.indicator ψ₁` and
`g = β • A.indicator φ`:
1. `lowerJ p μ f g = upperJ p μ f g`,
2. `upperJ p μ f g * (‖f‖_p^p + ‖g‖_p^p) = ‖f + g‖_p^p`,
3. `mooneyBound p μ f g < upperJ p μ f g * (‖f‖_p^p + ‖g‖_p^p)`. -/
theorem example_eq_and_mooneyBound_lt_of_zero {p α' β' : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hα : 0 < α') (hβ : 0 < β') {A B : Set α} (hdisj : Disjoint A B)
    {φ ψ₁ : α → ℝ}
    (hφ : MemLp (A.indicator φ) (ENNReal.ofReal p) μ)
    (hψ₁ : MemLp (B.indicator ψ₁) (ENNReal.ofReal p) μ)
    (hφ_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator φ x)
    (hψ₁_nn : ∀ᵐ x ∂μ, 0 ≤ B.indicator ψ₁ x)
    (hX_pos : 0 < ∫ x, A.indicator φ x ^ p ∂μ)
    (hY_pos : 0 < ∫ x, B.indicator ψ₁ x ^ p ∂μ) :
    let f : α → ℝ := α' • A.indicator φ + B.indicator ψ₁
    let g : α → ℝ := β' • A.indicator φ
    lowerJ p μ f g = upperJ p μ f g ∧
      upperJ p μ f g *
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) =
        lpNorm (f + g) (ENNReal.ofReal p) μ ^ p ∧
      mooneyBound p μ f g <
        upperJ p μ f g *
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := by
  intro f g
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let X : ℝ := ∫ x, A.indicator φ x ^ p ∂μ
  let Y : ℝ := ∫ x, B.indicator ψ₁ x ^ p ∂μ
  have hg_eq : g = β' • A.indicator φ + B.indicator (0 : α → ℝ) := by ext x; simp [g]
  have h0_mem : MemLp (B.indicator (0 : α → ℝ)) (ENNReal.ofReal p) μ := by
    rw [Set.indicator_zero']; exact MemLp.zero
  have h0_nn : ∀ᵐ x ∂μ, 0 ≤ B.indicator (0 : α → ℝ) x := ae_of_all _ fun _ ↦ by simp
  have hf_mem : MemLp f (ENNReal.ofReal p) μ := (hφ.const_smul α').add hψ₁
  have hg_mem : MemLp g (ENNReal.ofReal p) μ := hφ.const_smul β'
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := by
    filter_upwards [hφ_nn, hψ₁_nn] with x h1 h2
    dsimp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hφ_nn] with x h1
    dsimp only [g, Pi.smul_apply, smul_eq_mul]; positivity
  have hprop : ∀ᵐ x ∂μ, g x ≠ 0 → β' * f x = α' * g x := by
    refine ae_of_all _ fun x hgx_ne ↦ ?_
    dsimp only [f, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgx_ne ⊢
    have hxA : x ∈ A := by
      by_contra hxA; exact hgx_ne (by simp [Set.indicator_of_notMem hxA])
    have hxB : x ∉ B := Set.disjoint_left.1 hdisj hxA
    simp [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB]; ring
  obtain ⟨_, _, _, _, _, _, _, hg_ne, hj_eq, hm_eq⟩ :=
    example_perturbation_identities hp1 hα hβ hdisj hφ hψ₁ h0_mem hφ_nn hψ₁_nn h0_nn hX_pos
  have hJ_eq : upperJ p μ f g = lowerJ p μ f g :=
    (upperJ_eq_lowerJ_iff_disjoint_or_proportional hp1 hp2.ne hf_mem hg_mem
      hf_nn hg_nn (by simpa [← hg_eq] using hg_ne)).2 (Or.inr ⟨β', hβ, α', hα, hprop⟩)
  obtain ⟨_, _, hj0, hm0⟩ := example_continuity_setup (X := X) (Y := Y) hp1 hα hβ hX_pos hY_pos
  have hzero : (∫ x, B.indicator ψ₁ x ^ (p - 1) * B.indicator (0 : α → ℝ) x ∂μ,
      lpNorm (B.indicator (0 : α → ℝ)) (ENNReal.ofReal p) μ ^ p,
      ∫ x, (B.indicator ψ₁ x * B.indicator (0 : α → ℝ) x) ^ (p / 2) ∂μ) = (0 : ℝ × ℝ × ℝ) := by
    ext <;> simp [Real.zero_rpow hp0.ne', Real.zero_rpow (by linarith : p / 2 ≠ 0)]
  rw [← hg_eq] at hj_eq hm_eq
  rw [hzero] at hj_eq hm_eq
  have hj_prod : upperJ p μ f g *
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) =
      (α' + β') ^ p * X + Y :=
    hj_eq.trans hj0
  have hfg_pow : lpNorm (f + g) (ENNReal.ofReal p) μ ^ p = (α' + β') ^ p * X + Y := by
    have h_fg_eq : f + g = A.indicator ((α' + β') • φ) + B.indicator ψ₁ := by
      ext x
      dsimp only [f, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hxA : x ∈ A
      · have hxB : x ∉ B := Set.disjoint_left.1 hdisj hxA
        simp [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB]; ring
      · simp [Set.indicator_of_notMem hxA]
    have hαβ_nn : 0 ≤ α' + β' := by positivity
    have h_ind_mem : MemLp (A.indicator ((α' + β') • φ)) (ENNReal.ofReal p) μ := by
      rw [← smul_indicator_eq_indicator_smul]; exact hφ.const_smul (α' + β')
    have h_ind_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator ((α' + β') • φ) x := by
      rw [← smul_indicator_eq_indicator_smul]
      exact hφ_nn.mono fun _ h ↦ mul_nonneg hαβ_nn h
    rw [h_fg_eq, disjoint_indicator_rpow_integral hp0 hdisj h_ind_mem hψ₁ h_ind_nn hψ₁_nn]
    have h3 : (fun x ↦ A.indicator ((α' + β') • φ) x ^ p) =ᵐ[μ]
        fun x ↦ (α' + β') ^ p * A.indicator φ x ^ p := by
      rw [← smul_indicator_eq_indicator_smul]
      exact hφ_nn.mono fun _ hx ↦ Real.mul_rpow hαβ_nn hx
    rw [integral_congr_ae h3, integral_const_mul]
  have hm_eval : mooneyBound p μ f g =
      mooneyScalarRHS p ((α' ^ p + β' ^ p) * X + Y) ((α' * β') ^ (p / 2) * X) :=
    hm_eq.trans hm0
  refine ⟨hJ_eq.symm, hj_prod.trans hfg_pow.symm, ?_⟩
  rw [hj_prod, hm_eval]
  exact mooneyScalarRHS_lt_of_lt_two hp1 hp2 hα hβ hX_pos hY_pos

/-- **Example 2.5 (`1 < p < 2`, uniform strict improvement on a small `L^p(B)` ball).** Under the
hypotheses of `example_eq_and_mooneyBound_lt_of_zero`, there exists `δ > 0` such that for EVERY
nonnegative `ψ₂` with `ψ₂ 1_B ∈ Lᵖ(μ)` and `0 < ‖ψ₂ 1_B‖_p < δ`, setting
`g = β • A.indicator φ + B.indicator ψ₂`, we have
`mooneyBound p μ f g < upperJ p μ f g * (‖f‖_p^p + ‖g‖_p^p)` and
`mooneyBound p μ f g < lowerJ p μ f g * (‖f‖_p^p + ‖g‖_p^p)`. -/
theorem example_mooneyBound_lt_eventually_small {p α' β' : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hα : 0 < α') (hβ : 0 < β') {A B : Set α} (hdisj : Disjoint A B)
    {φ ψ₁ : α → ℝ}
    (hφ : MemLp (A.indicator φ) (ENNReal.ofReal p) μ)
    (hψ₁ : MemLp (B.indicator ψ₁) (ENNReal.ofReal p) μ)
    (hφ_nn : ∀ᵐ x ∂μ, 0 ≤ A.indicator φ x)
    (hψ₁_nn : ∀ᵐ x ∂μ, 0 ≤ B.indicator ψ₁ x)
    (hX_pos : 0 < ∫ x, A.indicator φ x ^ p ∂μ)
    (hY_pos : 0 < ∫ x, B.indicator ψ₁ x ^ p ∂μ) :
    let f : α → ℝ := α' • A.indicator φ + B.indicator ψ₁
    ∃ δ > 0, ∀ ψ₂ : α → ℝ,
      MemLp (B.indicator ψ₂) (ENNReal.ofReal p) μ →
      (∀ᵐ x ∂μ, 0 ≤ B.indicator ψ₂ x) →
      0 < lpNorm (B.indicator ψ₂) (ENNReal.ofReal p) μ →
      lpNorm (B.indicator ψ₂) (ENNReal.ofReal p) μ < δ →
      let g : α → ℝ := β' • A.indicator φ + B.indicator ψ₂
      mooneyBound p μ f g <
          upperJ p μ f g *
            (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ∧
        mooneyBound p μ f g <
          lowerJ p μ f g *
            (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := by
  intro f
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let X : ℝ := ∫ x, A.indicator φ x ^ p ∂μ
  let Y : ℝ := ∫ x, B.indicator ψ₁ x ^ p ∂μ
  obtain ⟨hcont_j, hcont_m, hj0, hm0⟩ :=
    example_continuity_setup (X := X) (Y := Y) hp1 hα hβ hX_pos hY_pos
  have hlt0 := mooneyScalarRHS_lt_of_lt_two hp1 hp2 hα hβ hX_pos hY_pos
  rw [← hj0, ← hm0] at hlt0
  obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.1 (hcont_m.eventually_lt hcont_j hlt0)
  have hY_nn : 0 ≤ Y := integral_nonneg_of_ae (hψ₁_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)
  obtain ⟨δ, hδ_pos, hδ⟩ := delta_from_eta (p := p) (Y := Y) hp0 hη_pos hY_nn
  refine ⟨δ, hδ_pos, fun ψ₂ hψ₂ hψ₂_nn hψ₂_pos hψ₂_lt ↦ ?_⟩
  intro g
  obtain ⟨hs₁_nn, hs₁_le, hs₂_nn, hs₃_nn, hs₃_le, _, _, hg_ne, h_j_eq, h_mooney_eq⟩ :=
    example_perturbation_identities hp1 hα hβ hdisj hφ hψ₁ hψ₂ hφ_nn hψ₁_nn hψ₂_nn hX_pos
  set r : ℝ := lpNorm (B.indicator ψ₂) (ENNReal.ofReal p) μ
  obtain ⟨hr1, hr2, hr3⟩ := hδ r hψ₂_pos.le hψ₂_lt
  have hY_norm : lpNorm (B.indicator ψ₁) (ENNReal.ofReal p) μ = Y ^ (1 / p) := by
    calc
      lpNorm (B.indicator ψ₁) (ENNReal.ofReal p) μ
          = (lpNorm (B.indicator ψ₁) (ENNReal.ofReal p) μ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul lpNorm_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ = Y ^ (1 / p) := by rw [lpNorm_rpow_eq_integral_of_nonneg hp0 hψ₁_nn hψ₁]
  have hY_pow1 : lpNorm (B.indicator ψ₁) (ENNReal.ofReal p) μ ^ (p - 1) = Y ^ ((p - 1) / p) := by
    rw [hY_norm, ← Real.rpow_mul hY_nn, one_div_mul_eq_div]
  have hY_pow2 : lpNorm (B.indicator ψ₁) (ENNReal.ofReal p) μ ^ (p / 2) = Y ^ (1 / 2 : ℝ) := by
    rw [hY_norm, ← Real.rpow_mul hY_nn, show 1 / p * (p / 2) = 1 / 2 by field_simp [hp0.ne']]
  have hs₁_lt : ∫ x, B.indicator ψ₁ x ^ (p - 1) * B.indicator ψ₂ x ∂μ < η := by
    rw [hY_pow1] at hs₁_le; exact hs₁_le.trans_lt hr1
  have hs₃_lt : ∫ x, (B.indicator ψ₁ x * B.indicator ψ₂ x) ^ (p / 2) ∂μ < η := by
    rw [Real.mul_rpow lpNorm_nonneg hψ₂_pos.le, hY_pow2] at hs₃_le
    exact hs₃_le.trans_lt hr3
  have hball : (∫ x, B.indicator ψ₁ x ^ (p - 1) * B.indicator ψ₂ x ∂μ,
      r ^ p, ∫ x, (B.indicator ψ₁ x * B.indicator ψ₂ x) ^ (p / 2) ∂μ) ∈ Metric.ball 0 η := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    rw [abs_of_nonneg hs₁_nn, abs_of_nonneg hs₂_nn, abs_of_nonneg hs₃_nn]
    exact max_lt hs₁_lt (max_lt hr2 hs₃_lt)
  have hm_lt_u : mooneyBound p μ f g <
      upperJ p μ f g *
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := by
    rw [h_j_eq, h_mooney_eq]
    exact hη hball
  have hf_mem : MemLp f (ENNReal.ofReal p) μ := (hφ.const_smul α').add hψ₁
  have hg_mem : MemLp g (ENNReal.ofReal p) μ := (hφ.const_smul β').add hψ₂
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := by
    filter_upwards [hφ_nn, hψ₁_nn] with x h1 h2
    dsimp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hφ_nn, hψ₂_nn] with x h1 h2
    dsimp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  have hu_le_l : upperJ p μ f g ≤ lowerJ p μ f g :=
    (upperJRatio_le_lowerJRatio_of_le_two hp1 hp2.le hf_mem hg_mem hf_nn hg_nn hg_ne).2
  have hsum_nn : 0 ≤ lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p :=
    add_nonneg (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg lpNorm_nonneg _)
  exact ⟨hm_lt_u, hm_lt_u.trans_le (mul_le_mul_of_nonneg_right hu_le_l hsum_nn)⟩

end Example25

end Papers.arxiv_2601_21594
