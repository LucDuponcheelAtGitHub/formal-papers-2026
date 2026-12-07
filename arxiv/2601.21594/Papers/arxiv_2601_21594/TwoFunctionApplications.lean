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
import Papers.arxiv_2601_21594.TwoFunctionBounds

/-!
# Remarks 2.3 and 2.4: Interpolation, Unit-Sphere Bounds, Ratio Ordering, and Error Estimate

This module formalizes Remark 2.3 and the quantitative inequalities of Remark 2.4 in Aghajani and
Kinnunen (`arXiv:2601.21594`, Section 2):

1. **Remark 2.3**:
   * Upper ratio bound `upperJRatio p μ f g ≤ ‖f‖_p / ‖g‖_p` (Eq. (2.2)) for `1 < p`.
   * Convex interpolation bound `‖f + g‖_p^p ≤ l (‖f‖_p + ‖g‖_p)^p + (1 - l) (‖f‖_p^p + ‖g‖_p^p)`
     (Eq. (2.3)) and the chain `(1 - l) + 2^{p - 1} l ≤ 2^{p - 1}` for `2 ≤ p`.
   * Simplified Mooney-type lower bound (Eq. (2.5)) for `2 ≤ p` and reverse bound for
     `1 ≤ p ≤ 2`, together with unit-sphere (`‖f‖_p = 1`, `‖g‖_p = 1`) corollaries for
     `‖(f + g) / 2‖_p^p` and `‖f - g‖_p^p`.
2. **Remark 2.4**:
   * Hölder comparison Eq. (2.7) and ratio ordering `lowerJRatio ≤ upperJRatio` (`2 ≤ p`)
     and `upperJRatio ≤ lowerJRatio` (`1 < p ≤ 2`, Eq. (2.8)).
   * Lipschitz error estimate `|upperJ p μ f g - lowerJ p μ f g| ≤ p 2^{p - 1} |R_u - R_l|`
     (Eq. (2.6)) for all `1 < p` when `‖f‖_p ≤ ‖g‖_p`.

## Main declarations

* `Papers.arxiv_2601_21594.upperJRatio_le_lpNorm_div`: Eq. (2.2).
* `Papers.arxiv_2601_21594.lpNorm_add_rpow_le_convex_comb_of_two_le`: Eq. (2.3).
* `Papers.arxiv_2601_21594.mooneyLower_le_lowerJ_of_two_le`,
  `Papers.arxiv_2601_21594.lowerJ_le_mooneyLower_of_le_two`: Eq. (2.5) and its
  `1 ≤ p ≤ 2` counterpart.
* `Papers.arxiv_2601_21594.lpNorm_sub_rpow_le_of_two_le`,
  `Papers.arxiv_2601_21594.lpNorm_sub_rpow_ge_of_le_two`: unit-sphere Hanner difference bounds.
* `Papers.arxiv_2601_21594.integral_mul_rpow_sub_one_le_holder`,
  `Papers.arxiv_2601_21594.lowerJRatio_le_upperJRatio_of_two_le`,
  `Papers.arxiv_2601_21594.upperJRatio_le_lowerJRatio_of_le_two`: Eqs. (2.7)
  and (2.8).
* `Papers.arxiv_2601_21594.abs_upperJ_sub_lowerJ_le_error`: error bound Eq. (2.6).

## Source correspondence

* `pams.tex` (`arXiv:2601.21594`):
  * Remark 2.3 (Eqs. (2.2)--(2.5), lines 427--508).
  * Remark 2.4 (Eqs. (2.6)--(2.8), lines 509--551).

## Formalization Notes

* In `pams.tex` line 550 (Remark 2.4), the text states "The case $p \in (0, 1)$ follows
  similarly" when proving Eq. (2.6) for $p \in (1, \infty)$; this is a typographical
  misprint for $p \in (1, 2)$.
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2601_21594

/-! ### Part 1: Remark 2.3 — Upper ratio bound, convex interpolation, and unit-sphere bounds -/

section Remark23

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Eq. (2.2) (Remark 2.3).** For `1 < p` and nonnegative `f, g ∈ Lᵖ(μ)` with
`lpNorm g (ENNReal.ofReal p) μ ≠ 0`, `upperJRatio p μ f g ≤ ‖f‖_p / ‖g‖_p`. -/
theorem upperJRatio_le_lpNorm_div {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    upperJRatio p μ f g ≤ lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hg_pos : 0 < lpNorm g (ENNReal.ofReal p) μ := lt_of_le_of_ne lpNorm_nonneg hg_ne.symm
  have hhold := lpNorm_one_mul_rpow_sub_one_le hp hg_nn hf_nn hg hf
  have hint_nn : 0 ≤ ∫ x, g x * f x ^ (p - 1) ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    exact mul_nonneg hgx (Real.rpow_nonneg hfx _)
  have hint_swap : ∫ x, f x ^ (p - 1) * g x ∂μ = ∫ x, g x * f x ^ (p - 1) ∂μ :=
    integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hnum : lpNorm (fun x ↦ f x * g x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ ≤
      lpNorm g (ENNReal.ofReal p) μ ^ (1 / (p - 1)) * lpNorm f (ENNReal.ofReal p) μ := by
    rw [lpNorm_mul_rpow_inv_sub_one_eq hp hf_nn hg_nn hf hg, hint_swap]
    calc
      (∫ x, g x * f x ^ (p - 1) ∂μ) ^ (1 / (p - 1))
          ≤ (lpNorm g (ENNReal.ofReal p) μ * lpNorm f (ENNReal.ofReal p) μ ^ (p - 1)) ^
              (1 / (p - 1)) :=
            Real.rpow_le_rpow hint_nn hhold (one_div_nonneg.2 hp1.le)
      _ = lpNorm g (ENNReal.ofReal p) μ ^ (1 / (p - 1)) *
            (lpNorm f (ENNReal.ofReal p) μ ^ (p - 1)) ^ (1 / (p - 1)) :=
            Real.mul_rpow lpNorm_nonneg (Real.rpow_nonneg lpNorm_nonneg _)
      _ = lpNorm g (ENNReal.ofReal p) μ ^ (1 / (p - 1)) * lpNorm f (ENNReal.ofReal p) μ := by
            rw [← Real.rpow_mul lpNorm_nonneg, mul_one_div_cancel hp1.ne', Real.rpow_one]
  have hden : lpNorm (fun x ↦ g x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ =
      lpNorm g (ENNReal.ofReal p) μ ^ (p / (p - 1)) :=
    lpNorm_rpow_conj_sub_one hp hg_nn hg.aestronglyMeasurable
  have hden_pos : 0 < lpNorm g (ENNReal.ofReal p) μ ^ (p / (p - 1)) :=
    Real.rpow_pos_of_pos hg_pos _
  rw [upperJRatio_def, hden]
  calc
    lpNorm (fun x ↦ f x * g x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ /
        lpNorm g (ENNReal.ofReal p) μ ^ (p / (p - 1))
        ≤ lpNorm g (ENNReal.ofReal p) μ ^ (1 / (p - 1)) * lpNorm f (ENNReal.ofReal p) μ /
            lpNorm g (ENNReal.ofReal p) μ ^ (p / (p - 1)) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
    _ = lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ := by
          have hsplit : lpNorm g (ENNReal.ofReal p) μ ^ (p / (p - 1)) =
              lpNorm g (ENNReal.ofReal p) μ ^ (1 / (p - 1)) * lpNorm g (ENNReal.ofReal p) μ := by
            have hexp : p / (p - 1) = 1 / (p - 1) + 1 := by field_simp [hp1.ne']; ring
            rw [hexp, Real.rpow_add hg_pos, Real.rpow_one]
          rw [hsplit]
          exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hg_pos _).ne'

/-- **Convex interpolation inequality Eq. (2.3) (Remark 2.3).** For `2 ≤ p` and nonnegative
`f, g ∈ Lᵖ(μ)` with `lpNorm g (ENNReal.ofReal p) μ ≠ 0`, setting
`l = if lpNorm f _ μ = 0 then 0 else upperJRatio p μ f g / (lpNorm f _ μ / lpNorm g _ μ)`,
we have `0 ≤ l ≤ 1`,
`‖f + g‖_p^p ≤ l (‖f‖_p + ‖g‖_p)^p + (1 - l) (‖f‖_p^p + ‖g‖_p^p)`, and
`‖f + g‖_p^p / (‖f‖_p^p + ‖g‖_p^p) ≤ (1 - l) + 2^{p - 1} l ≤ 2^{p - 1}`. -/
theorem lpNorm_add_rpow_le_convex_comb_of_two_le {p : ℝ} (hp : 2 ≤ p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    let T : ℝ := lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ
    let l : ℝ := if T = 0 then 0 else upperJRatio p μ f g / T
    0 ≤ l ∧ l ≤ 1 ∧
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p ≤
        l * (lpNorm f (ENNReal.ofReal p) μ + lpNorm g (ENNReal.ofReal p) μ) ^ p +
          (1 - l) * (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ∧
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ≤
        (1 - l) + 2 ^ (p - 1) * l ∧
      (1 - l) + 2 ^ (p - 1) * l ≤ 2 ^ (p - 1) := by
  intro T l
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hg_pos : 0 < lpNorm g (ENNReal.ofReal p) μ := lt_of_le_of_ne lpNorm_nonneg hg_ne.symm
  have hT_nn : 0 ≤ T := div_nonneg lpNorm_nonneg hg_pos.le
  have hR_le_T : upperJRatio p μ f g ≤ T :=
    upperJRatio_le_lpNorm_div hp1 hf hg hf_nn hg_nn hg_ne
  have hl_nn : 0 ≤ l := by
    dsimp [l]; split_ifs with hT0
    · exact le_rfl
    · exact div_nonneg (upperJRatio_nonneg p μ f g) hT_nn
  have hl_le : l ≤ 1 := by
    dsimp [l]; split_ifs with hT0
    · exact zero_le_one
    · exact (div_le_one (lt_of_le_of_ne hT_nn (Ne.symm hT0))).2 hR_le_T
  have hlT : l * T = upperJRatio p μ f g := by
    dsimp [l]; split_ifs with hT0
    · rw [hT0] at hR_le_T
      linarith [upperJRatio_nonneg p μ f g]
    · exact div_mul_cancel₀ _ hT0
  have hsec := rpow_add_one_sub_mul_le hp hl_nn hl_le hT_nn
  rw [hlT] at hsec
  have hup := lpNorm_add_rpow_div_le_upperJ_of_two_le hp hf hg hf_nn hg_nn hg_ne
  have hden_pos : 0 < 1 + T ^ p := by positivity
  have hJ_le : upperJ p μ f g ≤ (1 - l) + l * ((1 + T) ^ p / (1 + T ^ p)) := by
    rw [upperJ_def]
    change 1 + ((1 + upperJRatio p μ f g) ^ p - 1 - upperJRatio p μ f g ^ p) / (1 + T ^ p) ≤
      (1 - l) + l * ((1 + T) ^ p / (1 + T ^ p))
    have h1 : 1 + ((1 + upperJRatio p μ f g) ^ p - 1 - upperJRatio p μ f g ^ p) / (1 + T ^ p) ≤
        1 + l * ((1 + T) ^ p - 1 - T ^ p) / (1 + T ^ p) :=
      add_le_add_right (div_le_div_of_nonneg_right hsec hden_pos.le) 1
    have h2 : 1 + l * ((1 + T) ^ p - 1 - T ^ p) / (1 + T ^ p) =
        (1 - l) + l * ((1 + T) ^ p / (1 + T ^ p)) := by
      field_simp [hden_pos.ne']; ring
    linarith
  have hgp_pos : 0 < lpNorm g (ENNReal.ofReal p) μ ^ p := Real.rpow_pos_of_pos hg_pos _
  have hfp_nn : 0 ≤ lpNorm f (ENNReal.ofReal p) μ ^ p := Real.rpow_nonneg lpNorm_nonneg _
  have hfgp_pos : 0 < lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p := by
    linarith
  have hT_pow : (1 + T) ^ p / (1 + T ^ p) =
      (lpNorm f (ENNReal.ofReal p) μ + lpNorm g (ENNReal.ofReal p) μ) ^ p /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := by
    dsimp [T]
    have h1 : 1 + lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ =
        (lpNorm f (ENNReal.ofReal p) μ + lpNorm g (ENNReal.ofReal p) μ) /
          lpNorm g (ENNReal.ofReal p) μ := by
      field_simp [hg_pos.ne']; ring
    rw [h1, Real.div_rpow (add_nonneg lpNorm_nonneg hg_pos.le) hg_pos.le,
      Real.div_rpow lpNorm_nonneg hg_pos.le]
    field_simp [hgp_pos.ne', hfgp_pos.ne']; ring
  have h_quot : lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ≤
      (1 - l) + l * ((lpNorm f (ENNReal.ofReal p) μ + lpNorm g (ENNReal.ofReal p) μ) ^ p /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p)) := by
    rw [← hT_pow]; exact hup.trans hJ_le
  have h_cleared : lpNorm (f + g) (ENNReal.ofReal p) μ ^ p ≤
      l * (lpNorm f (ENNReal.ofReal p) μ + lpNorm g (ENNReal.ofReal p) μ) ^ p +
        (1 - l) * (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := by
    have hmul := (div_le_iff₀ hfgp_pos).1 h_quot
    calc
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p
          ≤ ((1 - l) + l * ((lpNorm f (ENNReal.ofReal p) μ + lpNorm g (ENNReal.ofReal p) μ) ^ p /
              (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p))) *
            (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := hmul
      _ = l * (lpNorm f (ENNReal.ofReal p) μ + lpNorm g (ENNReal.ofReal p) μ) ^ p +
            (1 - l) * (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := by
          field_simp [hfgp_pos.ne']; ring
  have h_2p1 : (1 + T) ^ p / (1 + T ^ p) ≤ 2 ^ (p - 1) := by
    have hconv := (convexOn_rpow (by linarith : 1 ≤ p)).2 (mem_Ici.2 zero_le_one) (mem_Ici.2 hT_nn)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, one_rpow] at hconv
    have hconv_eq : 1 / 2 * 1 + 1 / 2 * T = (1 + T) / 2 := by ring
    have hhalf : ((1 + T) / 2) ^ p = (1 + T) ^ p / (2 * 2 ^ (p - 1)) := by
      rw [Real.div_rpow (by positivity) zero_le_two]
      congr 1
      conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
    rw [hconv_eq, hhalf] at hconv
    have h2p1_pos : 0 < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos zero_lt_two _
    rw [div_le_iff₀ hden_pos]
    have h3 : (1 + T) ^ p ≤ 2 ^ (p - 1) * (1 + T ^ p) := by
      have h4 := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ 2 * 2 ^ (p - 1))
      have h5 : 2 * 2 ^ (p - 1) * ((1 + T) ^ p / (2 * 2 ^ (p - 1))) = (1 + T) ^ p := by
        field_simp [h2p1_pos.ne']
      linarith
    linarith
  have h_chain1 : lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ≤
      (1 - l) + 2 ^ (p - 1) * l := by
    have hmul := mul_le_mul_of_nonneg_left h_2p1 hl_nn
    linarith [hup.trans hJ_le]
  have h_one_le_2p1 : (1 : ℝ) ≤ 2 ^ (p - 1) :=
    Real.one_le_rpow one_le_two (by linarith)
  have h_chain2 : (1 - l) + 2 ^ (p - 1) * l ≤ 2 ^ (p - 1) := by
    nlinarith
  exact ⟨hl_nn, hl_le, h_cleared, h_chain1, h_chain2⟩

/-- **Eq. (2.5) (Remark 2.3) for `2 ≤ p`.**
`1 + (2^p - 2) (‖f g^{p-1}‖_1 / ‖g‖_p^p)^{p/2} / (1 + (‖f‖_p / ‖g‖_p)^p) ≤ lowerJ p μ f g`
and hence `≤ ‖f + g‖_p^p / (‖f‖_p^p + ‖g‖_p^p)`. -/
theorem mooneyLower_le_lowerJ_of_two_le {p : ℝ} (hp : 2 ≤ p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    1 + ((2 ^ p - 2) * lowerJRatio p μ f g ^ (p / 2)) /
        (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p) ≤
      lowerJ p μ f g ∧
    lowerJ p μ f g ≤
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := by
  have hm := rpow_add_ge_mooney hp zero_le_one (lowerJRatio_nonneg p μ f g)
  simp only [one_rpow, one_mul] at hm
  have hT_nn : 0 ≤ lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ :=
    div_nonneg lpNorm_nonneg lpNorm_nonneg
  have hden_pos : 0 < 1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p := by
    positivity
  have h1 : 1 + ((2 ^ p - 2) * lowerJRatio p μ f g ^ (p / 2)) /
      (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p) ≤
      lowerJ p μ f g := by
    rw [lowerJ_def]
    exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) hden_pos.le) 1
  exact ⟨h1, lowerJ_le_lpNorm_add_rpow_div_of_two_le hp hf hg hf_nn hg_nn hg_ne⟩

/-- **Reverse Eq. (2.5) (Remark 2.3) for `1 ≤ p ≤ 2`.** -/
theorem lowerJ_le_mooneyLower_of_le_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ≤
      lowerJ p μ f g ∧
    lowerJ p μ f g ≤
      1 + ((2 ^ p - 2) * lowerJRatio p μ f g ^ (p / 2)) /
        (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p) := by
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · have h_one : ENNReal.ofReal (1 : ℝ) = 1 := ENNReal.ofReal_one
    have hf1 : MemLp f 1 μ := by rwa [← h_one]
    have hg1 : MemLp g 1 μ := by rwa [← h_one]
    have hfg1 : MemLp (f + g) 1 μ := hf1.add hg1
    have hf_int : Integrable f μ := memLp_one_iff_integrable.1 hf1
    have hg_int : Integrable g μ := memLp_one_iff_integrable.1 hg1
    have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := hf_pos.mono fun _ h ↦ h.le
    have hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x := hg_pos.mono fun _ h ↦ h.le
    have hfg_nn : ∀ᵐ x ∂μ, 0 ≤ (f + g) x := by
      filter_upwards [hf_nn, hg_nn] with x hfx hgx
      exact add_nonneg hfx hgx
    have hf_lp : lpNorm f 1 μ = ∫ x, f x ∂μ := by
      rw [← Real.rpow_one (lpNorm f 1 μ), h_one.symm,
        lpNorm_rpow_eq_integral_of_nonneg zero_lt_one hf_nn hf]
      simp
    have hg_lp : lpNorm g 1 μ = ∫ x, g x ∂μ := by
      rw [← Real.rpow_one (lpNorm g 1 μ), h_one.symm,
        lpNorm_rpow_eq_integral_of_nonneg zero_lt_one hg_nn hg]
      simp
    have hfg_lp : lpNorm (f + g) 1 μ = ∫ x, (f + g) x ∂μ := by
      rw [← Real.rpow_one (lpNorm (f + g) 1 μ), h_one.symm,
        lpNorm_rpow_eq_integral_of_nonneg zero_lt_one hfg_nn (hf.add hg)]
      simp
    have h_add_lp : lpNorm (f + g) (ENNReal.ofReal 1) μ =
        lpNorm f (ENNReal.ofReal 1) μ + lpNorm g (ENNReal.ofReal 1) μ := by
      rw [h_one, hfg_lp, hf_lp, hg_lp]
      exact integral_add hf_int hg_int
    have hg_pos_norm : 0 < lpNorm g (ENNReal.ofReal 1) μ :=
      lt_of_le_of_ne lpNorm_nonneg hg_ne.symm
    have hsum_ne : lpNorm f (ENNReal.ofReal 1) μ + lpNorm g (ENNReal.ofReal 1) μ ≠ 0 := by
      linarith [lpNorm_nonneg (f := f) (p := ENNReal.ofReal 1) (μ := μ)]
    have hJ1 : lowerJ 1 μ f g = 1 := by
      rw [lowerJ_def]
      norm_num [Real.rpow_one]
    have h_lhs : lpNorm (f + g) (ENNReal.ofReal 1) μ ^ (1 : ℝ) /
        (lpNorm f (ENNReal.ofReal 1) μ ^ (1 : ℝ) +
          lpNorm g (ENNReal.ofReal 1) μ ^ (1 : ℝ)) = 1 := by
      simp only [Real.rpow_one, h_add_lp, div_self hsum_ne]
    rw [hJ1, h_lhs]
    norm_num
  · have hm := rpow_add_le_mooney hp1 hp2 zero_le_one (lowerJRatio_nonneg p μ f g)
    simp only [one_rpow, one_mul] at hm
    have hT_nn : 0 ≤ lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ :=
      div_nonneg lpNorm_nonneg lpNorm_nonneg
    have hden_pos : 0 <
        1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p := by
      positivity
    have h2 : lowerJ p μ f g ≤
        1 + ((2 ^ p - 2) * lowerJRatio p μ f g ^ (p / 2)) /
          (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p) := by
      rw [lowerJ_def]
      exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) hden_pos.le) 1
    exact ⟨lpNorm_add_rpow_div_le_lowerJ_of_le_two hp1_lt hp2 hf hg hf_pos hg_pos hg_ne, h2⟩

private lemma lpNorm_half_add_rpow_eq_div_two_rpow {p : ℝ} (f g : α → ℝ) :
    lpNorm ((f + g) / 2) (ENNReal.ofReal p) μ ^ p =
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p / 2 ^ p := by
  have h_eq : (f + g) / 2 = (2 : ℝ)⁻¹ • (f + g) := by
    ext x; simp [div_eq_inv_mul]
  rw [h_eq, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) lpNorm_nonneg, Real.inv_rpow zero_le_two, div_eq_inv_mul]

private lemma lpNorm_half_sub_rpow_eq_div_two_rpow {p : ℝ} (f g : α → ℝ) :
    lpNorm ((f - g) / 2) (ENNReal.ofReal p) μ ^ p =
      lpNorm (f - g) (ENNReal.ofReal p) μ ^ p / 2 ^ p := by
  have h_eq : (f - g) / 2 = (2 : ℝ)⁻¹ • (f - g) := by
    ext x; simp [div_eq_inv_mul]
  rw [h_eq, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) lpNorm_nonneg, Real.inv_rpow zero_le_two, div_eq_inv_mul]

/-- **Unit-sphere consequences in Remark 2.3 for `2 ≤ p`.** For nonnegative `f, g ∈ Lᵖ(μ)` with
`‖f‖_p = 1` and `‖g‖_p = 1`:
1. `2 + (2^p - 2) ‖f g^{p-1}‖_1^{p/2} ≤ ‖f + g‖_p^p`,
2. `1 - ‖(f + g) / 2‖_p^p ≤ (1 - 2^{1 - p}) (1 - ‖f g^{p-1}‖_1^{p/2})`,
3. `‖f - g‖_p^p ≤ (2^p - 2) (1 - ‖f g^{p-1}‖_1^{p/2})`. -/
theorem lpNorm_sub_rpow_le_of_two_le {p : ℝ} (hp : 2 ≤ p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf_norm : lpNorm f (ENNReal.ofReal p) μ = 1)
    (hg_norm : lpNorm g (ENNReal.ofReal p) μ = 1) :
    2 + (2 ^ p - 2) * lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2) ≤
        lpNorm (f + g) (ENNReal.ofReal p) μ ^ p ∧
      1 - lpNorm ((f + g) / 2) (ENNReal.ofReal p) μ ^ p ≤
        (1 - 2 ^ (1 - p)) * (1 - lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2)) ∧
      lpNorm (f - g) (ENNReal.ofReal p) μ ^ p ≤
        (2 ^ p - 2) * (1 - lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2)) := by
  obtain ⟨h1, h2⟩ := mooneyLower_le_lowerJ_of_two_le hp hf hg hf_nn hg_nn
    (by rw [hg_norm]; norm_num)
  have h_simp := h1.trans h2
  simp only [lowerJRatio_def, hf_norm, hg_norm, Real.one_rpow, div_one] at h_simp
  have hsum : 2 + (2 ^ p - 2) * lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2) ≤
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p := by
    have hmul := (le_div_iff₀ (by norm_num : (0 : ℝ) < 1 + 1)).1 h_simp
    linarith
  have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos zero_lt_two _
  have h2p_eq : (2 : ℝ) ^ (1 - p) = 2 / 2 ^ p := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
  have hhalf_add : 1 - lpNorm ((f + g) / 2) (ENNReal.ofReal p) μ ^ p ≤
      (1 - 2 ^ (1 - p)) * (1 - lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2)) := by
    rw [lpNorm_half_add_rpow_eq_div_two_rpow, h2p_eq]
    have hdiv := div_le_div_of_nonneg_right hsum h2p_pos.le
    have h3 : (2 + (2 ^ p - 2) * lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2)) / 2 ^ p =
        1 - (1 - 2 / 2 ^ p) * (1 - lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2)) := by
      field_simp [h2p_pos.ne']; ring
    linarith
  have hhan := lpNorm_half_add_rpow_add_lpNorm_half_sub_rpow_le hp hf hg hf_norm hg_norm
  have hsub : lpNorm (f - g) (ENNReal.ofReal p) μ ^ p ≤
      (2 ^ p - 2) * (1 - lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2)) := by
    have hhalf_sub : lpNorm ((f - g) / 2) (ENNReal.ofReal p) μ ^ p ≤
        1 - lpNorm ((f + g) / 2) (ENNReal.ofReal p) μ ^ p := by linarith
    rw [lpNorm_half_sub_rpow_eq_div_two_rpow] at hhalf_sub
    have h4 := hhalf_sub.trans hhalf_add
    rw [h2p_eq] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 h2p_pos.le
    have h6 : 2 ^ p * (lpNorm (f - g) (ENNReal.ofReal p) μ ^ p / 2 ^ p) =
        lpNorm (f - g) (ENNReal.ofReal p) μ ^ p := by field_simp [h2p_pos.ne']
    have h7 : 2 ^ p * ((1 - 2 / 2 ^ p) *
        (1 - lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2))) =
        (2 ^ p - 2) * (1 - lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2)) := by
      field_simp [h2p_pos.ne']
    linarith
  exact ⟨hsum, hhalf_add, hsub⟩

/-- **Unit-sphere consequences in Remark 2.3 for `1 ≤ p ≤ 2`.** For `f, g ∈ Lᵖ(μ)` with
`0 < f` a.e., `0 < g` a.e., `‖f‖_p = 1`, and `‖g‖_p = 1`, the reverse inequalities hold:
1. `‖f + g‖_p^p ≤ 2 + (2^p - 2) ‖f g^{p-1}‖_1^{p/2}`,
2. `(1 - 2^{1 - p}) (1 - ‖f g^{p-1}‖_1^{p/2}) ≤ 1 - ‖(f + g) / 2‖_p^p`,
3. `(2^p - 2) (1 - ‖f g^{p-1}‖_1^{p/2}) ≤ ‖f - g‖_p^p`. -/
theorem lpNorm_sub_rpow_ge_of_le_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hf_norm : lpNorm f (ENNReal.ofReal p) μ = 1)
    (hg_norm : lpNorm g (ENNReal.ofReal p) μ = 1) :
    lpNorm (f + g) (ENNReal.ofReal p) μ ^ p ≤
        2 + (2 ^ p - 2) * lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2) ∧
      (1 - 2 ^ (1 - p)) * (1 - lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2)) ≤
        1 - lpNorm ((f + g) / 2) (ENNReal.ofReal p) μ ^ p ∧
      (2 ^ p - 2) * (1 - lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2)) ≤
        lpNorm (f - g) (ENNReal.ofReal p) μ ^ p := by
  obtain ⟨h1, h2⟩ := lowerJ_le_mooneyLower_of_le_two hp1 hp2 hf hg hf_pos hg_pos
    (by rw [hg_norm]; norm_num)
  have h_simp := h1.trans h2
  simp only [lowerJRatio_def, hf_norm, hg_norm, Real.one_rpow, div_one] at h_simp
  have hsum : lpNorm (f + g) (ENNReal.ofReal p) μ ^ p ≤
      2 + (2 ^ p - 2) * lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2) := by
    have hmul := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 + 1)).1 h_simp
    linarith
  have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos zero_lt_two _
  have h2p_eq : (2 : ℝ) ^ (1 - p) = 2 / 2 ^ p := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
  have hhalf_add : (1 - 2 ^ (1 - p)) *
      (1 - lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2)) ≤
      1 - lpNorm ((f + g) / 2) (ENNReal.ofReal p) μ ^ p := by
    rw [lpNorm_half_add_rpow_eq_div_two_rpow, h2p_eq]
    have hdiv := div_le_div_of_nonneg_right hsum h2p_pos.le
    have h3 : (2 + (2 ^ p - 2) * lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2)) / 2 ^ p =
        1 - (1 - 2 / 2 ^ p) * (1 - lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2)) := by
      field_simp [h2p_pos.ne']; ring
    linarith
  have hhan := one_le_lpNorm_half_add_rpow_add_lpNorm_half_sub_rpow hp1 hp2 hf hg hf_norm hg_norm
  have hsub : (2 ^ p - 2) * (1 - lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2)) ≤
      lpNorm (f - g) (ENNReal.ofReal p) μ ^ p := by
    have hhalf_sub : 1 - lpNorm ((f + g) / 2) (ENNReal.ofReal p) μ ^ p ≤
        lpNorm ((f - g) / 2) (ENNReal.ofReal p) μ ^ p := by linarith
    rw [lpNorm_half_sub_rpow_eq_div_two_rpow] at hhalf_sub
    have h4 := hhalf_add.trans hhalf_sub
    rw [h2p_eq] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 h2p_pos.le
    have h6 : 2 ^ p * (lpNorm (f - g) (ENNReal.ofReal p) μ ^ p / 2 ^ p) =
        lpNorm (f - g) (ENNReal.ofReal p) μ ^ p := by field_simp [h2p_pos.ne']
    have h7 : 2 ^ p * ((1 - 2 / 2 ^ p) *
        (1 - lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2))) =
        (2 ^ p - 2) * (1 - lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ ^ (p / 2)) := by
      field_simp [h2p_pos.ne']
    linarith
  exact ⟨hsum, hhalf_add, hsub⟩

end Remark23

/-! ### Part 2: Remark 2.4 — Ratio comparison and Lipschitz error estimate -/

section Remark24Quant

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Eq. (2.7) (Remark 2.4).** For `2 ≤ p` and nonnegative `f, g ∈ Lᵖ(μ)`,
`∫ x, f x * g x ^ (p - 1) ∂μ ≤`
`(∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) * (∫ x, g x ^ p ∂μ) ^ (1 - 1 / (p - 1))`. -/
theorem integral_mul_rpow_sub_one_le_holder {p : ℝ} (hp : 2 ≤ p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    ∫ x, f x * g x ^ (p - 1) ∂μ ≤
      (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) *
        (∫ x, g x ^ p ∂μ) ^ (1 - 1 / (p - 1)) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · norm_num
  · have hp0 : 0 < p := by linarith
    have hp1 : 0 < p - 1 := by linarith
    have hp2_pos : 0 < p - 2 := by linarith
    let r : ℝ := p - 1
    let s : ℝ := (p - 1) / (p - 2)
    have hr1 : 1 < r := by dsimp [r]; linarith
    have hrs : r.HolderConjugate s := Real.holderConjugate_iff.2
      ⟨hr1, by dsimp [r, s]; field_simp [hp1.ne', hp2_pos.ne']; ring⟩
    let u : α → ℝ := fun x ↦ f x * g x ^ (1 / (p - 1))
    let v : α → ℝ := fun x ↦ g x ^ (p * (p - 2) / (p - 1))
    have hu_nn : ∀ᵐ x ∂μ, 0 ≤ u x := by
      filter_upwards [hf_nn, hg_nn] with x hfx hgx
      exact mul_nonneg hfx (Real.rpow_nonneg hgx _)
    have hv_nn : ∀ᵐ x ∂μ, 0 ≤ v x := hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _
    have hu_mem : MemLp u (ENNReal.ofReal r) μ :=
      memLp_mul_rpow_inv_sub_one (by linarith) hf hg hf_nn hg_nn
    have hv_mem : MemLp v (ENNReal.ofReal s) μ := by
      let qexp : ℝ := p * (p - 2) / (p - 1)
      have hqexp_pos : 0 < qexp := by dsimp [qexp]; positivity
      have hdiv_eq : p / qexp = s := by
        dsimp [qexp, s]; field_simp [hp0.ne', hp1.ne', hp2_pos.ne']
      have hmem := hg.norm_rpow_div (ENNReal.ofReal qexp)
      rw [ENNReal.toReal_ofReal hqexp_pos.le,
        ← ENNReal.ofReal_div_of_pos hqexp_pos, hdiv_eq] at hmem
      refine hmem.ae_eq (hg_nn.mono fun x hx ↦ ?_)
      dsimp only [v, qexp]
      rw [Real.norm_of_nonneg hx]
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hrs hu_nn hv_nn hu_mem hv_mem
    have huv_eq : ∫ x, u x * v x ∂μ = ∫ x, f x * g x ^ (p - 1) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hg_nn] with x hgx
      dsimp only [u, v]
      rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
      · rw [← hgx0, one_div]
        simp [Real.zero_rpow (inv_ne_zero hp1.ne'),
          Real.zero_rpow (div_ne_zero (mul_ne_zero hp0.ne' hp2_pos.ne') hp1.ne'),
          Real.zero_rpow hp1.ne']
      · rw [mul_assoc, ← Real.rpow_add hgx_pos]
        congr 2; field_simp [hp1.ne']; ring
    have hur_eq : ∫ x, u x ^ r ∂μ = ∫ x, f x ^ (p - 1) * g x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hf_nn, hg_nn] with x hfx hgx
      dsimp only [u, r]
      rw [Real.mul_rpow hfx (Real.rpow_nonneg hgx _), ← Real.rpow_mul hgx,
        one_div_mul_cancel hp1.ne', Real.rpow_one]
    have hvs_eq : ∫ x, v x ^ s ∂μ = ∫ x, g x ^ p ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hg_nn] with x hgx
      dsimp only [v, s]
      rw [← Real.rpow_mul hgx]
      congr 1; field_simp [(sub_pos.2 hp1).ne', hp2_pos.ne']
    have h1s_eq : 1 / s = 1 - 1 / (p - 1) := by
      dsimp [s]; field_simp [(sub_pos.2 hp1).ne', hp2_pos.ne']; ring
    rw [huv_eq, hur_eq, hvs_eq, h1s_eq] at hhold
    exact hhold

private lemma lpNorm_one_mul_rpow_sub_one_eq_integral {p : ℝ} (hp1 : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ = ∫ x, f x * g x ^ (p - 1) ∂μ := by
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  have hfg1_nn : ∀ᵐ x ∂μ, 0 ≤ f x * g x ^ (p - 1) := by
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    exact mul_nonneg hfx (Real.rpow_nonneg hgx _)
  have hfg1_mem : MemLp (fun x ↦ f x * g x ^ (p - 1)) (ENNReal.ofReal 1) μ := by
    rw [← h1]; exact memLp_one_iff_integrable.2 (integrable_mul_rpow_sub_one hp1 hf hg hg_nn)
  have h := lpNorm_rpow_eq_integral_of_nonneg zero_lt_one hfg1_nn hfg1_mem
  simpa only [Real.rpow_one, ← h1] using h

/-- **Eq. (2.8) (Remark 2.4) for `2 ≤ p`.**
`lowerJRatio p μ f g ≤ upperJRatio p μ f g` and `lowerJ p μ f g ≤ upperJ p μ f g`. -/
theorem lowerJRatio_le_upperJRatio_of_two_le {p : ℝ} (hp : 2 ≤ p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    lowerJRatio p μ f g ≤ upperJRatio p μ f g ∧ lowerJ p μ f g ≤ upperJ p μ f g := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hg_pos : 0 < lpNorm g (ENNReal.ofReal p) μ := lt_of_le_of_ne lpNorm_nonneg hg_ne.symm
  have h_lnum := lpNorm_one_mul_rpow_sub_one_eq_integral hp1 hf hg hf_nn hg_nn
  have h_gp : lpNorm g (ENNReal.ofReal p) μ ^ p = ∫ x, g x ^ p ∂μ :=
    lpNorm_rpow_eq_integral_of_nonneg hp0 hg_nn hg
  have hhold := integral_mul_rpow_sub_one_le_holder hp hf hg hf_nn hg_nn
  have h_unum : lpNorm (fun x ↦ f x * g x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ =
      (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) :=
    lpNorm_mul_rpow_inv_sub_one_eq hp1 hf_nn hg_nn hf hg
  have h_uden : lpNorm (fun x ↦ g x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ =
      (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1)) := by
    rw [lpNorm_rpow_conj_sub_one hp1 hg_nn hg.aestronglyMeasurable, ← h_gp,
      ← Real.rpow_mul lpNorm_nonneg]
    congr 1; field_simp [hp1_pos.ne']
  have hint_gp_pos : 0 < ∫ x, g x ^ p ∂μ := by
    rw [← h_gp]; exact Real.rpow_pos_of_pos hg_pos _
  have hratio : lowerJRatio p μ f g ≤ upperJRatio p μ f g := by
    rw [lowerJRatio_def, upperJRatio_def, h_lnum, h_gp, h_unum, h_uden]
    rw [div_le_div_iff₀ hint_gp_pos (Real.rpow_pos_of_pos hint_gp_pos _)]
    calc
      (∫ x, f x * g x ^ (p - 1) ∂μ) * (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1))
          ≤ ((∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) *
              (∫ x, g x ^ p ∂μ) ^ (1 - 1 / (p - 1))) * (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1)) :=
            mul_le_mul_of_nonneg_right hhold (Real.rpow_nonneg hint_gp_pos.le _)
      _ = (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) *
            ((∫ x, g x ^ p ∂μ) ^ (1 - 1 / (p - 1)) * (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1))) := by ring
      _ = (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) * ∫ x, g x ^ p ∂μ := by
            rw [← Real.rpow_add hint_gp_pos, sub_add_cancel, Real.rpow_one]
  have hJ : lowerJ p μ f g ≤ upperJ p μ f g := by
    rw [lowerJ_def, upperJ_def]
    have hH := (strictMonoOn_rpow_add_one_sub_rpow hp1).monotoneOn
      (mem_Ici.2 (lowerJRatio_nonneg p μ f g)) (mem_Ici.2 (upperJRatio_nonneg p μ f g)) hratio
    have hT_nn : 0 ≤ lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ :=
      div_nonneg lpNorm_nonneg lpNorm_nonneg
    have hden_pos :
        0 < 1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p := by
      positivity
    exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) hden_pos.le) 1
  exact ⟨hratio, hJ⟩

/-- **Ratio ordering (Remark 2.4) for `1 < p ≤ 2`.**
`upperJRatio p μ f g ≤ lowerJRatio p μ f g` and `upperJ p μ f g ≤ lowerJ p μ f g`. -/
theorem upperJRatio_le_lowerJRatio_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    upperJRatio p μ f g ≤ lowerJRatio p μ f g ∧ upperJ p μ f g ≤ lowerJ p μ f g := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
  have hg_pos : 0 < lpNorm g (ENNReal.ofReal p) μ := lt_of_le_of_ne lpNorm_nonneg hg_ne.symm
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  have hfg1_nn : ∀ᵐ x ∂μ, 0 ≤ f x * g x ^ (p - 1) := by
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    exact mul_nonneg hfx (Real.rpow_nonneg hgx _)
  have hfg1_mem : MemLp (fun x ↦ f x * g x ^ (p - 1)) (ENNReal.ofReal 1) μ := by
    rw [← h1]; exact memLp_one_iff_integrable.2 (integrable_mul_rpow_sub_one hp1 hf hg hg_nn)
  have h_lnum := lpNorm_one_mul_rpow_sub_one_eq_integral hp1 hf hg hf_nn hg_nn
  have h_gp : lpNorm g (ENNReal.ofReal p) μ ^ p = ∫ x, g x ^ p ∂μ :=
    lpNorm_rpow_eq_integral_of_nonneg hp0 hg_nn hg
  have h_unum : lpNorm (fun x ↦ f x * g x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ =
      (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) :=
    lpNorm_mul_rpow_inv_sub_one_eq hp1 hf_nn hg_nn hf hg
  have h_uden : lpNorm (fun x ↦ g x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ =
      (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1)) := by
    rw [lpNorm_rpow_conj_sub_one hp1 hg_nn hg.aestronglyMeasurable, ← h_gp,
      ← Real.rpow_mul lpNorm_nonneg]
    congr 1; field_simp [hp1_pos.ne']
  have hint_gp_pos : 0 < ∫ x, g x ^ p ∂μ := by
    rw [← h_gp]; exact Real.rpow_pos_of_pos hg_pos _
  have hratio : upperJRatio p μ f g ≤ lowerJRatio p μ f g := by
    rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
    · exact le_of_eq (by
        rw [lowerJRatio_def, upperJRatio_def, h_lnum, h_gp, h_unum, h_uden]
        simp only [show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.rpow_one])
    · have h2p_pos : 0 < 2 - p := sub_pos.2 hp2_lt
      let r : ℝ := 1 / (p - 1)
      let s : ℝ := 1 / (2 - p)
      have hrs : r.HolderConjugate s :=
        Real.holderConjugate_one_div hp1_pos h2p_pos (by ring)
      let u : α → ℝ := fun x ↦ (f x * g x ^ (p - 1)) ^ (p - 1)
      let v : α → ℝ := fun x ↦ (g x ^ p) ^ (2 - p)
      have hu_nn : ∀ᵐ x ∂μ, 0 ≤ u x := hfg1_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _
      have hv_nn : ∀ᵐ x ∂μ, 0 ≤ v x :=
        hg_nn.mono fun _ hx ↦ Real.rpow_nonneg (Real.rpow_nonneg hx _) _
      have hu_mem : MemLp u (ENNReal.ofReal r) μ := by
        have hmem := hfg1_mem.norm_rpow_div (ENNReal.ofReal (p - 1))
        rw [ENNReal.toReal_ofReal hp1_pos.le, ← ENNReal.ofReal_div_of_pos hp1_pos] at hmem
        refine hmem.ae_eq (hfg1_nn.mono fun x hx ↦ ?_)
        dsimp only [u]; rw [Real.norm_of_nonneg hx]
      have hv_mem : MemLp v (ENNReal.ofReal s) μ := by
        have hgp_mem : MemLp (fun x ↦ g x ^ p) (ENNReal.ofReal 1) μ := by
          have hint : Integrable (fun x ↦ g x ^ p) μ := by
            have h2 := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
            rw [ENNReal.toReal_ofReal hp0.le] at h2
            exact h2.congr (hg_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
          rw [← h1]; exact memLp_one_iff_integrable.2 hint
        have hmem := hgp_mem.norm_rpow_div (ENNReal.ofReal (2 - p))
        rw [ENNReal.toReal_ofReal h2p_pos.le, ← ENNReal.ofReal_div_of_pos h2p_pos] at hmem
        refine hmem.ae_eq (hg_nn.mono fun x hx ↦ ?_)
        dsimp only [v]; rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
      have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hrs hu_nn hv_nn hu_mem hv_mem
      have huv_eq : ∫ x, u x * v x ∂μ = ∫ x, f x ^ (p - 1) * g x ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hf_nn, hg_nn] with x hfx hgx
        dsimp only [u, v]
        rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
        · rw [← hgx0]; simp [Real.zero_rpow hp1_pos.ne', Real.zero_rpow hp0.ne',
            Real.zero_rpow h2p_pos.ne']
        · rw [Real.mul_rpow hfx (Real.rpow_nonneg hgx_pos.le _), ← Real.rpow_mul hgx_pos.le,
            ← Real.rpow_mul hgx_pos.le, mul_assoc, ← Real.rpow_add hgx_pos]
          have hexp : (p - 1) * (p - 1) + p * (2 - p) = 1 := by ring
          rw [hexp, Real.rpow_one]
      have hur_eq : ∫ x, u x ^ r ∂μ = ∫ x, f x * g x ^ (p - 1) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hfg1_nn] with x hx
        dsimp only [u, r]
        rw [← Real.rpow_mul hx, mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
      have hvs_eq : ∫ x, v x ^ s ∂μ = ∫ x, g x ^ p ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hg_nn] with x hgx
        dsimp only [v, s]
        rw [← Real.rpow_mul (Real.rpow_nonneg hgx _), mul_one_div_cancel h2p_pos.ne',
          Real.rpow_one]
      have h1r_eq : 1 / r = p - 1 := by dsimp [r]; rw [one_div_one_div]
      have h1s_eq : 1 / s = 2 - p := by dsimp [s]; rw [one_div_one_div]
      rw [huv_eq, hur_eq, hvs_eq, h1r_eq, h1s_eq] at hhold
      have hint_fg1_nn : 0 ≤ ∫ x, f x * g x ^ (p - 1) ∂μ := integral_nonneg_of_ae hfg1_nn
      have h_pow := Real.rpow_le_rpow (integral_nonneg_of_ae (by
        filter_upwards [hf_nn, hg_nn] with x hfx hgx
        exact mul_nonneg (Real.rpow_nonneg hfx _) hgx)) hhold (one_div_nonneg.2 hp1_pos.le)
      rw [Real.mul_rpow (Real.rpow_nonneg hint_fg1_nn _) (Real.rpow_nonneg hint_gp_pos.le _),
        ← Real.rpow_mul hint_fg1_nn, mul_one_div_cancel hp1_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hint_gp_pos.le] at h_pow
      rw [lowerJRatio_def, upperJRatio_def, h_lnum, h_gp, h_unum, h_uden]
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hint_gp_pos _) hint_gp_pos]
      calc
        (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) * ∫ x, g x ^ p ∂μ
            ≤ ((∫ x, f x * g x ^ (p - 1) ∂μ) *
                (∫ x, g x ^ p ∂μ) ^ ((2 - p) * (1 / (p - 1)))) * ∫ x, g x ^ p ∂μ :=
              mul_le_mul_of_nonneg_right h_pow hint_gp_pos.le
        _ = (∫ x, f x * g x ^ (p - 1) ∂μ) *
              ((∫ x, g x ^ p ∂μ) ^ ((2 - p) * (1 / (p - 1))) * ∫ x, g x ^ p ∂μ) := by ring
        _ = (∫ x, f x * g x ^ (p - 1) ∂μ) * (∫ x, g x ^ p ∂μ) ^ (1 / (p - 1)) := by
              congr 1
              conv_lhs => rhs; rw [← Real.rpow_one (∫ x, g x ^ p ∂μ)]
              rw [← Real.rpow_add hint_gp_pos]
              congr 1; field_simp [hp1_pos.ne']; ring
  have hJ : upperJ p μ f g ≤ lowerJ p μ f g := by
    rw [lowerJ_def, upperJ_def]
    have hH := (strictMonoOn_rpow_add_one_sub_rpow hp1).monotoneOn
      (mem_Ici.2 (upperJRatio_nonneg p μ f g)) (mem_Ici.2 (lowerJRatio_nonneg p μ f g)) hratio
    have hT_nn : 0 ≤ lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ :=
      div_nonneg lpNorm_nonneg lpNorm_nonneg
    have hden_pos :
        0 < 1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p := by
      positivity
    exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) hden_pos.le) 1
  exact ⟨hratio, hJ⟩

/-- **Eq. (2.6) (Remark 2.4).** For `1 < p` and nonnegative `f, g ∈ Lᵖ(μ)` with
`0 < ‖g‖_p` and `‖f‖_p ≤ ‖g‖_p`,
`|upperJ p μ f g - lowerJ p μ f g| ≤ p 2^{p - 1} |upperJRatio p μ f g - lowerJRatio p μ f g|`. -/
theorem abs_upperJ_sub_lowerJ_le_error {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0)
    (hfg_norm : lpNorm f (ENNReal.ofReal p) μ ≤ lpNorm g (ENNReal.ofReal p) μ) :
    |upperJ p μ f g - lowerJ p μ f g| ≤
      p * 2 ^ (p - 1) * |upperJRatio p μ f g - lowerJRatio p μ f g| := by
  have hg_pos : 0 < lpNorm g (ENNReal.ofReal p) μ := lt_of_le_of_ne lpNorm_nonneg hg_ne.symm
  have hT_le_one : lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ ≤ 1 :=
    (div_le_one hg_pos).2 hfg_norm
  have h_up_le : upperJRatio p μ f g ≤ 1 :=
    (upperJRatio_le_lpNorm_div hp hf hg hf_nn hg_nn hg_ne).trans hT_le_one
  have h_low_le : lowerJRatio p μ f g ≤ 1 := by
    rcases le_or_gt 2 p with hp2 | hp2
    · exact (lowerJRatio_le_upperJRatio_of_two_le hp2 hf hg hf_nn hg_nn hg_ne).1.trans h_up_le
    · have hhold := lpNorm_one_mul_rpow_sub_one_le hp hf_nn hg_nn hf hg
      have h_lnum := lpNorm_one_mul_rpow_sub_one_eq_integral hp hf hg hf_nn hg_nn
      have hgp_pos : 0 < lpNorm g (ENNReal.ofReal p) μ ^ p := Real.rpow_pos_of_pos hg_pos _
      rw [lowerJRatio_def, h_lnum, div_le_one hgp_pos]
      calc
        ∫ x, f x * g x ^ (p - 1) ∂μ
            ≤ lpNorm f (ENNReal.ofReal p) μ * lpNorm g (ENNReal.ofReal p) μ ^ (p - 1) := hhold
        _ ≤ lpNorm g (ENNReal.ofReal p) μ * lpNorm g (ENNReal.ofReal p) μ ^ (p - 1) :=
              mul_le_mul_of_nonneg_right hfg_norm (Real.rpow_nonneg hg_pos.le _)
        _ = lpNorm g (ENNReal.ofReal p) μ ^ p := by
              conv_lhs => lhs; rw [← Real.rpow_one (lpNorm g (ENNReal.ofReal p) μ)]
              rw [← Real.rpow_add hg_pos, add_sub_cancel]
  exact (abs_upperJ_sub_lowerJ_le p μ f g).trans
    (abs_rpow_add_one_sub_rpow_sub_le hp
      ⟨lowerJRatio_nonneg p μ f g, h_low_le⟩ ⟨upperJRatio_nonneg p μ f g, h_up_le⟩)

end Remark24Quant

end Papers.arxiv_2601_21594
