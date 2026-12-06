module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Manzur, Waleed Noor, "A Hardy-space
   operator acting on $\zeta$-zeros", arXiv:2610.03568, https://arxiv.org/abs/2610.03568v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Papers.arxiv_2610_03568.ZetaGrowthUnderRH
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.NumberTheory.LSeries.SmoothedSum

/-!
# Smoothed Dirichlet Polynomial Approximation to $1/\zeta(s)$ under RH

This module establishes `exists_dirichlet_approx_invZeta`, constructing finite smoothed Möbius
Dirichlet polynomials approximating $1/\zeta(1/2 + \delta + i y)$ uniformly with subpolynomial
weight $(|y| + 6)^{1/16}$ on vertical lines $0 < \delta < 1/4$ assuming `RiemannHypothesis`, via
Mellin inversion (`hasSum_mellinInv_Gamma_mul_LSeries`) and the Lindelöf-type bound
`exists_norm_invZeta_subpoly`.

## Source correspondence

- `main.tex` (Section 1, Equation (A) density step): auxiliary
  smoothed Dirichlet approximation used in the forward Nyman–Beurling–Báez-Duarte proof.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2610_03568

private lemma gamma_strip_bound_pow4 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∃ G₁ : ℝ, 0 < G₁ ∧ ∀ σ ∈ Set.Icc (-δ / 2) 2, ∀ t : ℝ, 1 ≤ |t| →
      ‖Gamma ((σ : ℂ) + (t : ℂ) * I)‖ ≤ G₁ / |t| ^ 4 := by
  have hΓ_cont : ContinuousOn Real.Gamma (Set.Icc (-δ / 2 + (4 : ℝ)) (2 + (4 : ℝ))) :=
    fun x hx ↦ (Real.differentiableAt_Gamma fun k _ ↦ by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith [hx.1]).continuousAt.continuousWithinAt
  obtain ⟨G₀, hG₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hΓ_cont
  refine ⟨max 1 G₀, by positivity, fun σ hσ t ht ↦ ?_⟩
  have hre_pos : 0 < ((σ : ℂ) + (t : ℂ) * I).re + (4 : ℝ) := by
    simp; linarith [hσ.1]
  have hprod := Complex.norm_Gamma_mul_prod_norm_le (s := (σ : ℂ) + (t : ℂ) * I) (n := 4) hre_pos
  have hpow_le : |t| ^ 4 ≤ ∏ k ∈ Finset.range 4, ‖(σ : ℂ) + (t : ℂ) * I + (k : ℂ)‖ := by
    calc |t| ^ 4 = ∏ _ ∈ Finset.range 4, |t| := by simp
      _ ≤ ∏ k ∈ Finset.range 4, ‖(σ : ℂ) + (t : ℂ) * I + (k : ℂ)‖ := by
          gcongr with k _
          simpa using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I + (k : ℂ))
  have hΓ_le : Real.Gamma (((σ : ℂ) + (t : ℂ) * I).re + (4 : ℝ)) ≤ max 1 G₀ :=
    (le_abs_self _).trans ((hG₀ _ ⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩).trans
      (le_max_right 1 G₀))
  rw [le_div_iff₀ (pow_pos (by linarith) 4)]
  calc ‖Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * |t| ^ 4
      ≤ ‖Gamma ((σ : ℂ) + (t : ℂ) * I)‖ *
          ∏ k ∈ Finset.range 4, ‖(σ : ℂ) + (t : ℂ) * I + (k : ℂ)‖ := by gcongr
    _ ≤ max 1 G₀ := hprod.trans hΓ_le

private lemma gamma_vertical_two_integrable : Complex.VerticalIntegrable Gamma 2 := by
  obtain ⟨G₃, hG₃⟩ := Complex.exists_norm_Gamma_le_mul_inv_one_add_sq_pow
    (σ := 2) (fun n h ↦ by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) 1
  refine (integrable_inv_one_add_sq.const_mul G₃).mono' ?_
    (ae_of_all _ fun t ↦ by simpa using hG₃ t)
  have hcont_G : Continuous fun t : ℝ ↦ Gamma ((2 : ℂ) + (t : ℂ) * I) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    refine ContinuousAt.comp (g := Gamma) (f := fun u : ℝ ↦ (2 : ℂ) + (u : ℂ) * I)
      (Complex.differentiableAt_Gamma _ fun k h ↦ ?_).continuousAt (by fun_prop)
    have hre := congrArg Complex.re h
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    simp at hre
    linarith
  exact hcont_G.aestronglyMeasurable

private lemma phi_vertical_bounds (hRH : RiemannHypothesis) {δ C G₁ G₂ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hC : 0 < C) (hG₁ : 0 < G₁)
    (hinv : ∀ z : ℂ, 1 / 2 + δ / 2 ≤ z.re → z.re ≤ 3 →
      ‖invZeta z‖ ≤ C * (|z.im| + 6) ^ (1 / 16 : ℝ))
    (hΓ_strip : ∀ σ ∈ Set.Icc (-δ / 2) 2, ∀ t : ℝ, 1 ≤ |t| →
      ‖Gamma ((σ : ℂ) + (t : ℂ) * I)‖ ≤ G₁ / |t| ^ 4)
    (hG₂ : ∀ t : ℝ, ‖Gamma ((-δ / 2 : ℝ) + (t : ℂ) * I)‖ ≤ G₂ * ((1 + t ^ 2) ^ 3)⁻¹)
    (y : ℝ) :
    let s : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + (y : ℂ) * I
    let φ : ℂ → ℂ := fun w ↦ Gamma (w + 1) * dslope (fun u ↦ invZeta (s + u)) 0 w
    let B₁ : ℝ := (3 * C) * max 1 G₂
    (∀ w : ℂ, w ≠ 0 → φ w = Gamma w * (invZeta (s + w) - invZeta s)) ∧
      DifferentiableOn ℂ φ {w : ℂ | -3 * δ / 4 < w.re ∧ w.re < 5 / 2} ∧
      (∀ σ ∈ Set.Icc (-δ / 2) 2, ∀ t : ℝ, 1 ≤ |t| →
        ‖φ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ G₁ * (4 * C * (|y| + 6) ^ (1 / 16 : ℝ)) / |t| ^ 3) ∧
      Complex.VerticalIntegrable φ (-δ / 2) ∧
      Complex.VerticalIntegrable φ 2 ∧
      ∀ t : ℝ, ‖φ ((-δ / 2 : ℝ) + (t : ℂ) * I)‖ ≤
        (|y| + 6) ^ (1 / 16 : ℝ) * B₁ * (1 + t ^ 2)⁻¹ := by
  intro s φ B₁
  have hφ_eq : ∀ w : ℂ, w ≠ 0 → φ w = Gamma w * (invZeta (s + w) - invZeta s) := fun w hw ↦ by
    simp only [φ, dslope_of_ne _ hw, slope_def_field, add_zero, Complex.Gamma_add_one w hw]
    field_simp [hw]; ring
  have hφ_diff : DifferentiableOn ℂ φ {w : ℂ | -3 * δ / 4 < w.re ∧ w.re < 5 / 2} := by
    have hstrip_nhds : {w : ℂ | -3 * δ / 4 < w.re ∧ w.re < 5 / 2} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const) |>.mem_nhds
        ⟨by simp; linarith, by simp⟩
    have hinv_d : DifferentiableOn ℂ (fun u ↦ invZeta (s + u))
        {w : ℂ | -3 * δ / 4 < w.re ∧ w.re < 5 / 2} :=
      (differentiableOn_invZeta hRH).comp
        (differentiable_const s |>.add differentiable_id).differentiableOn
        fun w hw ↦ by simp [s]; linarith [hw.1]
    refine DifferentiableOn.mul (fun w hw ↦ ?_)
      ((Complex.differentiableOn_dslope hstrip_nhds).mpr hinv_d)
    refine ((Complex.differentiableAt_Gamma (w + 1) fun k h ↦ ?_).comp w
      (differentiableAt_id.add_const 1)).differentiableWithinAt
    have hre : ((w + 1).re : ℝ) = -(k : ℝ) := by simpa using congrArg Complex.re h
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp at hre
    linarith [hw.1]
  have hφ_bound : ∀ σ ∈ Set.Icc (-δ / 2) 2, ∀ t : ℝ, 1 ≤ |t| →
      ‖φ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ G₁ * (4 * C * (|y| + 6) ^ (1 / 16 : ℝ)) / |t| ^ 3 := by
    intro σ hσ t ht1
    have hw_ne : ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := fun h ↦ by
      have him : t = 0 := by simpa using congrArg Complex.im h
      rw [him, abs_zero] at ht1; linarith
    have hΓ := hΓ_strip σ hσ t ht1
    have hinv1 := hinv (s + ((σ : ℂ) + (t : ℂ) * I)) (by simp [s]; linarith [hσ.1])
      (by simp [s]; linarith [hσ.2])
    have hinv0 := hinv s (by simp [s]; linarith) (by simp [s]; linarith)
    have him_le : |(s + ((σ : ℂ) + (t : ℂ) * I)).im| + 6 ≤ (|y| + 6) * (2 * |t|) := by
      have : (s + ((σ : ℂ) + (t : ℂ) * I)).im = y + t := by simp [s]
      rw [this]
      have habs : |y + t| ≤ |y| + |t| := abs_add_le y t
      nlinarith [abs_nonneg y, ht1]
    have him_pow : (|(s + ((σ : ℂ) + (t : ℂ) * I)).im| + 6) ^ (1 / 16 : ℝ) ≤
        (|y| + 6) ^ (1 / 16 : ℝ) * (2 * |t|) := by
      have h2t_ge1 : 1 ≤ 2 * |t| := by linarith
      have ht_pow : (2 * |t|) ^ (1 / 16 : ℝ) ≤ 2 * |t| := by
        calc (2 * |t|) ^ (1 / 16 : ℝ) ≤ (2 * |t|) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2t_ge1 (by norm_num)
          _ = 2 * |t| := Real.rpow_one _
      calc (|(s + ((σ : ℂ) + (t : ℂ) * I)).im| + 6) ^ (1 / 16 : ℝ)
          ≤ ((|y| + 6) * (2 * |t|)) ^ (1 / 16 : ℝ) :=
            Real.rpow_le_rpow (by positivity) him_le (by norm_num)
        _ = (|y| + 6) ^ (1 / 16 : ℝ) * (2 * |t|) ^ (1 / 16 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (|y| + 6) ^ (1 / 16 : ℝ) * (2 * |t|) := by gcongr
    have hnum : ‖invZeta (s + ((σ : ℂ) + (t : ℂ) * I)) - invZeta s‖ ≤
        4 * C * (|y| + 6) ^ (1 / 16 : ℝ) * |t| := by
      have hs_im : |s.im| = |y| := by simp [s]
      rw [hs_im] at hinv0
      have h0_le : C * (|y| + 6) ^ (1 / 16 : ℝ) ≤ 2 * C * ((|y| + 6) ^ (1 / 16 : ℝ) * |t|) := by
        have hpos : 0 ≤ C * (|y| + 6) ^ (1 / 16 : ℝ) := by positivity
        nlinarith
      calc ‖invZeta (s + ((σ : ℂ) + (t : ℂ) * I)) - invZeta s‖
          ≤ ‖invZeta (s + ((σ : ℂ) + (t : ℂ) * I))‖ + ‖invZeta s‖ := norm_sub_le _ _
        _ ≤ C * ((|y| + 6) ^ (1 / 16 : ℝ) * (2 * |t|)) +
              2 * C * ((|y| + 6) ^ (1 / 16 : ℝ) * |t|) :=
            add_le_add (hinv1.trans (mul_le_mul_of_nonneg_left him_pow (by positivity)))
              (hinv0.trans h0_le)
        _ = 4 * C * (|y| + 6) ^ (1 / 16 : ℝ) * |t| := by ring
    rw [hφ_eq _ hw_ne, norm_mul]
    have hpow_split : |t| ^ 4 = |t| * |t| ^ 3 := by ring
    have ht_pos : 0 < |t| := by linarith
    calc ‖Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * ‖invZeta (s + ((σ : ℂ) + (t : ℂ) * I)) - invZeta s‖
        ≤ (G₁ / |t| ^ 4) * (4 * C * (|y| + 6) ^ (1 / 16 : ℝ) * |t|) := by gcongr
      _ = G₁ * (4 * C * (|y| + 6) ^ (1 / 16 : ℝ)) / |t| ^ 3 := by
          rw [hpow_split]; field_simp [ht_pos.ne', (pow_pos ht_pos 3).ne']
  have hφ_neg_bound : ∀ t : ℝ,
      ‖φ ((-δ / 2 : ℝ) + (t : ℂ) * I)‖ ≤ (|y| + 6) ^ (1 / 16 : ℝ) * B₁ * (1 + t ^ 2)⁻¹ := by
    intro t
    let w : ℂ := (-δ / 2 : ℝ) + (t : ℂ) * I
    have hw_ne : w ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [w] at this; linarith
    have hinv1 := hinv (s + w) (by simp [s, w]; linarith) (by simp [s, w]; linarith)
    have hinv0 := hinv s (by simp [s]; linarith) (by simp [s]; linarith)
    have him_le : |(s + w).im| + 6 ≤ (|y| + 6) * (2 * (1 + t ^ 2)) := by
      have : (s + w).im = y + t := by simp [s, w]
      rw [this]; nlinarith [abs_add_le y t, abs_nonneg y, sq_abs t, sq_nonneg (|t| - 1)]
    have him_pow : (|(s + w).im| + 6) ^ (1 / 16 : ℝ) ≤
        (|y| + 6) ^ (1 / 16 : ℝ) * (2 * (1 + t ^ 2)) := by
      have h2t_ge1 : 1 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg t]
      have h2t_pow : (2 * (1 + t ^ 2)) ^ (1 / 16 : ℝ) ≤ 2 * (1 + t ^ 2) := by
        calc (2 * (1 + t ^ 2)) ^ (1 / 16 : ℝ) ≤ (2 * (1 + t ^ 2)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2t_ge1 (by norm_num)
          _ = 2 * (1 + t ^ 2) := Real.rpow_one _
      calc (|(s + w).im| + 6) ^ (1 / 16 : ℝ)
          ≤ ((|y| + 6) * (2 * (1 + t ^ 2))) ^ (1 / 16 : ℝ) :=
            Real.rpow_le_rpow (by positivity) him_le (by norm_num)
        _ = (|y| + 6) ^ (1 / 16 : ℝ) * (2 * (1 + t ^ 2)) ^ (1 / 16 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (|y| + 6) ^ (1 / 16 : ℝ) * (2 * (1 + t ^ 2)) := by gcongr
    have hnum : ‖invZeta (s + w) - invZeta s‖ ≤
        (|y| + 6) ^ (1 / 16 : ℝ) * (3 * C) * (1 + t ^ 2) := by
      have hs_im : |s.im| = |y| := by simp [s]
      rw [hs_im] at hinv0
      have h1t_ge1 : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
      have h0_le : C * (|y| + 6) ^ (1 / 16 : ℝ) ≤
          C * ((|y| + 6) ^ (1 / 16 : ℝ) * (1 + t ^ 2)) := by
        have hpos : 0 ≤ C * (|y| + 6) ^ (1 / 16 : ℝ) := by positivity
        nlinarith
      calc ‖invZeta (s + w) - invZeta s‖ ≤ ‖invZeta (s + w)‖ + ‖invZeta s‖ := norm_sub_le _ _
        _ ≤ C * ((|y| + 6) ^ (1 / 16 : ℝ) * (2 * (1 + t ^ 2))) +
              C * ((|y| + 6) ^ (1 / 16 : ℝ) * (1 + t ^ 2)) :=
            add_le_add (hinv1.trans (mul_le_mul_of_nonneg_left him_pow (by positivity)))
              (hinv0.trans h0_le)
        _ = (|y| + 6) ^ (1 / 16 : ℝ) * (3 * C) * (1 + t ^ 2) := by ring
    have hpow_div : (1 + t ^ 2) * ((1 + t ^ 2) ^ 3)⁻¹ ≤ (1 + t ^ 2)⁻¹ := by
      have hpos1 : 0 < 1 + t ^ 2 := by positivity
      have hpow2 : (1 + t ^ 2) ^ 3 = (1 + t ^ 2) * (1 + t ^ 2) * (1 + t ^ 2) := by ring
      rw [hpow2, mul_inv, mul_inv, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ hpos1.ne', one_mul]
      exact mul_le_of_le_one_left (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [sq_nonneg t]))
    rw [hφ_eq _ hw_ne, norm_mul]
    have hG2_le : G₂ ≤ max 1 G₂ := le_max_right 1 G₂
    calc ‖Gamma w‖ * ‖invZeta (s + w) - invZeta s‖
        ≤ (G₂ * ((1 + t ^ 2) ^ 3)⁻¹) *
            ((|y| + 6) ^ (1 / 16 : ℝ) * (3 * C) * (1 + t ^ 2)) :=
          mul_le_mul (hG₂ t) hnum (norm_nonneg _) ((norm_nonneg _).trans (hG₂ t))
      _ ≤ (max 1 G₂ * ((1 + t ^ 2) ^ 3)⁻¹) *
            ((|y| + 6) ^ (1 / 16 : ℝ) * (3 * C) * (1 + t ^ 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hG2_le (by positivity)) (by positivity)
      _ = (|y| + 6) ^ (1 / 16 : ℝ) * B₁ * ((1 + t ^ 2) * ((1 + t ^ 2) ^ 3)⁻¹) := by
          dsimp [B₁]; ring
      _ ≤ (|y| + 6) ^ (1 / 16 : ℝ) * B₁ * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hpow_div (by positivity)
  have hint_neg : Complex.VerticalIntegrable φ (-δ / 2) :=
    (integrable_inv_one_add_sq.const_mul ((|y| + 6) ^ (1 / 16 : ℝ) * B₁)).mono'
      ((hφ_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
        simp; constructor <;> linarith).aestronglyMeasurable)
      (ae_of_all _ hφ_neg_bound)
  have hint_two : Complex.VerticalIntegrable φ 2 := by
    have hcont : Continuous fun t : ℝ ↦ φ ((2 : ℂ) + (t : ℂ) * I) :=
      hφ_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by simp; constructor <;> linarith
    obtain ⟨M₂, hM₂'⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    let A₂ : ℝ := 2 * max 1 M₂ + 2 * (G₁ * (4 * C * (|y| + 6) ^ (1 / 16 : ℝ)))
    refine (integrable_inv_one_add_sq.const_mul A₂).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    by_cases ht1 : |t| ≤ 1
    · have h1t : 1 / 2 ≤ (1 + t ^ 2)⁻¹ := by
        rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
        nlinarith [sq_abs t, abs_nonneg t]
      have hA2 : 2 * max 1 M₂ ≤ A₂ := by
        have hpos : 0 ≤ 2 * (G₁ * (4 * C * (|y| + 6) ^ (1 / 16 : ℝ))) := by positivity
        dsimp [A₂]; linarith
      calc ‖φ ((2 : ℂ) + (t : ℂ) * I)‖ ≤ M₂ := hM₂' t (abs_le.mp ht1)
        _ ≤ max 1 M₂ := le_max_right 1 M₂
        _ = (2 * max 1 M₂) * (1 / 2) := by ring
        _ ≤ (2 * max 1 M₂) * (1 + t ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left h1t (by positivity)
        _ ≤ A₂ * (1 + t ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hA2 (by positivity)
    · push Not at ht1
      have h3 : 1 + t ^ 2 ≤ 2 * |t| ^ 3 := by
        have : |t| ^ 2 ≤ |t| ^ 3 := by nlinarith [sq_nonneg |t|]
        nlinarith [sq_abs t]
      have hinv3 : (1 : ℝ) / |t| ^ 3 ≤ 2 * (1 + t ^ 2)⁻¹ := by
        rw [inv_eq_one_div, ← mul_div_assoc, mul_one,
          div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc ‖φ ((2 : ℂ) + (t : ℂ) * I)‖ ≤
              G₁ * (4 * C * (|y| + 6) ^ (1 / 16 : ℝ)) / |t| ^ 3 :=
            hφ_bound 2 ⟨by linarith, le_rfl⟩ t ht1.le
        _ = G₁ * (4 * C * (|y| + 6) ^ (1 / 16 : ℝ)) * (1 / |t| ^ 3) := by ring
        _ ≤ G₁ * (4 * C * (|y| + 6) ^ (1 / 16 : ℝ)) * (2 * (1 + t ^ 2)⁻¹) := by gcongr
        _ = (2 * (G₁ * (4 * C * (|y| + 6) ^ (1 / 16 : ℝ)))) * (1 + t ^ 2)⁻¹ := by ring
        _ ≤ A₂ * (1 + t ^ 2)⁻¹ := by
            gcongr; dsimp [A₂]; linarith [le_max_left (1 : ℝ) M₂]
  exact ⟨hφ_eq, hφ_diff, hφ_bound, hint_neg, hint_two, hφ_neg_bound⟩

private lemma mellin_invZeta_shift_bound (hRH : RiemannHypothesis) {δ C G₁ G₂ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hC : 0 < C) (hG₁ : 0 < G₁)
    (hinv : ∀ z : ℂ, 1 / 2 + δ / 2 ≤ z.re → z.re ≤ 3 →
      ‖invZeta z‖ ≤ C * (|z.im| + 6) ^ (1 / 16 : ℝ))
    (hΓ_strip : ∀ σ ∈ Set.Icc (-δ / 2) 2, ∀ t : ℝ, 1 ≤ |t| →
      ‖Gamma ((σ : ℂ) + (t : ℂ) * I)‖ ≤ G₁ / |t| ^ 4)
    (hG₂ : ∀ t : ℝ, ‖Gamma ((-δ / 2 : ℝ) + (t : ℂ) * I)‖ ≤ G₂ * ((1 + t ^ 2) ^ 3)⁻¹)
    {X : ℝ} (hX_pos : 0 < X) (y : ℝ) :
    let s : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + (y : ℂ) * I
    let f : ℕ → ℂ := fun n ↦ (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)
    let B₁ : ℝ := (3 * C) * max 1 G₂
    let I_bound : ℝ := (2 * Real.pi)⁻¹ * (B₁ * Real.pi)
    ‖mellinInv 2 (fun w ↦ Gamma w * LSeries f w) (1 / X) -
      invZeta s * Real.exp (-(1 / X))‖ ≤
      I_bound * X ^ (-δ / 2) * (|y| + 6) ^ (1 / 16 : ℝ) := by
  intro s f B₁ I_bound
  let ψ : ℂ → ℂ := dslope (fun u ↦ invZeta (s + u)) 0
  let φ : ℂ → ℂ := fun w ↦ Gamma (w + 1) * ψ w
  obtain ⟨hφ_eq, hφ_diff, hφ_bound, hint_neg, hint_two, hφ_neg_bound⟩ :=
    phi_vertical_bounds hRH hδ0 hδ1 hC hG₁ hinv hΓ_strip hG₂ y
  have hLs : ∀ w : ℂ, w.re = 2 → Gamma w * LSeries f w = Gamma w * invZeta (s + w) := by
    intro w hw
    have hre1 : 1 < (s + w).re := by simp [s, hw]; linarith
    have hne1 : s + w ≠ 1 := fun h ↦ by simp [h] at hre1
    have hLeq : LSeries f w = LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) (s + w) := by
      rw [LSeries_def₀ (by simp [f]), LSeries_def₀ (by simp)]
      refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [f]
      · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        simp only [f]; rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne,
          Complex.cpow_def_of_ne_zero hn_ne, div_eq_mul_inv, div_eq_mul_inv, ← Complex.exp_neg,
          ← Complex.exp_neg, mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hinv_zeta : LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) (s + w) =
        (riemannZeta (s + w))⁻¹ := by
      have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hre1
      have hL1 : LSeries (fun n ↦ (ArithmeticFunction.zeta n : ℂ)) (s + w) =
          riemannZeta (s + w) := by
        rw [← LSeries_one_eq_riemannZeta hre1]
        exact LSeries_congr (s := s + w) fun hn ↦ by simp [ArithmeticFunction.zeta_apply, hn]
      rw [hL1] at hmul
      exact eq_inv_of_mul_eq_one_right hmul
    rw [hLeq, hinv_zeta, invZeta_of_ne_one hne1]
  have hshift : mellinInv 2 φ (1 / X) = mellinInv (-δ / 2) φ (1 / X) := by
    refine MeasureTheory.mellinInv_eq_of_differentiableOn_strip
      ⟨by linarith, by norm_num⟩ ⟨by linarith, by linarith⟩ (one_div_pos.mpr hX_pos)
      hφ_diff hint_two hint_neg fun ε' hε' ↦ ?_
    obtain ⟨T₁, hT₁⟩ := exists_nat_gt (max 2 (G₁ * (4 * C * (|y| + 6) ^ (1 / 16 : ℝ)) / ε' + 1))
    refine ⟨(T₁ : ℝ), fun t ht σ hσ ↦ ?_⟩
    rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hσ
    have ht1 : 1 ≤ |t| := by have : (2 : ℝ) ≤ T₁ := (le_max_left 2 _).trans hT₁.le; linarith
    have ht3 : |t| ≤ |t| ^ 3 := by nlinarith [sq_nonneg |t|]
    have hb := hφ_bound σ hσ t ht1
    have hT1_lt : G₁ * (4 * C * (|y| + 6) ^ (1 / 16 : ℝ)) / ε' < |t| := by
      have := (le_max_right 2 _).trans_lt (hT₁.trans_le ht); linarith
    calc ‖φ ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          G₁ * (4 * C * (|y| + 6) ^ (1 / 16 : ℝ)) / |t| ^ 3 := hb
      _ ≤ G₁ * (4 * C * (|y| + 6) ^ (1 / 16 : ℝ)) / |t| :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) ht3
      _ ≤ ε' := (div_le_iff₀ (by linarith)).mpr (by nlinarith [(div_lt_iff₀ hε').mp hT1_lt])
  have hmellin_split : mellinInv 2 (fun w ↦ Gamma w * LSeries f w) (1 / X) =
      mellinInv (-δ / 2) φ (1 / X) + invZeta s * Real.exp (-(1 / X)) := by
    rw [← hshift, ← Complex.mellinInv_Gamma (by norm_num : (0 : ℝ) < 2) (one_div_pos.mpr hX_pos)]
    simp only [mellinInv, Complex.real_smul, smul_eq_mul]
    have hcomb :
        (∫ t : ℝ, ((1 / X : ℝ) : ℂ) ^ (-(((2 : ℝ) : ℂ) + (t : ℂ) * I)) *
            φ (((2 : ℝ) : ℂ) + (t : ℂ) * I)) +
          invZeta s * ∫ t : ℝ,
            ((1 / X : ℝ) : ℂ) ^ (-(((2 : ℝ) : ℂ) + (t : ℂ) * I)) *
              Gamma (((2 : ℝ) : ℂ) + (t : ℂ) * I) =
          ∫ t : ℝ, ((1 / X : ℝ) : ℂ) ^ (-(((2 : ℝ) : ℂ) + (t : ℂ) * I)) *
            (φ (((2 : ℝ) : ℂ) + (t : ℂ) * I) +
              invZeta s * Gamma (((2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
      rw [← integral_const_mul]
      have hadd := integral_add (hint_two.integrable_cpow_smul (one_div_pos.mpr hX_pos))
        ((gamma_vertical_two_integrable.integrable_cpow_smul (one_div_pos.mpr hX_pos)).const_mul
          (invZeta s))
      simp only [smul_eq_mul] at hadd
      refine hadd.symm.trans (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
      change ((1 / X : ℝ) : ℂ) ^ (-(((2 : ℝ) : ℂ) + (t : ℂ) * I)) *
            φ (((2 : ℝ) : ℂ) + (t : ℂ) * I) +
          invZeta s * (((1 / X : ℝ) : ℂ) ^ (-(((2 : ℝ) : ℂ) + (t : ℂ) * I)) *
            Gamma (((2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        ((1 / X : ℝ) : ℂ) ^ (-(((2 : ℝ) : ℂ) + (t : ℂ) * I)) *
          (φ (((2 : ℝ) : ℂ) + (t : ℂ) * I) +
            invZeta s * Gamma (((2 : ℝ) : ℂ) + (t : ℂ) * I))
      rw [mul_left_comm (invZeta s), ← mul_add]
    rw [mul_left_comm (invZeta s) ((1 / (2 * Real.pi) : ℝ) : ℂ), ← mul_add, hcomb]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hw_ne : (((2 : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    have hL2 := hLs (((2 : ℝ) : ℂ) + (t : ℂ) * I) (by simp)
    have hφ2 := hφ_eq (((2 : ℝ) : ℂ) + (t : ℂ) * I) hw_ne
    linear_combination ((1 / X : ℝ) : ℂ) ^ (-(((2 : ℝ) : ℂ) + (t : ℂ) * I)) * (hL2 - hφ2)
  rw [hmellin_split, add_sub_cancel_right]
  have hle := MeasureTheory.norm_mellinInv_le (-δ / 2) φ (one_div_pos.mpr hX_pos)
  have hint_le : ∫ t : ℝ, ‖φ ((-δ / 2 : ℝ) + (t : ℂ) * I)‖ ≤
      (|y| + 6) ^ (1 / 16 : ℝ) * B₁ * Real.pi := by
    calc ∫ t : ℝ, ‖φ ((-δ / 2 : ℝ) + (t : ℂ) * I)‖
        ≤ ∫ t : ℝ, (|y| + 6) ^ (1 / 16 : ℝ) * B₁ * (1 + t ^ 2)⁻¹ :=
          integral_mono hint_neg.norm (integrable_inv_one_add_sq.const_mul _) hφ_neg_bound
      _ = (|y| + 6) ^ (1 / 16 : ℝ) * B₁ * Real.pi := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hneg_half : -δ / 2 = -(δ / 2) := by ring
  have hpow_X : (1 / X) ^ (-(-δ / 2)) = X ^ (-δ / 2) := by
    rw [show -(-δ / 2) = δ / 2 by ring, one_div, Real.inv_rpow hX_pos.le,
      hneg_half, Real.rpow_neg hX_pos.le]
  calc ‖mellinInv (-δ / 2) φ (1 / X)‖
      ≤ (2 * Real.pi)⁻¹ * (1 / X) ^ (-(-δ / 2)) *
          ∫ t : ℝ, ‖φ ((-δ / 2 : ℝ) + (t : ℂ) * I)‖ := hle
    _ ≤ (2 * Real.pi)⁻¹ * X ^ (-δ / 2) * ((|y| + 6) ^ (1 / 16 : ℝ) * B₁ * Real.pi) := by
        rw [hpow_X]; gcongr
    _ = I_bound * X ^ (-δ / 2) * (|y| + 6) ^ (1 / 16 : ℝ) := by dsimp [I_bound]; ring

/-- Under `RiemannHypothesis`, for every $0 < \delta < 1/4$ and $\varepsilon > 0$, there is a
finite Dirichlet polynomial $\sum_{m=1}^M d_m m^{-1/2 - i y}$ approximating
$1/\zeta(1/2 + \delta + i y)$ within $\varepsilon (|y| + 6)^{1/16}$ for all $y \in \mathbb{R}$. -/
theorem exists_dirichlet_approx_invZeta (hRH : RiemannHypothesis) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hε : 0 < ε) :
    ∃ (M : ℕ) (d : ℕ → ℂ), 1 ≤ M ∧ ∀ y : ℝ,
      ‖(∑ m ∈ Finset.Icc 1 M, d m * (m : ℂ) ^ (-(1 / 2 : ℂ) - (y : ℂ) * I)) -
        invZeta (((1 / 2 + δ : ℝ) : ℂ) + (y : ℂ) * I)‖ < ε * (|y| + 6) ^ (1 / 16 : ℝ) := by
  obtain ⟨C, hC, hinv⟩ :=
    exists_norm_invZeta_subpoly hRH (by linarith : 0 < δ / 2) (by linarith : δ / 2 < 1 / 4)
  obtain ⟨G₁, hG₁, hΓ_strip⟩ := gamma_strip_bound_pow4 hδ0 hδ1
  obtain ⟨G₂, hG₂⟩ := Complex.exists_norm_Gamma_le_mul_inv_one_add_sq_pow
    (σ := -δ / 2) (fun n h ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp at h; linarith
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
        linarith) 3
  let B₁ : ℝ := (3 * C) * max 1 G₂
  let I_bound : ℝ := (2 * Real.pi)⁻¹ * (B₁ * Real.pi)
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt (max 1 ((I_bound / (ε / 3)) ^ (2 / δ) + C / (ε / 3) + 2))
  let X : ℝ := max 1 (X₀ : ℝ)
  have hX_pos : 0 < X := by linarith [le_max_left (1 : ℝ) (X₀ : ℝ)]
  have hsum_exp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 + δ)) * Real.exp (-(n : ℝ) / X)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity : 0 < 1 / X)))).mul_left 1)
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Nat.cast_zero, Real.zero_rpow (by linarith only [hδ0] : -(1 / 2 + δ) ≠ 0), zero_mul]
      positivity
    · have hrp := Real.rpow_le_one_of_one_le_of_nonpos
        (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)) (by linarith : -(1 / 2 + δ) ≤ 0)
      rw [one_mul, ← Real.exp_nat_mul]
      calc (n : ℝ) ^ (-(1 / 2 + δ)) * Real.exp (-(n : ℝ) / X)
          ≤ 1 * Real.exp (-(n : ℝ) / X) := by gcongr
        _ = Real.exp ((n : ℝ) * -(1 / X)) := by ring_nf
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hsum_exp.tendsto_sum_tsum_nat.eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3)))
  obtain ⟨M, hM⟩ := exists_gt (max 1 M₀)
  let d : ℕ → ℂ := fun m ↦ (ArithmeticFunction.moebius m : ℂ) *
    (((m : ℝ) ^ (-δ) : ℝ) : ℂ) * (Real.exp (-(m : ℝ) / X) : ℂ)
  refine ⟨M, d, (le_max_left 1 M₀).trans hM.le, fun y ↦ ?_⟩
  let s : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + (y : ℂ) * I
  let f : ℕ → ℂ := fun n ↦ (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)
  have hf_sum : LSeriesSummable f 2 := by
    refine (ArithmeticFunction.LSeriesSummable_moebius_iff (s := s + 2).mpr
      (by simp [s]; linarith)).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f]
    · simp only [f, LSeries.term_of_ne_zero hn]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne,
        Complex.cpow_def_of_ne_zero hn_ne, div_eq_mul_inv, div_eq_mul_inv, ← Complex.exp_neg,
        ← Complex.exp_neg, mul_assoc, ← Complex.exp_add]
      congr 2; ring
  have hhas := TauCeti.LSeries.hasSum_mellinInv_Gamma_mul_LSeries
    (by simp [f] : f 0 = 0) (by norm_num : (0 : ℝ) < 2) hf_sum (one_div_pos.mpr hX_pos)
  have herr1 : ‖mellinInv 2 (fun w ↦ Gamma w * LSeries f w) (1 / X) -
      invZeta s * Real.exp (-(1 / X))‖ < (ε / 3) * (|y| + 6) ^ (1 / 16 : ℝ) := by
    have hshift_le := mellin_invZeta_shift_bound hRH hδ0 hδ1 hC hG₁ hinv hΓ_strip hG₂ hX_pos y
    have hX_lt : (I_bound / (ε / 3)) ^ (2 / δ) < X :=
      lt_of_lt_of_le
        (by
          have hmax := le_max_right (1 : ℝ) ((I_bound / (ε / 3)) ^ (2 / δ) + C / (ε / 3) + 2)
          have hC0 : 0 ≤ C / (ε / 3) := by positivity
          linarith only [hX₀, hmax, hC0])
        (le_max_of_le_right hX₀.le)
    have hX_rpow : I_bound * X ^ (-δ / 2) < ε / 3 := by
      have h1 : I_bound / (ε / 3) < X ^ (δ / 2) := by
        have := Real.rpow_lt_rpow (by positivity) hX_lt (by positivity : 0 < δ / 2)
        rwa [← Real.rpow_mul (by positivity : 0 ≤ I_bound / (ε / 3)),
          show (2 / δ) * (δ / 2) = 1 by field_simp [hδ0.ne'], Real.rpow_one] at this
      rw [show -δ / 2 = -(δ / 2) by ring, Real.rpow_neg hX_pos.le, ← div_eq_mul_inv,
        div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ (by positivity : 0 < ε / 3)).mp h1; linarith
    have hp6 : 0 < (|y| + 6) ^ (1 / 16 : ℝ) := by positivity
    calc ‖mellinInv 2 (fun w ↦ Gamma w * LSeries f w) (1 / X) -
            invZeta s * Real.exp (-(1 / X))‖
        ≤ I_bound * X ^ (-δ / 2) * (|y| + 6) ^ (1 / 16 : ℝ) := hshift_le
      _ < (ε / 3) * (|y| + 6) ^ (1 / 16 : ℝ) := mul_lt_mul_of_pos_right hX_rpow hp6
  have herr2 : ‖invZeta s * Real.exp (-(1 / X)) - invZeta s‖ <
      (ε / 3) * (|y| + 6) ^ (1 / 16 : ℝ) := by
    have hexp_sub : ‖(Real.exp (-(1 / X)) : ℂ) - 1‖ ≤ 1 / X := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor
      · linarith [Real.add_one_le_exp (-(1 / X))]
      · have hexp_le : Real.exp (-(1 / X)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ 1 / X))
        linarith [hexp_le, (by positivity : 0 < 1 / X)]
    have hX_gt : C / (ε / 3) < X :=
      lt_of_lt_of_le
        (by
          have hmax := le_max_right (1 : ℝ) ((I_bound / (ε / 3)) ^ (2 / δ) + C / (ε / 3) + 2)
          have hI0 : 0 ≤ (I_bound / (ε / 3)) ^ (2 / δ) := by positivity
          linarith only [hX₀, hmax, hI0])
        (le_max_of_le_right hX₀.le)
    have hC_X : C * (1 / X) < ε / 3 := by
      rw [← mul_div_assoc, mul_one, div_lt_iff₀ hX_pos]
      nlinarith [(div_lt_iff₀ (by positivity : 0 < ε / 3)).mp hX_gt]
    have hinv_s := hinv s (by simp [s]; linarith) (by simp [s]; linarith)
    have hs_im : |s.im| = |y| := by simp [s]
    calc ‖invZeta s * Real.exp (-(1 / X)) - invZeta s‖
        = ‖invZeta s‖ * ‖(Real.exp (-(1 / X)) : ℂ) - 1‖ := by
          rw [show invZeta s * Real.exp (-(1 / X)) - invZeta s =
            invZeta s * ((Real.exp (-(1 / X)) : ℂ) - 1) by ring, norm_mul]
      _ ≤ (C * (|y| + 6) ^ (1 / 16 : ℝ)) * (1 / X) := by
          rw [hs_im] at hinv_s
          nlinarith [norm_nonneg (invZeta s), norm_nonneg ((Real.exp (-(1 / X)) : ℂ) - 1)]
      _ = (C * (1 / X)) * (|y| + 6) ^ (1 / 16 : ℝ) := by ring
      _ < (ε / 3) * (|y| + 6) ^ (1 / 16 : ℝ) := by gcongr
  have hterm_eq : ∀ m : ℕ, 1 ≤ m →
      d m * (m : ℂ) ^ (-(1 / 2 : ℂ) - (y : ℂ) * I) = f m * (Real.exp (-(m : ℝ) / X) : ℂ) := by
    intro m hm
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [d, f]
    rw [Complex.ofReal_cpow hm_pos.le, Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero hm_ne,
      Complex.cpow_def_of_ne_zero hm_ne, Complex.ofReal_neg]
    calc (ArithmeticFunction.moebius m : ℂ) * Complex.exp (Complex.log (m : ℂ) * -(δ : ℂ)) *
          (Real.exp (-(m : ℝ) / X) : ℂ) *
          Complex.exp (Complex.log (m : ℂ) * (-(1 / 2 : ℂ) - (y : ℂ) * I))
        = (ArithmeticFunction.moebius m : ℂ) *
            (Complex.exp (Complex.log (m : ℂ) * -(δ : ℂ)) *
              Complex.exp (Complex.log (m : ℂ) * (-(1 / 2 : ℂ) - (y : ℂ) * I))) *
            (Real.exp (-(m : ℝ) / X) : ℂ) := by ring
      _ = (ArithmeticFunction.moebius m : ℂ) * Complex.exp (Complex.log (m : ℂ) * (-s)) *
            (Real.exp (-(m : ℝ) / X) : ℂ) := by
          rw [← Complex.exp_add]; congr 3; simp [s]; ring
      _ = (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s) *
            (Real.exp (-(m : ℝ) / X) : ℂ) := by
          rw [← Complex.cpow_def_of_ne_zero hm_ne]
  have herr3 : ‖(∑ m ∈ Finset.Icc 1 M, d m * (m : ℂ) ^ (-(1 / 2 : ℂ) - (y : ℂ) * I)) -
      mellinInv 2 (fun w ↦ Gamma w * LSeries f w) (1 / X)‖ <
      (ε / 3) * (|y| + 6) ^ (1 / 16 : ℝ) := by
    have hhas' : HasSum (fun n : ℕ ↦ f n * (Real.exp (-(n : ℝ) / X) : ℂ))
        (mellinInv 2 (fun w ↦ Gamma w * LSeries f w) (1 / X)) := by
      refine hhas.congr_fun fun n ↦ ?_; congr 2; ring_nf
    have htsum_eq : mellinInv 2 (fun w ↦ Gamma w * LSeries f w) (1 / X) =
        (∑ m ∈ Finset.Icc 1 M, d m * (m : ℂ) ^ (-(1 / 2 : ℂ) - (y : ℂ) * I)) +
          ∑' i : ℕ, f (i + (M + 1)) * (Real.exp (-((i + (M + 1) : ℕ) : ℝ) / X) : ℂ) := by
      rw [← hhas'.tsum_eq, ← hhas'.summable.sum_add_tsum_nat_add (M + 1),
        Finset.sum_range_succ', show f 0 * (Real.exp (-(0 : ℕ) / X) : ℂ) = 0 by simp [f], add_zero]
      congr 1
      refine Finset.sum_bij (fun i _ ↦ i + 1)
        (fun _ hi ↦ Finset.mem_Icc.mpr ⟨by omega, by simp only [Finset.mem_range] at hi; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hm; omega),
          by simp only [Finset.mem_Icc] at hm; omega⟩)
        (fun i _ ↦ (hterm_eq (i + 1) (by omega)).symm)
    rw [htsum_eq, sub_add_cancel_left, norm_neg]
    have hdom_tail : ∀ i : ℕ, ‖f (i + (M + 1)) * (Real.exp (-((i + (M + 1) : ℕ) : ℝ) / X) : ℂ)‖ ≤
        ((i + (M + 1) : ℕ) : ℝ) ^ (-(1 / 2 + δ)) * Real.exp (-((i + (M + 1) : ℕ) : ℝ) / X) := by
      intro i
      have hpos_k : (0 : ℝ) < ((i + (M + 1) : ℕ) : ℝ) := by positivity
      have hre_s : (-s).re = -(1 / 2 + δ) := by simp [s]
      rw [norm_mul, norm_mul, Complex.norm_intCast,
        show ((i + (M + 1) : ℕ) : ℂ) = (((i + (M + 1) : ℕ) : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos_k,
        hre_s, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hμ : |(ArithmeticFunction.moebius (i + (M + 1)) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      calc |(ArithmeticFunction.moebius (i + (M + 1)) : ℝ)| *
            ((i + (M + 1) : ℕ) : ℝ) ^ (-(1 / 2 + δ)) * Real.exp (-((i + (M + 1) : ℕ) : ℝ) / X)
          ≤ 1 * ((i + (M + 1) : ℕ) : ℝ) ^ (-(1 / 2 + δ)) *
              Real.exp (-((i + (M + 1) : ℕ) : ℝ) / X) := by gcongr
        _ = ((i + (M + 1) : ℕ) : ℝ) ^ (-(1 / 2 + δ)) *
              Real.exp (-((i + (M + 1) : ℕ) : ℝ) / X) := by rw [one_mul]
    have htail_lt : ∑' i : ℕ, ((i + (M + 1) : ℕ) : ℝ) ^ (-(1 / 2 + δ)) *
        Real.exp (-((i + (M + 1) : ℕ) : ℝ) / X) < ε / 3 := by
      have hM_mem : (∑ n ∈ Finset.range (M + 1),
          (n : ℝ) ^ (-(1 / 2 + δ)) * Real.exp (-(n : ℝ) / X)) ∈
          Metric.ball (∑' n : ℕ, (n : ℝ) ^ (-(1 / 2 + δ)) * Real.exp (-(n : ℝ) / X)) (ε / 3) :=
        hM₀ (M + 1) (by have := (le_max_right 1 M₀).trans_lt hM; omega)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hM_mem
      rw [← hsum_exp.sum_add_tsum_nat_add (M + 1)] at hM_mem; linarith [hM_mem.1]
    have hp6 : (1 : ℝ) ≤ (|y| + 6) ^ (1 / 16 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg y]) (by norm_num)
    have htail_summ : Summable fun i : ℕ ↦
        ‖f (i + (M + 1)) * (Real.exp (-((i + (M + 1) : ℕ) : ℝ) / X) : ℂ)‖ :=
      (hhas'.summable.comp_injective (add_left_injective (M + 1))).norm
    calc ‖∑' i : ℕ, f (i + (M + 1)) * (Real.exp (-((i + (M + 1) : ℕ) : ℝ) / X) : ℂ)‖
        ≤ ∑' i : ℕ, ‖f (i + (M + 1)) * (Real.exp (-((i + (M + 1) : ℕ) : ℝ) / X) : ℂ)‖ :=
          norm_tsum_le_tsum_norm htail_summ
      _ ≤ ∑' i : ℕ, ((i + (M + 1) : ℕ) : ℝ) ^ (-(1 / 2 + δ)) *
            Real.exp (-((i + (M + 1) : ℕ) : ℝ) / X) :=
          Summable.tsum_le_tsum hdom_tail htail_summ
            (hsum_exp.comp_injective (add_left_injective (M + 1)))
      _ < ε / 3 := htail_lt
      _ ≤ (ε / 3) * (|y| + 6) ^ (1 / 16 : ℝ) := le_mul_of_one_le_right (by positivity) hp6
  calc ‖(∑ m ∈ Finset.Icc 1 M, d m * (m : ℂ) ^ (-(1 / 2 : ℂ) - (y : ℂ) * I)) - invZeta s‖
      ≤ ‖(∑ m ∈ Finset.Icc 1 M, d m * (m : ℂ) ^ (-(1 / 2 : ℂ) - (y : ℂ) * I)) -
          mellinInv 2 (fun w ↦ Gamma w * LSeries f w) (1 / X)‖ +
        ‖mellinInv 2 (fun w ↦ Gamma w * LSeries f w) (1 / X) -
          invZeta s * Real.exp (-(1 / X))‖ +
        ‖invZeta s * Real.exp (-(1 / X)) - invZeta s‖ := by
        have h1 := norm_sub_le_norm_sub_add_norm_sub
          (∑ m ∈ Finset.Icc 1 M, d m * (m : ℂ) ^ (-(1 / 2 : ℂ) - (y : ℂ) * I))
          (mellinInv 2 (fun w ↦ Gamma w * LSeries f w) (1 / X))
          (invZeta s)
        have h2 := norm_sub_le_norm_sub_add_norm_sub
          (mellinInv 2 (fun w ↦ Gamma w * LSeries f w) (1 / X))
          (invZeta s * Real.exp (-(1 / X)))
          (invZeta s)
        linarith
    _ < (ε / 3) * (|y| + 6) ^ (1 / 16 : ℝ) +
          (ε / 3) * (|y| + 6) ^ (1 / 16 : ℝ) +
          (ε / 3) * (|y| + 6) ^ (1 / 16 : ℝ) :=
        add_lt_add (add_lt_add herr3 herr1) herr2
    _ = ε * (|y| + 6) ^ (1 / 16 : ℝ) := by ring

end Papers.arxiv_2610_03568

end
