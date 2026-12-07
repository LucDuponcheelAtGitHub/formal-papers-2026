module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2608_12844.OymaWaveScale

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Topology.Circle.Metric

/-!
# Single-Interval Lifting for Separated Tail Arcs and Cut Curves

This module isolates the per-element lifting steps used by
`Papers.«arxiv-2608.12844».OymaWaveSweep`:

1. `oymaTailArc_lift_step`: lifts one separated tail arc `[I_lo, I_hi]` and propagates its
   interval bounds, length expansion, open-neighborhood ball preimage under `oymaRotPsi`, and
   unimodular boundary image under `Ψ ∘ oymaRotPsi`.
2. `oymaCutCurve_lift_step`: lifts one already-cut curve record `(l_lo, l_hi, pt_ang, r_lo, r_hi)`
   and its compact interior curve `C_set` via `oymaRotG`, propagating interval separation, length
   bounds, convex ball distortion, `μH[1]` lower bounds, and `Ψ ∘ oymaRotPsi` boundary targets.

## Main declarations

* `Papers.«arxiv-2608.12844».oymaTailArc_lift_step`
* `Papers.«arxiv-2608.12844».oymaCutCurve_lift_step`

## Source correspondence

Supports Section 1 and Section 4 (`\label{thm:main}`, `\cite{OymaConstant}`) of
`S-V3.tex`.

-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2608_12844

private lemma inv_min_le_add_cut {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 / min x y ≤ 1 / x + 1 / y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)

private lemma inv_min_sq_le_add_cut {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 / (min x y) ^ 2 ≤ 1 / x ^ 2 + 1 / y ^ 2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)

private lemma chord_dist_ge_of_sep_cut {η₀ t₀ t d : ℝ} (hη₀ : η₀ ∈ Ioo 0 (π / 8))
    (ht₀ : t₀ ∈ Icc η₀ (2 * π - η₀)) (ht : t ∈ Icc η₀ (2 * π - η₀))
    (hd_pos : 0 ≤ d) (hsep : d ≤ |t - t₀|) :
    min (d / 2) η₀ ≤ ‖(Circle.exp t₀ : ℂ) - (Circle.exp t : ℂ)‖ := by
  obtain ⟨hle, hgt⟩ := circleExp_dist_ge_of_mem_Icc hη₀.1.le ht₀ ht
  rw [abs_sub_comm] at hle hgt
  rcases le_or_gt |t - t₀| π with hpi | hpi
  · have h1 : (2 / π) * d ≤ (2 / π) * |t - t₀| := mul_le_mul_of_nonneg_left hsep (by positivity)
    have h2 : (1 / 2 : ℝ) ≤ 2 / π := by
      rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith only [Real.pi_lt_four]
    have h3 : d / 2 ≤ (2 / π) * d := by
      have := mul_le_mul_of_nonneg_right h2 hd_pos; linarith only [this]
    exact (min_le_left _ _).trans (h3.trans (h1.trans (hle hpi)))
  · have h1 : η₀ ≤ (4 / π) * η₀ := by
      have : 1 ≤ 4 / π := by rw [one_le_div Real.pi_pos]; linarith only [Real.pi_lt_four]
      exact le_mul_of_one_le_left hη₀.1.le this
    exact (min_le_right _ _).trans (h1.trans (hgt hpi))

private lemma cut_basic_bounds {ε₁ θ c₀ s : ℝ} (hε₁ : ε₁ ∈ Ioo 0 (1 / 16))
    (hθ_def : θ = min (π / 8) (ε₁ * π / 2)) (hc₀_def : c₀ = ε₁ * θ ^ 2 / 2 ^ 22)
    (hs_pos : 0 < s) (hs_half : s ≤ 1 / 2) :
    0 < θ ∧ θ ≤ π / 8 ∧ θ < π / 4 ∧ 0 < c₀ ∧ c₀ < 1 / 2 ^ 28 ∧
      2 * c₀ * s ≤ Real.tan (θ / 2) / 2 ∧
      2 * c₀ * s ≤ (θ / 1024) * (s / 16) ∧ 2 * c₀ * s ≤ 1 / 2 := by
  have hε₁_pos := hε₁.1
  have hθ_pos : 0 < θ := by rw [hθ_def]; exact lt_min (by positivity) (by positivity)
  have hθ_le : θ ≤ π / 8 := hθ_def ▸ min_le_left _ _
  have hθ4 : θ < π / 4 := lt_of_le_of_lt hθ_le (by linarith only [Real.pi_pos])
  have hθ_half : θ < 1 / 2 := hθ_le.trans_lt (by linarith only [Real.pi_lt_four])
  have hc₀_pos : 0 < c₀ := by rw [hc₀_def]; positivity
  have hc₀_lt : c₀ < 1 / 2 ^ 28 := by
    rw [hc₀_def]; have hsq : θ ^ 2 < 1 / 4 := by nlinarith only [hθ_pos, hθ_half]
    nlinarith only [hε₁.1, hε₁.2, hsq]
  have ha_s16 : 2 * c₀ * s ≤ (θ / 1024) * (s / 16) := by
    rw [hc₀_def]
    have hθsq : θ ^ 2 ≤ θ := by nlinarith only [hθ_pos, hθ_half]
    have hε1 : ε₁ * θ ^ 2 ≤ θ := by nlinarith only [hε₁.2, hθ_pos, hθsq]
    calc 2 * (ε₁ * θ ^ 2 / 2 ^ 22) * s
        ≤ 2 * (θ / 2 ^ 22) * s := by gcongr
      _ = (2 / 2 ^ 22 : ℝ) * (θ * s) := by ring
      _ ≤ (1 / 16384 : ℝ) * (θ * s) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (θ / 1024) * (s / 16) := by ring
  have ha_th : 2 * c₀ * s ≤ θ / 1024 :=
    ha_s16.trans (mul_le_of_le_one_right (by positivity) (by linarith only [hs_half]))
  have htan := tan_half_ge_quarter hθ_pos hθ_le
  exact ⟨hθ_pos, hθ_le, hθ4, hc₀_pos, hc₀_lt, ha_th.trans (by linarith only [htan, hθ_pos]),
    ha_s16, by linarith only [ha_th, hθ_half]⟩

private lemma cut_drift_lt_s32 {η₀ c₀ s : ℝ} {n : ℕ} (hc₀_pos : 0 < c₀)
    (hc₀_lt : c₀ < 1 / 2 ^ 28) (hs_pos : 0 < s) (hs_eta : s ≤ η₀ / 8) (hn : 1 ≤ n) :
    oymaStepDrift c₀ η₀ s n < s / 32 := by
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hη_pos : 0 < η₀ := by linarith only [hs_pos, hs_eta]
  have hs_le_ns : s ≤ (n : ℝ) * s := le_mul_of_one_le_left hs_pos.le hn_ge
  have hpi2 : oymaStepDrift c₀ η₀ s n ≤
      4 * π * (2 * c₀ * s) ^ 2 * (16 / s + 1 / η₀) := by
    rw [oymaStepDrift_def]; gcongr
  have hinv_eta : 1 / η₀ ≤ 1 / (8 * s) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hs_eta])
  have h18 : 1 / (8 * s) ≤ 1 / s :=
    one_div_le_one_div_of_le hs_pos (by linarith only [hs_pos])
  have hsum_inv : 16 / s + 1 / η₀ ≤ 17 / s := by
    have h17 : 16 / s + 1 / s = 17 / s := by ring
    linarith only [hinv_eta, h18, h17]
  have hmul : 4 * π * (2 * c₀ * s) ^ 2 * (16 / s + 1 / η₀) ≤
      4 * π * (4 * c₀ ^ 2 * s ^ 2) * (17 / s) := by
    rw [show (2 * c₀ * s) ^ 2 = 4 * c₀ ^ 2 * s ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hsum_inv (by positivity)
  have heq : 4 * π * (4 * c₀ ^ 2 * s ^ 2) * (17 / s) = 272 * π * c₀ ^ 2 * s := by
    field_simp [hs_pos.ne']; ring
  have hc : 272 * 4 * c₀ ^ 2 < 1 / 32 := by nlinarith only [hc₀_pos, hc₀_lt]
  have hpi_c : 272 * π * c₀ ^ 2 < 1 / 32 := by nlinarith only [hc, hc₀_pos, Real.pi_lt_four]
  have hfin : 272 * π * c₀ ^ 2 * s < s / 32 := by nlinarith only [hpi_c, hs_pos]
  linarith only [hpi2, hmul, heq, hfin]

/-- Lifts one separated tail interval `[I_lo, I_hi]` under `oymaLiftRotG t₀ θ a` and propagates
drift, length bounds, open-neighborhood ball preimages under `oymaRotPsi`, and unimodularity
under `Ψ ∘ oymaRotPsi`. -/
theorem oymaTailArc_lift_step
    {η₀ ε₁ θ c₀ s lo₀ hi₀ H_drift t₀ a I_lo I_hi I_init I_rad : ℝ} {i k : ℕ}
    {Ω₁ N N' : Set ℂ} {Ψ : ℂ → ℂ}
    (hη₀ : η₀ ∈ Ioo 0 (π / 8)) (hε₁ : ε₁ ∈ Ioo 0 (1 / 16))
    (hθ_def : θ = min (π / 8) (ε₁ * π / 2)) (hc₀_def : c₀ = ε₁ * θ ^ 2 / 2 ^ 22)
    (hs_pos : 0 < s) (hs_half : s ≤ 1 / 2) (hs_eta : s ≤ η₀ / 8)
    (hlo_gt : η₀ + 3 * H_drift ≤ lo₀) (hhi_lt : hi₀ + 3 * H_drift ≤ 2 * π - η₀)
    (hS_drift_le : ∑ n ∈ Finset.Icc (i + 2) (i + 1 + k), oymaStepDrift c₀ η₀ s n ≤ H_drift)
    (hδ1_le : oymaStepDrift c₀ η₀ s (i + 1) ≤ H_drift)
    (ha_pos : 0 < a) (ha_le : a ≤ 2 * c₀ * s)
    (ht₀_mem : t₀ ∈ Icc η₀ (2 * π - η₀))
    (hsep : ∀ t ∈ Icc I_lo I_hi, (((i + 1 : ℕ) : ℝ) * (s / 4) ≤ t - t₀) ∧
      (((i + 1 : ℕ) : ℝ) * (s / 8) ≤ |t - t₀|))
    (hI_lt : I_lo < I_hi)
    (hI_lo_bd : lo₀ - ∑ n ∈ Finset.Icc (i + 2) (i + 1 + k), oymaStepDrift c₀ η₀ s n ≤ I_lo)
    (hI_hi_bd : I_hi ≤ hi₀ + ∑ n ∈ Finset.Icc (i + 2) (i + 1 + k), oymaStepDrift c₀ η₀ s n)
    (hI_wid : s / 2 < I_hi - I_lo)
    (hI_len_bd : I_hi - I_lo ≤
      Real.exp (∑ n ∈ Finset.Icc (i + 2) (i + 1 + k), oymaStepLen c₀ η₀ s n) * I_init)
    (hI_rad_pos : 0 < I_rad) (hI_rad_le : I_rad ≤ (θ / 16384) * s)
    (hI_rad_prod : (θ / 16384) * s ≤
      I_rad * Real.exp (∑ n ∈ Finset.Icc (i + 2) (i + 1 + k), oymaStepEtaPsi θ c₀ η₀ s n))
    (hI_closed : ∀ t ∈ Icc I_lo I_hi, closedBall (Circle.exp t : ℂ) I_rad ⊆ N)
    (hI_circle : ∀ t ∈ Icc I_lo I_hi, (Circle.exp t : ℂ) ∈ N ∧ ‖Ψ (Circle.exp t : ℂ)‖ = 1)
    (hN' : N' = Ω₁ ∩ oymaRotPsi (Circle.exp t₀) θ a ⁻¹' N)
    (hΩ_sub : ∀ {d : ℝ} {ξ : Circle}, 0 < d → d ≤ 2 → a ≤ (θ / 1024) * d →
      d ≤ ‖(Circle.exp t₀ : ℂ) - (ξ : ℂ)‖ →
      closedBall (ξ : ℂ) ((θ / 1024) * d) ⊆ Ω₁ ∧
      ∀ w ∈ closedBall (ξ : ℂ) ((θ / 1024) * d),
        ‖oymaRotPsi (Circle.exp t₀) θ a w - w‖ ≤ 64 * a ^ 2 / d ∧
          ‖deriv (oymaRotPsi (Circle.exp t₀) θ a) w - 1‖ ≤
            64 * a ^ 2 / ((θ / 1024) * d ^ 2))
    (hpsi_diff : DifferentiableOn ℂ (oymaRotPsi (Circle.exp t₀) θ a) Ω₁)
    (hΩ₁_open : IsOpen Ω₁)
    (hpsi_left : LeftInvOn (oymaRotPsi (Circle.exp t₀) θ a) (oymaRotG (Circle.exp t₀) θ a)
      (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotArc (Circle.exp t₀) a))) :
    let I'_lo := oymaLiftRotG t₀ θ a I_lo
    let I'_hi := oymaLiftRotG t₀ θ a I_hi
    let I'_rad := I_rad * Real.exp (-oymaStepEtaPsi θ c₀ η₀ s (i + 1))
    let Ψ' := Ψ ∘ oymaRotPsi (Circle.exp t₀) θ a
    I_hi - I_lo ≤ I'_hi - I'_lo ∧
      I'_lo < I'_hi ∧
      lo₀ - ∑ n ∈ Finset.Icc (i + 1) (i + (k + 1)), oymaStepDrift c₀ η₀ s n ≤ I'_lo ∧
      I'_hi ≤ hi₀ + ∑ n ∈ Finset.Icc (i + 1) (i + (k + 1)), oymaStepDrift c₀ η₀ s n ∧
      s / 2 < I'_hi - I'_lo ∧
      I'_hi - I'_lo ≤
        Real.exp (∑ n ∈ Finset.Icc (i + 1) (i + (k + 1)), oymaStepLen c₀ η₀ s n) * I_init ∧
      0 < I'_rad ∧ I'_rad ≤ (θ / 16384) * s ∧
      (θ / 16384) * s ≤
        I'_rad * Real.exp (∑ n ∈ Finset.Icc (i + 1) (i + (k + 1)), oymaStepEtaPsi θ c₀ η₀ s n) ∧
      (∀ t ∈ Icc I'_lo I'_hi, closedBall (Circle.exp t : ℂ) I'_rad ⊆ N') ∧
      (∀ t ∈ Icc I'_lo I'_hi, (Circle.exp t : ℂ) ∈ N' ∧ ‖Ψ' (Circle.exp t : ℂ)‖ = 1) := by
  intro I'_lo I'_hi I'_rad Ψ'
  obtain ⟨hθ_pos, _, hθ4_lt, hc₀_pos, hc₀_lt, _, ha_s16, _⟩ :=
    cut_basic_bounds hε₁ hθ_def hc₀_def hs_pos hs_half
  have hθ2 : θ ∈ Ioo 0 (π / 2) := ⟨hθ_pos, lt_trans hθ4_lt (by linarith only [Real.pi_pos])⟩
  have hθ4 : θ ∈ Ioo 0 (π / 4) := ⟨hθ_pos, hθ4_lt⟩
  have hδ_drift_nn : 0 ≤ oymaStepDrift c₀ η₀ s (i + 1) := by
    have hη_pos : 0 < η₀ := hη₀.1; rw [oymaStepDrift_def]; positivity
  have hH_drift_nn : 0 ≤ H_drift := hδ_drift_nn.trans hδ1_le
  have hI_lo_eta : η₀ ≤ I_lo := by linarith only [hlo_gt, hI_lo_bd, hS_drift_le, hH_drift_nn]
  have hI_hi_eta : I_hi ≤ 2 * π - η₀ := by
    linarith only [hhi_lt, hI_hi_bd, hS_drift_le, hH_drift_nn]
  have hwid_s8 : s / 8 ≤ I_hi - I_lo := by linarith only [hI_wid, hs_pos]
  obtain ⟨h1_im, hdrift_im, harc_im, hlt_im, hexp_im, hlen_im, _⟩ :=
    oymaLiftRotG_interval_separated hη₀ hε₁ hθ_def hc₀_def
      hs_pos hs_half hs_eta ha_pos ha_le ht₀_mem hI_lt ⟨hI_lo_eta, hI_hi_eta⟩
      (by omega : 1 ≤ i + 1) (fun t ht ↦ (hsep t ht).2) hwid_s8
  have hdrift_lo : |I'_lo - I_lo| ≤ oymaStepDrift c₀ η₀ s (i + 1) :=
    (hdrift_im I_lo (left_mem_Icc.mpr hI_lt.le)).2
  have hdrift_hi : |I'_hi - I_hi| ≤ oymaStepDrift c₀ η₀ s (i + 1) :=
    (hdrift_im I_hi (right_mem_Icc.mpr hI_lt.le)).2
  have hsum_drift_eq := finset_sum_Icc_tail_step (oymaStepDrift c₀ η₀ s) i k
  have hsum_len_eq := finset_sum_Icc_tail_step (oymaStepLen c₀ η₀ s) i k
  have hsum_psi_eq := finset_sum_Icc_tail_step (oymaStepEtaPsi θ c₀ η₀ s) i k
  have hlo'_bd : lo₀ - ∑ n ∈ Finset.Icc (i + 1) (i + (k + 1)), oymaStepDrift c₀ η₀ s n ≤ I'_lo := by
    rw [abs_sub_le_iff] at hdrift_lo; linarith only [hI_lo_bd, hdrift_lo.2, hsum_drift_eq]
  have hhi'_bd : I'_hi ≤ hi₀ + ∑ n ∈ Finset.Icc (i + 1) (i + (k + 1)), oymaStepDrift c₀ η₀ s n := by
    rw [abs_sub_le_iff] at hdrift_hi; linarith only [hI_hi_bd, hdrift_hi.1, hsum_drift_eq]
  have hexp_len : I'_hi - I'_lo ≤
      Real.exp (∑ n ∈ Finset.Icc (i + 1) (i + (k + 1)), oymaStepLen c₀ η₀ s n) * I_init := by
    calc I'_hi - I'_lo
        ≤ Real.exp (oymaStepLen c₀ η₀ s (i + 1)) * (I_hi - I_lo) := hlen_im
      _ ≤ Real.exp (oymaStepLen c₀ η₀ s (i + 1)) *
            (Real.exp (∑ n ∈ Finset.Icc (i + 2) (i + 1 + k), oymaStepLen c₀ η₀ s n) * I_init) :=
          mul_le_mul_of_nonneg_left hI_len_bd (Real.exp_pos _).le
      _ = (Real.exp (∑ n ∈ Finset.Icc (i + 2) (i + 1 + k), oymaStepLen c₀ η₀ s n) *
            Real.exp (oymaStepLen c₀ η₀ s (i + 1))) * I_init := by ring
      _ = Real.exp (∑ n ∈ Finset.Icc (i + 1) (i + (k + 1)), oymaStepLen c₀ η₀ s n) * I_init := by
          rw [← Real.exp_add, hsum_len_eq]
  have hη_nn : 0 ≤ oymaStepEtaPsi θ c₀ η₀ s (i + 1) := by
    have hη_pos : 0 < η₀ := hη₀.1; rw [oymaStepEtaPsi_def]; positivity
  have hrad_pos : 0 < I'_rad := mul_pos hI_rad_pos (Real.exp_pos _)
  have hrad_le : I'_rad ≤ (θ / 16384) * s := by
    calc I'_rad ≤ I_rad * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hη_nn)) hI_rad_pos.le
      _ ≤ (θ / 16384) * s := by rw [mul_one]; exact hI_rad_le
  have hrad_prod : (θ / 16384) * s ≤
      I'_rad * Real.exp (∑ n ∈ Finset.Icc (i + 1) (i + (k + 1)), oymaStepEtaPsi θ c₀ η₀ s n) := by
    have heq_rad :
        I'_rad * Real.exp (∑ n ∈ Finset.Icc (i + 1) (i + (k + 1)), oymaStepEtaPsi θ c₀ η₀ s n) =
        I_rad * Real.exp (∑ n ∈ Finset.Icc (i + 2) (i + 1 + k), oymaStepEtaPsi θ c₀ η₀ s n) := by
      dsimp [I'_rad]; rw [mul_assoc, ← Real.exp_add, ← hsum_psi_eq]; congr 2; ring
    rwa [heq_rad]
  have hclosed : ∀ t' ∈ Icc I'_lo I'_hi,
      closedBall (Circle.exp t' : ℂ) I'_rad ⊆ N' ∧
      ((Circle.exp t' : ℂ) ∈ N' ∧ ‖Ψ' (Circle.exp t' : ℂ)‖ = 1) := by
    intro t' ht'
    obtain ⟨t, ht, hlift_eq⟩ := oymaLiftRotG_mem_Icc_exists hθ2 ha_pos hI_lt.le
      (fun x hx ↦ (harc_im x hx).1) (fun x hx ↦ (h1_im x hx).1)
      (fun x hx ↦ (h1_im x hx).2) ht'
    have harc_t := harc_im t ht
    have hdrift_t := (hdrift_im t ht).2
    rw [hlift_eq] at harc_t hdrift_t
    have ht'_bd : t' ∈ Icc η₀ (2 * π - η₀) := by
      rw [abs_sub_le_iff] at hdrift_t
      exact ⟨by linarith only [hI_lo_eta, hI_lo_bd, hlo_gt, hS_drift_le, hdrift_t.2, hδ1_le, ht.1],
        by linarith only [hI_hi_eta, hI_hi_bd, hhi_lt, hS_drift_le, hdrift_t.1, hδ1_le, ht.2]⟩
    have hδ_lt_s32 := cut_drift_lt_s32 hc₀_pos hc₀_lt hs_pos hs_eta (by omega : 1 ≤ i + 1)
    have hsep_t' : ((i + 1 : ℕ) : ℝ) * (s / 8) ≤ |t' - t₀| := by
      rw [abs_sub_le_iff] at hdrift_t
      have h1 := (hsep t ht).1
      have h2 : (1 : ℝ) ≤ (i + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ i + 1)
      have h3 : s / 32 ≤ ((i + 1 : ℕ) : ℝ) * (s / 8) := by nlinarith only [h2, hs_pos]
      have h4 : ((i + 1 : ℕ) : ℝ) * (s / 4) =
          ((i + 1 : ℕ) : ℝ) * (s / 8) + ((i + 1 : ℕ) : ℝ) * (s / 8) := by ring
      have h5 : ((i + 1 : ℕ) : ℝ) * (s / 8) ≤ t' - t₀ := by
        linarith only [h1, h4, hdrift_t.2, hδ_lt_s32, h3]
      exact h5.trans (le_abs_self _)
    let d : ℝ := min (((i + 1 : ℕ) : ℝ) * s / 16) η₀
    have hd_pos : 0 < d := lt_min (by positivity) hη₀.1
    have hd_le2 : d ≤ 2 := (min_le_right _ _).trans (by linarith only [hη₀.2, Real.pi_lt_four])
    have hd_ge_s16 : s / 16 ≤ d := by
      have h2 : (1 : ℝ) ≤ (i + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ i + 1)
      exact le_min (by nlinarith only [h2, hs_pos]) (by linarith only [hs_eta, hs_pos])
    have ha_d : a ≤ (θ / 1024) * d :=
      ha_le.trans (ha_s16.trans (mul_le_mul_of_nonneg_left hd_ge_s16 (by positivity)))
    have hd_eq : min (((i + 1 : ℕ) : ℝ) * (s / 8) / 2) η₀ = d := by
      dsimp [d]; congr 1; ring
    have hd_chord : d ≤ ‖(Circle.exp t₀ : ℂ) - (Circle.exp t' : ℂ)‖ := by
      rw [← hd_eq]
      exact chord_dist_ge_of_sep_cut hη₀ ht₀_mem ht'_bd (by positivity) hsep_t'
    have hpsi_eq : oymaRotPsi (Circle.exp t₀) θ a (Circle.exp t' : ℂ) = (Circle.exp t : ℂ) := by
      rw [harc_t.2.1]; exact hpsi_left (Or.inr ⟨Circle.exp t, harc_t.1, rfl⟩)
    have hrad_cap : I'_rad ≤ (θ / 1024) * d :=
      hrad_le.trans ((by nlinarith only [hθ_pos, hs_pos] :
        (θ / 16384) * s ≤ (θ / 1024) * (s / 16)).trans
        (mul_le_mul_of_nonneg_left hd_ge_s16 (by positivity)))
    have hd_inv_sq : 1 / d ^ 2 ≤ 256 / (((i + 1 : ℕ) : ℝ) ^ 2 * s ^ 2) + 1 / η₀ ^ 2 := by
      have h1 := inv_min_sq_le_add_cut (by positivity : 0 < ((i + 1 : ℕ) : ℝ) * s / 16) hη₀.1
      rwa [show 1 / (((i + 1 : ℕ) : ℝ) * s / 16) ^ 2 =
        256 / (((i + 1 : ℕ) : ℝ) ^ 2 * s ^ 2) by ring] at h1
    have hmul_rad : (1 + 64 * a ^ 2 / ((θ / 1024) * d ^ 2)) * I'_rad ≤ I_rad := by
      have h_eta_le : 64 * a ^ 2 / ((θ / 1024) * d ^ 2) ≤ oymaStepEtaPsi θ c₀ η₀ s (i + 1) := by
        rw [show 64 * a ^ 2 / ((θ / 1024) * d ^ 2) = 64 * a ^ 2 / (θ / 1024) * (1 / d ^ 2) by ring]
        calc 64 * a ^ 2 / (θ / 1024) * (1 / d ^ 2)
            ≤ 64 * (2 * c₀ * s) ^ 2 / (θ / 1024) *
                (256 / (((i + 1 : ℕ) : ℝ) ^ 2 * s ^ 2) + 1 / η₀ ^ 2) := by
              have hη_pos : 0 < η₀ := hη₀.1; gcongr
          _ = oymaStepEtaPsi θ c₀ η₀ s (i + 1) := by rw [oymaStepEtaPsi_def]
      have hexp_ge : 1 + 64 * a ^ 2 / ((θ / 1024) * d ^ 2) ≤
          Real.exp (oymaStepEtaPsi θ c₀ η₀ s (i + 1)) :=
        (by linarith only [h_eta_le] : 1 + 64 * a ^ 2 / ((θ / 1024) * d ^ 2) ≤
          1 + oymaStepEtaPsi θ c₀ η₀ s (i + 1)).trans
          (by linarith only [Real.add_one_le_exp (oymaStepEtaPsi θ c₀ η₀ s (i + 1))])
      calc (1 + 64 * a ^ 2 / ((θ / 1024) * d ^ 2)) * I'_rad
          ≤ Real.exp (oymaStepEtaPsi θ c₀ η₀ s (i + 1)) * I'_rad :=
            mul_le_mul_of_nonneg_right hexp_ge hrad_pos.le
        _ = I_rad := by
            dsimp [I'_rad]
            rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hcb_sub := oymaRotPsi_closedBall_preimage hθ4 ha_pos hd_pos hd_le2 ha_d hd_chord
      hΩ_sub hΩ₁_open hpsi_diff hpsi_eq hrad_pos hrad_cap (hI_closed t ht) hmul_rad
    rw [← hN'] at hcb_sub
    have hψ_val : Ψ' (Circle.exp t' : ℂ) = Ψ (Circle.exp t : ℂ) := by
      change Ψ (oymaRotPsi (Circle.exp t₀) θ a (Circle.exp t' : ℂ)) = Ψ (Circle.exp t : ℂ)
      rw [hpsi_eq]
    exact ⟨hcb_sub, hcb_sub (mem_closedBall_self hrad_pos.le), by
      rw [hψ_val]; exact (hI_circle t ht).2⟩
  exact ⟨hexp_im, hlt_im, hlo'_bd, hhi'_bd, lt_of_lt_of_le hI_wid hexp_im, hexp_len,
    hrad_pos, hrad_le, hrad_prod, fun t ht ↦ (hclosed t ht).1, fun t ht ↦ (hclosed t ht).2⟩

/-- Lifts one cut-curve interval record and its compact interior curve `C_set` under `oymaRotG`,
preserving interval ordering, drift and length bounds, convex ball distortion, `μH[1]` lower
bounds, and unimodularity under `Ψ ∘ oymaRotPsi`. -/
theorem oymaCutCurve_lift_step
    {η₀ ε₁ θ c₀ s lo₀ hi₀ H_drift H_len H_curve t₀ a : ℝ} {p : ℕ}
    {l_lo l_hi pt_ang r_lo r_hi initLen driftPast baseTarget curTarget C_rad : ℝ}
    {C_set Ω₁ N N' : Set ℂ} {Ψ : ℂ → ℂ}
    (hη₀ : η₀ ∈ Ioo 0 (π / 8)) (hε₁ : ε₁ ∈ Ioo 0 (1 / 16))
    (hθ_def : θ = min (π / 8) (ε₁ * π / 2)) (hc₀_def : c₀ = ε₁ * θ ^ 2 / 2 ^ 22)
    (hs_pos : 0 < s) (hs_half : s ≤ 1 / 2) (hs_eta : s ≤ η₀ / 8)
    (hlo_gt : η₀ + 3 * H_drift ≤ lo₀) (hhi_lt : hi₀ + 3 * H_drift ≤ 2 * π - η₀)
    (hH_curve_le : H_curve ≤ ε₁ / 8)
    (hS_drift_le : ∑ n ∈ Finset.Icc 1 p, oymaStepDrift c₀ η₀ s n ≤ H_drift)
    (hS_curve_le : ∑ n ∈ Finset.Icc 1 p, oymaStepCurve c₀ η₀ s n ≤ H_curve)
    (hδ_curve_le : oymaStepCurve c₀ η₀ s (p + 1) ≤ H_curve)
    (hS_curve_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 p, oymaStepCurve c₀ η₀ s n)
    (hH_curve_nn : 0 ≤ H_curve)
    (ha_pos : 0 < a) (ha_le : a ≤ 2 * c₀ * s)
    (ht₀_mem : t₀ ∈ Icc η₀ (2 * π - η₀))
    (hsep_all : ∀ t ∈ Icc l_lo r_hi, ((p + 1 : ℕ) : ℝ) * (s / 8) ≤ |t - t₀|)
    (hl_lt : l_lo < l_hi) (hl_pt : l_hi < pt_ang) (hpt_r : pt_ang < r_lo) (hr_lt : r_lo < r_hi)
    (hdrift_le : driftPast ≤ 2 * H_drift)
    (hl_bd : lo₀ - (driftPast + ∑ n ∈ Finset.Icc 1 p, oymaStepDrift c₀ η₀ s n) ≤ l_lo)
    (hr_bd : r_hi ≤ hi₀ + (driftPast + ∑ n ∈ Finset.Icc 1 p, oymaStepDrift c₀ η₀ s n))
    (hl_wid : s / 8 ≤ l_hi - l_lo) (hr_wid : s / 8 ≤ r_hi - r_lo)
    (hlen_bd : (l_hi - l_lo) + (r_hi - r_lo) ≤
      (1 - (5 / 3) * c₀) * Real.exp (H_len + ∑ n ∈ Finset.Icc 1 p, oymaStepLen c₀ η₀ s n) * initLen)
    (hC_comp : IsCompact C_set) (hC_ball : C_set ⊆ ball (0 : ℂ) 1)
    (hC_rad_pos : 0 < C_rad)
    (hC_rad_bd : C_rad ≤ (4 * c₀ * s) * Real.exp (∑ n ∈ Finset.Icc 1 p, oymaStepCurve c₀ η₀ s n))
    (hC_cb : C_set ⊆ closedBall (Circle.exp pt_ang : ℂ) C_rad)
    (hbase_nn : 0 ≤ baseTarget) (hcur_nn : 0 ≤ curTarget)
    (hcur_ge : baseTarget * (1 - ∑ n ∈ Finset.Icc 1 p, oymaStepCurve c₀ η₀ s n) ≤ curTarget)
    (hmeas_ge : ENNReal.ofReal curTarget ≤ μH[1] C_set)
    (hl_circle : ∀ t ∈ Icc l_lo l_hi, (Circle.exp t : ℂ) ∈ N ∧ ‖Ψ (Circle.exp t : ℂ)‖ = 1)
    (hr_circle : ∀ t ∈ Icc r_lo r_hi, (Circle.exp t : ℂ) ∈ N ∧ ‖Ψ (Circle.exp t : ℂ)‖ = 1)
    (hC_psi_sub : Ψ '' C_set ⊆ (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo 0 (2 * π))))
    (hN' : N' = Ω₁ ∩ oymaRotPsi (Circle.exp t₀) θ a ⁻¹' N)
    (hpsi_left : LeftInvOn (oymaRotPsi (Circle.exp t₀) θ a) (oymaRotG (Circle.exp t₀) θ a)
      (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotArc (Circle.exp t₀) a)))
    (himg_arc : oymaRotG (Circle.exp t₀) θ a ''
        (((↑) : Circle → ℂ) '' oymaRotArc (Circle.exp t₀) a) =
      (((↑) : Circle → ℂ) '' oymaRotNewArc (Circle.exp t₀) θ a))
    (hsub_arc : ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' oymaRotNewArc (Circle.exp t₀) θ a) ⊆ Ω₁) :
    let g := oymaRotG (Circle.exp t₀) θ a
    let δ := oymaStepCurve c₀ η₀ s (p + 1)
    let l'_lo := oymaLiftRotG t₀ θ a l_lo
    let l'_hi := oymaLiftRotG t₀ θ a l_hi
    let pt' := oymaLiftRotG t₀ θ a pt_ang
    let r'_lo := oymaLiftRotG t₀ θ a r_lo
    let r'_hi := oymaLiftRotG t₀ θ a r_hi
    let cur' := curTarget * (1 - δ)
    let rad' := C_rad * Real.exp δ
    let C'_set := g '' C_set
    let Ψ' := Ψ ∘ oymaRotPsi (Circle.exp t₀) θ a
    l_hi - l_lo ≤ l'_hi - l'_lo ∧ r_hi - r_lo ≤ r'_hi - r'_lo ∧
      l'_lo < l'_hi ∧ l'_hi < pt' ∧ pt' < r'_lo ∧ r'_lo < r'_hi ∧
      lo₀ - (driftPast + ∑ n ∈ Finset.Icc 1 (p + 1), oymaStepDrift c₀ η₀ s n) ≤ l'_lo ∧
      r'_hi ≤ hi₀ + (driftPast + ∑ n ∈ Finset.Icc 1 (p + 1), oymaStepDrift c₀ η₀ s n) ∧
      (l'_hi - l'_lo) + (r'_hi - r'_lo) ≤
        (1 - (5 / 3) * c₀) *
          Real.exp (H_len + ∑ n ∈ Finset.Icc 1 (p + 1), oymaStepLen c₀ η₀ s n) * initLen ∧
      IsCompact C'_set ∧ C'_set ⊆ ball (0 : ℂ) 1 ∧ 0 < rad' ∧
      rad' ≤ (4 * c₀ * s) * Real.exp (∑ n ∈ Finset.Icc 1 (p + 1), oymaStepCurve c₀ η₀ s n) ∧
      C'_set ⊆ closedBall (Circle.exp pt' : ℂ) rad' ∧
      0 ≤ cur' ∧
      baseTarget * (1 - ∑ n ∈ Finset.Icc 1 (p + 1), oymaStepCurve c₀ η₀ s n) ≤ cur' ∧
      ENNReal.ofReal cur' ≤ μH[1] C'_set ∧
      (∀ t ∈ Icc l'_lo l'_hi, (Circle.exp t : ℂ) ∈ N' ∧ ‖Ψ' (Circle.exp t : ℂ)‖ = 1) ∧
      (∀ t ∈ Icc r'_lo r'_hi, (Circle.exp t : ℂ) ∈ N' ∧ ‖Ψ' (Circle.exp t : ℂ)‖ = 1) ∧
      Ψ' '' C'_set ⊆ (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo 0 (2 * π))) := by
  intro g δ l'_lo l'_hi pt' r'_lo r'_hi cur' rad' C'_set Ψ'
  obtain ⟨hθ_pos, _, hθ4_lt, hc₀_pos, hc₀_lt, ha_tan, _, ha_half⟩ :=
    cut_basic_bounds hε₁ hθ_def hc₀_def hs_pos hs_half
  have hθ2 : θ ∈ Ioo 0 (π / 2) := ⟨hθ_pos, lt_trans hθ4_lt (by linarith only [Real.pi_pos])⟩
  have hδ_curve_nn : 0 ≤ δ := by
    have hη_pos : 0 < η₀ := hη₀.1; dsimp [δ]; rw [oymaStepCurve_def]; positivity
  have hS_drift_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 p, oymaStepDrift c₀ η₀ s n := by
    refine Finset.sum_nonneg fun n _ ↦ ?_
    have hη_pos : 0 < η₀ := hη₀.1; rw [oymaStepDrift_def]; positivity
  have hH_drift_nn : 0 ≤ H_drift := hS_drift_nn.trans hS_drift_le
  have hC_lo_eta : η₀ ≤ l_lo := by
    linarith only [hlo_gt, hl_bd, hdrift_le, hS_drift_le, hH_drift_nn]
  have hC_hi_eta : r_hi ≤ 2 * π - η₀ := by
    linarith only [hhi_lt, hr_bd, hdrift_le, hS_drift_le, hH_drift_nn]
  have hwid_full : s / 8 ≤ r_hi - l_lo := by
    linarith only [hl_pt, hpt_r, hr_lt, hl_wid, hs_pos]
  have hC_lt_full : l_lo < r_hi := lt_trans hl_lt (lt_trans hl_pt (lt_trans hpt_r hr_lt))
  obtain ⟨_, hdrift_full, harc_full, _, _, _, hmono_full⟩ :=
    oymaLiftRotG_interval_separated hη₀ hε₁ hθ_def hc₀_def
      hs_pos hs_half hs_eta ha_pos ha_le ht₀_mem hC_lt_full ⟨hC_lo_eta, hC_hi_eta⟩
      (by omega : 1 ≤ p + 1) hsep_all hwid_full
  have hl_lo_mem : l_lo ∈ Icc l_lo r_hi := left_mem_Icc.mpr hC_lt_full.le
  have hl_hi_mem : l_hi ∈ Icc l_lo r_hi := ⟨hl_lt.le, (hl_pt.trans (hpt_r.trans hr_lt)).le⟩
  have hpt_mem : pt_ang ∈ Icc l_lo r_hi := ⟨(hl_lt.trans hl_pt).le, (hpt_r.trans hr_lt).le⟩
  have hr_lo_mem : r_lo ∈ Icc l_lo r_hi := ⟨(hl_lt.trans (hl_pt.trans hpt_r)).le, hr_lt.le⟩
  have hr_hi_mem : r_hi ∈ Icc l_lo r_hi := right_mem_Icc.mpr hC_lt_full.le
  have hord₁ : l'_lo < l'_hi := hmono_full hl_lo_mem hl_hi_mem hl_lt
  have hord₂ : l'_hi < pt' := hmono_full hl_hi_mem hpt_mem hl_pt
  have hord₃ : pt' < r'_lo := hmono_full hpt_mem hr_lo_mem hpt_r
  have hord₄ : r'_lo < r'_hi := hmono_full hr_lo_mem hr_hi_mem hr_lt
  have hl_lo_drift : |l'_lo - l_lo| ≤ oymaStepDrift c₀ η₀ s (p + 1) :=
    (hdrift_full l_lo hl_lo_mem).2
  have hr_hi_drift : |r'_hi - r_hi| ≤ oymaStepDrift c₀ η₀ s (p + 1) :=
    (hdrift_full r_hi hr_hi_mem).2
  have hsum_drift_succ : ∑ n ∈ Finset.Icc 1 (p + 1), oymaStepDrift c₀ η₀ s n =
      ∑ n ∈ Finset.Icc 1 p, oymaStepDrift c₀ η₀ s n + oymaStepDrift c₀ η₀ s (p + 1) :=
    by rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1)]
  have hC'_lo_bd : lo₀ - (driftPast + ∑ n ∈ Finset.Icc 1 (p + 1), oymaStepDrift c₀ η₀ s n) ≤
      l'_lo := by
    rw [abs_sub_le_iff] at hl_lo_drift; linarith only [hl_bd, hl_lo_drift.2, hsum_drift_succ]
  have hC'_hi_bd : r'_hi ≤
      hi₀ + (driftPast + ∑ n ∈ Finset.Icc 1 (p + 1), oymaStepDrift c₀ η₀ s n) := by
    rw [abs_sub_le_iff] at hr_hi_drift; linarith only [hr_bd, hr_hi_drift.1, hsum_drift_succ]
  obtain ⟨hl_1, _, hl_arc, _, hl_exp, hl_len, _⟩ :=
    oymaLiftRotG_interval_separated hη₀ hε₁ hθ_def hc₀_def
      hs_pos hs_half hs_eta ha_pos ha_le ht₀_mem hl_lt
      ⟨hC_lo_eta, (hl_pt.trans (hpt_r.trans hr_lt)).le.trans hC_hi_eta⟩ (by omega : 1 ≤ p + 1)
      (fun t ht ↦ hsep_all t ⟨ht.1, ht.2.trans (hl_pt.trans (hpt_r.trans hr_lt)).le⟩) hl_wid
  obtain ⟨hr_1, _, hr_arc, _, hr_exp, hr_len, _⟩ :=
    oymaLiftRotG_interval_separated hη₀ hε₁ hθ_def hc₀_def
      hs_pos hs_half hs_eta ha_pos ha_le ht₀_mem hr_lt
      ⟨hC_lo_eta.trans (hl_lt.trans (hl_pt.trans hpt_r)).le, hC_hi_eta⟩ (by omega : 1 ≤ p + 1)
      (fun t ht ↦ hsep_all t ⟨(hl_lt.trans (hl_pt.trans hpt_r)).le.trans ht.1, ht.2⟩) hr_wid
  have hC'_l_circle : ∀ t' ∈ Icc l'_lo l'_hi,
      (Circle.exp t' : ℂ) ∈ N' ∧ ‖Ψ' (Circle.exp t' : ℂ)‖ = 1 := by
    intro t' ht'
    obtain ⟨t, ht, hlift_eq⟩ := oymaLiftRotG_mem_Icc_exists hθ2 ha_pos hl_lt.le
      (fun x hx ↦ (hl_arc x hx).1) (fun x hx ↦ (hl_1 x hx).1) (fun x hx ↦ (hl_1 x hx).2) ht'
    have harc_t := (hl_arc t ht).1
    have hexp_t := (hl_arc t ht).2.1
    rw [hlift_eq] at hexp_t
    have hmem_Ω₁ : (Circle.exp t' : ℂ) ∈ Ω₁ := by
      rw [hexp_t]; refine hsub_arc (Or.inr ?_); rw [← himg_arc]
      exact ⟨(Circle.exp t : ℂ), ⟨Circle.exp t, harc_t, rfl⟩, rfl⟩
    have hpsi_t : oymaRotPsi (Circle.exp t₀) θ a (Circle.exp t' : ℂ) = (Circle.exp t : ℂ) := by
      rw [hexp_t]; exact hpsi_left (Or.inr ⟨Circle.exp t, harc_t, rfl⟩)
    have hc_old := hl_circle t ht
    refine ⟨?_, ?_⟩
    · rw [hN']; refine ⟨hmem_Ω₁, ?_⟩
      change oymaRotPsi (Circle.exp t₀) θ a (Circle.exp t' : ℂ) ∈ N
      rw [hpsi_t]; exact hc_old.1
    · change ‖Ψ (oymaRotPsi (Circle.exp t₀) θ a (Circle.exp t' : ℂ))‖ = 1
      rw [hpsi_t]; exact hc_old.2
  have hC'_r_circle : ∀ t' ∈ Icc r'_lo r'_hi,
      (Circle.exp t' : ℂ) ∈ N' ∧ ‖Ψ' (Circle.exp t' : ℂ)‖ = 1 := by
    intro t' ht'
    obtain ⟨t, ht, hlift_eq⟩ := oymaLiftRotG_mem_Icc_exists hθ2 ha_pos hr_lt.le
      (fun x hx ↦ (hr_arc x hx).1) (fun x hx ↦ (hr_1 x hx).1) (fun x hx ↦ (hr_1 x hx).2) ht'
    have harc_t := (hr_arc t ht).1
    have hexp_t := (hr_arc t ht).2.1
    rw [hlift_eq] at hexp_t
    have hmem_Ω₁ : (Circle.exp t' : ℂ) ∈ Ω₁ := by
      rw [hexp_t]; refine hsub_arc (Or.inr ?_); rw [← himg_arc]
      exact ⟨(Circle.exp t : ℂ), ⟨Circle.exp t, harc_t, rfl⟩, rfl⟩
    have hpsi_t : oymaRotPsi (Circle.exp t₀) θ a (Circle.exp t' : ℂ) = (Circle.exp t : ℂ) := by
      rw [hexp_t]; exact hpsi_left (Or.inr ⟨Circle.exp t, harc_t, rfl⟩)
    have hc_old := hr_circle t ht
    refine ⟨?_, ?_⟩
    · rw [hN']; refine ⟨hmem_Ω₁, ?_⟩
      change oymaRotPsi (Circle.exp t₀) θ a (Circle.exp t' : ℂ) ∈ N
      rw [hpsi_t]; exact hc_old.1
    · change ‖Ψ (oymaRotPsi (Circle.exp t₀) θ a (Circle.exp t' : ℂ))‖ = 1
      rw [hpsi_t]; exact hc_old.2
  have hsum_len_succ : H_len + ∑ n ∈ Finset.Icc 1 (p + 1), oymaStepLen c₀ η₀ s n =
      (H_len + ∑ n ∈ Finset.Icc 1 p, oymaStepLen c₀ η₀ s n) + oymaStepLen c₀ η₀ s (p + 1) := by
    rw [Finset.sum_Icc_succ_top (a := 1) (by omega)]; ring
  have hlen_bd' : (l'_hi - l'_lo) + (r'_hi - r'_lo) ≤
      (1 - (5 / 3) * c₀) *
        Real.exp (H_len + ∑ n ∈ Finset.Icc 1 (p + 1), oymaStepLen c₀ η₀ s n) * initLen := by
    have hsum_step : (l'_hi - l'_lo) + (r'_hi - r'_lo) ≤
        Real.exp (oymaStepLen c₀ η₀ s (p + 1)) * ((l_hi - l_lo) + (r_hi - r_lo)) := by
      linarith only [hl_len, hr_len]
    calc (l'_hi - l'_lo) + (r'_hi - r'_lo)
        ≤ Real.exp (oymaStepLen c₀ η₀ s (p + 1)) * ((l_hi - l_lo) + (r_hi - r_lo)) := hsum_step
      _ ≤ Real.exp (oymaStepLen c₀ η₀ s (p + 1)) *
            ((1 - (5 / 3) * c₀) *
              Real.exp (H_len + ∑ n ∈ Finset.Icc 1 p, oymaStepLen c₀ η₀ s n) * initLen) :=
          mul_le_mul_of_nonneg_left hlen_bd (Real.exp_pos _).le
      _ = (1 - (5 / 3) * c₀) *
            (Real.exp (H_len + ∑ n ∈ Finset.Icc 1 p, oymaStepLen c₀ η₀ s n) *
              Real.exp (oymaStepLen c₀ η₀ s (p + 1))) * initLen := by ring
      _ = (1 - (5 / 3) * c₀) *
            Real.exp (H_len + ∑ n ∈ Finset.Icc 1 (p + 1), oymaStepLen c₀ η₀ s n) * initLen := by
          rw [← Real.exp_add, ← hsum_len_succ]
  let d : ℝ := min (((p + 1 : ℕ) : ℝ) * s / 16) η₀
  have hd_pos : 0 < d := lt_min (by positivity) hη₀.1
  have hpt_bd : pt_ang ∈ Icc η₀ (2 * π - η₀) :=
    ⟨hC_lo_eta.trans (hl_lt.trans hl_pt).le, (hpt_r.trans hr_lt).le.trans hC_hi_eta⟩
  have hd_eq : min (((p + 1 : ℕ) : ℝ) * (s / 8) / 2) η₀ = d := by
    dsimp [d]; congr 1; ring
  have hd_chord : d ≤ ‖(Circle.exp t₀ : ℂ) - (Circle.exp pt_ang : ℂ)‖ := by
    rw [← hd_eq]
    exact chord_dist_ge_of_sep_cut hη₀ ht₀_mem hpt_bd (by positivity) (hsep_all pt_ang hpt_mem)
  have hH_curve_half : H_curve ≤ 1 / 2 := hH_curve_le.trans (by linarith only [hε₁.2])
  have hexp_H_curve : Real.exp H_curve ≤ 2 := by
    have := exp_le_one_add_two_mul hH_curve_nn hH_curve_half; linarith only [this, hH_curve_half]
  have hC_rad_le8 : C_rad ≤ 8 * c₀ * s := calc
    C_rad ≤ (4 * c₀ * s) * Real.exp (∑ n ∈ Finset.Icc 1 p, oymaStepCurve c₀ η₀ s n) := hC_rad_bd
    _ ≤ (4 * c₀ * s) * Real.exp H_curve :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hS_curve_le) (by positivity)
    _ ≤ (4 * c₀ * s) * 2 := mul_le_mul_of_nonneg_left hexp_H_curve (by positivity)
    _ = 8 * c₀ * s := by ring
  have hd_ge_s16 : s / 16 ≤ d := by
    have h2 : (1 : ℝ) ≤ (p + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ p + 1)
    exact le_min (by nlinarith only [h2, hs_pos]) (by linarith only [hs_eta, hs_pos])
  have h4a_dr : 4 * a ≤ d - C_rad ∧ d / 2 ≤ d - C_rad := by
    have hc16 : 16 * c₀ * s ≤ s / 32 := by nlinarith only [hc₀_pos, hc₀_lt, hs_pos]
    have hc8 : 8 * c₀ * s ≤ s / 32 := by nlinarith only [hc16, hc₀_pos, hs_pos]
    have h4a_le : 4 * a ≤ 8 * c₀ * s := by linarith only [ha_le]
    exact ⟨by linarith only [h4a_le, hC_rad_le8, hc16, hd_ge_s16, hs_pos],
      by linarith only [hC_rad_le8, hc8, hd_ge_s16, hs_pos]⟩
  let ε := 8 * a ^ 2 / (d - C_rad) + 16 * a ^ 2 / (d - C_rad) ^ 2
  have hdr_pos : 0 < d - C_rad := lt_of_lt_of_le (half_pos hd_pos) h4a_dr.2
  have hε_le_δ : ε ≤ δ := by
    have hinv1 : 1 / (d - C_rad) ≤ 32 / ((p + 1 : ℝ) * s) + 2 / η₀ := by
      have h1 : 1 / (d - C_rad) ≤ 2 / d := by
        rw [div_le_div_iff₀ hdr_pos hd_pos]; linarith only [h4a_dr.2]
      have h2 := inv_min_le_add_cut (by positivity : 0 < ((p + 1 : ℕ) : ℝ) * s / 16) hη₀.1
      have h3 : 2 / d ≤ 2 * (16 / (((p + 1 : ℕ) : ℝ) * s) + 1 / η₀) := by
        rw [show 2 / d = 2 * (1 / d) by ring]
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        rwa [show 1 / (((p + 1 : ℕ) : ℝ) * s / 16) =
          16 / (((p + 1 : ℕ) : ℝ) * s) by ring] at h2
      have h4 : 2 * (16 / (((p + 1 : ℕ) : ℝ) * s) + 1 / η₀) =
          32 / ((p + 1 : ℝ) * s) + 2 / η₀ := by push_cast; ring
      linarith only [h1, h3, h4]
    have hinv2 : 1 / (d - C_rad) ^ 2 ≤ 1024 / ((p + 1 : ℝ) ^ 2 * s ^ 2) + 4 / η₀ ^ 2 := by
      have h1 : 1 / (d - C_rad) ^ 2 ≤ 4 / d ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hdr_pos) (sq_pos_of_pos hd_pos)]
        nlinarith only [h4a_dr.2, hd_pos, hdr_pos]
      have h2 := inv_min_sq_le_add_cut (by positivity : 0 < ((p + 1 : ℕ) : ℝ) * s / 16) hη₀.1
      have h3 : 4 / d ^ 2 ≤ 4 * (256 / (((p + 1 : ℕ) : ℝ) ^ 2 * s ^ 2) + 1 / η₀ ^ 2) := by
        rw [show 4 / d ^ 2 = 4 * (1 / d ^ 2) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rwa [show 1 / (((p + 1 : ℕ) : ℝ) * s / 16) ^ 2 =
          256 / (((p + 1 : ℕ) : ℝ) ^ 2 * s ^ 2) by ring] at h2
      have h4 : 4 * (256 / (((p + 1 : ℕ) : ℝ) ^ 2 * s ^ 2) + 1 / η₀ ^ 2) =
          1024 / ((p + 1 : ℝ) ^ 2 * s ^ 2) + 4 / η₀ ^ 2 := by push_cast; ring
      linarith only [h1, h3, h4]
    rw [show ε = 8 * a ^ 2 * (1 / (d - C_rad)) + 16 * a ^ 2 * (1 / (d - C_rad) ^ 2) by
      dsimp [ε]; ring]
    calc 8 * a ^ 2 * (1 / (d - C_rad)) + 16 * a ^ 2 * (1 / (d - C_rad) ^ 2)
        ≤ 8 * (2 * c₀ * s) ^ 2 * (32 / ((p + 1 : ℝ) * s) + 2 / η₀) +
            16 * (2 * c₀ * s) ^ 2 * (1024 / ((p + 1 : ℝ) ^ 2 * s ^ 2) + 4 / η₀ ^ 2) := by
          have hη_pos : 0 < η₀ := hη₀.1; gcongr
      _ = δ := by dsimp [δ]; rw [oymaStepCurve_def]; push_cast; ring
  have hδ_lt1 : δ ≤ 1 / 128 := hδ_curve_le.trans (hH_curve_le.trans (by linarith only [hε₁.2]))
  obtain ⟨hC'_comp, hC'_ball_g, hC'_meas⟩ :=
    oymaRotG_convex_ball_distort hθ2 ha_pos (ha_le.trans ha_tan) (ha_le.trans ha_half)
      hC_rad_pos.le h4a_dr.1 hd_chord (by rw [Circle.norm_coe])
      (subset_inter hC_cb (hC_ball.trans ball_subset_closedBall))
      hC_comp (lt_of_le_of_lt (hε_le_δ.trans hδ_lt1) (by norm_num))
  have hC'_sub_ball : C'_set ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_ball : w ∈ ball (0 : ℂ) 1 := hC_ball hw
    rw [mem_ball_zero_iff] at hw_ball ⊢
    exact (oymaRotG_norm_le_in_ball (Circle.exp t₀) hθ2 ha_pos (ha_le.trans ha_tan)
      (mem_ball_zero_iff.mpr hw_ball)).trans_lt hw_ball
  have hpt_exp_eq : (Circle.exp pt' : ℂ) = g (Circle.exp pt_ang : ℂ) := by
    dsimp only [g, pt']; exact (harc_full pt_ang hpt_mem).2.1
  have hC'_cb : C'_set ⊆ closedBall (Circle.exp pt' : ℂ) rad' := by
    refine hC'_ball_g.trans ?_; rw [hpt_exp_eq]
    refine Metric.closedBall_subset_closedBall ?_
    have hexp_ge : 1 + ε ≤ Real.exp δ :=
      (by linarith only [hε_le_δ] : 1 + ε ≤ 1 + δ).trans (by linarith only [Real.add_one_le_exp δ])
    calc (1 + ε) * C_rad ≤ Real.exp δ * C_rad := mul_le_mul_of_nonneg_right hexp_ge hC_rad_pos.le
      _ = rad' := by dsimp [rad']; rw [mul_comm]
  have hC'_rad_bd : rad' ≤
      (4 * c₀ * s) * Real.exp (∑ n ∈ Finset.Icc 1 (p + 1), oymaStepCurve c₀ η₀ s n) := by
    dsimp [rad', δ]; rw [Finset.sum_Icc_succ_top (a := 1) (by omega), Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC_rad_bd (Real.exp_pos _).le
  have h1mδ_nn : 0 ≤ 1 - δ := by linarith only [hδ_lt1]
  have hC'_cur_ge : baseTarget * (1 - ∑ n ∈ Finset.Icc 1 (p + 1), oymaStepCurve c₀ η₀ s n) ≤
      cur' := by
    let S := ∑ n ∈ Finset.Icc 1 p, oymaStepCurve c₀ η₀ s n
    have hprod : 1 - (S + δ) ≤ (1 - S) * (1 - δ) := by nlinarith only [hS_curve_nn, hδ_curve_nn]
    have h1 : baseTarget * (1 - ∑ n ∈ Finset.Icc 1 (p + 1), oymaStepCurve c₀ η₀ s n) ≤
        (baseTarget * (1 - S)) * (1 - δ) := by
      rw [Finset.sum_Icc_succ_top (a := 1) (by omega)]
      calc baseTarget * (1 - (S + δ)) ≤ baseTarget * ((1 - S) * (1 - δ)) :=
            mul_le_mul_of_nonneg_left hprod hbase_nn
        _ = (baseTarget * (1 - S)) * (1 - δ) := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right hcur_ge h1mδ_nn)
  have hC'_meas_ge : ENNReal.ofReal cur' ≤ μH[1] C'_set := by
    have h1m_le : 1 - δ ≤ 1 - ε := by linarith only [hε_le_δ]
    calc ENNReal.ofReal cur' = ENNReal.ofReal (1 - δ) * ENNReal.ofReal curTarget := by
          dsimp [cur']; rw [mul_comm, ENNReal.ofReal_mul h1mδ_nn]
      _ ≤ ENNReal.ofReal (1 - ε) * μH[1] C_set := by gcongr
      _ ≤ μH[1] C'_set := hC'_meas
  have hΨ'_C : Ψ' '' C'_set ⊆ (((↑) : Circle → ℂ) '' (Circle.exp '' Ioo 0 (2 * π))) := by
    have himg_eq : Ψ' '' C'_set = Ψ '' C_set := by
      ext z; simp only [mem_image, Ψ', C'_set, Function.comp_apply, g]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, by rw [hpsi_left (Or.inl (hC_ball hw))]⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨g w, ⟨w, hw, rfl⟩, by rw [hpsi_left (Or.inl (hC_ball hw))]⟩
    rw [himg_eq]; exact hC_psi_sub
  exact ⟨hl_exp, hr_exp, hord₁, hord₂, hord₃, hord₄, hC'_lo_bd, hC'_hi_bd, hlen_bd', hC'_comp,
    hC'_sub_ball, mul_pos hC_rad_pos (Real.exp_pos _), hC'_rad_bd, hC'_cb,
    mul_nonneg hcur_nn h1mδ_nn, hC'_cur_ge, hC'_meas_ge, hC'_l_circle, hC'_r_circle, hΨ'_C⟩

end Papers.arxiv_2608_12844
