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
public import Papers.arxiv_2608_12844.OymaWaveInterval

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dyadic Scale Selection and Stepwise Harmonic Sum Bounds

This module proves the dyadic scale-selection and finite-sum bounds supporting the single-sweep
zipper argument in `Papers.«arxiv-2608.12844».OymaWaveSweep`:

1. `oymaLiftRotG_mem_Icc_exists`: intermediate-value surjectivity of `oymaLiftRotG` on `[u, v]`.
2. `oymaStepSums_le`: upper bounds on `∑ n ∈ Icc 1 M_max` for `oymaStepDrift`, `oymaStepLen`,
   `oymaStepCurve`, and `oymaStepEtaPsi` at `s = 2⁻ᴷ`, `M_max = 2^{K+5}`.
3. `oymaWave_choose_scale`: chooses a dyadic scale `K ≥ 4` satisfying all step-drift, length,
   curve-capture, inverse-ball, and interior-distortion budgets simultaneously.

## Main declarations

* `Papers.«arxiv-2608.12844».oymaLiftRotG_mem_Icc_exists`
* `Papers.«arxiv-2608.12844».oymaStepSums_le`
* `Papers.«arxiv-2608.12844».oymaWave_choose_scale`

## Source correspondence

Supports Section 1 and Section 4 (`\label{thm:main}`, `\cite{OymaConstant}`) of
`S-V3.tex`.

-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2608_12844

/-- Intermediate-value surjectivity of `oymaLiftRotG t₀ θ a` onto `[lift u, lift v]` when `g` maps
`Circle.exp '' [u, v]` unimodularly into `Sphere 0 1 \ {1}` inside `oymaRotArc`. -/
theorem oymaLiftRotG_mem_Icc_exists {t₀ θ a u v : ℝ} (hθ : θ ∈ Ioo 0 (π / 2))
    (ha : 0 < a) (huv : u ≤ v)
    (harc : ∀ t ∈ Icc u v, Circle.exp t ∈ oymaRotArc (Circle.exp t₀) a)
    (h1 : ∀ t ∈ Icc u v, ‖oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ)‖ = 1)
    (hne1 : ∀ t ∈ Icc u v, oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ) ≠ 1)
    {t' : ℝ} (ht' : t' ∈ Icc (oymaLiftRotG t₀ θ a u) (oymaLiftRotG t₀ θ a v)) :
    ∃ t ∈ Icc u v, oymaLiftRotG t₀ θ a t = t' := by
  obtain ⟨_, ⟨W, _, hUW, hg_diff⟩, _⟩ := oymaRotG_properties (Circle.exp t₀) hθ ha
  let fc : Circle → Circle := fun ξ ↦
    if h : ‖oymaRotG (Circle.exp t₀) θ a (ξ : ℂ)‖ = 1 then
      ⟨oymaRotG (Circle.exp t₀) θ a (ξ : ℂ), mem_sphere_zero_iff_norm.mpr h⟩
    else 1
  have hfc_eq : ∀ t ∈ Icc u v, (fc (Circle.exp t) : ℂ) =
      oymaRotG (Circle.exp t₀) θ a (Circle.exp t : ℂ) := fun t ht ↦
    congrArg ((↑) : Circle → ℂ) (dite_eq_left (h1 t ht))
  have hfc_cont : ContinuousOn fc (Circle.exp '' Icc u v) := by
    refine (Topology.IsInducing.subtypeVal (Y := ℂ)).continuousOn_iff.mpr ?_
    have hcont_g : ContinuousOn (fun ξ : Circle ↦ oymaRotG (Circle.exp t₀) θ a (ξ : ℂ))
        (Circle.exp '' Icc u v) :=
      hg_diff.continuousOn.comp continuous_subtype_val.continuousOn
        fun ξ ⟨t, ht, hteq⟩ ↦ hUW (Or.inr ⟨ξ, hteq ▸ harc t ht, rfl⟩)
    exact hcont_g.congr fun ξ ⟨t, ht, hteq⟩ ↦ hteq ▸ hfc_eq t ht
  have hne_c : ∀ ξ ∈ Circle.exp '' Icc u v, fc ξ ≠ 1 := by
    rintro _ ⟨t, ht, rfl⟩ hc
    have hc' := congrArg ((↑) : Circle → ℂ) hc
    rw [hfc_eq t ht, Circle.coe_one] at hc'
    exact hne1 t ht hc'
  have hcomp : ContinuousOn (fun t ↦ circleLift (fc (Circle.exp t))) (Icc u v) :=
    circleLift_properties.2.2.comp
      (hfc_cont.comp Circle.exp.continuous.continuousOn (mapsTo_image _ _))
      fun t ht ↦ hne_c _ (mem_image_of_mem _ ht)
  have hcont : ContinuousOn (oymaLiftRotG t₀ θ a) (Icc u v) := hcomp.congr fun t ht ↦ by
    rw [oymaLiftRotG_apply (h1 t ht)]
    congr 1; apply Subtype.ext; exact (hfc_eq t ht).symm
  exact intermediate_value_Icc huv hcont ht'

/-- Explicit harmonic and inverse-square step-sum bounds over `Finset.Icc 1 M_max` at dyadic scale
`s = (1 / 2) ^ K`, `M_max = 2 ^ (K + 5)`. -/
theorem oymaStepSums_le {η₀ θ c₀ s : ℝ} {K M_max : ℕ}
    (hη_pos : 0 < η₀) (hθ_pos : 0 < θ) (hc₀_pos : 0 < c₀)
    (hs_def : s = (1 / 2 : ℝ) ^ K) (hM_max_def : M_max = 2 ^ (K + 5)) :
    (M_max : ℝ) * s = 32 ∧
    (∑ n ∈ Finset.Icc 1 M_max, oymaStepDrift c₀ η₀ s n) ≤
      256 * π * c₀ ^ 2 * s * (K + 6) + 512 * π * c₀ ^ 2 * s / η₀ ∧
    (∑ n ∈ Finset.Icc 1 M_max, oymaStepLen c₀ η₀ s n) ≤
      512 * c₀ ^ 2 * s * (K + 6) + 1024 * c₀ ^ 2 * s / η₀ +
        32768 * c₀ ^ 2 + 2048 * c₀ ^ 2 * s / η₀ ^ 2 ∧
    (∑ n ∈ Finset.Icc 1 M_max, oymaStepCurve c₀ η₀ s n) ≤
      1024 * c₀ ^ 2 * s * (K + 6) + 2048 * c₀ ^ 2 * s / η₀ +
        131072 * c₀ ^ 2 + 8192 * c₀ ^ 2 * s / η₀ ^ 2 ∧
    (∑ n ∈ Finset.Icc 1 M_max, oymaStepEtaPsi θ c₀ η₀ s n) ≤
      (2 ^ 27 / θ) * c₀ ^ 2 + (2 ^ 25 / (θ * η₀ ^ 2)) * c₀ ^ 2 * s := by
  let a_max : ℝ := 2 * c₀ * s
  have hs_pos : 0 < s := by rw [hs_def]; positivity
  have hMs : (M_max : ℝ) * s = 32 := by
    rw [hM_max_def, hs_def]
    push_cast; rw [pow_add, one_div, inv_pow]; field_simp; norm_num
  have h_inv : ∑ n ∈ Finset.Icc (1 : ℕ) M_max, (1 : ℝ) / n ≤ (K : ℝ) + 6 := by
    rw [hM_max_def]
    exact (sum_inv_le_two_pow_add_one (K + 5)).trans_eq (by push_cast; ring)
  have h_sq : ∑ n ∈ Finset.Icc (1 : ℕ) M_max, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 :=
    sum_inv_sq_le_two M_max
  have hcard : ((Finset.Icc (1 : ℕ) M_max).card : ℝ) = (M_max : ℝ) := by
    rw [Nat.card_Icc]; simp
  have ha2_eq : a_max ^ 2 = 4 * c₀ ^ 2 * s ^ 2 := by dsimp [a_max]; ring
  have hH_drift : ∑ n ∈ Finset.Icc 1 M_max, oymaStepDrift c₀ η₀ s n ≤
      256 * π * c₀ ^ 2 * s * (K + 6) + 512 * π * c₀ ^ 2 * s / η₀ := by
    have hsplit : ∑ n ∈ Finset.Icc 1 M_max, oymaStepDrift c₀ η₀ s n =
        4 * π * a_max ^ 2 * ((16 / s) * (∑ n ∈ Finset.Icc 1 M_max, (1 : ℝ) / n) +
          (M_max : ℝ) / η₀) := by
      simp_rw [oymaStepDrift_def]; dsimp [a_max]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      congr 1; congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
      · ring
    have hcalc : 4 * π * (4 * c₀ ^ 2 * s ^ 2) *
        ((16 / s) * ((K : ℝ) + 6) + (M_max : ℝ) / η₀) =
        256 * π * c₀ ^ 2 * s * (K + 6) +
        16 * π * c₀ ^ 2 * s * ((M_max : ℝ) * s) / η₀ := by
      field_simp [hs_pos.ne', hη_pos.ne']; ring
    calc ∑ n ∈ Finset.Icc 1 M_max, oymaStepDrift c₀ η₀ s n
        = 4 * π * (4 * c₀ ^ 2 * s ^ 2) *
            ((16 / s) * (∑ n ∈ Finset.Icc 1 M_max, (1 : ℝ) / n) + (M_max : ℝ) / η₀) := by
          rw [hsplit, ha2_eq]
      _ ≤ 4 * π * (4 * c₀ ^ 2 * s ^ 2) *
            ((16 / s) * ((K : ℝ) + 6) + (M_max : ℝ) / η₀) := by gcongr
      _ = 256 * π * c₀ ^ 2 * s * (K + 6) + 512 * π * c₀ ^ 2 * s / η₀ := by
          rw [hcalc, hMs]; ring
  have hH_len : ∑ n ∈ Finset.Icc 1 M_max, oymaStepLen c₀ η₀ s n ≤
      512 * c₀ ^ 2 * s * (K + 6) + 1024 * c₀ ^ 2 * s / η₀ +
        32768 * c₀ ^ 2 + 2048 * c₀ ^ 2 * s / η₀ ^ 2 := by
    have hsplit : ∑ n ∈ Finset.Icc 1 M_max, oymaStepLen c₀ η₀ s n =
        8 * a_max ^ 2 * ((16 / s) * (∑ n ∈ Finset.Icc 1 M_max, (1 : ℝ) / n) +
          (M_max : ℝ) / η₀) +
        16 * a_max ^ 2 * ((256 / s ^ 2) * (∑ n ∈ Finset.Icc 1 M_max, (1 : ℝ) / (n : ℝ) ^ 2) +
          (M_max : ℝ) / η₀ ^ 2) := by
      simp_rw [oymaStepLen_def]; dsimp [a_max]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        hcard]
      congr 1
      · congr 1; congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
        · ring
      · congr 1; congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
        · ring
    have hc1 : 8 * (4 * c₀ ^ 2 * s ^ 2) * ((16 / s) * ((K : ℝ) + 6) + (M_max : ℝ) / η₀) =
        512 * c₀ ^ 2 * s * (K + 6) + 32 * c₀ ^ 2 * s * ((M_max : ℝ) * s) / η₀ := by
      field_simp [hs_pos.ne', hη_pos.ne']; ring
    have hc2 : 16 * (4 * c₀ ^ 2 * s ^ 2) * ((256 / s ^ 2) * 2 + (M_max : ℝ) / η₀ ^ 2) =
        32768 * c₀ ^ 2 + 64 * c₀ ^ 2 * s * ((M_max : ℝ) * s) / η₀ ^ 2 := by
      field_simp [hs_pos.ne', hη_pos.ne']; ring
    calc ∑ n ∈ Finset.Icc 1 M_max, oymaStepLen c₀ η₀ s n
        = 8 * (4 * c₀ ^ 2 * s ^ 2) *
            ((16 / s) * (∑ n ∈ Finset.Icc 1 M_max, (1 : ℝ) / n) + (M_max : ℝ) / η₀) +
          16 * (4 * c₀ ^ 2 * s ^ 2) *
            ((256 / s ^ 2) * (∑ n ∈ Finset.Icc 1 M_max, (1 : ℝ) / (n : ℝ) ^ 2) +
              (M_max : ℝ) / η₀ ^ 2) := by rw [hsplit, ha2_eq]
      _ ≤ 8 * (4 * c₀ ^ 2 * s ^ 2) * ((16 / s) * ((K : ℝ) + 6) + (M_max : ℝ) / η₀) +
          16 * (4 * c₀ ^ 2 * s ^ 2) * ((256 / s ^ 2) * 2 + (M_max : ℝ) / η₀ ^ 2) := by gcongr
      _ = _ := by rw [hc1, hc2, hMs]; ring
  have hH_curve : ∑ n ∈ Finset.Icc 1 M_max, oymaStepCurve c₀ η₀ s n ≤
      1024 * c₀ ^ 2 * s * (K + 6) + 2048 * c₀ ^ 2 * s / η₀ +
        131072 * c₀ ^ 2 + 8192 * c₀ ^ 2 * s / η₀ ^ 2 := by
    have hsplit : ∑ n ∈ Finset.Icc 1 M_max, oymaStepCurve c₀ η₀ s n =
        8 * a_max ^ 2 * ((32 / s) * (∑ n ∈ Finset.Icc 1 M_max, (1 : ℝ) / n) +
          2 * (M_max : ℝ) / η₀) +
        16 * a_max ^ 2 * ((1024 / s ^ 2) * (∑ n ∈ Finset.Icc 1 M_max, (1 : ℝ) / (n : ℝ) ^ 2) +
          4 * (M_max : ℝ) / η₀ ^ 2) := by
      simp_rw [oymaStepCurve_def]; dsimp [a_max]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        hcard]
      congr 1
      · congr 1; congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
        · ring
      · congr 1; congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
        · ring
    have hc1 : 8 * (4 * c₀ ^ 2 * s ^ 2) * ((32 / s) * ((K : ℝ) + 6) + 2 * (M_max : ℝ) / η₀) =
        1024 * c₀ ^ 2 * s * (K + 6) + 64 * c₀ ^ 2 * s * ((M_max : ℝ) * s) / η₀ := by
      field_simp [hs_pos.ne', hη_pos.ne']; ring
    have hc2 : 16 * (4 * c₀ ^ 2 * s ^ 2) * ((1024 / s ^ 2) * 2 + 4 * (M_max : ℝ) / η₀ ^ 2) =
        131072 * c₀ ^ 2 + 256 * c₀ ^ 2 * s * ((M_max : ℝ) * s) / η₀ ^ 2 := by
      field_simp [hs_pos.ne', hη_pos.ne']; ring
    calc ∑ n ∈ Finset.Icc 1 M_max, oymaStepCurve c₀ η₀ s n
        = 8 * (4 * c₀ ^ 2 * s ^ 2) *
            ((32 / s) * (∑ n ∈ Finset.Icc 1 M_max, (1 : ℝ) / n) + 2 * (M_max : ℝ) / η₀) +
          16 * (4 * c₀ ^ 2 * s ^ 2) *
            ((1024 / s ^ 2) * (∑ n ∈ Finset.Icc 1 M_max, (1 : ℝ) / (n : ℝ) ^ 2) +
              4 * (M_max : ℝ) / η₀ ^ 2) := by rw [hsplit, ha2_eq]
      _ ≤ 8 * (4 * c₀ ^ 2 * s ^ 2) * ((32 / s) * ((K : ℝ) + 6) + 2 * (M_max : ℝ) / η₀) +
          16 * (4 * c₀ ^ 2 * s ^ 2) * ((1024 / s ^ 2) * 2 + 4 * (M_max : ℝ) / η₀ ^ 2) := by gcongr
      _ = _ := by rw [hc1, hc2, hMs]; ring
  have hH_psi : ∑ n ∈ Finset.Icc 1 M_max, oymaStepEtaPsi θ c₀ η₀ s n ≤
      (2 ^ 27 / θ) * c₀ ^ 2 + (2 ^ 25 / (θ * η₀ ^ 2)) * c₀ ^ 2 * s := by
    have hsplit : ∑ n ∈ Finset.Icc 1 M_max, oymaStepEtaPsi θ c₀ η₀ s n =
        64 * a_max ^ 2 / (θ / 1024) *
          ((256 / s ^ 2) * (∑ n ∈ Finset.Icc 1 M_max, (1 : ℝ) / (n : ℝ) ^ 2) +
            (M_max : ℝ) / η₀ ^ 2) := by
      simp_rw [oymaStepEtaPsi_def]; dsimp [a_max]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      congr 1; congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
      · ring
    have hc : 64 * (4 * c₀ ^ 2 * s ^ 2) / (θ / 1024) * ((256 / s ^ 2) * 2 + (M_max : ℝ) / η₀ ^ 2) =
        (2 ^ 27 / θ) * c₀ ^ 2 +
          (2 ^ 18 / (θ * η₀ ^ 2)) * c₀ ^ 2 * s * ((M_max : ℝ) * s) := by
      field_simp [hs_pos.ne', hθ_pos.ne', hη_pos.ne']; ring
    calc ∑ n ∈ Finset.Icc 1 M_max, oymaStepEtaPsi θ c₀ η₀ s n
        = 64 * (4 * c₀ ^ 2 * s ^ 2) / (θ / 1024) *
            ((256 / s ^ 2) * (∑ n ∈ Finset.Icc 1 M_max, (1 : ℝ) / (n : ℝ) ^ 2) +
              (M_max : ℝ) / η₀ ^ 2) := by rw [hsplit, ha2_eq]
      _ ≤ 64 * (4 * c₀ ^ 2 * s ^ 2) / (θ / 1024) *
            ((256 / s ^ 2) * 2 + (M_max : ℝ) / η₀ ^ 2) := by gcongr
      _ = (2 ^ 27 / θ) * c₀ ^ 2 + (2 ^ 23 / (θ * η₀ ^ 2)) * c₀ ^ 2 * s := by rw [hc, hMs]; ring
      _ ≤ (2 ^ 27 / θ) * c₀ ^ 2 + (2 ^ 25 / (θ * η₀ ^ 2)) * c₀ ^ 2 * s := by gcongr <;> norm_num
  exact ⟨hMs, hH_drift, hH_len, hH_curve, hH_psi⟩

/-- Selects a dyadic subdivision depth `K ≥ 4` satisfying all quantitative single-sweep step
budgets (`oymaStepDrift`, `oymaStepLen`, `oymaStepCurve`, `oymaStepEtaPsi`, and interior ball
distortion). -/
theorem oymaWave_choose_scale
    {η₀ ε_step δ_drift R_old ε_wave ρ₀ d_min : ℝ}
    (hη₀ : η₀ ∈ Ioo 0 (π / 8)) (hε : ε_step ∈ Ioo 0 1)
    (hδ_drift : 0 < δ_drift) (hR_old : R_old ∈ Ico 0 1) (hε_wave : ε_wave ∈ Ioo 0 (1 / 4))
    (hρ₀ : 0 < ρ₀) (hd_min : 0 < d_min) :
    let ε₁ := ε_step / 16
    let θ := min (π / 8) (ε₁ * π / 2)
    let c₀ := ε₁ * θ ^ 2 / 2 ^ 22
    ∃ K : ℕ,
      let s : ℝ := (1 / 2 : ℝ) ^ K
      let M_max : ℕ := 2 ^ (K + 5)
      let ε_S : ℝ := 8 * (2 * c₀ * s) ^ 2 / (1 - R_old) + 16 * (2 * c₀ * s) ^ 2 / (1 - R_old) ^ 2
      4 ≤ K ∧
      s ≤ 1 / 2 ∧
      s ≤ η₀ / 8 ∧
      (θ / 16384) * s ≤ ρ₀ / 2 ∧
      8 * c₀ * s ≤ (1 - R_old) / 4 ∧
      s ≤ d_min ∧
      (M_max : ℝ) * s = 32 ∧
      3 * (∑ n ∈ Finset.Icc 1 M_max, oymaStepDrift c₀ η₀ s n) ≤ δ_drift ∧
      2 * (∑ n ∈ Finset.Icc 1 M_max, oymaStepLen c₀ η₀ s n) ≤ c₀ / 16 ∧
      (∑ n ∈ Finset.Icc 1 M_max, oymaStepCurve c₀ η₀ s n) ≤ ε₁ / 8 ∧
      (∑ n ∈ Finset.Icc 1 M_max, oymaStepEtaPsi θ c₀ η₀ s n) ≤ 1 / 4 ∧
      (M_max : ℝ) * ε_S ≤ min ε_wave (1 / 4) := by
  intro ε₁ θ c₀
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; linarith [hε.1]
  have hε₁_lt : ε₁ < 1 / 16 := by dsimp [ε₁]; linarith [hε.2]
  have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ_le : θ ≤ π / 8 := min_le_left _ _
  have hθ_half : θ < 1 / 2 := hθ_le.trans_lt (by linarith [Real.pi_lt_four])
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hc₀_lt : c₀ < 1 / 2 ^ 28 := by
    dsimp [c₀]; have hsq : θ ^ 2 < 1 / 4 := by nlinarith
    nlinarith
  have hR_pos : 0 < 1 - R_old := sub_pos.mpr hR_old.2
  have hη_pos : 0 < η₀ := hη₀.1
  have h_pure_len : 2 * (32768 * c₀ ^ 2) ≤ c₀ / 32 := by nlinarith
  have h_pure_curve : 131072 * c₀ ^ 2 ≤ ε₁ / 16 := by
    have hc_le_eps : c₀ ≤ ε₁ := by
      dsimp [c₀]; have : θ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    nlinarith
  have h_pure_psi : (2 ^ 27 / θ) * c₀ ^ 2 ≤ 1 / 8 := by
    have h1 : (2 ^ 27 / θ) * c₀ ^ 2 = ε₁ ^ 2 * θ ^ 3 / 2 ^ 17 := by
      dsimp [c₀]; field_simp [hθ_pos.ne']
    rw [h1]
    have hsq : θ ^ 2 ≤ 1 / 4 := by nlinarith
    have hcube : θ ^ 3 ≤ 1 / 8 := by nlinarith
    have he2 : ε₁ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  let C_drift := 3 * (256 * π * c₀ ^ 2 + 512 * π * c₀ ^ 2 / η₀)
  let C_len := 2 * (512 * c₀ ^ 2 + 1024 * c₀ ^ 2 / η₀ + 2048 * c₀ ^ 2 / η₀ ^ 2)
  let C_curve := 1024 * c₀ ^ 2 + 2048 * c₀ ^ 2 / η₀ + 8192 * c₀ ^ 2 / η₀ ^ 2
  let C_psi := (2 ^ 25 / (θ * η₀ ^ 2)) * c₀ ^ 2
  let C_S := 32 * (8 * (2 * c₀) ^ 2 / (1 - R_old) + 16 * (2 * c₀) ^ 2 / (1 - R_old) ^ 2)
  have hCd_pos : 0 < C_drift := by dsimp [C_drift]; positivity
  have hCl_pos : 0 < C_len := by dsimp [C_len]; positivity
  have hCc_pos : 0 < C_curve := by dsimp [C_curve]; positivity
  have hCp_pos : 0 < C_psi := by dsimp [C_psi]; positivity
  have hCS_pos : 0 < C_S := by dsimp [C_S]; positivity
  let bound := min (1 / 2) (min d_min (min (η₀ / 8) (min ((ρ₀ / 2) / (θ / 16384))
    (min (((1 - R_old) / 4) / (8 * c₀)) (min (δ_drift / C_drift)
    (min ((c₀ / 32) / C_len) (min ((ε₁ / 16) / C_curve)
    (min ((1 / 8) / C_psi) ((min ε_wave (1 / 4)) / C_S)))))))))
  have hbound_pos : 0 < bound := by
    have hmin_wave : 0 < min ε_wave (1 / 4) := lt_min hε_wave.1 (by norm_num)
    dsimp [bound]; positivity
  obtain ⟨K, hK4, hK_lt⟩ := exists_dyadic_add_six_mul_lt hbound_pos
  let s : ℝ := (1 / 2 : ℝ) ^ K
  let M_max := 2 ^ (K + 5)
  have hs_pos : 0 < s := by positivity
  have hK6 : (1 : ℝ) ≤ (K : ℝ) + 6 := by linarith [show (0 : ℝ) ≤ K by positivity]
  have hs_le_K6 : s ≤ ((K : ℝ) + 6) * s := le_mul_of_one_le_left hs_pos.le hK6
  have hK_le : ((K : ℝ) + 6) * s ≤ bound := by dsimp [s]; exact hK_lt.le
  have hs_le : s ≤ bound := hs_le_K6.trans hK_le
  have hs_half : s ≤ 1 / 2 := hs_le.trans (min_le_left _ _)
  have hs_dmin : s ≤ d_min := hs_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs_eta : s ≤ η₀ / 8 :=
    hs_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs_rho : (θ / 16384) * s ≤ ρ₀ / 2 := by
    have h1 := hs_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    rwa [le_div_iff₀ (by positivity), mul_comm] at h1
  have hs_R : 8 * c₀ * s ≤ (1 - R_old) / 4 := by
    have h1 := hs_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    rwa [le_div_iff₀ (by positivity), mul_comm] at h1
  have hD_bd : ((K : ℝ) + 6) * s ≤ δ_drift / C_drift :=
    hK_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hL_bd : ((K : ℝ) + 6) * s ≤ (c₀ / 32) / C_len :=
    hK_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))))
  have hC_bd : ((K : ℝ) + 6) * s ≤ (ε₁ / 16) / C_curve :=
    hK_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))))))
  have hP_bd : ((K : ℝ) + 6) * s ≤ (1 / 8) / C_psi :=
    hK_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))))
  have hS_bd : s ≤ (min ε_wave (1 / 4)) / C_S :=
    hs_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))))
  obtain ⟨hMs, hsum_d, hsum_l, hsum_c, hsum_p⟩ :=
    oymaStepSums_le hη_pos hθ_pos hc₀_pos rfl rfl
  have hD_drift_bd : 3 * (∑ n ∈ Finset.Icc 1 M_max, oymaStepDrift c₀ η₀ s n) ≤ δ_drift := by
    rw [le_div_iff₀ hCd_pos] at hD_bd
    have h1 : 512 * π * c₀ ^ 2 * s / η₀ ≤ 512 * π * c₀ ^ 2 * ((K + 6) * s) / η₀ := by gcongr
    have h2 : 3 * (256 * π * c₀ ^ 2 * s * (K + 6) + 512 * π * c₀ ^ 2 * s / η₀) ≤
        ((K : ℝ) + 6) * s * C_drift := by
      have : ((K : ℝ) + 6) * s * C_drift =
          3 * (256 * π * c₀ ^ 2 * s * (K + 6) + 512 * π * c₀ ^ 2 * ((K + 6) * s) / η₀) := by
        dsimp [C_drift]; ring
      linarith
    exact (mul_le_mul_of_nonneg_left hsum_d (by norm_num)).trans (h2.trans hD_bd)
  have hH_len_bd : 2 * (∑ n ∈ Finset.Icc 1 M_max, oymaStepLen c₀ η₀ s n) ≤ c₀ / 16 := by
    rw [le_div_iff₀ hCl_pos] at hL_bd
    have h1 : 1024 * c₀ ^ 2 * s / η₀ ≤ 1024 * c₀ ^ 2 * ((K + 6) * s) / η₀ := by gcongr
    have h2 : 2048 * c₀ ^ 2 * s / η₀ ^ 2 ≤ 2048 * c₀ ^ 2 * ((K + 6) * s) / η₀ ^ 2 := by gcongr
    have h3 : 2 * (512 * c₀ ^ 2 * s * (K + 6) + 1024 * c₀ ^ 2 * s / η₀ +
        2048 * c₀ ^ 2 * s / η₀ ^ 2) ≤ ((K : ℝ) + 6) * s * C_len := by
      have : ((K : ℝ) + 6) * s * C_len =
          2 * (512 * c₀ ^ 2 * s * (K + 6) + 1024 * c₀ ^ 2 * ((K + 6) * s) / η₀ +
          2048 * c₀ ^ 2 * ((K + 6) * s) / η₀ ^ 2) := by
        dsimp [C_len]; ring
      linarith
    linarith [mul_le_mul_of_nonneg_left hsum_l (by norm_num : (0 : ℝ) ≤ 2)]
  have hH_curve_bd : ∑ n ∈ Finset.Icc 1 M_max, oymaStepCurve c₀ η₀ s n ≤ ε₁ / 8 := by
    rw [le_div_iff₀ hCc_pos] at hC_bd
    have h1 : 2048 * c₀ ^ 2 * s / η₀ ≤ 2048 * c₀ ^ 2 * ((K + 6) * s) / η₀ := by gcongr
    have h2 : 8192 * c₀ ^ 2 * s / η₀ ^ 2 ≤ 8192 * c₀ ^ 2 * ((K + 6) * s) / η₀ ^ 2 := by gcongr
    have h3 : 1024 * c₀ ^ 2 * s * (K + 6) + 2048 * c₀ ^ 2 * s / η₀ +
        8192 * c₀ ^ 2 * s / η₀ ^ 2 ≤ ((K : ℝ) + 6) * s * C_curve := by
      have : ((K : ℝ) + 6) * s * C_curve =
          1024 * c₀ ^ 2 * s * (K + 6) + 2048 * c₀ ^ 2 * ((K + 6) * s) / η₀ +
          8192 * c₀ ^ 2 * ((K + 6) * s) / η₀ ^ 2 := by
        dsimp [C_curve]; ring
      linarith
    linarith
  have hH_psi_bd : ∑ n ∈ Finset.Icc 1 M_max, oymaStepEtaPsi θ c₀ η₀ s n ≤ 1 / 4 := by
    rw [le_div_iff₀ hCp_pos] at hP_bd
    have h1 : (2 ^ 25 / (θ * η₀ ^ 2)) * c₀ ^ 2 * s ≤ ((K : ℝ) + 6) * s * C_psi := by
      calc (2 ^ 25 / (θ * η₀ ^ 2)) * c₀ ^ 2 * s
          ≤ (2 ^ 25 / (θ * η₀ ^ 2)) * c₀ ^ 2 * ((K + 6) * s) := by gcongr
        _ = ((K : ℝ) + 6) * s * C_psi := by dsimp [C_psi]; ring
    linarith
  have hH_S_bd : (M_max : ℝ) * (8 * (2 * c₀ * s) ^ 2 / (1 - R_old) +
      16 * (2 * c₀ * s) ^ 2 / (1 - R_old) ^ 2) ≤ min ε_wave (1 / 4) := by
    rw [le_div_iff₀ hCS_pos] at hS_bd
    have h_eq : (M_max : ℝ) * (8 * (2 * c₀ * s) ^ 2 / (1 - R_old) +
        16 * (2 * c₀ * s) ^ 2 / (1 - R_old) ^ 2) =
        s * ((M_max : ℝ) * s) * (8 * (2 * c₀) ^ 2 / (1 - R_old) +
        16 * (2 * c₀) ^ 2 / (1 - R_old) ^ 2) := by ring
    rw [h_eq, hMs]
    calc s * 32 * (8 * (2 * c₀) ^ 2 / (1 - R_old) + 16 * (2 * c₀) ^ 2 / (1 - R_old) ^ 2)
        = s * C_S := by dsimp [C_S]; ring
      _ ≤ min ε_wave (1 / 4) := hS_bd
  exact ⟨K, hK4, hs_half, hs_eta, hs_rho, hs_R, hs_dmin, hMs, hD_drift_bd, hH_len_bd,
    hH_curve_bd, hH_psi_bd, hH_S_bd⟩

end Papers.arxiv_2608_12844
