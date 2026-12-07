/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahesh Godavarti, "Convergence of
   Differential Entropies -- II", arXiv:2602.13493 (v2), https://arxiv.org/abs/2602.13493v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13493.Orlicz

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Unification of Existing Sufficient Conditions for Differential Entropy Convergence

Formalizes Section 4 of Mahesh Godavarti,
*Convergence of Differential Entropies -- II* (`arXiv:2602.13493v2`), recovering the sufficient
conditions of Godavarti–Hero (2004), Piera–Parada (2009), and Ghourchian–Gohari–Amini (2017) as
corollaries of the Orlicz criterion (Theorem 8):

* `\label{cor:GH4}` (`godavarti_hero_fixed_exponent_entropy_tendsto`): fixed-exponent moment bound
  `sup_n ∫ f_n |log f_n|^α < ∞` (`α > 1`) implies finiteness of each `H(f_n)` and `H(f_n) → H(f)`
  (via Theorem 8 with `Ψ(t) = t^α`).
* `\label{cor:GH1}` (`godavarti_hero_bounded_moment_entropy_tendsto`): uniform density bound
  `f_n(x) ≤ C₁` and fractional moment bound `∫ ‖x‖^β f_n(x) dx ≤ C₂` (`C₁, C₂, β > 0`) imply
  `sup_n ∫ f_n |log f_n|^2 < ∞` and `H(f_n) → H(f)`.
* `\label{cor:PP}` (`piera_parada_dominated_entropy_tendsto`,
  `piera_parada_density_ratio_entropy_tendsto`): bounded density ratio `f_n / f ≤ C` a.e. (with
  `f > 0` a.e., or more generally `f_n ≤ C f` a.e.) implies `H(f_n) → H(f)` via the exponentially
  capped de la Vallée–Poussin Orlicz test function `Ψ(t) = Φ(t / 2)`.
* `\label{cor:GGA}` (`ghourchian_gohari_amini_tv_entropy_tendsto`): total variation convergence
  `∫ ‖f_n - f‖ → 0` under uniform density bound `f_n ≤ m` and moment bound `∫ ‖x‖^α f_n ≤ v`
  implies `H(f_n) → H(f)`.
* Table 2 checkable criteria
  (`convolution_bounded_moment_entropy_tendsto`, `subexponential_orlicz_entropy_tendsto`,
  `stretched_exponential_tail_entropy_tendsto`, `barely_superlinear_orlicz_entropy_tendsto`):
  smooth additive noise convolution `f_n = f_{X_n} * f_Z` with bounded `f_Z` and finite `β`-moment,
  sub-exponential moment condition `sup_n ∫ f_n e^{s |log f_n|} < ∞` (`s > 0`), uniform
  stretched-exponential tail `P_{f_n}(|log f_n| > t) ≤ a exp(-b t^γ)`, and barely superlinear
  condition `sup_n ∫ f_n |log f_n| log(1 + |log f_n|) < ∞`.

## Main declarations

* `Papers.arxiv_2602_13493.godavarti_hero_fixed_exponent_entropy_tendsto`
* `Papers.arxiv_2602_13493.godavarti_hero_bounded_moment_entropy_tendsto`
* `Papers.arxiv_2602_13493.piera_parada_dominated_entropy_tendsto`
* `Papers.arxiv_2602_13493.piera_parada_density_ratio_entropy_tendsto`
* `Papers.arxiv_2602_13493.ghourchian_gohari_amini_tv_entropy_tendsto`
* `Papers.arxiv_2602_13493.convolution_bounded_moment_entropy_tendsto`
* `Papers.arxiv_2602_13493.subexponential_orlicz_entropy_tendsto`
* `Papers.arxiv_2602_13493.stretched_exponential_tail_entropy_tendsto`
* `Papers.arxiv_2602_13493.barely_superlinear_orlicz_entropy_tendsto`

## Source correspondence

* `\label{cor:GH4}`: `godavarti_hero_fixed_exponent_entropy_tendsto`
* `\label{cor:GH1}`: `godavarti_hero_bounded_moment_entropy_tendsto`
* `\label{cor:PP}`: `piera_parada_dominated_entropy_tendsto`,
  `piera_parada_density_ratio_entropy_tendsto`
* `\label{cor:GGA}`: `ghourchian_gohari_amini_tv_entropy_tendsto`
* `\label{tab:roadmap}`: `convolution_bounded_moment_entropy_tendsto`,
  `subexponential_orlicz_entropy_tendsto`, `stretched_exponential_tail_entropy_tendsto`,
  `barely_superlinear_orlicz_entropy_tendsto`

## Formalization notes

Table 2 (`\label{tab:roadmap}`, `convergence_II_v28.tex:513-514` of `arXiv:2602.13493v2`) states
the additive-noise convolution criterion without a finite `β`-moment hypothesis on the noise
density `f_Z`. Without `∫ ‖z‖^β f_Z(z) dz < ∞`, the literal criterion fails even when
`f_n → f_Z` a.e. and in `L¹` with `H(f_Z) = 0` (see
`convolution_without_noise_moment_counterexample` in
`Papers.arxiv_2602_13493.ConvolutionCounterexample`). Here
`convolution_bounded_moment_entropy_tendsto` proves the sharp repair adding
`Integrable (fun z ↦ ‖z‖ ^ β * f_Z z) volume`. See `Papers/arxiv_2602_13493/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2602_13493

open Filter InformationTheory MeasureTheory Real Set Topology
open scoped ENNReal NNReal Nat

section GodavartiHeroCorollaries

/-- **Corollary 10 (`\label{cor:GH4}`, Recovering Godavarti–Hero Theorem 4)**: let `{f_n}` and `f`
be Lebesgue probability densities on `E` with `f_n → f` in measure and `H(f)` finite. If
`sup_n ∫ x, f_n(x) |log f_n(x)|^α < ∞` for a fixed `α > 1`, then each `H(f_n)` is finite and
`H(f_n) → H(f)`. -/
theorem godavarti_hero_fixed_exponent_entropy_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hm : TendstoInMeasure volume f_seq atTop f)
    (hf_ent : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    {α : ℝ} (hα : 1 < α)
    (hα_int : ∀ n, Integrable (fun x ↦ f_seq n x * |Real.log (f_seq n x)| ^ α) volume)
    (hα_bdd : BddAbove (Set.range fun n ↦ ∫ x, f_seq n x * |Real.log (f_seq n x)| ^ α)) :
    (∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
      Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hsup : Tendsto (fun t : ℝ ↦ t ^ α / t) atTop atTop := by
    have hev : (fun t : ℝ ↦ t ^ α / t) =ᶠ[atTop] fun t : ℝ ↦ t ^ (α - 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      conv_lhs => rhs; rw [← Real.rpow_one t]
      exact (Real.rpow_sub ht α 1).symm
    exact Tendsto.congr' hev.symm (tendsto_rpow_atTop (sub_pos.mpr hα))
  refine orlicz_entropy_tendsto hf_seq hf hm hf_ent
    ⟨fun t ↦ t ^ α, Real.zero_rpow hα_pos.ne', fun t ht ↦ Real.rpow_nonneg ht α,
      fun x (hx : 0 ≤ x) y _ hxy ↦ Real.rpow_le_rpow hx hxy hα_pos.le,
      convexOn_rpow hα.le, hsup, hα_int, hα_bdd⟩

private lemma mul_abs_log_rpow_two_le
    {t C₁ norm_x β : ℝ} (ht_nn : 0 ≤ t) (ht_le : t ≤ C₁)
    (hx_nn : 0 ≤ norm_x) :
    t * |Real.log t| ^ (2 : ℝ) ≤
      (Real.log (max C₁ 1)) ^ 2 * t + norm_x ^ β * t +
        8 * Real.exp (-(1 / 2) * norm_x ^ (β / 2)) := by
  have hrpow2 : ∀ u : ℝ, |u| ^ (2 : ℝ) = u ^ 2 := fun u ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hrpow2]
  have hterm1_nn : 0 ≤ (Real.log (max C₁ 1)) ^ 2 * t := mul_nonneg (sq_nonneg _) ht_nn
  have hterm2_nn : 0 ≤ norm_x ^ β * t := mul_nonneg (Real.rpow_nonneg hx_nn β) ht_nn
  have hterm3_nn : 0 ≤ 8 * Real.exp (-(1 / 2) * norm_x ^ (β / 2)) := by positivity
  rcases eq_or_lt_of_le ht_nn with rfl | ht_pos
  · simp only [zero_mul]
    positivity
  by_cases ht1 : 1 ≤ t
  · have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlog_le : Real.log t ≤ Real.log (max C₁ 1) :=
      Real.log_le_log ht_pos (ht_le.trans (le_max_left C₁ 1))
    have hsq_le : (Real.log t) ^ 2 ≤ (Real.log (max C₁ 1)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    have h1 : t * (Real.log t) ^ 2 ≤ (Real.log (max C₁ 1)) ^ 2 * t := by
      rw [mul_comm t]
      exact mul_le_mul_of_nonneg_right hsq_le ht_nn
    linarith
  · push Not at ht1
    set u : ℝ := -Real.log t
    have hu_pos : 0 < u := neg_pos.mpr (Real.log_neg ht_pos ht1)
    have hsq_u : (Real.log t) ^ 2 = u ^ 2 := by dsimp [u]; ring
    rw [hsq_u]
    by_cases hu_le : u ≤ norm_x ^ (β / 2)
    · have hsq_le : u ^ 2 ≤ (norm_x ^ (β / 2)) ^ 2 :=
        pow_le_pow_left₀ hu_pos.le hu_le 2
      have hpow_beta : (norm_x ^ (β / 2)) ^ 2 = norm_x ^ β := by
        rw [← Real.rpow_natCast (norm_x ^ (β / 2)) 2, ← Real.rpow_mul hx_nn]
        ring_nf
      rw [hpow_beta] at hsq_le
      have h1 : t * u ^ 2 ≤ norm_x ^ β * t := by
        rw [mul_comm t]
        exact mul_le_mul_of_nonneg_right hsq_le ht_nn
      linarith
    · push Not at hu_le
      have ht_exp : t = Real.exp (-u) := by
        dsimp [u]
        rw [neg_neg, Real.exp_log ht_pos]
      have hexp_bound : (u / 2) ^ 2 / ((2 : ℕ)! : ℝ) ≤ Real.exp (u / 2) :=
        Real.pow_div_factorial_le_exp (u / 2) (by positivity) 2
      have hfact : ((2 : ℕ)! : ℝ) = 2 := by norm_num
      rw [hfact] at hexp_bound
      have hu2_le : u ^ 2 ≤ 8 * Real.exp (u / 2) := by linarith
      have hprod_le : t * u ^ 2 ≤ 8 * Real.exp (-(1 / 2) * u) := by
        calc t * u ^ 2
            ≤ t * (8 * Real.exp (u / 2)) := mul_le_mul_of_nonneg_left hu2_le ht_nn
          _ = 8 * (Real.exp (-u) * Real.exp (u / 2)) := by rw [ht_exp]; ring
          _ = 8 * Real.exp (-u + u / 2) := by rw [← Real.exp_add]
          _ = 8 * Real.exp (-(1 / 2) * u) := by ring_nf
      have hexp_mono : Real.exp (-(1 / 2) * u) ≤ Real.exp (-(1 / 2) * norm_x ^ (β / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith

/-- **Corollary 11 (`\label{cor:GH1}`, Recovering Godavarti–Hero Theorem 1)**: let `{f_n}` and `f`
be Lebesgue probability densities on `E` with `f_n → f` in measure and `H(f)` finite. If there
exist `C₁, C₂ : ℝ` and `β > 0` such that `f_n(x) ≤ C₁` a.e. and
`∫ x, ‖x‖^β f_n(x) ≤ C₂` for all `n`, then each `H(f_n)` is finite and `H(f_n) → H(f)`. -/
theorem godavarti_hero_bounded_moment_entropy_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hm : TendstoInMeasure volume f_seq atTop f)
    (hf_ent : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    {C₁ C₂ β : ℝ} (hβ : 0 < β)
    (h_upper : ∀ n, ∀ᵐ x ∂volume, f_seq n x ≤ C₁)
    (h_mom_int : ∀ n, Integrable (fun x ↦ ‖x‖ ^ β * f_seq n x) volume)
    (h_mom_le : ∀ n, ∫ x, ‖x‖ ^ β * f_seq n x ≤ C₂) :
    (∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
      Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) := by
  have htail_int : Integrable (fun x : E ↦ 8 * Real.exp (-(1 / 2) * ‖x‖ ^ (β / 2))) volume :=
    (integrable_exp_neg_rpow_norm (E := E) (a := 1 / 2) (γ := β / 2)
      (by norm_num) (half_pos hβ)).const_mul 8
  set L : ℝ := (Real.log (max C₁ 1)) ^ 2
  have h2_bound : ∀ n,
      Integrable (fun x ↦ f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ)) volume ∧
      ∫ x, f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ) ≤
        L + C₂ + ∫ x : E, 8 * Real.exp (-(1 / 2) * ‖x‖ ^ (β / 2)) := by
    intro n
    have hi1 : Integrable (fun x : E ↦ L * f_seq n x) volume := (hf_seq n).integrable.const_mul L
    have hi12 : Integrable (fun x : E ↦ L * f_seq n x + ‖x‖ ^ β * f_seq n x) volume :=
      hi1.add (h_mom_int n)
    have hdom_int : Integrable
        (fun x : E ↦ L * f_seq n x + ‖x‖ ^ β * f_seq n x +
          8 * Real.exp (-(1 / 2) * ‖x‖ ^ (β / 2))) volume :=
      hi12.add htail_int
    have hmeas : AEStronglyMeasurable
        (fun x ↦ f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ)) volume := by
      have hlog_meas : AEMeasurable (fun x ↦ |Real.log (f_seq n x)|) volume :=
        continuous_abs.measurable.comp_aemeasurable
          (Real.measurable_log.comp_aemeasurable (hf_seq n).integrable.aemeasurable)
      exact (hf_seq n).integrable.aestronglyMeasurable.mul
        ((measurable_id.pow_const (2 : ℝ)).comp_aemeasurable hlog_meas).aestronglyMeasurable
    have hpt_ae : ∀ᵐ x ∂volume,
        f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ) ≤
          L * f_seq n x + ‖x‖ ^ β * f_seq n x +
            8 * Real.exp (-(1 / 2) * ‖x‖ ^ (β / 2)) := by
      filter_upwards [h_upper n] with x hx_le
      exact mul_abs_log_rpow_two_le ((hf_seq n).nonneg x) hx_le (norm_nonneg x)
    have hnn : ∀ x, 0 ≤ f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ) := fun x ↦
      mul_nonneg ((hf_seq n).nonneg x) (Real.rpow_nonneg (abs_nonneg _) 2)
    have hint : Integrable (fun x ↦ f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ)) volume := by
      refine hdom_int.mono' hmeas ?_
      filter_upwards [hpt_ae] with x hx
      rw [Real.norm_of_nonneg (hnn x)]
      exact hx
    refine ⟨hint, ?_⟩
    calc ∫ x, f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ)
        ≤ ∫ x, (L * f_seq n x + ‖x‖ ^ β * f_seq n x +
            8 * Real.exp (-(1 / 2) * ‖x‖ ^ (β / 2))) :=
          integral_mono_ae hint hdom_int hpt_ae
      _ = (L * (∫ x, f_seq n x) + ∫ x, ‖x‖ ^ β * f_seq n x) +
            ∫ x : E, 8 * Real.exp (-(1 / 2) * ‖x‖ ^ (β / 2)) := by
          rw [integral_add hi12 htail_int, integral_add hi1 (h_mom_int n), integral_const_mul]
      _ ≤ L + C₂ + ∫ x : E, 8 * Real.exp (-(1 / 2) * ‖x‖ ^ (β / 2)) := by
          rw [(hf_seq n).integral_eq_one, mul_one]
          linarith [h_mom_le n]
  exact godavarti_hero_fixed_exponent_entropy_tendsto hf_seq hf hm hf_ent one_lt_two
    (fun n ↦ (h2_bound n).1)
    ⟨L + C₂ + ∫ x : E, 8 * Real.exp (-(1 / 2) * ‖x‖ ^ (β / 2)),
      by rintro _ ⟨n, rfl⟩; exact (h2_bound n).2⟩

end GodavartiHeroCorollaries

section PieraParadaAndGGACorollaries

private lemma dominated_orlicz_pointwise_le
    {Φ : ℝ → ℝ} (hΦ_nn : ∀ t, 0 ≤ Φ t) (hΦ_mono : Monotone Φ)
    (hΦ_conv : ConvexOn ℝ univ Φ) (hΦ_cap : ∀ t ≥ 0, Φ t ≤ 4 * Real.exp (t / 4))
    {C' t_n t : ℝ} (hC' : 1 ≤ C') (ht_n_nn : 0 ≤ t_n) (ht_nn : 0 ≤ t) (hle : t_n ≤ C' * t) :
    t_n * Φ (|Real.log t_n| / 2) ≤
      ((4 + C' * Φ (Real.log C')) / 2) * t + (C' / 2) * (t * Φ |Real.log t|) := by
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one hC'
  have hlogC'_nn : 0 ≤ Real.log C' := Real.log_nonneg hC'
  have hK_nn : 0 ≤ 4 + C' * Φ (Real.log C') :=
    add_nonneg (by norm_num) (mul_nonneg hC'_pos.le (hΦ_nn _))
  have hrhs1_nn : 0 ≤ ((4 + C' * Φ (Real.log C')) / 2) * t :=
    mul_nonneg (div_nonneg hK_nn zero_le_two) ht_nn
  have hrhs2_nn : 0 ≤ (C' / 2) * (t * Φ |Real.log t|) :=
    mul_nonneg (div_nonneg hC'_pos.le zero_le_two) (mul_nonneg ht_nn (hΦ_nn _))
  rcases eq_or_lt_of_le ht_n_nn with rfl | ht_n_pos
  · simp only [zero_mul]
    exact add_nonneg hrhs1_nn hrhs2_nn
  have ht_pos : 0 < t := by
    by_contra hnot
    have ht0 : t = 0 := le_antisymm (not_lt.mp hnot) ht_nn
    subst ht0
    linarith
  set r : ℝ := t_n / t
  have hr_pos : 0 < r := div_pos ht_n_pos ht_pos
  have hr_le : r ≤ C' := (div_le_iff₀ ht_pos).mpr hle
  have htn_eq : t_n = r * t := (div_mul_cancel₀ t_n ht_pos.ne').symm
  have hlog_eq : Real.log t_n = Real.log r + Real.log t := by
    rw [htn_eq, Real.log_mul hr_pos.ne' ht_pos.ne']
  have habs_div : |Real.log t_n| / 2 ≤ (1 / 2) * |Real.log r| + (1 / 2) * |Real.log t| := by
    have htri : |Real.log t_n| ≤ |Real.log r| + |Real.log t| := by
      rw [hlog_eq]
      exact abs_add_le _ _
    linarith
  have hΦ_split : Φ (|Real.log t_n| / 2) ≤
      (1 / 2) * Φ |Real.log r| + (1 / 2) * Φ |Real.log t| := by
    have h1 := hΦ_mono habs_div
    have h2 := hΦ_conv.2 (mem_univ |Real.log r|) (mem_univ |Real.log t|)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h2
    exact h1.trans h2
  have hrΦ_bound : r * Φ |Real.log r| ≤ 4 + C' * Φ (Real.log C') := by
    by_cases hr1 : r < 1
    · set s : ℝ := -Real.log r
      have hs_pos : 0 < s := neg_pos.mpr (Real.log_neg hr_pos hr1)
      have habs_s : |Real.log r| = s := by
        dsimp [s]
        exact abs_of_neg (Real.log_neg hr_pos hr1)
      have hr_exp : r = Real.exp (-s) := by
        dsimp [s]
        rw [neg_neg, Real.exp_log hr_pos]
      have hcap := hΦ_cap s hs_pos.le
      have hprod : r * Φ |Real.log r| ≤ 4 := by
        rw [habs_s, hr_exp]
        calc Real.exp (-s) * Φ s
            ≤ Real.exp (-s) * (4 * Real.exp (s / 4)) :=
              mul_le_mul_of_nonneg_left hcap (Real.exp_pos _).le
          _ = 4 * (Real.exp (-s) * Real.exp (s / 4)) := by ring
          _ = 4 * Real.exp (-s + s / 4) := by rw [← Real.exp_add]
          _ ≤ 4 * 1 := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_) (by norm_num)
              linarith
          _ = 4 := mul_one 4
      have hsecond_nn : 0 ≤ C' * Φ (Real.log C') := mul_nonneg hC'_pos.le (hΦ_nn _)
      linarith
    · push Not at hr1
      have hlog_r_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
      have habs_r : |Real.log r| = Real.log r := abs_of_nonneg hlog_r_nn
      have hlog_le : Real.log r ≤ Real.log C' := Real.log_le_log hr_pos hr_le
      have hΦ_le : Φ |Real.log r| ≤ Φ (Real.log C') := by
        rw [habs_r]
        exact hΦ_mono hlog_le
      have hprod : r * Φ |Real.log r| ≤ C' * Φ (Real.log C') :=
        mul_le_mul hr_le hΦ_le (hΦ_nn _) hC'_pos.le
      linarith
  calc t_n * Φ (|Real.log t_n| / 2)
      ≤ t_n * ((1 / 2) * Φ |Real.log r| + (1 / 2) * Φ |Real.log t|) :=
        mul_le_mul_of_nonneg_left hΦ_split ht_n_nn
    _ = ((r * Φ |Real.log r|) / 2) * t + (r / 2) * (t * Φ |Real.log t|) := by
        rw [htn_eq]; ring
    _ ≤ ((4 + C' * Φ (Real.log C')) / 2) * t + (C' / 2) * (t * Φ |Real.log t|) := by
        have h1 : ((r * Φ |Real.log r|) / 2) * t ≤ ((4 + C' * Φ (Real.log C')) / 2) * t :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrΦ_bound zero_le_two) ht_nn
        have h2 : (r / 2) * (t * Φ |Real.log t|) ≤ (C' / 2) * (t * Φ |Real.log t|) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr_le zero_le_two)
            (mul_nonneg ht_nn (hΦ_nn _))
        linarith

/-- **Corollary 12 (`\label{cor:PP}`, Recovering Piera–Parada under `f_n ≤ C f` a.e.)**: let
`{f_n}` and `f` be Lebesgue probability densities on `E` with `f_n → f` in measure and `H(f)`
finite. If there exists `C : ℝ` such that `f_n(x) ≤ C f(x)` a.e. for all `n`, then each `H(f_n)`
is finite and `H(f_n) → H(f)`. -/
theorem piera_parada_dominated_entropy_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hm : TendstoInMeasure volume f_seq atTop f)
    (hf_ent : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    {C : ℝ} (h_dom : ∀ n, ∀ᵐ x ∂volume, f_seq n x ≤ C * f x) :
    (∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
      Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) := by
  let f_enn : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  have hf_enn_meas : AEMeasurable f_enn volume := hf.integrable.aemeasurable.ennreal_ofReal
  have hf_enn_lt : ∀ᵐ x ∂volume, f_enn x < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hlog_int_wd : Integrable (fun x ↦ Real.log (f x)) (volume.withDensity f_enn) := by
    rw [integrable_withDensity_iff_integrable_smul₀' hf_enn_meas hf_enn_lt]
    refine hf_ent.congr (ae_of_all _ fun x ↦ ?_)
    dsimp [f_enn]
    rw [ENNReal.toReal_ofReal (hf.nonneg x)]
  obtain ⟨Φ, hΦ0, hΦ_nn, hΦ_mono, hΦ_conv, hΦ_sup, hΦ_int_wd, hΦ_cap⟩ :=
    exists_convexOn_superlinear_integrable_exp_bound hlog_int_wd
  have hΦ_int : Integrable (fun x ↦ f x * Φ |Real.log (f x)|) volume := by
    rw [integrable_withDensity_iff_integrable_smul₀' hf_enn_meas hf_enn_lt] at hΦ_int_wd
    refine hΦ_int_wd.congr (ae_of_all _ fun x ↦ ?_)
    dsimp [f_enn]
    rw [ENNReal.toReal_ofReal (hf.nonneg x)]
  let Ψ : ℝ → ℝ := fun t ↦ Φ (t / 2)
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, hΦ0]
  have hΨ_nn : ∀ t ≥ 0, 0 ≤ Ψ t := fun t _ ↦ hΦ_nn (t / 2)
  have hΨ_mono : MonotoneOn Ψ (Ici 0) := fun x _ y _ hxy ↦
    hΦ_mono (div_le_div_of_nonneg_right hxy zero_le_two)
  have hΨ_conv : ConvexOn ℝ (Ici 0) Ψ := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [Ψ]
    have h2 := hΦ_conv.2 (mem_univ (x / 2)) (mem_univ (y / 2)) ha hb hab
    simp only [smul_eq_mul] at h2 ⊢
    have hlin : (a * x + b * y) / 2 = a * (x / 2) + b * (y / 2) := by ring
    rwa [hlin]
  have hΨ_sup : Tendsto (fun t ↦ Ψ t / t) atTop atTop := by
    have hev : (fun t : ℝ ↦ Ψ t / t) =ᶠ[atTop] fun t : ℝ ↦ (1 / 2 : ℝ) * (Φ (t / 2) / (t / 2)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp [Ψ]
      ring
    have hhalf_top : Tendsto (fun t : ℝ ↦ t / 2) atTop atTop :=
      (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)).congr fun t ↦ by
        dsimp [id]; ring
    exact Tendsto.congr' hev.symm
      ((hΦ_sup.comp hhalf_top).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  set C' : ℝ := max C 1
  have hC'1 : 1 ≤ C' := le_max_right C 1
  set K : ℝ := 4 + C' * Φ (Real.log C')
  have hdom_int : Integrable
      (fun x ↦ (K / 2) * f x + (C' / 2) * (f x * Φ |Real.log (f x)|)) volume :=
    (hf.integrable.const_mul (K / 2)).add (hΦ_int.const_mul (C' / 2))
  have hΨ_bound : ∀ n,
      Integrable (fun x ↦ f_seq n x * Ψ |Real.log (f_seq n x)|) volume ∧
      ∫ x, f_seq n x * Ψ |Real.log (f_seq n x)| ≤
        K / 2 + (C' / 2) * ∫ x, f x * Φ |Real.log (f x)| := by
    intro n
    have hmeas : AEStronglyMeasurable
        (fun x ↦ f_seq n x * Ψ |Real.log (f_seq n x)|) volume := by
      have hΨ_meas : Measurable Ψ := hΦ_mono.measurable.comp (measurable_id.div_const 2)
      have hlog_meas : AEMeasurable (fun x ↦ |Real.log (f_seq n x)|) volume :=
        continuous_abs.measurable.comp_aemeasurable
          (Real.measurable_log.comp_aemeasurable (hf_seq n).integrable.aemeasurable)
      exact (hf_seq n).integrable.aestronglyMeasurable.mul
        (hΨ_meas.comp_aemeasurable hlog_meas).aestronglyMeasurable
    have hpt_ae : ∀ᵐ x ∂volume,
        f_seq n x * Ψ |Real.log (f_seq n x)| ≤
          (K / 2) * f x + (C' / 2) * (f x * Φ |Real.log (f x)|) := by
      filter_upwards [h_dom n] with x hx
      have hx' : f_seq n x ≤ C' * f x :=
        hx.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (hf.nonneg x))
      exact dominated_orlicz_pointwise_le hΦ_nn hΦ_mono hΦ_conv hΦ_cap
        hC'1 ((hf_seq n).nonneg x) (hf.nonneg x) hx'
    have hnn : ∀ x, 0 ≤ f_seq n x * Ψ |Real.log (f_seq n x)| := fun x ↦
      mul_nonneg ((hf_seq n).nonneg x) (hΨ_nn _ (abs_nonneg _))
    have hint : Integrable (fun x ↦ f_seq n x * Ψ |Real.log (f_seq n x)|) volume := by
      refine hdom_int.mono' hmeas ?_
      filter_upwards [hpt_ae] with x hx
      rw [Real.norm_of_nonneg (hnn x)]
      exact hx
    refine ⟨hint, ?_⟩
    calc ∫ x, f_seq n x * Ψ |Real.log (f_seq n x)|
        ≤ ∫ x, ((K / 2) * f x + (C' / 2) * (f x * Φ |Real.log (f x)|)) :=
          integral_mono_ae hint hdom_int hpt_ae
      _ = (K / 2) * (∫ x, f x) + (C' / 2) * ∫ x, f x * Φ |Real.log (f x)| := by
          rw [integral_add (hf.integrable.const_mul (K / 2)) (hΦ_int.const_mul (C' / 2)),
            integral_const_mul, integral_const_mul]
      _ = K / 2 + (C' / 2) * ∫ x, f x * Φ |Real.log (f x)| := by
          rw [hf.integral_eq_one, mul_one]
  exact orlicz_entropy_tendsto hf_seq hf hm hf_ent
    ⟨Ψ, hΨ0, hΨ_nn, hΨ_mono, hΨ_conv, hΨ_sup, fun n ↦ (hΨ_bound n).1,
      ⟨K / 2 + (C' / 2) * ∫ x, f x * Φ |Real.log (f x)|,
        by rintro _ ⟨n, rfl⟩; exact (hΨ_bound n).2⟩⟩

/-- **Corollary 12 (`\label{cor:PP}`, Recovering Piera–Parada Theorem IV.1)**: let `{f_n}` and `f`
be Lebesgue probability densities on `E` with `f_n → f` in measure and `H(f)` finite. If `f > 0`
almost everywhere and `f_n(x) / f(x) ≤ C` almost everywhere for all `n`, then each `H(f_n)` is
finite and `H(f_n) → H(f)`. -/
theorem piera_parada_density_ratio_entropy_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hm : TendstoInMeasure volume f_seq atTop f)
    (hf_ent : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hf_pos : ∀ᵐ x ∂volume, 0 < f x)
    {C : ℝ} (h_ratio : ∀ n, ∀ᵐ x ∂volume, f_seq n x / f x ≤ C) :
    (∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
      Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) := by
  refine piera_parada_dominated_entropy_tendsto (C := C) hf_seq hf hm hf_ent fun n ↦ ?_
  filter_upwards [hf_pos, h_ratio n] with x hx_pos hx_div
  exact (div_le_iff₀ hx_pos).mp hx_div

/-- **Corollary 13 (`\label{cor:GGA}`, Recovering Ghourchian–Gohari–Amini Theorem 1)**: let
`{f_n}` and `f` be Lebesgue probability densities on `E` with `H(f)` finite. If there exist
`m, v : ℝ` and `α > 0` such that `f_n(x) ≤ m` a.e. and `∫ x, ‖x‖^α f_n(x) ≤ v` for all
`n`, and `∫ x, ‖f_n(x) - f(x)‖ → 0`, then each `H(f_n)` is finite and `H(f_n) → H(f)`. -/
theorem ghourchian_gohari_amini_tv_entropy_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hf_ent : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    {m v α : ℝ} (hα : 0 < α)
    (h_upper : ∀ n, ∀ᵐ x ∂volume, f_seq n x ≤ m)
    (h_mom_int : ∀ n, Integrable (fun x ↦ ‖x‖ ^ α * f_seq n x) volume)
    (h_mom_le : ∀ n, ∫ x, ‖x‖ ^ α * f_seq n x ≤ v)
    (h_tv : Tendsto (fun n ↦ ∫ x, ‖f_seq n x - f x‖) atTop (𝓝 0)) :
    (∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
      Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) := by
  have hm_meas : TendstoInMeasure volume f_seq atTop f :=
    ((tendsto_integral_norm_sub_iff_isUIAndTight
      (fun n ↦ (hf_seq n).integrable) hf.integrable).mp h_tv).1
  exact godavarti_hero_bounded_moment_entropy_tendsto hf_seq hf hm_meas hf_ent
    hα h_upper h_mom_int h_mom_le

end PieraParadaAndGGACorollaries

section TableRoadmapCriteria

/-- **Table 2 checkable criterion (sub-exponential Orlicz bound)**: if
`sup_n ∫ x, f_n(x) exp(s |log f_n(x)|) < ∞` for some `s > 0`, then each `H(f_n)` is finite and
`H(f_n) → H(f)`. -/
theorem subexponential_orlicz_entropy_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hm : TendstoInMeasure volume f_seq atTop f)
    (hf_ent : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    {s : ℝ} (hs : 0 < s)
    (hs_int : ∀ n, Integrable (fun x ↦ f_seq n x * Real.exp (s * |Real.log (f_seq n x)|)) volume)
    (hs_bdd : BddAbove (Set.range fun n ↦
      ∫ x, f_seq n x * Real.exp (s * |Real.log (f_seq n x)|))) :
    (∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
      Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) := by
  have hsup : Tendsto (fun t : ℝ ↦ Real.exp (s * t) / t) atTop atTop := by
    have hev : ∀ᶠ t : ℝ in atTop, (s ^ 2 / 2) * t ≤ Real.exp (s * t) / t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hexp := Real.pow_div_factorial_le_exp (s * t) (by positivity) 2
      have hfact : ((2 : ℕ)! : ℝ) = 2 := by norm_num
      rw [hfact] at hexp
      rw [le_div_iff₀ ht]
      nlinarith
    exact tendsto_atTop_mono' atTop hev
      (tendsto_id.const_mul_atTop (by positivity : 0 < s ^ 2 / 2))
  exact orlicz_entropy_tendsto_of_superlinear hf_seq hf hm hf_ent
    (fun t _ ↦ (Real.exp_pos (s * t)).le) hsup hs_int hs_bdd

/-- **Table 2 checkable criterion (barely superlinear Orlicz bound)**: if
`sup_n ∫ x, f_n(x) |log f_n(x)| log(1 + |log f_n(x)|) < ∞`, then each `H(f_n)` is finite and
`H(f_n) → H(f)`. -/
theorem barely_superlinear_orlicz_entropy_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hm : TendstoInMeasure volume f_seq atTop f)
    (hf_ent : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (h_int : ∀ n, Integrable (fun x ↦
      f_seq n x * (|Real.log (f_seq n x)| * Real.log (1 + |Real.log (f_seq n x)|))) volume)
    (h_bdd : BddAbove (Set.range fun n ↦
      ∫ x, f_seq n x * (|Real.log (f_seq n x)| * Real.log (1 + |Real.log (f_seq n x)|)))) :
    (∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
      Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) := by
  have hΨ := orliczLogOneAdd_properties
  exact orlicz_entropy_tendsto hf_seq hf hm hf_ent
    ⟨orliczLogOneAdd, hΨ.1, hΨ.2.1, hΨ.2.2.1, hΨ.2.2.2.1, hΨ.2.2.2.2.1, h_int, h_bdd⟩

private lemma summable_sq_mul_exp_neg_rpow {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hγ : 0 < γ) :
    Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ 2 * (a * Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ γ)) := by
  set m : ℕ := ⌈4 / γ⌉₊
  have hmγ : (4 : ℝ) ≤ (m : ℝ) * γ := by
    have hceil : 4 / γ ≤ (m : ℝ) := Nat.le_ceil (4 / γ)
    exact (div_le_iff₀ hγ).mp hceil
  set C : ℝ := 4 * a * (m ! : ℝ) / b ^ m
  have hsum_inv : Summable fun k : ℕ ↦ C * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have hbase : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    exact (hbase.comp_injective Nat.succ_injective).mul_left C
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum_inv
  set t : ℝ := ((k + 1 : ℕ) : ℝ)
  have ht1 : (1 : ℝ) ≤ t := by simp [t]
  have ht_pos : 0 < t := by linarith
  have hk2_le : ((k + 2 : ℕ) : ℝ) ≤ 2 * t := by
    have : ((k + 2 : ℕ) : ℝ) = t + 1 := by simp [t]; ring
    linarith
  have hk2_sq : ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * t ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hk2_le 2
    linarith
  have hexp_pow : (b * t ^ γ) ^ m / (m ! : ℝ) ≤ Real.exp (b * t ^ γ) :=
    Real.pow_div_factorial_le_exp (b * t ^ γ) (by positivity) m
  have ht4_le : t ^ (4 : ℝ) ≤ (t ^ γ) ^ m := by
    rw [← Real.rpow_natCast (t ^ γ) m, ← Real.rpow_mul ht_pos.le, mul_comm γ (m : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hmγ
  have hbm_pos : 0 < b ^ m * t ^ (4 : ℝ) := by positivity
  have hbm_le : b ^ m * t ^ (4 : ℝ) ≤ (b * t ^ γ) ^ m := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ht4_le (by positivity)
  have hexp_neg_le : Real.exp (-b * t ^ γ) ≤ (m ! : ℝ) / (b ^ m * t ^ (4 : ℝ)) := by
    have h1 : Real.exp (-b * t ^ γ) = (Real.exp (b * t ^ γ))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1; ring
    rw [h1, le_div_iff₀ hbm_pos]
    have hfac_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h2 : (b ^ m * t ^ (4 : ℝ)) / (m ! : ℝ) ≤ Real.exp (b * t ^ γ) :=
      (div_le_div_of_nonneg_right hbm_le hfac_pos.le).trans hexp_pow
    have h3 : b ^ m * t ^ (4 : ℝ) ≤ Real.exp (b * t ^ γ) * (m ! : ℝ) :=
      (div_le_iff₀ hfac_pos).mp h2
    calc (Real.exp (b * t ^ γ))⁻¹ * (b ^ m * t ^ (4 : ℝ))
        ≤ (Real.exp (b * t ^ γ))⁻¹ * (Real.exp (b * t ^ γ) * (m ! : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (m ! : ℝ) := by
          rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
  have ht4_eq : t ^ (4 : ℝ) = t ^ 2 * t ^ 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  calc ((k + 2 : ℕ) : ℝ) ^ 2 * (a * Real.exp (-b * t ^ γ))
      ≤ (4 * t ^ 2) * (a * ((m ! : ℝ) / (b ^ m * t ^ (4 : ℝ)))) := by
        refine mul_le_mul hk2_sq (mul_le_mul_of_nonneg_left hexp_neg_le ha)
          (by positivity) (by positivity)
    _ = C * (t ^ 2)⁻¹ := by
        dsimp [C]
        rw [ht4_eq]
        field_simp [ht_pos.ne', (pow_pos hb m).ne']

/-- **Table 2 checkable criterion (stretched-exponential tail)**: if
`P_{f_n}(|log f_n| > t) = ∫_{t < |log f_n|} f_n ≤ a exp(-b t^γ)` uniformly in `n` for all `t ≥ 0`
(with `a ≥ 0`, `b > 0`, `γ > 0`), then `sup_n ∫ f_n |log f_n|^2 < ∞`, each `H(f_n)` is finite,
and `H(f_n) → H(f)`. -/
theorem stretched_exponential_tail_entropy_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_seq : ∀ n, IsProbabilityDensity (f_seq n)) (hf : IsProbabilityDensity f)
    (hm : TendstoInMeasure volume f_seq atTop f)
    (hf_ent : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hγ : 0 < γ)
    (h_tail : ∀ n, ∀ t ≥ 0,
      ∫ x in {x : E | t < |Real.log (f_seq n x)|}, f_seq n x ≤ a * Real.exp (-b * t ^ γ)) :
    (∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
      Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) := by
  let g : ℕ → ℝ := fun k ↦
    ((k + 2 : ℕ) : ℝ) ^ 2 * (a * Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ γ))
  have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ by dsimp [g]; positivity
  have hg_sum : Summable g := summable_sq_mul_exp_neg_rpow ha hb hγ
  set B : ℝ := 1 + ∑' k, g k
  have hB_nn : 0 ≤ B := add_nonneg zero_le_one (tsum_nonneg hg_nn)
  have h2_bound : ∀ n,
      Integrable (fun x ↦ f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ)) volume ∧
      ∫ x, f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ) ≤ B := by
    intro n
    let S : ℕ → Set E := fun k ↦
      match k with
      | 0 => {x : E | |Real.log (f_seq n x)| ≤ 1}
      | k + 1 => {x : E | ((k + 1 : ℕ) : ℝ) < |Real.log (f_seq n x)| ∧
          |Real.log (f_seq n x)| ≤ ((k + 2 : ℕ) : ℝ)}
    have hcover : (⋃ k, S k) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      set u : ℝ := |Real.log (f_seq n x)|
      by_cases hu : u ≤ 1
      · exact ⟨0, hu⟩
      · push Not at hu
        have hceil_ge : 2 ≤ ⌈u⌉₊ := by
          by_contra hlt
          have hle1 : ⌈u⌉₊ ≤ 1 := by omega
          have : u ≤ (1 : ℝ) := (Nat.le_ceil u).trans (by exact_mod_cast hle1)
          linarith
        refine ⟨⌈u⌉₊ - 1, ?_⟩
        have hsub : ⌈u⌉₊ - 1 = (⌈u⌉₊ - 2) + 1 := by omega
        rw [hsub]
        dsimp [S]
        have h1 : (((⌈u⌉₊ - 2) + 1 : ℕ) : ℝ) < u := by
          have : ((⌈u⌉₊ - 2) + 1 : ℕ) = ⌈u⌉₊ - 1 := by omega
          rw [this]
          exact (Nat.lt_ceil.mp (by omega : ⌈u⌉₊ - 1 < ⌈u⌉₊))
        have h2 : u ≤ (((⌈u⌉₊ - 2) + 2 : ℕ) : ℝ) := by
          have : ((⌈u⌉₊ - 2) + 2 : ℕ) = ⌈u⌉₊ := by omega
          rw [this]
          exact Nat.le_ceil u
        exact ⟨h1, h2⟩
    have hlog_aemeas : AEMeasurable (fun x ↦ |Real.log (f_seq n x)|) volume :=
      continuous_abs.measurable.comp_aemeasurable
        (Real.measurable_log.comp_aemeasurable (hf_seq n).integrable.aemeasurable)
    have hS0_nm : NullMeasurableSet (S 0) volume :=
      nullMeasurableSet_le hlog_aemeas aemeasurable_const
    have hSsucc_nm : ∀ k, NullMeasurableSet (S (k + 1)) volume := fun k ↦
      (nullMeasurableSet_lt aemeasurable_const hlog_aemeas).inter
        (nullMeasurableSet_le hlog_aemeas aemeasurable_const)
    have h0_le : ∫⁻ x in S 0, ENNReal.ofReal (f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ)) ≤
        ENNReal.ofReal 1 := by
      calc ∫⁻ x in S 0, ENNReal.ofReal (f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ))
          ≤ ∫⁻ x in S 0, ENNReal.ofReal (f_seq n x) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem₀ hS0_nm] with x hx
            refine ENNReal.ofReal_le_ofReal ?_
            have hsq : |Real.log (f_seq n x)| ^ (2 : ℝ) ≤ 1 :=
              Real.rpow_le_one (abs_nonneg _) hx zero_le_two
            calc f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ)
                ≤ f_seq n x * 1 := mul_le_mul_of_nonneg_left hsq ((hf_seq n).nonneg x)
              _ = f_seq n x := mul_one _
        _ ≤ ∫⁻ x, ENNReal.ofReal (f_seq n x) := setLIntegral_le_lintegral (S 0) _
        _ = ENNReal.ofReal (∫ x, f_seq n x) :=
            (ofReal_integral_eq_lintegral_ofReal (hf_seq n).integrable
              (ae_of_all _ (hf_seq n).nonneg)).symm
        _ = ENNReal.ofReal 1 := by rw [(hf_seq n).integral_eq_one]
    have hsucc_le : ∀ k : ℕ,
        ∫⁻ x in S (k + 1), ENNReal.ofReal (f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ)) ≤
          ENNReal.ofReal (g k) := by
      intro k
      let T : Set E := {x : E | ((k + 1 : ℕ) : ℝ) < |Real.log (f_seq n x)|}
      have hsub : S (k + 1) ⊆ T := fun _ hx ↦ hx.1
      have hpt : ∀ x ∈ S (k + 1),
          ENNReal.ofReal (f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ)) ≤
            ENNReal.ofReal (((k + 2 : ℕ) : ℝ) ^ 2) * ENNReal.ofReal (f_seq n x) := by
        intro x hx
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : |Real.log (f_seq n x)| ^ (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ (abs_nonneg _) hx.2 2
        calc f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ)
            ≤ f_seq n x * ((k + 2 : ℕ) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq ((hf_seq n).nonneg x)
          _ = ((k + 2 : ℕ) : ℝ) ^ 2 * f_seq n x := mul_comm _ _
      calc ∫⁻ x in S (k + 1), ENNReal.ofReal (f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ))
          ≤ ∫⁻ x in S (k + 1),
              ENNReal.ofReal (((k + 2 : ℕ) : ℝ) ^ 2) * ENNReal.ofReal (f_seq n x) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem₀ (hSsucc_nm k)] with x hx
            exact hpt x hx
        _ = ENNReal.ofReal (((k + 2 : ℕ) : ℝ) ^ 2) *
              ∫⁻ x in S (k + 1), ENNReal.ofReal (f_seq n x) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (((k + 2 : ℕ) : ℝ) ^ 2) * ∫⁻ x in T, ENNReal.ofReal (f_seq n x) :=
            mul_le_mul_right (lintegral_mono_set hsub) _
        _ = ENNReal.ofReal (((k + 2 : ℕ) : ℝ) ^ 2) * ENNReal.ofReal (∫ x in T, f_seq n x) := by
            rw [ofReal_integral_eq_lintegral_ofReal (hf_seq n).integrable.integrableOn
              (ae_of_all _ (hf_seq n).nonneg)]
        _ = ENNReal.ofReal (((k + 2 : ℕ) : ℝ) ^ 2 * ∫ x in T, f_seq n x) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (g k) := by
            refine ENNReal.ofReal_le_ofReal ?_
            exact mul_le_mul_of_nonneg_left (h_tail n ((k + 1 : ℕ) : ℝ) (by positivity))
              (by positivity)
    have hlint_le :
        ∫⁻ x, ENNReal.ofReal (f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ)) ≤
          ENNReal.ofReal B := by
      let F : ℕ → ℝ≥0∞ := fun k ↦
        ∫⁻ x in S k, ENNReal.ofReal (f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ))
      calc ∫⁻ x, ENNReal.ofReal (f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ))
          = ∫⁻ x in ⋃ k, S k, ENNReal.ofReal (f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ)) := by
            rw [hcover, Measure.restrict_univ]
        _ ≤ ∑' k, F k := lintegral_iUnion_le S _
        _ ≤ ENNReal.ofReal B := ENNReal.tsum_le_of_sum_range_le fun N ↦ by
            cases N with
            | zero => simp
            | succ N =>
              rw [Finset.sum_range_succ']
              calc (∑ k ∈ Finset.range N, F (k + 1)) + F 0
                  ≤ (∑ k ∈ Finset.range N, ENNReal.ofReal (g k)) + ENNReal.ofReal 1 :=
                    add_le_add (Finset.sum_le_sum fun k _ ↦ hsucc_le k) h0_le
                _ = ENNReal.ofReal (∑ k ∈ Finset.range N, g k) + ENNReal.ofReal 1 := by
                    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hg_nn k]
                _ ≤ ENNReal.ofReal (∑' k, g k) + ENNReal.ofReal 1 :=
                    add_le_add
                      (ENNReal.ofReal_le_ofReal (hg_sum.sum_le_tsum _ fun k _ ↦ hg_nn k)) le_rfl
                _ = ENNReal.ofReal B := by
                    rw [add_comm, ← ENNReal.ofReal_add zero_le_one (tsum_nonneg hg_nn)]
    have hmeas : AEStronglyMeasurable
        (fun x ↦ f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ)) volume := by
      exact (hf_seq n).integrable.aestronglyMeasurable.mul
        ((measurable_id.pow_const (2 : ℝ)).comp_aemeasurable hlog_aemeas).aestronglyMeasurable
    have hnn : ∀ x, 0 ≤ f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ) := fun x ↦
      mul_nonneg ((hf_seq n).nonneg x) (Real.rpow_nonneg (abs_nonneg _) 2)
    have hfin :
        HasFiniteIntegral (fun x ↦ f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ)) volume := by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top
    have hint : Integrable (fun x ↦ f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ)) volume :=
      ⟨hmeas, hfin⟩
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas]
    calc (∫⁻ x, ENNReal.ofReal (f_seq n x * |Real.log (f_seq n x)| ^ (2 : ℝ))).toReal
        ≤ (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
      _ = B := ENNReal.toReal_ofReal hB_nn
  exact godavarti_hero_fixed_exponent_entropy_tendsto hf_seq hf hm hf_ent one_lt_two
    (fun n ↦ (h2_bound n).1) ⟨B, by rintro _ ⟨n, rfl⟩; exact (h2_bound n).2⟩

private lemma norm_rpow_le_two_rpow_add {E : Type*} [NormedAddCommGroup E] {β : ℝ} (hβ : 0 < β)
    (x y : E) :
    ‖x‖ ^ β ≤ 2 ^ β * (‖y‖ ^ β + ‖x - y‖ ^ β) := by
  have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    have h : x = y + (x - y) := by abel
    calc ‖x‖ = ‖y + (x - y)‖ := by rw [← h]
      _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le y (x - y)
  have hmax : ‖x‖ ≤ 2 * max ‖y‖ ‖x - y‖ := by
    linarith [le_max_left ‖y‖ ‖x - y‖, le_max_right ‖y‖ ‖x - y‖]
  have hrpow : ‖x‖ ^ β ≤ (2 * max ‖y‖ ‖x - y‖) ^ β :=
    Real.rpow_le_rpow (norm_nonneg x) hmax hβ.le
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg y))] at hrpow
  have hmax_le : (max ‖y‖ ‖x - y‖) ^ β ≤ ‖y‖ ^ β + ‖x - y‖ ^ β := by
    rcases le_total ‖y‖ ‖x - y‖ with h | h
    · rw [max_eq_right h]
      linarith [Real.rpow_nonneg (norm_nonneg y) β]
    · rw [max_eq_left h]
      linarith [Real.rpow_nonneg (norm_nonneg (x - y)) β]
  exact hrpow.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))

/-- **Table 2 checkable criterion (smooth additive noise convolution)**:
if `f_n = f_{X_n} * f_Z` where `f_Z` is a probability density bounded a.e. by `M` with finite
`β`-moment (`β > 0`), and `f_{X_n}` are probability densities with uniformly bounded `β`-moments
`∫ ‖y‖^β f_{X_n}(y) ≤ C₂`, then each `f_n` is a probability density with finite entropy and
`H(f_n) → H(f)` (reducing to Corollary 11). -/
theorem convolution_bounded_moment_entropy_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    {f_X : ℕ → E → ℝ} {f_Z : E → ℝ} {f_seq : ℕ → E → ℝ} {f : E → ℝ}
    (hf_X : ∀ n, IsProbabilityDensity (f_X n)) (hf_Z : IsProbabilityDensity f_Z)
    (hconv : ∀ n x, f_seq n x = ∫ y, f_X n y * f_Z (x - y))
    (hf : IsProbabilityDensity f)
    (hm : TendstoInMeasure volume f_seq atTop f)
    (hf_ent : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    {M C₂ β : ℝ} (hβ : 0 < β)
    (hZ_upper : ∀ᵐ z ∂volume, f_Z z ≤ M)
    (hX_mom_int : ∀ n, Integrable (fun y ↦ ‖y‖ ^ β * f_X n y) volume)
    (hX_mom_le : ∀ n, ∫ y, ‖y‖ ^ β * f_X n y ≤ C₂)
    (hZ_mom_int : Integrable (fun z ↦ ‖z‖ ^ β * f_Z z) volume) :
    (∀ n, IsProbabilityDensity (f_seq n)) ∧
      (∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
      Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) := by
  set M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hZ_upper' : ∀ᵐ z ∂volume, f_Z z ≤ M' :=
    hZ_upper.mono fun _ h ↦ h.trans (le_max_left M 0)
  have hZ_ae_prod : AEMeasurable (fun p : E × E ↦ f_Z (p.1 - p.2)) (volume.prod volume) :=
    hf_Z.integrable.aemeasurable.comp_quasiMeasurePreserving
      (MeasureTheory.quasiMeasurePreserving_sub (μ := volume) (ν := volume))
  have hZ_mom_nn : 0 ≤ ∫ z : E, ‖z‖ ^ β * f_Z z :=
    integral_nonneg fun z ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg z) β) (hf_Z.nonneg z)
  have hconv_props : ∀ n,
      IsProbabilityDensity (f_seq n) ∧
      (∀ x, f_seq n x ≤ M') ∧
      Integrable (fun x ↦ ‖x‖ ^ β * f_seq n x) volume ∧
      ∫ x, ‖x‖ ^ β * f_seq n x ≤ 2 ^ β * (C₂ + ∫ z : E, ‖z‖ ^ β * f_Z z) := by
    intro n
    have hX_ae_prod : AEMeasurable (fun p : E × E ↦ f_X n p.2) (volume.prod volume) :=
      (hf_X n).integrable.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hprod_ae : AEMeasurable
        (fun p : E × E ↦ ENNReal.ofReal (f_X n p.2 * f_Z (p.1 - p.2))) (volume.prod volume) :=
      (hX_ae_prod.mul hZ_ae_prod).ennreal_ofReal
    have hinner_int : ∀ x : E, Integrable (fun y ↦ f_X n y * f_Z (x - y)) volume := by
      intro x
      have hmp := Measure.measurePreserving_sub_left (volume : Measure E) x
      have hmeas_z : AEStronglyMeasurable (fun y ↦ f_Z (x - y)) volume :=
        hf_Z.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
      have hmeas_prod : AEStronglyMeasurable (fun y ↦ f_X n y * f_Z (x - y)) volume :=
        (hf_X n).integrable.aestronglyMeasurable.mul hmeas_z
      refine ((hf_X n).integrable.const_mul M').mono' hmeas_prod ?_
      filter_upwards [hmp.quasiMeasurePreserving.ae hZ_upper'] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg ((hf_X n).nonneg y) (hf_Z.nonneg _))]
      calc f_X n y * f_Z (x - y)
          ≤ f_X n y * M' := mul_le_mul_of_nonneg_left hy ((hf_X n).nonneg y)
        _ = M' * f_X n y := mul_comm _ _
    have hfn_nn : ∀ x, 0 ≤ f_seq n x := fun x ↦ by
      rw [hconv n x]
      exact integral_nonneg fun y ↦ mul_nonneg ((hf_X n).nonneg y) (hf_Z.nonneg _)
    have hfn_le : ∀ x, f_seq n x ≤ M' := fun x ↦ by
      rw [hconv n x]
      have hmp := Measure.measurePreserving_sub_left (volume : Measure E) x
      calc ∫ y, f_X n y * f_Z (x - y)
          ≤ ∫ y, M' * f_X n y := by
            refine integral_mono_ae (hinner_int x) ((hf_X n).integrable.const_mul M') ?_
            filter_upwards [hmp.quasiMeasurePreserving.ae hZ_upper'] with y hy
            calc f_X n y * f_Z (x - y)
                ≤ f_X n y * M' := mul_le_mul_of_nonneg_left hy ((hf_X n).nonneg y)
              _ = M' * f_X n y := mul_comm _ _
        _ = M' * ∫ y, f_X n y := integral_const_mul M' _
        _ = M' := by rw [(hf_X n).integral_eq_one, mul_one]
    have hfn_ofReal : ∀ x,
        ENNReal.ofReal (f_seq n x) = ∫⁻ y, ENNReal.ofReal (f_X n y * f_Z (x - y)) := fun x ↦ by
      rw [hconv n x]
      exact ofReal_integral_eq_lintegral_ofReal (hinner_int x)
        (ae_of_all _ fun y ↦ mul_nonneg ((hf_X n).nonneg y) (hf_Z.nonneg _))
    have hfn_meas_enn : AEMeasurable (fun x ↦ ENNReal.ofReal (f_seq n x)) volume := by
      have h := hprod_ae.lintegral_prod_right'
      exact h.congr (ae_of_all _ fun x ↦ (hfn_ofReal x).symm)
    have hfn_meas : AEStronglyMeasurable (f_seq n) volume := by
      have h := hfn_meas_enn.ennreal_toReal.aestronglyMeasurable
      exact h.congr (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (hfn_nn x))
    have hfn_lint_eq : ∫⁻ x, ENNReal.ofReal (f_seq n x) = ENNReal.ofReal 1 := by
      calc ∫⁻ x, ENNReal.ofReal (f_seq n x)
          = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f_X n y * f_Z (x - y)) := by
            simp_rw [hfn_ofReal]
        _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (f_X n y * f_Z (x - y)) :=
            lintegral_lintegral_swap hprod_ae
        _ = ∫⁻ y, ENNReal.ofReal (f_X n y) * ∫⁻ x, ENNReal.ofReal (f_Z (x - y)) := by
            refine lintegral_congr fun y ↦ ?_
            simp_rw [ENNReal.ofReal_mul ((hf_X n).nonneg y)]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ∫⁻ y, ENNReal.ofReal (f_X n y) * ENNReal.ofReal 1 := by
            refine lintegral_congr fun y ↦ ?_
            congr 1
            rw [MeasureTheory.lintegral_sub_right_eq_self (fun z ↦ ENNReal.ofReal (f_Z z)) y,
              ← ofReal_integral_eq_lintegral_ofReal hf_Z.integrable (ae_of_all _ hf_Z.nonneg),
              hf_Z.integral_eq_one]
        _ = ENNReal.ofReal 1 := by
            simp only [ENNReal.ofReal_one, mul_one]
            rw [← ofReal_integral_eq_lintegral_ofReal (hf_X n).integrable
              (ae_of_all _ (hf_X n).nonneg), (hf_X n).integral_eq_one, ENNReal.ofReal_one]
    have hfn_int : Integrable (f_seq n) volume :=
      ⟨hfn_meas, by rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hfn_nn), hfn_lint_eq]
                    exact ENNReal.ofReal_lt_top⟩
    have hfn_int_one : ∫ x, f_seq n x = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hfn_nn) hfn_meas, hfn_lint_eq,
        ENNReal.toReal_ofReal zero_le_one]
    have hpd : IsProbabilityDensity (f_seq n) := ⟨hfn_nn, hfn_int, hfn_int_one⟩
    have hmom_nn : ∀ x, 0 ≤ ‖x‖ ^ β * f_seq n x := fun x ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg x) β) (hfn_nn x)
    have hmom_meas : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ β * f_seq n x) volume :=
      ((continuous_norm.measurable.pow_const β).aestronglyMeasurable).mul hfn_meas
    have hX_mom_nn : 0 ≤ ∫ y : E, ‖y‖ ^ β * f_X n y :=
      integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg y) β) ((hf_X n).nonneg y)
    have hC₂_nn : 0 ≤ C₂ := hX_mom_nn.trans (hX_mom_le n)
    have hterm1_ae : AEMeasurable
        (fun p : E × E ↦ ENNReal.ofReal (‖p.2‖ ^ β * f_X n p.2 * f_Z (p.1 - p.2)))
        (volume.prod volume) := by
      have h1 : AEMeasurable (fun p : E × E ↦ ‖p.2‖ ^ β * f_X n p.2) (volume.prod volume) :=
        (hX_mom_int n).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact (h1.mul hZ_ae_prod).ennreal_ofReal
    have hterm2_ae : AEMeasurable
        (fun p : E × E ↦ ENNReal.ofReal (f_X n p.2 * (‖p.1 - p.2‖ ^ β * f_Z (p.1 - p.2))))
        (volume.prod volume) := by
      have h2 : AEMeasurable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ β * f_Z (p.1 - p.2))
          (volume.prod volume) :=
        hZ_mom_int.aemeasurable.comp_quasiMeasurePreserving
          (MeasureTheory.quasiMeasurePreserving_sub (μ := volume) (ν := volume))
      exact (hX_ae_prod.mul h2).ennreal_ofReal
    have hI1 :
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖y‖ ^ β * f_X n y * f_Z (x - y)) =
          ENNReal.ofReal (∫ y, ‖y‖ ^ β * f_X n y) := by
      rw [lintegral_lintegral_swap hterm1_ae]
      calc ∫⁻ y, ∫⁻ x, ENNReal.ofReal (‖y‖ ^ β * f_X n y * f_Z (x - y))
          = ∫⁻ y, ENNReal.ofReal (‖y‖ ^ β * f_X n y) * ∫⁻ x, ENNReal.ofReal (f_Z (x - y)) := by
            refine lintegral_congr fun y ↦ ?_
            simp_rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg y) β)
              ((hf_X n).nonneg y))]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ∫⁻ y, ENNReal.ofReal (‖y‖ ^ β * f_X n y) := by
            refine lintegral_congr fun y ↦ ?_
            rw [MeasureTheory.lintegral_sub_right_eq_self (fun z ↦ ENNReal.ofReal (f_Z z)) y,
              ← ofReal_integral_eq_lintegral_ofReal hf_Z.integrable (ae_of_all _ hf_Z.nonneg),
              hf_Z.integral_eq_one, ENNReal.ofReal_one, mul_one]
        _ = ENNReal.ofReal (∫ y, ‖y‖ ^ β * f_X n y) :=
            (ofReal_integral_eq_lintegral_ofReal (hX_mom_int n)
              (ae_of_all _ fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg y) β)
                ((hf_X n).nonneg y))).symm
    have hI2 :
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f_X n y * (‖x - y‖ ^ β * f_Z (x - y))) =
          ENNReal.ofReal (∫ z, ‖z‖ ^ β * f_Z z) := by
      rw [lintegral_lintegral_swap hterm2_ae]
      calc ∫⁻ y, ∫⁻ x, ENNReal.ofReal (f_X n y * (‖x - y‖ ^ β * f_Z (x - y)))
          = ∫⁻ y, ENNReal.ofReal (f_X n y) *
              ∫⁻ x, ENNReal.ofReal (‖x - y‖ ^ β * f_Z (x - y)) := by
            refine lintegral_congr fun y ↦ ?_
            simp_rw [ENNReal.ofReal_mul ((hf_X n).nonneg y)]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ∫⁻ y, ENNReal.ofReal (f_X n y) * ENNReal.ofReal (∫ z, ‖z‖ ^ β * f_Z z) := by
            refine lintegral_congr fun y ↦ ?_
            congr 1
            rw [MeasureTheory.lintegral_sub_right_eq_self
              (fun z ↦ ENNReal.ofReal (‖z‖ ^ β * f_Z z)) y,
              ← ofReal_integral_eq_lintegral_ofReal hZ_mom_int
                (ae_of_all _ fun z ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg z) β)
                  (hf_Z.nonneg z))]
        _ = ENNReal.ofReal (∫ z, ‖z‖ ^ β * f_Z z) := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
              ← ofReal_integral_eq_lintegral_ofReal (hf_X n).integrable
                (ae_of_all _ (hf_X n).nonneg),
              (hf_X n).integral_eq_one, ENNReal.ofReal_one, one_mul]
    have hmom_lint_le :
        ∫⁻ x, ENNReal.ofReal (‖x‖ ^ β * f_seq n x) ≤
          ENNReal.ofReal (2 ^ β * (C₂ + ∫ z : E, ‖z‖ ^ β * f_Z z)) := by
      have hstep : ∀ x : E,
          ENNReal.ofReal (‖x‖ ^ β * f_seq n x) ≤
            ENNReal.ofReal (2 ^ β) *
              ((∫⁻ y, ENNReal.ofReal (‖y‖ ^ β * f_X n y * f_Z (x - y))) +
                ∫⁻ y, ENNReal.ofReal (f_X n y * (‖x - y‖ ^ β * f_Z (x - y)))) := by
        intro x
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) β), hfn_ofReal x,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ∫⁻ y, ENNReal.ofReal (‖x‖ ^ β) * ENNReal.ofReal (f_X n y * f_Z (x - y))
            ≤ ∫⁻ y, ENNReal.ofReal (2 ^ β) *
                (ENNReal.ofReal (‖y‖ ^ β * f_X n y * f_Z (x - y)) +
                  ENNReal.ofReal (f_X n y * (‖x - y‖ ^ β * f_Z (x - y)))) := by
              refine lintegral_mono fun y ↦ ?_
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) β),
                ← ENNReal.ofReal_add
                  (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg y) β) ((hf_X n).nonneg y))
                    (hf_Z.nonneg _))
                  (mul_nonneg ((hf_X n).nonneg y)
                    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) β) (hf_Z.nonneg _))),
                ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hnr := norm_rpow_le_two_rpow_add hβ x y
              have hprod_nn : 0 ≤ f_X n y * f_Z (x - y) :=
                mul_nonneg ((hf_X n).nonneg y) (hf_Z.nonneg _)
              calc ‖x‖ ^ β * (f_X n y * f_Z (x - y))
                  ≤ (2 ^ β * (‖y‖ ^ β + ‖x - y‖ ^ β)) * (f_X n y * f_Z (x - y)) :=
                    mul_le_mul_of_nonneg_right hnr hprod_nn
                _ = 2 ^ β * (‖y‖ ^ β * f_X n y * f_Z (x - y) +
                      f_X n y * (‖x - y‖ ^ β * f_Z (x - y))) := by ring
          _ = ENNReal.ofReal (2 ^ β) *
                ∫⁻ y, (ENNReal.ofReal (‖y‖ ^ β * f_X n y * f_Z (x - y)) +
                  ENNReal.ofReal (f_X n y * (‖x - y‖ ^ β * f_Z (x - y)))) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal (2 ^ β) *
                ((∫⁻ y, ENNReal.ofReal (‖y‖ ^ β * f_X n y * f_Z (x - y))) +
                  ∫⁻ y, ENNReal.ofReal (f_X n y * (‖x - y‖ ^ β * f_Z (x - y)))) := by
              congr 1
              refine lintegral_add_left' ?_ _
              have hmp := Measure.measurePreserving_sub_left (volume : Measure E) x
              have hz : AEMeasurable (fun y ↦ f_Z (x - y)) volume :=
                hf_Z.integrable.aemeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
              exact ((hX_mom_int n).aemeasurable.mul hz).ennreal_ofReal
      calc ∫⁻ x, ENNReal.ofReal (‖x‖ ^ β * f_seq n x)
          ≤ ∫⁻ x, ENNReal.ofReal (2 ^ β) *
              ((∫⁻ y, ENNReal.ofReal (‖y‖ ^ β * f_X n y * f_Z (x - y))) +
                ∫⁻ y, ENNReal.ofReal (f_X n y * (‖x - y‖ ^ β * f_Z (x - y)))) :=
            lintegral_mono hstep
        _ = ENNReal.ofReal (2 ^ β) *
              ∫⁻ x, ((∫⁻ y, ENNReal.ofReal (‖y‖ ^ β * f_X n y * f_Z (x - y))) +
                ∫⁻ y, ENNReal.ofReal (f_X n y * (‖x - y‖ ^ β * f_Z (x - y)))) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (2 ^ β) *
              ((∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖y‖ ^ β * f_X n y * f_Z (x - y))) +
                ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f_X n y * (‖x - y‖ ^ β * f_Z (x - y)))) := by
            congr 1
            exact lintegral_add_left' hterm1_ae.lintegral_prod_right' _
        _ = ENNReal.ofReal (2 ^ β) *
              (ENNReal.ofReal (∫ y, ‖y‖ ^ β * f_X n y) +
                ENNReal.ofReal (∫ z, ‖z‖ ^ β * f_Z z)) := by
            rw [hI1, hI2]
        _ = ENNReal.ofReal (2 ^ β * ((∫ y, ‖y‖ ^ β * f_X n y) + ∫ z, ‖z‖ ^ β * f_Z z)) := by
            rw [← ENNReal.ofReal_add hX_mom_nn hZ_mom_nn, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (2 ^ β * (C₂ + ∫ z, ‖z‖ ^ β * f_Z z)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            exact mul_le_mul_of_nonneg_left (add_le_add (hX_mom_le n) le_rfl) (by positivity)
    have hmom_int : Integrable (fun x ↦ ‖x‖ ^ β * f_seq n x) volume :=
      ⟨hmom_meas, by
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hmom_nn)]
        exact hmom_lint_le.trans_lt ENNReal.ofReal_lt_top⟩
    have hmom_le : ∫ x, ‖x‖ ^ β * f_seq n x ≤ 2 ^ β * (C₂ + ∫ z : E, ‖z‖ ^ β * f_Z z) := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hmom_nn) hmom_meas]
      calc (∫⁻ x, ENNReal.ofReal (‖x‖ ^ β * f_seq n x)).toReal
          ≤ (ENNReal.ofReal (2 ^ β * (C₂ + ∫ z : E, ‖z‖ ^ β * f_Z z))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hmom_lint_le
        _ = 2 ^ β * (C₂ + ∫ z : E, ‖z‖ ^ β * f_Z z) :=
            ENNReal.toReal_ofReal (mul_nonneg (by positivity) (add_nonneg hC₂_nn hZ_mom_nn))
    exact ⟨hpd, hfn_le, hmom_int, hmom_le⟩
  have hmain := godavarti_hero_bounded_moment_entropy_tendsto
    (fun n ↦ (hconv_props n).1) hf hm hf_ent hβ
    (fun n ↦ ae_of_all _ (hconv_props n).2.1)
    (fun n ↦ (hconv_props n).2.2.1)
    (fun n ↦ (hconv_props n).2.2.2)
  exact ⟨fun n ↦ (hconv_props n).1, hmain.1, hmain.2⟩

end TableRoadmapCriteria

end Papers.arxiv_2602_13493
