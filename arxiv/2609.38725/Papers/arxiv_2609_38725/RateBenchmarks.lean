module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Joint Source-Channel Coding
   of Gaussian Sources over Block Erasure Channels: Nonasymptotic Bounds and Channel-Uniform
   Normal Approximations", arXiv:2609.38725 (v2), https://arxiv.org/abs/2609.38725v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38725.Blocklengths
public import Papers.arxiv_2609_38725.Codes
public import Papers.arxiv_2609_38725.SeparateCoding

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2609_38725.NonasymptoticAchievability
import Papers.arxiv_2609_38725.SemiAsymptoticAchievability
import Papers.arxiv_2609_38725.SemiAsymptoticConverse
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Stationary Asymptotic Optimal Rate and Numerical Benchmark Checks

Asymptotic rate limits for stationary block erasure channels, Figure 1 benchmark verification,
and joint intended-domain non-vacuity checks for `arXiv:2609.38725v2` under standard Lean axioms:

1. **Stationary asymptotic optimal rate**: convergence of $R_A(n)$, $R_{\mathrm{det}}^\star(n)$,
   $R^\star(n)$, $R_C(n)$, and $\widetilde{R}(n)$ to
   $C / R(d) = (1 - p) \log(2^m) / (\frac{1}{2} \log(\sigma^2 / d))$ as $n \to \infty$ for all
   `m : ℕ`, `p ∈ [0, 1]`, `σ > 0`, `d ∈ (0, σ^2)`, and `ε ∈ (0, 1)`.
2. **Numerical benchmark and joint non-vacuity**: verification that
   $((1 - 0.1) \log(2^{100})) / R(0.1) \in (54.185, 54.186)$ (matching `54.1854`), and joint
   intended-domain inhabitation witnesses for operational JSCC and optimized-SSCC blocklengths.

## Main declarations

- `Papers.arxiv_2609_38725.tendsto_achievableRate_stationary`,
  `Papers.arxiv_2609_38725.tendsto_converseRate_stationary`,
  `Papers.arxiv_2609_38725.tendsto_optDeterministicRate_stationary`,
  `Papers.arxiv_2609_38725.tendsto_optRate_stationary`,
  `Papers.arxiv_2609_38725.tendsto_normalApproxRate_stationary`
- `Papers.arxiv_2609_38725.benchmark_asymptoticRate_mem_Ioo`,
  `Papers.arxiv_2609_38725.exists_intended_domain_nonempty_blocklengths`,
  `Papers.arxiv_2609_38725.exists_intended_domain_ssccOptBlocklength`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.38725v2`):
- Section VI, Numerical Evaluation (`\label{sec:numerical-evaluation}`, Figure
  `\label{RA_vs_RC}`, L1748–1793).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38725

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

private lemma gaussianRateDistortion_pos {σ d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) : 0 < gaussianRateDistortion σ d := by
  rw [gaussianRateDistortion_of_lt hd.1 hd.2]
  exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hd.1).mpr hd.2))

private lemma blecMean_const_eq (m n : ℕ) (p : ℝ) :
    blecMean m n (fun _ : Fin n ↦ p) = (n : ℝ) * ((1 - p) * Real.log ((2 : ℝ) ^ m)) := by
  rw [blecMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma blecVariance_const_eq (m n : ℕ) (p : ℝ) :
    blecVariance m n (fun _ : Fin n ↦ p) =
      (n : ℝ) * ((Real.log ((2 : ℝ) ^ m)) ^ 2 * (p * (1 - p))) := by
  rw [blecVariance_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma real_log_le_two_mul_sqrt {k : ℕ} (hk : 1 ≤ k) : Real.log (k : ℝ) ≤ 2 * √(k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsqk_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hlog : Real.log (k : ℝ) = 2 * Real.log (√(k : ℝ)) := by
    conv_lhs => rw [← Real.sq_sqrt hk_pos.le, Real.log_pow, Nat.cast_ofNat]
  have hlin : Real.log (√(k : ℝ)) ≤ √(k : ℝ) :=
    (Real.log_le_sub_one_of_pos hsqk_pos).trans (by linarith)
  linarith

private lemma eventually_achievableRate_lower (m : ℕ) {p σ d ε : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2))
    (hε : ε ∈ Ioo (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ((1 - p) * Real.log ((2 : ℝ) ^ m)) / gaussianRateDistortion σ d - η ≤
        achievableRate m n (fun _ : Fin n ↦ p) σ d ε := by
  let L : ℝ := ((1 - p) * Real.log ((2 : ℝ) ^ m)) / gaussianRateDistortion σ d
  have hR_pos : 0 < gaussianRateDistortion σ d := gaussianRateDistortion_pos hd
  rcases le_or_gt L (η / 2) with hL_sm | hL_lg
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hnn : 0 ≤ achievableRate m n (fun _ : Fin n ↦ p) σ d ε := by
      rw [achievableRate_def]; positivity
    linarith
  · let δr : ℝ := η / 2
    have hδr_pos : 0 < δr := by positivity
    let r : ℝ := L - δr
    have hr_pos : 0 < r := by dsimp [r, δr]; linarith
    obtain ⟨k₀, hk₀, C, _, hach⟩ := semi_asymptotic_achievability.{0} hσ hd hε m
    let V₀ : ℝ := (Real.log ((2 : ℝ) ^ m)) ^ 2 * (p * (1 - p))
    have hV₀_nn : 0 ≤ V₀ := by
      dsimp [V₀]; exact mul_nonneg (sq_nonneg _) (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
    let M₀ : ℝ := |stdNormalUpperQuantile ε| * √(r / 2 + V₀) + √r
    have hM₀_nn : 0 ≤ M₀ := by positivity
    let N : ℕ := max 1 (max (Nat.ceil ((k₀ : ℝ) / r)) (max (Nat.ceil (1 / δr))
      (max (Nat.ceil (2 * C / (δr * gaussianRateDistortion σ d)))
        (Nat.ceil ((2 * M₀ / (δr * gaussianRateDistortion σ d)) ^ 2)))))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hkr_ge : (k₀ : ℝ) ≤ r * (n : ℝ) := by
      have h1 : (k₀ : ℝ) / r ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
        exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
      exact ((div_le_iff₀ hr_pos).mp h1).trans_eq (mul_comm _ _)
    let k : ℕ := Nat.floor (r * (n : ℝ))
    have hk_ge_k₀ : k₀ ≤ k := Nat.le_floor hkr_ge
    have hk1 : 1 ≤ k := hk₀.trans hk_ge_k₀
    have hk_le_rn : (k : ℝ) ≤ r * (n : ℝ) := Nat.floor_le (mul_nonneg hr_pos.le hn_pos.le)
    have hC_le : C ≤ (n : ℝ) * (δr * gaussianRateDistortion σ d / 2) := by
      have h1 : 2 * C / (δr * gaussianRateDistortion σ d) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
        exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))))
      have h2 := (div_le_iff₀ (mul_pos hδr_pos hR_pos)).mp h1
      linarith
    have hM₀_le : M₀ * √(n : ℝ) ≤ (n : ℝ) * (δr * gaussianRateDistortion σ d / 2) := by
      have h1 : (2 * M₀ / (δr * gaussianRateDistortion σ d)) ^ 2 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans hn)))))
      have hsqrt : 2 * M₀ / (δr * gaussianRateDistortion σ d) ≤ √(n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * M₀ / (δr * gaussianRateDistortion σ d))]
        exact Real.sqrt_le_sqrt h1
      have hmul := mul_le_mul_of_nonneg_right hsqrt (mul_pos hδr_pos hR_pos).le
      have hrew : (2 * M₀ / (δr * gaussianRateDistortion σ d)) *
          (δr * gaussianRateDistortion σ d) = 2 * M₀ := by
        field_simp [hδr_pos.ne', hR_pos.ne']
      rw [hrew] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (n : ℝ))
      have hmul_rhs : √(n : ℝ) * (δr * gaussianRateDistortion σ d) * √(n : ℝ) =
          (n : ℝ) * (δr * gaussianRateDistortion σ d) := by
        rw [mul_right_comm, Real.mul_self_sqrt hn_pos.le]
      rw [hmul_rhs] at hmul2
      linarith
    have hsum_V : (Real.log ((2 : ℝ) ^ m)) ^ 2 * ∑ _i : Fin n, p * (1 - p) = (n : ℝ) * V₀ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [V₀]; ring
    have hsqrt_V : √((k : ℝ) / 2 + (Real.log ((2 : ℝ) ^ m)) ^ 2 * ∑ _i : Fin n, p * (1 - p)) ≤
        √(r / 2 + V₀) * √(n : ℝ) := by
      rw [hsum_V, ← Real.sqrt_mul (by positivity : 0 ≤ r / 2 + V₀)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlog_ub : (1 / 2 : ℝ) * Real.log (k : ℝ) ≤ √r * √(n : ℝ) := by
      calc (1 / 2 : ℝ) * Real.log (k : ℝ)
          ≤ (1 / 2 : ℝ) * (2 * √(k : ℝ)) :=
            mul_le_mul_of_nonneg_left (real_log_le_two_mul_sqrt hk1) (by norm_num)
        _ = √(k : ℝ) := by ring
        _ ≤ √(r * (n : ℝ)) := Real.sqrt_le_sqrt hk_le_rn
        _ = √r * √(n : ℝ) := Real.sqrt_mul hr_pos.le (n : ℝ)
    have hlhs_le :
        √((k : ℝ) / 2 + (Real.log ((2 : ℝ) ^ m)) ^ 2 * ∑ _i : Fin n, p * (1 - p)) *
            stdNormalUpperQuantile ε + (1 / 2 : ℝ) * Real.log (k : ℝ) + C ≤
          (n : ℝ) * (δr * gaussianRateDistortion σ d) := by
      have hq1 : √((k : ℝ) / 2 + (Real.log ((2 : ℝ) ^ m)) ^ 2 * ∑ _i : Fin n, p * (1 - p)) *
            stdNormalUpperQuantile ε ≤
          |stdNormalUpperQuantile ε| * (√(r / 2 + V₀) * √(n : ℝ)) := by
        calc √((k : ℝ) / 2 + (Real.log ((2 : ℝ) ^ m)) ^ 2 * ∑ _i : Fin n, p * (1 - p)) *
              stdNormalUpperQuantile ε
            ≤ √((k : ℝ) / 2 + (Real.log ((2 : ℝ) ^ m)) ^ 2 * ∑ _i : Fin n, p * (1 - p)) *
                |stdNormalUpperQuantile ε| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)
          _ = |stdNormalUpperQuantile ε| *
                √((k : ℝ) / 2 + (Real.log ((2 : ℝ) ^ m)) ^ 2 * ∑ _i : Fin n, p * (1 - p)) := by
              ring
          _ ≤ |stdNormalUpperQuantile ε| * (√(r / 2 + V₀) * √(n : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_V (abs_nonneg _)
      dsimp [M₀] at hM₀_le
      linarith
    have hrhs_ge : (n : ℝ) * (δr * gaussianRateDistortion σ d) ≤
        Real.log ((2 : ℝ) ^ m) * ∑ _i : Fin n, (1 - p) - ((k : ℝ) / 2) * Real.log (σ ^ 2 / d) := by
      have hsum_1mp : Real.log ((2 : ℝ) ^ m) * ∑ _i : Fin n, (1 - p) =
          (n : ℝ) * (L * gaussianRateDistortion σ d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [L]; field_simp [hR_pos.ne']
      have hRd_eq : ((k : ℝ) / 2) * Real.log (σ ^ 2 / d) =
          (k : ℝ) * gaussianRateDistortion σ d := by
        rw [gaussianRateDistortion_of_lt hd.1 hd.2]; ring
      rw [hsum_1mp, hRd_eq]
      have hkR : (k : ℝ) * gaussianRateDistortion σ d ≤ r * (n : ℝ) * gaussianRateDistortion σ d :=
        mul_le_mul_of_nonneg_right hk_le_rn hR_pos.le
      dsimp [r] at hkR; linarith
    have hbound := (hach n (fun _ ↦ hp) hk_ge_k₀ (hlhs_le.trans hrhs_ge)).1
    have hk_le_sSup : k ≤ achievableBlocklength m n (fun _ : Fin n ↦ p) σ d ε := by
      rw [achievableBlocklength_def]
      exact le_csSup (bddAbove_achievableBlocklengthSet m n (fun _ ↦ hp) hσ hd hε) ⟨hk1, hbound⟩
    have h1n_le : 1 / (n : ℝ) ≤ δr := by
      have h1 : 1 / δr ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
        exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans hn))))
      rw [div_le_iff₀ hn_pos]
      have := (div_le_iff₀ hδr_pos).mp h1
      linarith
    have hlt_k : r * (n : ℝ) - 1 < (k : ℝ) := by linarith [Nat.lt_floor_add_one (r * (n : ℝ))]
    have hrate_ge : L - η ≤ (k : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have hmul : (1 / (n : ℝ)) * (n : ℝ) ≤ δr * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h1n_le hn_pos.le
      rw [one_div_mul_cancel hn_pos.ne'] at hmul
      dsimp [r, δr] at hlt_k hmul ⊢; linarith
    have hrate_mono : (k : ℝ) / (n : ℝ) ≤ achievableRate m n (fun _ : Fin n ↦ p) σ d ε := by
      rw [achievableRate_def]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hk_le_sSup) hn_pos.le
    exact hrate_ge.trans hrate_mono

private lemma eventually_converseRate_upper (m : ℕ) {p σ d ε : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2))
    (hε : ε ∈ Ioo (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      converseRate m n (fun _ : Fin n ↦ p) σ d ε ≤
        ((1 - p) * Real.log ((2 : ℝ) ^ m)) / gaussianRateDistortion σ d + η := by
  let L : ℝ := ((1 - p) * Real.log ((2 : ℝ) ^ m)) / gaussianRateDistortion σ d
  have hR_pos : 0 < gaussianRateDistortion σ d := gaussianRateDistortion_pos hd
  have hL_nn : 0 ≤ L := div_nonneg (mul_nonneg (sub_nonneg.mpr hp.2)
    (Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))) hR_pos.le
  have hδ : d / σ ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hd.1 (sq_pos_of_pos hσ), (div_lt_one (sq_pos_of_pos hσ)).mpr hd.2⟩
  obtain ⟨k₂, _, D, hD, hnorm⟩ := abs_sphericalCapConverseBound_sub_normal_le hδ m
  let δr : ℝ := η / 2
  have hδr_pos : 0 < δr := by positivity
  let r : ℝ := L + δr
  have hr_pos : 0 < r := by positivity
  let η₀ : ℝ := (1 - ε) / 2
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; linarith [hε.2]
  let V₀ : ℝ := (Real.log ((2 : ℝ) ^ m)) ^ 2 * (p * (1 - p))
  have hV₀_nn : 0 ≤ V₀ := by
    dsimp [V₀]; exact mul_nonneg (sq_nonneg _) (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
  let c₁ : ℝ := gaussianRateDistortion σ d * δr / r
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let c₂ : ℝ := √(1 / 2 + V₀ / r)
  let A : ℝ := |stdNormalUpperQuantile η₀| * c₂
  have hA_nn : 0 ≤ A := by positivity
  let K_fix : ℕ := max k₂ (max (Nat.ceil ((D / η₀) ^ 2 + 1)) (Nat.ceil ((A / c₁) ^ 2)))
  let N : ℕ := max 1 (max (Nat.ceil ((K_fix : ℝ) / r)) (Nat.ceil (1 / δr)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hK_le_rn : (K_fix : ℝ) ≤ r * (n : ℝ) := by
    have h1 : (K_fix : ℝ) / r ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
    exact ((div_le_iff₀ hr_pos).mp h1).trans_eq (mul_comm _ _)
  have hk_ub : converseBlocklength m n (fun _ : Fin n ↦ p) σ d ε ≤ Nat.floor (r * (n : ℝ)) := by
    rw [converseBlocklength_def]
    refine csSup_le' fun k hk ↦ ?_
    by_contra hlt
    have hk_gt_rn : r * (n : ℝ) < (k : ℝ) := by
      have hk_ge : Nat.floor (r * (n : ℝ)) + 1 ≤ k := Nat.lt_of_not_le hlt
      exact (Nat.lt_floor_add_one (r * (n : ℝ))).trans_le (by exact_mod_cast hk_ge)
    have hk_ge_K : K_fix ≤ k := by exact_mod_cast (hK_le_rn.trans hk_gt_rn.le)
    have hk_k₂ : k₂ ≤ k := (le_max_left _ _).trans hk_ge_K
    have hk_D : ((D / η₀) ^ 2 + 1 : ℝ) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hk_ge_K)))
    have hk_A : (A / c₁) ^ 2 ≤ (k : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hk_ge_K)))
    have hsqk_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk.1)
    have hDlt : D / √(k : ℝ) < η₀ := by
      have hlt_sqrt : D / η₀ < √(k : ℝ) := by
        rw [← Real.sqrt_sq (div_pos hD hη₀_pos).le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      rw [div_lt_iff₀ hsqk_pos]
      calc D = η₀ * (D / η₀) := by field_simp [hη₀_pos.ne']
        _ < η₀ * √(k : ℝ) := mul_lt_mul_of_pos_left hlt_sqrt hη₀_pos
    have hn_le_kr : (n : ℝ) ≤ (k : ℝ) / r := (le_div_iff₀ hr_pos).mpr (by linarith)
    have hmean_gap : blecMean m n (fun _ ↦ p) - (k : ℝ) * gaussianRateDistortion σ d ≤
        -c₁ * (k : ℝ) := by
      rw [blecMean_const_eq]
      have h1 : (n : ℝ) * ((1 - p) * Real.log ((2 : ℝ) ^ m)) =
          (n : ℝ) * (L * gaussianRateDistortion σ d) := by
        dsimp [L]; field_simp [hR_pos.ne']
      rw [h1]
      have h2 : (n : ℝ) * (L * gaussianRateDistortion σ d) ≤
          ((k : ℝ) / r) * (L * gaussianRateDistortion σ d) :=
        mul_le_mul_of_nonneg_right hn_le_kr (mul_nonneg hL_nn hR_pos.le)
      have h3 : ((k : ℝ) / r) * (L * gaussianRateDistortion σ d) -
          (k : ℝ) * gaussianRateDistortion σ d = -c₁ * (k : ℝ) := by
        dsimp [c₁, r]; field_simp [hr_pos.ne']; ring
      linarith
    have hS_ub : combinedStdDev m n k (fun _ ↦ p) ≤ c₂ * √(k : ℝ) := by
      rw [combinedStdDev_def, blecVariance_const_eq,
        ← Real.sqrt_mul (by positivity : 0 ≤ 1 / 2 + V₀ / r)]
      exact Real.sqrt_le_sqrt (by
        have hV : (n : ℝ) * V₀ ≤ ((k : ℝ) / r) * V₀ := mul_le_mul_of_nonneg_right hn_le_kr hV₀_nn
        have hrew : (1 / 2 + V₀ / r) * (k : ℝ) = (k : ℝ) / 2 + ((k : ℝ) / r) * V₀ := by ring
        linarith)
    have hAc : A * √(k : ℝ) ≤ c₁ * (k : ℝ) := by
      have hsqrt : A / c₁ ≤ √(k : ℝ) := by
        rw [← Real.sqrt_sq (div_nonneg hA_nn hc₁_pos.le)]
        exact Real.sqrt_le_sqrt hk_A
      have hmul := mul_le_mul_of_nonneg_right hsqrt hc₁_pos.le
      rw [div_mul_cancel₀ A hc₁_pos.ne'] at hmul
      calc A * √(k : ℝ) ≤ (√(k : ℝ) * c₁) * √(k : ℝ) := mul_le_mul_of_nonneg_right hmul hsqk_pos.le
        _ = c₁ * (√(k : ℝ) * √(k : ℝ)) := by ring
        _ = c₁ * (k : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg k)]
    have hx_le : (blecMean m n (fun _ ↦ p) - (k : ℝ) * gaussianRateDistortion σ d -
        (1 / 2 : ℝ) * Real.log (k : ℝ)) / combinedStdDev m n k (fun _ ↦ p) ≤
        -stdNormalUpperQuantile η₀ := by
      have hS_pos := combinedStdDev_pos m n hk.1 (fun _ ↦ hp)
      have hlogk : 0 ≤ (1 / 2 : ℝ) * Real.log (k : ℝ) :=
        mul_nonneg (by norm_num) (Real.log_nonneg (Nat.one_le_cast.mpr hk.1))
      have hnum : blecMean m n (fun _ ↦ p) - (k : ℝ) * gaussianRateDistortion σ d -
          (1 / 2 : ℝ) * Real.log (k : ℝ) ≤
          -stdNormalUpperQuantile η₀ * combinedStdDev m n k (fun _ ↦ p) := by
        have h1 : |stdNormalUpperQuantile η₀| * combinedStdDev m n k (fun _ ↦ p) ≤
            A * √(k : ℝ) := by
          dsimp [A]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hS_ub (abs_nonneg _)
        have h2 : -(|stdNormalUpperQuantile η₀| * combinedStdDev m n k (fun _ ↦ p)) ≤
            -stdNormalUpperQuantile η₀ * combinedStdDev m n k (fun _ ↦ p) := by
          rw [← neg_mul]
          exact mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self _)) hS_pos.le
        linarith
      exact (div_le_iff₀ hS_pos).mpr hnum
    have hQB : gaussianQ (-stdNormalUpperQuantile η₀) = (1 + ε) / 2 := by
      have hη₀ : η₀ ∈ Ioo (0 : ℝ) 1 := ⟨hη₀_pos, by dsimp [η₀]; linarith [hε.1]⟩
      rw [ProbabilityTheory.gaussianQ_neg (stdNormalUpperQuantile η₀),
        ProbabilityTheory.gaussianQ_stdNormalUpperQuantile hη₀]
      dsimp [η₀]; ring
    have hQ_ge : (1 + ε) / 2 ≤ gaussianQ ((blecMean m n (fun _ ↦ p) -
        (k : ℝ) * gaussianRateDistortion σ d - (1 / 2 : ℝ) * Real.log (k : ℝ)) /
        combinedStdDev m n k (fun _ ↦ p)) :=
      hQB ▸ ProbabilityTheory.strictAnti_gaussianQ.antitone hx_le
    have hnorm_k := hnorm hσ hd rfl n (fun _ ↦ hp) hk_k₂
    have hcap_gt : ε < sphericalCapConverseBound m n k (fun _ ↦ p) σ d := by
      have hlow := (abs_le.mp hnorm_k).1
      dsimp [η₀] at hDlt; linarith
    have hcon_gt := hcap_gt.trans_le
      (sphericalCapConverseBound_le_nonasymptoticConverseBound m n k (fun _ ↦ hp) σ d)
    linarith [hk.2]
  have hfl_le : (Nat.floor (r * (n : ℝ)) : ℝ) ≤ r * (n : ℝ) :=
    Nat.floor_le (mul_nonneg hr_pos.le hn_pos.le)
  rw [converseRate_def]
  calc (converseBlocklength m n (fun _ : Fin n ↦ p) σ d ε : ℝ) / (n : ℝ)
      ≤ (Nat.floor (r * (n : ℝ)) : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hk_ub) hn_pos.le
    _ ≤ (r * (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hfl_le hn_pos.le
    _ = L + δr := by dsimp [r]; field_simp [hn_pos.ne']
    _ ≤ L + η := by dsimp [δr]; linarith

/-- Stationary asymptotic optimal rate for the achievability rate $R_A(n) = k_A(n) / n$:
$\lim_{n \to \infty} R_A(n) = \frac{(1 - p) \log(2^m)}{\frac{1}{2} \log(\sigma^2 / d)}$. -/
theorem tendsto_achievableRate_stationary (m : ℕ) {p σ d ε : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2))
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ achievableRate m n (fun _ : Fin n ↦ p) σ d ε) atTop
      (𝓝 (((1 - p) * Real.log ((2 : ℝ) ^ m)) / gaussianRateDistortion σ d)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hlow := eventually_achievableRate_lower m hp hσ hd hε (half_pos hη)
  have hup := eventually_converseRate_upper m hp hσ hd hε (half_pos hη)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlow.and hup)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  have hach_le_con : achievableRate m n (fun _ : Fin n ↦ p) σ d ε ≤
      converseRate m n (fun _ : Fin n ↦ p) σ d ε :=
    (achievableRate_le_optDeterministicRate m n (fun _ ↦ hp) hσ hd hε).trans
      ((optDeterministicRate_le_optRate.{0} m n (fun _ ↦ hp) hσ hd hε).trans
        (optRate_le_converseRate.{0} m n (fun _ ↦ hp) hσ hd hε))
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Stationary asymptotic optimal rate for the converse rate $R_C(n) = k_C(n) / n$:
$\lim_{n \to \infty} R_C(n) = \frac{(1 - p) \log(2^m)}{\frac{1}{2} \log(\sigma^2 / d)}$. -/
theorem tendsto_converseRate_stationary (m : ℕ) {p σ d ε : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2))
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ converseRate m n (fun _ : Fin n ↦ p) σ d ε) atTop
      (𝓝 (((1 - p) * Real.log ((2 : ℝ) ^ m)) / gaussianRateDistortion σ d)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hlow := eventually_achievableRate_lower m hp hσ hd hε (half_pos hη)
  have hup := eventually_converseRate_upper m hp hσ hd hε (half_pos hη)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlow.and hup)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  have hach_le_con : achievableRate m n (fun _ : Fin n ↦ p) σ d ε ≤
      converseRate m n (fun _ : Fin n ↦ p) σ d ε :=
    (achievableRate_le_optDeterministicRate m n (fun _ ↦ hp) hσ hd hε).trans
      ((optDeterministicRate_le_optRate.{0} m n (fun _ ↦ hp) hσ hd hε).trans
        (optRate_le_converseRate.{0} m n (fun _ ↦ hp) hσ hd hε))
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Stationary asymptotic optimal rate for the deterministic optimal rate
$R_{\mathrm{det}}^\star(n) = k_{\mathrm{det}}^\star(n) / n$. -/
theorem tendsto_optDeterministicRate_stationary (m : ℕ) {p σ d ε : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2))
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ optDeterministicRate m n (fun _ : Fin n ↦ p) σ d ε) atTop
      (𝓝 (((1 - p) * Real.log ((2 : ℝ) ^ m)) / gaussianRateDistortion σ d)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_achievableRate_stationary m hp hσ hd hε)
    (tendsto_converseRate_stationary m hp hσ hd hε)
    (fun n ↦ achievableRate_le_optDeterministicRate m n (fun _ ↦ hp) hσ hd hε)
    (fun n ↦ (optDeterministicRate_le_optRate.{0} m n (fun _ ↦ hp) hσ hd hε).trans
      (optRate_le_converseRate.{0} m n (fun _ ↦ hp) hσ hd hε))

/-- Stationary asymptotic optimal JSCC rate (Section VI):
$\lim_{n \to \infty} \frac{k^\star(n)}{n} = \frac{C}{R(d)} =
\frac{(1 - p) \log(2^m)}{\frac{1}{2} \log(\sigma^2 / d)}$. -/
theorem tendsto_optRate_stationary.{u} (m : ℕ) {p σ d ε : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2))
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ optRate.{u} m n (fun _ : Fin n ↦ p) σ d ε) atTop
      (𝓝 (((1 - p) * Real.log ((2 : ℝ) ^ m)) / ((1 / 2 : ℝ) * Real.log (σ ^ 2 / d)))) := by
  rw [← gaussianRateDistortion_of_lt hd.1 hd.2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_achievableRate_stationary m hp hσ hd hε)
    (tendsto_converseRate_stationary m hp hσ hd hε)
    (fun n ↦ (achievableRate_le_optDeterministicRate m n (fun _ ↦ hp) hσ hd hε).trans
      (optDeterministicRate_le_optRate.{u} m n (fun _ ↦ hp) hσ hd hε))
    (fun n ↦ optRate_le_converseRate.{u} m n (fun _ ↦ hp) hσ hd hε)

/-- Stationary asymptotic limit of the normal-approximation rate $\widetilde{R}(n) =
\widetilde{k}(n) / n$. -/
theorem tendsto_normalApproxRate_stationary (m : ℕ) {p σ d ε : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) :
    Tendsto (fun n : ℕ ↦ normalApproxRate m n (fun _ : Fin n ↦ p) σ d ε) atTop
      (𝓝 (((1 - p) * Real.log ((2 : ℝ) ^ m)) / ((1 / 2 : ℝ) * Real.log (σ ^ 2 / d)))) := by
  rw [← gaussianRateDistortion_of_lt hd.1 hd.2, Metric.tendsto_atTop]
  intro η hη
  let L : ℝ := ((1 - p) * Real.log ((2 : ℝ) ^ m)) / gaussianRateDistortion σ d
  have hR_pos : 0 < gaussianRateDistortion σ d := gaussianRateDistortion_pos hd
  have hL_nn : 0 ≤ L := div_nonneg (mul_nonneg (sub_nonneg.mpr hp.2)
    (Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))) hR_pos.le
  let δr : ℝ := η / 4
  have hδr_pos : 0 < δr := by dsimp [δr]; positivity
  let r_up : ℝ := L + δr
  have hr_up_pos : 0 < r_up := by positivity
  let V₀ : ℝ := (Real.log ((2 : ℝ) ^ m)) ^ 2 * (p * (1 - p))
  have hV₀_nn : 0 ≤ V₀ := mul_nonneg (sq_nonneg _) (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
  let c₁ : ℝ := gaussianRateDistortion σ d * δr / r_up
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let c₂ : ℝ := √(1 / 2 + V₀ / r_up)
  let A_up : ℝ := |stdNormalUpperQuantile ε| * c₂
  have hA_up_nn : 0 ≤ A_up := by positivity
  let K_up : ℕ := max 1 (Nat.ceil ((A_up / c₁) ^ 2 + 1))
  let N_up : ℕ := max 1 (Nat.ceil ((K_up : ℝ) / r_up))
  have hup_ev :
      ∀ᶠ n : ℕ in atTop, normalApproxRate m n (fun _ : Fin n ↦ p) σ d ε ≤ L + δr := by
    filter_upwards [eventually_ge_atTop N_up] with n hn
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hK_le_rn : (K_up : ℝ) ≤ r_up * (n : ℝ) := by
      have h1 : (K_up : ℝ) / r_up ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hn))
      exact ((div_le_iff₀ hr_up_pos).mp h1).trans_eq (mul_comm _ _)
    have hk_ub : normalApproxBlocklength m n (fun _ : Fin n ↦ p) σ d ε ≤
        Nat.floor (r_up * (n : ℝ)) := by
      rw [normalApproxBlocklength_def]
      refine csSup_le' fun k hk ↦ ?_
      by_contra hlt
      have hk_gt_rn : r_up * (n : ℝ) < (k : ℝ) := by
        have hk_ge : Nat.floor (r_up * (n : ℝ)) + 1 ≤ k := Nat.lt_of_not_le hlt
        exact (Nat.lt_floor_add_one (r_up * (n : ℝ))).trans_le (by exact_mod_cast hk_ge)
      have hk_ge_K : K_up ≤ k := by exact_mod_cast (hK_le_rn.trans hk_gt_rn.le)
      have hk_A : (A_up / c₁) ^ 2 + 1 ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hk_ge_K))
      have hn_le_kr : (n : ℝ) ≤ (k : ℝ) / r_up :=
        (le_div_iff₀ hr_up_pos).mpr ((mul_comm (n : ℝ) r_up).trans_le hk_gt_rn.le)
      have hsqk_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk.1)
      have hmean_gap : blecMean m n (fun _ ↦ p) - ((k : ℝ) / 2) * Real.log (σ ^ 2 / d) ≤
          -c₁ * (k : ℝ) := by
        rw [blecMean_const_eq, show ((k : ℝ) / 2) * Real.log (σ ^ 2 / d) =
            (k : ℝ) * gaussianRateDistortion σ d by
          rw [gaussianRateDistortion_of_lt hd.1 hd.2]; ring]
        have h1 : (n : ℝ) * ((1 - p) * Real.log ((2 : ℝ) ^ m)) =
            (n : ℝ) * (L * gaussianRateDistortion σ d) := by
          dsimp [L]; field_simp [hR_pos.ne']
        rw [h1]
        have h2 : (n : ℝ) * (L * gaussianRateDistortion σ d) ≤
            ((k : ℝ) / r_up) * (L * gaussianRateDistortion σ d) :=
          mul_le_mul_of_nonneg_right hn_le_kr (mul_nonneg hL_nn hR_pos.le)
        have h3 : ((k : ℝ) / r_up) * (L * gaussianRateDistortion σ d) -
            (k : ℝ) * gaussianRateDistortion σ d = -c₁ * (k : ℝ) := by
          dsimp [c₁, r_up]; field_simp [hr_up_pos.ne']; ring
        linarith
      have hS_ub : √((k : ℝ) / 2 + blecVariance m n (fun _ ↦ p)) ≤ c₂ * √(k : ℝ) := by
        rw [blecVariance_const_eq, ← Real.sqrt_mul (by positivity : 0 ≤ 1 / 2 + V₀ / r_up)]
        exact Real.sqrt_le_sqrt (by
          have hV : (n : ℝ) * V₀ ≤ ((k : ℝ) / r_up) * V₀ :=
            mul_le_mul_of_nonneg_right hn_le_kr hV₀_nn
          have hrew : (1 / 2 + V₀ / r_up) * (k : ℝ) =
              (k : ℝ) / 2 + ((k : ℝ) / r_up) * V₀ := by ring
          linarith)
      have hAc : A_up * √(k : ℝ) < c₁ * (k : ℝ) := by
        have hsqrt : A_up / c₁ < √(k : ℝ) := by
          rw [← Real.sqrt_sq (div_nonneg hA_up_nn hc₁_pos.le)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
        have hmul := mul_lt_mul_of_pos_right hsqrt hc₁_pos
        rw [div_mul_cancel₀ A_up hc₁_pos.ne'] at hmul
        calc A_up * √(k : ℝ) < (√(k : ℝ) * c₁) * √(k : ℝ) :=
              mul_lt_mul_of_pos_right hmul hsqk_pos
          _ = c₁ * (√(k : ℝ) * √(k : ℝ)) := by ring
          _ = c₁ * (k : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg k)]
      have hS_abs : -(A_up * √(k : ℝ)) ≤
          √((k : ℝ) / 2 + blecVariance m n (fun _ ↦ p)) * stdNormalUpperQuantile ε := by
        have h1 : -(|stdNormalUpperQuantile ε| * √((k : ℝ) / 2 + blecVariance m n (fun _ ↦ p))) ≤
            √((k : ℝ) / 2 + blecVariance m n (fun _ ↦ p)) * stdNormalUpperQuantile ε := by
          rw [← neg_mul, mul_comm (√_) (stdNormalUpperQuantile ε)]
          exact mul_le_mul_of_nonneg_right (neg_abs_le _) (Real.sqrt_nonneg _)
        have h2 : |stdNormalUpperQuantile ε| * √((k : ℝ) / 2 + blecVariance m n (fun _ ↦ p)) ≤
            A_up * √(k : ℝ) := by
          dsimp [A_up]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hS_ub (abs_nonneg _)
        linarith
      have hlogk : 0 ≤ (1 / 2 : ℝ) * Real.log (k : ℝ) :=
        mul_nonneg (by norm_num) (Real.log_nonneg (Nat.one_le_cast.mpr hk.1))
      rw [neg_mul] at hmean_gap
      linarith [hk.2]
    have hfl := Nat.floor_le (mul_nonneg hr_up_pos.le hn_pos.le)
    rw [normalApproxRate_def]
    calc (normalApproxBlocklength m n (fun _ : Fin n ↦ p) σ d ε : ℝ) / (n : ℝ)
        ≤ (Nat.floor (r_up * (n : ℝ)) : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hk_ub) hn_pos.le
      _ ≤ (r_up * (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hfl hn_pos.le
      _ = L + δr := by dsimp [r_up]; field_simp [hn_pos.ne']
  have hlow_ev :
      ∀ᶠ n : ℕ in atTop, L - 2 * δr ≤ normalApproxRate m n (fun _ : Fin n ↦ p) σ d ε := by
    rcases le_or_gt L δr with hL_sm | _
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hnn : 0 ≤ normalApproxRate m n (fun _ : Fin n ↦ p) σ d ε := by
        rw [normalApproxRate_def]; positivity
      dsimp [δr] at hL_sm ⊢; linarith
    · let r_lo : ℝ := L - δr
      have hr_lo_pos : 0 < r_lo := by dsimp [r_lo]; linarith
      let M₀ : ℝ := |stdNormalUpperQuantile ε| * √(r_lo / 2 + V₀) + √r_lo
      have hM₀_nn : 0 ≤ M₀ := by positivity
      let N_lo : ℕ := max 1 (max (Nat.ceil (1 / r_lo)) (max (Nat.ceil (1 / δr))
        (Nat.ceil ((M₀ / (δr * gaussianRateDistortion σ d)) ^ 2))))
      filter_upwards [eventually_ge_atTop N_lo] with n hn
      have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      let k : ℕ := Nat.floor (r_lo * (n : ℝ))
      have hk1 : 1 ≤ k := by
        refine Nat.le_floor ?_
        have h1 : (1 : ℝ) / r_lo ≤ (n : ℝ) :=
          (Nat.le_ceil ((1 : ℝ) / r_lo)).trans (by
            exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
        rw [Nat.cast_one]
        exact ((div_le_iff₀ hr_lo_pos).mp h1).trans_eq (mul_comm _ _)
      have hk_le_rn : (k : ℝ) ≤ r_lo * (n : ℝ) := Nat.floor_le (mul_nonneg hr_lo_pos.le hn_pos.le)
      have hM₀_le : M₀ * √(n : ℝ) ≤ (n : ℝ) * (δr * gaussianRateDistortion σ d) := by
        have h1 : (M₀ / (δr * gaussianRateDistortion σ d)) ^ 2 ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
        have hsqrt : M₀ / (δr * gaussianRateDistortion σ d) ≤ √(n : ℝ) := by
          rw [← Real.sqrt_sq (div_nonneg hM₀_nn (mul_pos hδr_pos hR_pos).le)]
          exact Real.sqrt_le_sqrt h1
        have hmul := mul_le_mul_of_nonneg_right hsqrt (mul_pos hδr_pos hR_pos).le
        rw [div_mul_cancel₀ M₀ (mul_pos hδr_pos hR_pos).ne'] at hmul
        have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (n : ℝ))
        have hmul_rhs : √(n : ℝ) * (δr * gaussianRateDistortion σ d) * √(n : ℝ) =
            (n : ℝ) * (δr * gaussianRateDistortion σ d) := by
          rw [mul_right_comm, Real.mul_self_sqrt hn_pos.le]
        rw [hmul_rhs] at hmul2
        linarith
      have hsqrt_V : √((k : ℝ) / 2 + blecVariance m n (fun _ ↦ p)) ≤
          √(r_lo / 2 + V₀) * √(n : ℝ) := by
        rw [blecVariance_const_eq, ← Real.sqrt_mul (by positivity : 0 ≤ r_lo / 2 + V₀)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hlog_ub : (1 / 2 : ℝ) * Real.log (k : ℝ) ≤ √r_lo * √(n : ℝ) := by
        calc (1 / 2 : ℝ) * Real.log (k : ℝ)
            ≤ (1 / 2 : ℝ) * (2 * √(k : ℝ)) :=
              mul_le_mul_of_nonneg_left (real_log_le_two_mul_sqrt hk1) (by norm_num)
          _ = √(k : ℝ) := by ring
          _ ≤ √(r_lo * (n : ℝ)) := Real.sqrt_le_sqrt hk_le_rn
          _ = √r_lo * √(n : ℝ) := Real.sqrt_mul hr_lo_pos.le (n : ℝ)
      have hcond_le :
          √((k : ℝ) / 2 + blecVariance m n (fun _ ↦ p)) * stdNormalUpperQuantile ε +
              (1 / 2 : ℝ) * Real.log (k : ℝ) ≤
            blecMean m n (fun _ ↦ p) - ((k : ℝ) / 2) * Real.log (σ ^ 2 / d) := by
        have hq : √((k : ℝ) / 2 + blecVariance m n (fun _ ↦ p)) * stdNormalUpperQuantile ε ≤
            |stdNormalUpperQuantile ε| * (√(r_lo / 2 + V₀) * √(n : ℝ)) := by
          calc √((k : ℝ) / 2 + blecVariance m n (fun _ ↦ p)) * stdNormalUpperQuantile ε
              ≤ √((k : ℝ) / 2 + blecVariance m n (fun _ ↦ p)) * |stdNormalUpperQuantile ε| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)
            _ = |stdNormalUpperQuantile ε| *
                  √((k : ℝ) / 2 + blecVariance m n (fun _ ↦ p)) := by
                ring
            _ ≤ |stdNormalUpperQuantile ε| * (√(r_lo / 2 + V₀) * √(n : ℝ)) :=
                mul_le_mul_of_nonneg_left hsqrt_V (abs_nonneg _)
        have hrhs : (n : ℝ) * (δr * gaussianRateDistortion σ d) ≤
            blecMean m n (fun _ ↦ p) - ((k : ℝ) / 2) * Real.log (σ ^ 2 / d) := by
          rw [blecMean_const_eq, show ((k : ℝ) / 2) * Real.log (σ ^ 2 / d) =
              (k : ℝ) * gaussianRateDistortion σ d by
            rw [gaussianRateDistortion_of_lt hd.1 hd.2]; ring]
          have h1 : (n : ℝ) * ((1 - p) * Real.log ((2 : ℝ) ^ m)) =
              (n : ℝ) * (L * gaussianRateDistortion σ d) := by
            dsimp [L]; field_simp [hR_pos.ne']
          have h2 : (k : ℝ) * gaussianRateDistortion σ d ≤
              r_lo * (n : ℝ) * gaussianRateDistortion σ d :=
            mul_le_mul_of_nonneg_right hk_le_rn hR_pos.le
          rw [h1]; dsimp [r_lo] at h2; linarith
        dsimp [M₀] at hM₀_le
        linarith
      have hk_le_sup : k ≤ normalApproxBlocklength m n (fun _ : Fin n ↦ p) σ d ε := by
        rw [normalApproxBlocklength_def]
        exact le_csSup (bddAbove_normalApproxBlocklengthSet m n (fun _ ↦ hp) hσ hd) ⟨hk1, hcond_le⟩
      have h1n_le : 1 / (n : ℝ) ≤ δr := by
        have h1 : 1 / δr ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
          exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans hn))))
        rw [div_le_iff₀ hn_pos]; linarith [(div_le_iff₀ hδr_pos).mp h1]
      have hlt_k : r_lo * (n : ℝ) - 1 < (k : ℝ) := by
        linarith [Nat.lt_floor_add_one (r_lo * (n : ℝ))]
      have hrate_ge : L - 2 * δr ≤ (k : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have hmul : (1 / (n : ℝ)) * (n : ℝ) ≤ δr * (n : ℝ) :=
          mul_le_mul_of_nonneg_right h1n_le hn_pos.le
        rw [one_div_mul_cancel hn_pos.ne'] at hmul
        dsimp [r_lo] at hlt_k; linarith
      rw [normalApproxRate_def]
      exact hrate_ge.trans (div_le_div_of_nonneg_right (by exact_mod_cast hk_le_sup) hn_pos.le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlow_ev.and hup_ev)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  dsimp [L, δr] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Numerical benchmark check for the Figure 1 parameters `(m, σ, d, p) = (100, 1, 0.1, 0.1)`:
the asymptotic limit $C / R(d) = \frac{(1 - 0.1) \log(2^{100})}{\frac{1}{2} \log(1 / 0.1)}$ lies
in $(54.185, 54.186)$, matching the reported value `54.1854`. -/
theorem benchmark_asymptoticRate_mem_Ioo :
    ((1 - (1 / 10 : ℝ)) * Real.log ((2 : ℝ) ^ 100)) / gaussianRateDistortion 1 (1 / 10) ∈
      Ioo (54.185 : ℝ) 54.186 := by
  rw [gaussianRateDistortion_of_lt (by norm_num) (by norm_num),
    show (1 : ℝ) ^ 2 / (1 / 10 : ℝ) = 10 by norm_num, Real.log_pow, Real.log_ten_eq]
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog5_lo : (1.6094379123 : ℝ) < Real.log 5 := Real.log_five_gt_d9
  have hlog5_hi : Real.log 5 < (1.6094379126 : ℝ) := Real.log_five_lt_d9
  have hden_pos : 0 < (1 / 2 : ℝ) * (Real.log 2 + Real.log 5) := by linarith
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; norm_num; nlinarith
  · rw [div_lt_iff₀ hden_pos]; norm_num; nlinarith

/-- Joint intended-domain non-vacuity check: there exist `m, n, k ≥ 1`, `σ > 0`, `d ∈ (0, σ^2)`,
`ε ∈ (0, 1)`, and `p : Fin n → [0, 1]` on which `achievableBlocklength`,
`optDeterministicBlocklength`, `optBlocklength`, and `converseBlocklength` are all strictly
positive and `ExistsDeterministicJSCCCode` and `ExistsJSCCCode` are jointly inhabited. -/
theorem exists_intended_domain_nonempty_blocklengths.{u} :
    ∃ (m n k : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ),
      1 ≤ m ∧ 1 ≤ n ∧ 1 ≤ k ∧ (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ 0 < σ ∧
        d ∈ Ioo (0 : ℝ) (σ ^ 2) ∧ ε ∈ Ioo (0 : ℝ) 1 ∧
        1 ≤ achievableBlocklength m n p σ d ε ∧
        1 ≤ optDeterministicBlocklength m n p σ d ε ∧
        1 ≤ optBlocklength.{u} m n p σ d ε ∧
        1 ≤ converseBlocklength m n p σ d ε ∧
        ExistsDeterministicJSCCCode m n k p σ d ε ∧
        ExistsJSCCCode.{u} m n k p σ d ε := by
  have hσ : (0 : ℝ) < 1 := one_pos
  have hd : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) ((1 : ℝ) ^ 2) := ⟨by norm_num, by norm_num⟩
  have hε : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hlim := eventually_achievableRate_lower 1 hp hσ hd hε (by norm_num : (0 : ℝ) < 1 / 4)
  have hpos_L : 1 / 4 < ((1 - (0 : ℝ)) * Real.log ((2 : ℝ) ^ 1)) /
      gaussianRateDistortion 1 (1 / 2) - 1 / 4 := by
    rw [gaussianRateDistortion_of_lt hd.1 hd.2, pow_one, show (1 : ℝ) ^ 2 / (1 / 2 : ℝ) = 2 by
      norm_num]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hval : ((1 - (0 : ℝ)) * Real.log 2) / ((1 / 2 : ℝ) * Real.log 2) = 2 := by
      field_simp [hlog2_pos.ne']; ring
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.and (eventually_ge_atTop 1))
  obtain ⟨hR_ge, _⟩ := hN (max N 1) (le_max_left N 1)
  have hkA_pos : 0 < achievableBlocklength 1 (max N 1) (fun _ ↦ 0) 1 (1 / 2) (1 / 2) := by
    by_contra h0
    have hzero : achievableBlocklength 1 (max N 1) (fun _ ↦ 0) 1 (1 / 2) (1 / 2) = 0 := by omega
    have hr0 : achievableRate 1 (max N 1) (fun _ ↦ 0) 1 (1 / 2) (1 / 2) = 0 := by
      rw [achievableRate_def, hzero, Nat.cast_zero, zero_div]
    linarith
  have hkA1 : 1 ≤ achievableBlocklength 1 (max N 1) (fun _ ↦ 0) 1 (1 / 2) (1 / 2) := hkA_pos
  have hkDet1 : 1 ≤ optDeterministicBlocklength 1 (max N 1) (fun _ ↦ 0) 1 (1 / 2) (1 / 2) :=
    hkA1.trans (achievableBlocklength_le_optDeterministicBlocklength 1 (max N 1) (fun _ ↦ hp)
      hσ hd hε)
  have hkOpt1 : 1 ≤ optBlocklength.{u} 1 (max N 1) (fun _ ↦ 0) 1 (1 / 2) (1 / 2) :=
    hkDet1.trans (optDeterministicBlocklength_le_optBlocklength.{u} 1 (max N 1) (fun _ ↦ hp)
      hσ hd hε)
  have hkC1 : 1 ≤ converseBlocklength 1 (max N 1) (fun _ ↦ 0) 1 (1 / 2) (1 / 2) :=
    hkOpt1.trans (optBlocklength_le_converseBlocklength.{u} 1 (max N 1) (fun _ ↦ hp)
      hσ hd hε)
  obtain ⟨k, hk_mem⟩ := exists_lt_of_lt_csSup' (by
    rw [← achievableBlocklength_def]; exact hkA_pos : 0 < sSup _)
  have hdet := exists_jscc_code_of_nonasymptoticAchievabilityBound hk_mem.1.1 hσ hd
    (fun _ ↦ hp) hk_mem.1.2
  exact ⟨1, max N 1, k, fun _ ↦ 0, 1, 1 / 2, 1 / 2, le_rfl, le_max_right N 1, hk_mem.1.1,
    fun _ ↦ hp, hσ, hd, hε, hkA1, hkDet1, hkOpt1, hkC1, hdet, hdet.existsJSCCCode.{u}⟩

/-- Joint intended-domain non-vacuity check for optimized symmetrized SSCC blocklengths:
for `(m, n, σ, d, ε) = (1, 1, 1, 1/2, 3/4)` and `p = 0`, `k = 2` is admissible via `M = 1`,
yielding `2 ≤ ssccOptBlocklength 1 1 p 1 (1/2) (3/4)`. -/
theorem exists_intended_domain_ssccOptBlocklength :
    ∃ (m n : ℕ) (p : Fin n → ℝ) (σ d ε : ℝ),
      1 ≤ m ∧ 1 ≤ n ∧ (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ 0 < σ ∧
        d ∈ Ioo (0 : ℝ) (σ ^ 2) ∧ ε ∈ Ioo (0 : ℝ) 1 ∧
        1 ≤ ssccOptBlocklength m n p σ d ε ∧
        1 ≤ ssccOptRate m n p σ d ε := by
  have hσ : (0 : ℝ) < 1 := one_pos
  have hd : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) ((1 : ℝ) ^ 2) := ⟨by norm_num, by norm_num⟩
  have hε : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hbound : ssccOptAchievabilityBound 1 1 2 (fun _ : Fin 1 ↦ (0 : ℝ)) 1 (1 / 2) ≤ 3 / 4 := by
    have hle1 : ssccOptAchievabilityBound 1 1 2 (fun _ : Fin 1 ↦ (0 : ℝ)) 1 (1 / 2) ≤
        ssccAchievabilityBound 1 1 2 1 (fun _ : Fin 1 ↦ (0 : ℝ)) 1 (1 / 2) := by
      obtain ⟨M₀, _, hopt, hmin⟩ :=
        exists_min_ssccAchievabilityBound (m := 1) (n := 1) (k := 2) (by omega)
          (fun _ ↦ hp) hσ hd
      rw [← hopt]; exact hmin 1 le_rfl
    have hval1 : ssccAchievabilityBound 1 1 2 1 (fun _ : Fin 1 ↦ (0 : ℝ)) 1 (1 / 2) =
        Real.exp (-(1 / 2 : ℝ)) := by
      have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 2) :=
        TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by norm_num)
      rw [ssccAchievabilityBound_def]
      simp only [↓reduceIte, Nat.cast_ofNat, one_pow, div_one,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
      rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic,
        TauCeti.Probability.chiSquaredMeasure_two,
        TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num : (0 : ℝ) < 1 / 2) 1]
      norm_num
    have hexp_lt : Real.exp (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      have hsq : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = Real.exp (-1) := by
        rw [← Real.exp_nat_mul]; norm_num
      have hexp_neg1 : Real.exp (-1) < 1 / 2 := Real.exp_neg_one_lt_half
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]
    exact hle1.trans (hval1 ▸ hexp_lt)
  have hk2 : 2 ≤ ssccOptBlocklength 1 1 (fun _ : Fin 1 ↦ (0 : ℝ)) 1 (1 / 2) (3 / 4) := by
    rw [ssccOptBlocklength_def]
    exact le_csSup (bddAbove_ssccOptBlocklengthSet 1 1 (fun _ ↦ hp) hσ hd hε)
      ⟨by omega, hbound⟩
  refine ⟨1, 1, fun _ ↦ 0, 1, 1 / 2, 3 / 4, le_rfl, le_rfl, fun _ ↦ hp, hσ, hd, hε,
    by omega, ?_⟩
  rw [ssccOptRate_def, Nat.cast_one, div_one]
  exact_mod_cast (by omega :
    1 ≤ ssccOptBlocklength 1 1 (fun _ : Fin 1 ↦ (0 : ℝ)) 1 (1 / 2) (3 / 4))

end Papers.arxiv_2609_38725
