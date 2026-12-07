module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.GWTreeMessageDefs
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2610_25391.GWBlockMessageLp
import Papers.arxiv_2610_25391.GWTreeMessageBound
import Papers.arxiv_2610_25391.GWTreeMessageCoupling

/-!
# Well-Definedness and Exponential Moments of Galton–Watson Tree Messages

Proves `prop:GWT-message-well-definedness-finiteness` (`gwTree_message_well_definedness_finiteness`
and `gwTree_message_well_definedness_finiteness_of_fixed`) for `arXiv:2610.25391v2`, showing that
for sufficiently large average degree `d`, the infinite-horizon Galton–Watson tree messages
`gwTreeMsgX` and `gwTreeMsgY` are almost surely finite and admit positive exponential moments.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.gwTree_message_well_definedness_finiteness`,
  `Papers.arxiv_2610_25391.gwTree_message_well_definedness_finiteness_of_fixed`
  (`prop:GWT-message-well-definedness-finiteness`).

## Source correspondence

`section/coupling-independence.tex` (lines 703–711) and
`appendix/Poisson-estimation.tex` (lines 690–716),
`arXiv:2610.25391v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat Topology

/-! ### Elementary Growth and Moment Helpers -/

section WellDefinedHelpers

private lemma log_pow_four_le_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 4 ≤ 4096 * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)
  rw [Real.log_rpow hx_pos] at h1
  have hlog_le : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by linarith
  have hpow4 : (Real.log x) ^ 4 ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlog_nn hlog_le 4
  have hrpow : (x ^ (1 / 8 : ℝ)) ^ 4 = Real.sqrt x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, Real.sqrt_eq_rpow]
    congr 1; norm_num
  calc (Real.log x) ^ 4
      ≤ (8 : ℝ) ^ 4 * (x ^ (1 / 8 : ℝ)) ^ 4 := by rwa [mul_pow] at hpow4
    _ = 4096 * Real.sqrt x := by rw [hrpow]; norm_num

private lemma sum_range_pow_le_pow_self {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    ∑ j ∈ Finset.range n, x ^ j ≤ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ']
    nlinarith [pow_nonneg (by linarith : 0 ≤ x) n]

private lemma integrable_one_add_pow_of_exp {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (hint : Integrable (fun z : ℕ ↦ Real.exp (t * (z : ℝ))) μ) (q : ℕ) :
    Integrable (fun z : ℕ ↦ (1 + (z : ℝ)) ^ q) μ := by
  refine (((integrable_const (1 : ℝ)).add (integrable_pow_of_integrable_exp ht hint q)).const_mul
    ((2 : ℝ) ^ q)).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  rcases le_total (z : ℝ) 1 with hz | hz
  · exact (pow_le_pow_left₀ (by positivity) (by linarith) q).trans
      (le_mul_of_one_le_right (by positivity)
        (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) z) q]))
  · exact ((pow_le_pow_left₀ (by positivity) (by linarith) q).trans_eq
      (mul_pow 2 (z : ℝ) q)).trans (by gcongr; linarith)

private lemma one_le_integral_one_add_pow {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (hint : Integrable (fun z : ℕ ↦ Real.exp (t * (z : ℝ))) μ) (q : ℕ) :
    1 ≤ ∫ z : ℕ, (1 + (z : ℝ)) ^ q ∂μ := by
  calc (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂μ := by simp
    _ ≤ ∫ z : ℕ, (1 + (z : ℝ)) ^ q ∂μ :=
      integral_mono (integrable_const _) (integrable_one_add_pow_of_exp ht hint q)
        fun z ↦ one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) z])

private lemma offspringMean_le_exp_of_log_moment {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (hint : Integrable (fun z : ℕ ↦ Real.exp (t * (z : ℝ))) μ)
    {E : ℝ} (hlog : Real.log (∫ z : ℕ, (1 + (z : ℝ)) ^ 2 ∂μ) / 2 ≤ E) :
    offspringMean μ ≤ Real.exp (2 * E) := by
  have hint1 := integrable_pow_of_integrable_exp ht hint 1
  have hint2 := integrable_one_add_pow_of_exp ht hint 2
  have hmean : offspringMean μ ≤ ∫ z : ℕ, (1 + (z : ℝ)) ^ 2 ∂μ := by
    rw [offspringMean_def]
    refine integral_mono (by simpa using hint1) hint2 fun z ↦ ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) z]
  have hge1 := one_le_integral_one_add_pow ht hint 2
  have hlog' : Real.log (∫ z : ℕ, (1 + (z : ℝ)) ^ 2 ∂μ) ≤ 2 * E := by linarith
  exact hmean.trans ((Real.exp_log (by linarith)).symm.trans_le (Real.exp_le_exp.mpr hlog'))

private lemma genSize_lp_le_exp_of_log_moment {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (hint : Integrable (fun z : ℕ ↦ Real.exp (t * (z : ℝ))) μ)
    {k q : ℕ} (hq : 1 ≤ q) {E : ℝ}
    (hlog : Real.log (∫ z : ℕ, (1 + (z : ℝ)) ^ q ∂μ) / (q : ℝ) ≤ E) :
    (∫ ω : List ℕ → ℕ, (ulamHarrisGenSize ω k : ℝ) ^ q ∂gwTreeMeasure μ) ^ (1 / (q : ℝ)) ≤
      (2 : ℝ) ^ k * Real.exp ((k : ℝ) * E) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hint_gen := integrable_genSize_pow μ ht hint k q
  have hint_z := integrable_pow_of_integrable_exp ht hint q
  have hint_z_rpow : Integrable (fun z : ℕ ↦ (z : ℝ) ^ (q : ℝ)) μ := by
    simpa only [Real.rpow_natCast] using hint_z
  have hint_ball : Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisBallSize ω k : ℝ) ^ q)
      (gwTreeMeasure μ) := by
    simpa only [Real.rpow_natCast] using
      integrable_ulamHarrisBallSize_pow_gwTreeMeasure μ (Nat.one_le_cast.mpr hq) hint_z_rpow k
  have hint_one := integrable_one_add_pow_of_exp ht hint q
  have hgen_le : ∫ ω : List ℕ → ℕ, (ulamHarrisGenSize ω k : ℝ) ^ q ∂gwTreeMeasure μ ≤
      ∫ ω : List ℕ → ℕ, (ulamHarrisBallSize ω k : ℝ) ^ q ∂gwTreeMeasure μ := by
    refine integral_mono hint_gen hint_ball fun ω ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ q
    rw [ulamHarrisBallSize_eq_sum]
    exact Nat.cast_le.mpr (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  have hpop_lp :
      (∫ ω : List ℕ → ℕ, (ulamHarrisBallSize ω k : ℝ) ^ q ∂gwTreeMeasure μ) ^ (1 / (q : ℝ)) ≤
        (1 + (∫ z : ℕ, (z : ℝ) ^ q ∂μ) ^ (1 / (q : ℝ))) ^ k := by
    simpa only [Real.rpow_natCast] using
      population_lp_le μ (Nat.one_le_cast.mpr hq) hint_z_rpow k
  have hpop := (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hgen_le
    (by positivity : 0 ≤ 1 / (q : ℝ))).trans hpop_lp
  have hge1 := one_le_integral_one_add_pow ht hint q
  have hbase_le : (∫ z : ℕ, (1 + (z : ℝ)) ^ q ∂μ) ^ (1 / (q : ℝ)) ≤ Real.exp E := by
    rw [Real.rpow_def_of_pos (by linarith), mul_one_div]
    exact Real.exp_le_exp.mpr hlog
  have hz_le : (∫ z : ℕ, (z : ℝ) ^ q ∂μ) ^ (1 / (q : ℝ)) ≤
      (∫ z : ℕ, (1 + (z : ℝ)) ^ q ∂μ) ^ (1 / (q : ℝ)) := by
    refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
      (integral_mono hint_z hint_one fun z ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by linarith) q) (by positivity)
  have h1_le : 1 ≤ (∫ z : ℕ, (1 + (z : ℝ)) ^ q ∂μ) ^ (1 / (q : ℝ)) :=
    Real.one_le_rpow hge1 (by positivity)
  have hstep : 1 + (∫ z : ℕ, (z : ℝ) ^ q ∂μ) ^ (1 / (q : ℝ)) ≤ 2 * Real.exp E := by linarith
  refine hpop.trans ((pow_le_pow_left₀ (by positivity) hstep k).trans_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul]

private lemma block_moments_satisfy {η α : ℝ} (hη0 : 0 < η) (hα0 : 0 < α) (hα1 : α < 1)
    {d C_η C_P C_L c₁ c₃ : ℝ} (hCη_pos : 0 < C_η) (hCP_pos : 0 < C_P)
    (hc₁_eq : c₁ = (η ^ 2 / 60) / (4 * C_P))
    (hc₃_eq : c₃ = ((4 * C_η + 1) / 2 + 10 * C_η) * C_L)
    (hCP_bound : 4 * C_η / Real.log (1 / α) ≤ C_P)
    (hd_2 : 2 ≤ d) (hlog_pos : 0 < Real.log (d + 2))
    {L_b P : ℕ} (h4L : 4 * Real.log 4 / Real.log (1 / α) ≤ (L_b : ℝ))
    (hLb_ub : (L_b : ℝ) ≤ C_L * (Real.log (d + 2)) ^ 2)
    (hP_ge2 : 2 ≤ P) (hP_ge_real : C_P * Real.log (d + 2) ≤ (P : ℝ))
    (hP_le_real : (P : ℝ) ≤ 2 * C_P * Real.log (d + 2)) (h2P_le_d : 2 * (P : ℝ) ≤ d)
    (hexp_1536 :
      96 * Real.exp (-c₁ * d / Real.log (d + 2) + c₃ * (Real.log (d + 2)) ^ 3) ≤ 1 / 16)
    (μ_Z : Measure ℕ) [IsProbabilityMeasure μ_Z] (δ : unitInterval)
    (hδ_le : (δ : ℝ) ≤ Real.exp (-(η ^ 2 / 60) * d + (L_b : ℝ) * Real.log (d + 2)))
    (t_Z : ℝ) (ht_Z : 0 < t_Z)
    (hint_Z : Integrable (fun z : ℕ ↦ Real.exp (t_Z * (z : ℝ))) μ_Z)
    (hlog_Z : ∀ p : ℕ, 2 ≤ p →
      Real.log (∫ z : ℕ, (1 + (z : ℝ)) ^ p ∂μ_Z) / (p : ℝ) ≤
        C_η * (L_b : ℝ) * Real.log (d + (p : ℝ))) :
    blockDecay α L_b * (offspringMean μ_Z) ^ (1 / (P : ℝ)) ≤ 1 / 4 ∧
    ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) ≤
        1 / 4 ∧
    ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 2 : ℝ) ^ P ∂gwTreeMeasure μ_Z) ^ (1 / (P : ℝ)) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) ≤
        1 / 16 := by
  have hA_pos : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα0 hα1)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfin_Z := hasFiniteOffspringMean_of_integrable_exp μ_Z ht_Z hint_Z
  have hm_le : offspringMean μ_Z ≤ Real.exp (2 * C_η * (L_b : ℝ) * Real.log (d + 2)) := by
    have h2 := hlog_Z 2 le_rfl
    exact (offspringMean_le_exp_of_log_moment ht_Z hint_Z h2).trans_eq (by ring_nf)
  have hmom1 : blockDecay α L_b * (offspringMean μ_Z) ^ (1 / (P : ℝ)) ≤ 1 / 4 := by
    have hm_rpow : (offspringMean μ_Z) ^ (1 / (P : ℝ)) ≤
        Real.exp (2 * C_η * (L_b : ℝ) * Real.log (d + 2) / (P : ℝ)) := by
      calc (offspringMean μ_Z) ^ (1 / (P : ℝ))
          ≤ (Real.exp (2 * C_η * (L_b : ℝ) * Real.log (d + 2))) ^ (1 / (P : ℝ)) :=
            Real.rpow_le_rpow (offspringMean_nonneg μ_Z) hm_le (by positivity)
        _ = Real.exp (2 * C_η * (L_b : ℝ) * Real.log (d + 2) / (P : ℝ)) := by
            rw [← Real.exp_mul, mul_one_div]
    have hbeta : blockDecay α L_b = Real.exp (-Real.log (1 / α) * (L_b : ℝ)) := by
      rw [blockDecay_def, ← Real.rpow_natCast α L_b, Real.rpow_def_of_pos hα0]
      congr 1; rw [one_div, Real.log_inv]; ring
    have hdiv_le : 2 * C_η * Real.log (d + 2) / (P : ℝ) ≤ Real.log (1 / α) / 2 := by
      rw [div_le_iff₀ hP_pos]
      have hAC : 4 * C_η ≤ Real.log (1 / α) * C_P := (div_le_iff₀' hA_pos).mp hCP_bound
      calc 2 * C_η * Real.log (d + 2)
          ≤ (Real.log (1 / α) / 2) * (C_P * Real.log (d + 2)) := by nlinarith only [hAC, hlog_pos]
        _ ≤ (Real.log (1 / α) / 2) * (P : ℝ) :=
            mul_le_mul_of_nonneg_left hP_ge_real (by positivity)
    have hLb_4 : Real.log 4 ≤ (Real.log (1 / α) / 2) * (L_b : ℝ) := by
      have h4A : 4 * Real.log 4 ≤ Real.log (1 / α) * (L_b : ℝ) := (div_le_iff₀' hA_pos).mp h4L
      linarith only [h4A, Real.log_pos (by norm_num : (1 : ℝ) < 4)]
    calc blockDecay α L_b * (offspringMean μ_Z) ^ (1 / (P : ℝ))
        ≤ Real.exp (-Real.log (1 / α) * (L_b : ℝ)) *
            Real.exp (2 * C_η * (L_b : ℝ) * Real.log (d + 2) / (P : ℝ)) := by
          rw [← hbeta]; exact mul_le_mul_of_nonneg_left hm_rpow (blockDecay_pos hα0 L_b).le
      _ = Real.exp ((-Real.log (1 / α) + 2 * C_η * Real.log (d + 2) / (P : ℝ)) * (L_b : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(Real.log (1 / α) / 2) * (L_b : ℝ)) :=
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by linarith only [hdiv_le]) (Nat.cast_nonneg L_b))
      _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith only [hLb_4])
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hpE_le : (markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent ≤
      3 * Real.exp (-(η ^ 2 / 60) * d + (4 * C_η + 1) * (L_b : ℝ) * Real.log (d + 2)) := by
    have hnear := blockNearMarkEvent_prob_le μ_Z δ
    have hE_nn : 0 ≤ 2 * C_η * (L_b : ℝ) * Real.log (d + 2) := by positivity
    have h1m : 1 + offspringMean μ_Z + (offspringMean μ_Z) ^ 2 ≤
        3 * Real.exp (4 * C_η * (L_b : ℝ) * Real.log (d + 2)) := by
      have hm1 : 1 ≤ Real.exp (4 * C_η * (L_b : ℝ) * Real.log (d + 2)) :=
        Real.one_le_exp (by positivity)
      have hm2 : offspringMean μ_Z ≤ Real.exp (4 * C_η * (L_b : ℝ) * Real.log (d + 2)) :=
        hm_le.trans (Real.exp_le_exp.mpr (by nlinarith only [hE_nn]))
      have hm3 : (offspringMean μ_Z) ^ 2 ≤
          Real.exp (4 * C_η * (L_b : ℝ) * Real.log (d + 2)) := by
        refine (pow_le_pow_left₀ (offspringMean_nonneg μ_Z) hm_le 2).trans ?_
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (le_of_eq (by push_cast; ring))
      linarith only [hm1, hm2, hm3]
    calc (markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent
        ≤ (δ : ℝ) * (1 + offspringMean μ_Z + (offspringMean μ_Z) ^ 2) := hnear
      _ ≤ Real.exp (-(η ^ 2 / 60) * d + (L_b : ℝ) * Real.log (d + 2)) *
            (3 * Real.exp (4 * C_η * (L_b : ℝ) * Real.log (d + 2))) :=
          mul_le_mul hδ_le h1m
            (add_nonneg (add_nonneg zero_le_one (offspringMean_nonneg μ_Z)) (sq_nonneg _))
            (Real.exp_pos _).le
      _ = 3 * Real.exp (-(η ^ 2 / 60) * d + (4 * C_η + 1) * (L_b : ℝ) * Real.log (d + 2)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hpE_rpow :
      ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) ≤
        3 * Real.exp (-c₁ * d / Real.log (d + 2) +
          ((4 * C_η + 1) / 2) * (L_b : ℝ) * Real.log (d + 2)) := by
    have hpow_le := Real.rpow_le_rpow measureReal_nonneg hpE_le
      (by positivity : 0 ≤ 1 / (2 * (P : ℝ)))
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul] at hpow_le
    have hP2_real : (2 : ℝ) ≤ (P : ℝ) := Nat.ofNat_le_cast.mpr hP_ge2
    have h3_le : (3 : ℝ) ^ (1 / (2 * (P : ℝ))) ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (by rw [div_le_one (by positivity)]; linarith only [hP2_real])).trans_eq (Real.rpow_one 3)
    have hneg_le : -(η ^ 2 / 60) * d * (1 / (2 * (P : ℝ))) ≤ -c₁ * d / Real.log (d + 2) := by
      have hnum : (η ^ 2 / 60) * d / (2 * (P : ℝ)) ≥ c₁ * d / Real.log (d + 2) := by
        rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
        have hd_nn : 0 ≤ d := by linarith only [hd_2]
        have hc1_nn : 0 ≤ c₁ := by rw [hc₁_eq]; positivity
        calc c₁ * d * (2 * (P : ℝ))
            ≤ c₁ * d * (4 * C_P * Real.log (d + 2)) :=
              mul_le_mul_of_nonneg_left (by linarith only [hP_le_real]) (mul_nonneg hc1_nn hd_nn)
          _ = (η ^ 2 / 60) * d * Real.log (d + 2) := by
              rw [hc₁_eq]; field_simp [hCP_pos.ne']
      linarith only [hnum,
        show -(η ^ 2 / 60) * d * (1 / (2 * (P : ℝ))) = -((η ^ 2 / 60) * d / (2 * (P : ℝ))) by ring,
        show -c₁ * d / Real.log (d + 2) = -(c₁ * d / Real.log (d + 2)) by ring]
    have hpos_le : ((4 * C_η + 1) * (L_b : ℝ) * Real.log (d + 2)) * (1 / (2 * (P : ℝ))) ≤
        ((4 * C_η + 1) / 2) * (L_b : ℝ) * Real.log (d + 2) := by
      have hdiv2 : ((4 * C_η + 1) * (L_b : ℝ) * Real.log (d + 2)) / (2 * (P : ℝ)) ≤
          ((4 * C_η + 1) * (L_b : ℝ) * Real.log (d + 2)) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hP2_real])
      linarith only [hdiv2,
        show ((4 * C_η + 1) * (L_b : ℝ) * Real.log (d + 2)) * (1 / (2 * (P : ℝ))) =
          ((4 * C_η + 1) * (L_b : ℝ) * Real.log (d + 2)) / (2 * (P : ℝ)) by ring,
        show ((4 * C_η + 1) / 2) * (L_b : ℝ) * Real.log (d + 2) =
          ((4 * C_η + 1) * (L_b : ℝ) * Real.log (d + 2)) / 2 by ring]
    have hexp_le : Real.exp ((-(η ^ 2 / 60) * d + (4 * C_η + 1) * (L_b : ℝ) * Real.log (d + 2)) *
          (1 / (2 * (P : ℝ)))) ≤
        Real.exp (-c₁ * d / Real.log (d + 2) +
          ((4 * C_η + 1) / 2) * (L_b : ℝ) * Real.log (d + 2)) :=
      Real.exp_le_exp.mpr (by rw [add_mul]; exact add_le_add hneg_le hpos_le)
    exact hpow_le.trans (mul_le_mul h3_le hexp_le (Real.exp_pos _).le (by norm_num))
  have hlog_dp : Real.log (d + (P : ℝ)) ≤ 2 * Real.log (d + 2) ∧
      Real.log (d + ((2 * P : ℕ) : ℝ)) ≤ 2 * Real.log (d + 2) := by
    have h2d_sq : d + ((2 * P : ℕ) : ℝ) ≤ (d + 2) ^ 2 := by
      push_cast; nlinarith only [hd_2, h2P_le_d]
    have h12 : d + (P : ℝ) ≤ d + ((2 * P : ℕ) : ℝ) := by
      push_cast; linarith only [hP_pos]
    have hlog2 := Real.log_le_log (by positivity : 0 < d + ((2 * P : ℕ) : ℝ)) h2d_sq
    rw [Real.log_pow] at hlog2
    have hlog1 := Real.log_le_log (by positivity : 0 < d + (P : ℝ)) h12
    exact ⟨hlog1.trans (hlog2.trans_eq (by push_cast; ring)),
      hlog2.trans_eq (by push_cast; ring)⟩
  have hN2_le : (∫ ω, (ulamHarrisGenSize ω 2 : ℝ) ^ P ∂gwTreeMeasure μ_Z) ^ (1 / (P : ℝ)) ≤
      4 * Real.exp (4 * C_η * (L_b : ℝ) * Real.log (d + 2)) := by
    have h1 := genSize_lp_le_exp_of_log_moment ht_Z hint_Z (k := 2) (by omega : 1 ≤ P)
      (hlog_Z P hP_ge2)
    have h2_eq : (2 : ℝ) ^ 2 = 4 := by norm_num
    have hexp : (2 : ℝ) * (C_η * (L_b : ℝ) * Real.log (d + (P : ℝ))) ≤
        4 * C_η * (L_b : ℝ) * Real.log (d + 2) := by
      calc (2 : ℝ) * (C_η * (L_b : ℝ) * Real.log (d + (P : ℝ)))
          ≤ 2 * (C_η * (L_b : ℝ) * (2 * Real.log (d + 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_dp.1 (by positivity)) (by norm_num)
        _ = 4 * C_η * (L_b : ℝ) * Real.log (d + 2) := by ring
    refine h1.trans ?_
    push_cast; rw [h2_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
  have hN3_le : (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^
        (1 / (2 * (P : ℝ))) ≤
      8 * Real.exp (6 * C_η * (L_b : ℝ) * Real.log (d + 2)) := by
    have h2P_eq : ((2 * P : ℕ) : ℝ) = 2 * (P : ℝ) := by push_cast; ring
    have h1 := genSize_lp_le_exp_of_log_moment ht_Z hint_Z (k := 3) (by omega : 1 ≤ 2 * P)
      (hlog_Z (2 * P) (by omega))
    rw [h2P_eq] at h1
    have h8_eq : (2 : ℝ) ^ 3 = 8 := by norm_num
    have hexp : (3 : ℝ) * (C_η * (L_b : ℝ) * Real.log (d + ((2 * P : ℕ) : ℝ))) ≤
        6 * C_η * (L_b : ℝ) * Real.log (d + 2) := by
      calc (3 : ℝ) * (C_η * (L_b : ℝ) * Real.log (d + ((2 * P : ℕ) : ℝ)))
          ≤ 3 * (C_η * (L_b : ℝ) * (2 * Real.log (d + 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_dp.2 (by positivity)) (by norm_num)
        _ = 6 * C_η * (L_b : ℝ) * Real.log (d + 2) := by ring
    refine h1.trans ?_
    push_cast; rw [h8_eq, ← h2P_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
  have hLlog_le : (L_b : ℝ) * Real.log (d + 2) ≤ C_L * (Real.log (d + 2)) ^ 3 :=
    (mul_le_mul_of_nonneg_right hLb_ub hlog_pos.le).trans_eq (by ring)
  have hmom2 : ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) ≤
      1 / 4 := by
    calc ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
          (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ)))
        ≤ (3 * Real.exp (-c₁ * d / Real.log (d + 2) +
              ((4 * C_η + 1) / 2) * (L_b : ℝ) * Real.log (d + 2))) *
            (8 * Real.exp (6 * C_η * (L_b : ℝ) * Real.log (d + 2))) :=
          mul_le_mul hpE_rpow hN3_le (by positivity) (by positivity)
      _ = 24 * Real.exp (-c₁ * d / Real.log (d + 2) +
            ((4 * C_η + 1) / 2 + 6 * C_η) * ((L_b : ℝ) * Real.log (d + 2))) := by
          calc (3 * Real.exp (-c₁ * d / Real.log (d + 2) +
                  ((4 * C_η + 1) / 2) * (L_b : ℝ) * Real.log (d + 2))) *
                (8 * Real.exp (6 * C_η * (L_b : ℝ) * Real.log (d + 2)))
              = 24 * (Real.exp (-c₁ * d / Real.log (d + 2) +
                  ((4 * C_η + 1) / 2) * (L_b : ℝ) * Real.log (d + 2)) *
                Real.exp (6 * C_η * (L_b : ℝ) * Real.log (d + 2))) := by ring
            _ = 24 * Real.exp (-c₁ * d / Real.log (d + 2) +
                  ((4 * C_η + 1) / 2 + 6 * C_η) * ((L_b : ℝ) * Real.log (d + 2))) := by
                rw [← Real.exp_add]; congr 2; ring
      _ ≤ 96 * Real.exp (-c₁ * d / Real.log (d + 2) + c₃ * (Real.log (d + 2)) ^ 3) := by
          refine mul_le_mul (by norm_num) (Real.exp_le_exp.mpr ?_)
            (Real.exp_pos _).le (by norm_num)
          have hmul1 : ((4 * C_η + 1) / 2 + 6 * C_η) * ((L_b : ℝ) * Real.log (d + 2)) ≤
              ((4 * C_η + 1) / 2 + 10 * C_η) * ((L_b : ℝ) * Real.log (d + 2)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hCη_pos]) (by positivity)
          have hmul2 : ((4 * C_η + 1) / 2 + 10 * C_η) * ((L_b : ℝ) * Real.log (d + 2)) ≤
              c₃ * (Real.log (d + 2)) ^ 3 := by
            rw [hc₃_eq, mul_assoc]; exact mul_le_mul_of_nonneg_left hLlog_le (by positivity)
          linarith only [hmul1, hmul2]
      _ ≤ 1 / 4 := hexp_1536.trans (by norm_num)
  have hmom3 : ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 2 : ℝ) ^ P ∂gwTreeMeasure μ_Z) ^ (1 / (P : ℝ)) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) ≤
      1 / 16 := by
    calc ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
          (∫ ω, (ulamHarrisGenSize ω 2 : ℝ) ^ P ∂gwTreeMeasure μ_Z) ^ (1 / (P : ℝ)) *
          (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ)))
        ≤ (3 * Real.exp (-c₁ * d / Real.log (d + 2) +
              ((4 * C_η + 1) / 2) * (L_b : ℝ) * Real.log (d + 2))) *
            (4 * Real.exp (4 * C_η * (L_b : ℝ) * Real.log (d + 2))) *
            (8 * Real.exp (6 * C_η * (L_b : ℝ) * Real.log (d + 2))) :=
          mul_le_mul (mul_le_mul hpE_rpow hN2_le (by positivity) (by positivity)) hN3_le
            (by positivity) (by positivity)
      _ = 96 * Real.exp (-c₁ * d / Real.log (d + 2) +
            ((4 * C_η + 1) / 2 + 10 * C_η) * ((L_b : ℝ) * Real.log (d + 2))) := by
          calc (3 * Real.exp (-c₁ * d / Real.log (d + 2) +
                  ((4 * C_η + 1) / 2) * (L_b : ℝ) * Real.log (d + 2))) *
                (4 * Real.exp (4 * C_η * (L_b : ℝ) * Real.log (d + 2))) *
                (8 * Real.exp (6 * C_η * (L_b : ℝ) * Real.log (d + 2)))
              = 96 * (Real.exp (-c₁ * d / Real.log (d + 2) +
                  ((4 * C_η + 1) / 2) * (L_b : ℝ) * Real.log (d + 2)) *
                Real.exp (4 * C_η * (L_b : ℝ) * Real.log (d + 2)) *
                Real.exp (6 * C_η * (L_b : ℝ) * Real.log (d + 2))) := by ring
            _ = 96 * Real.exp (-c₁ * d / Real.log (d + 2) +
                  ((4 * C_η + 1) / 2 + 10 * C_η) * ((L_b : ℝ) * Real.log (d + 2))) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ 96 * Real.exp (-c₁ * d / Real.log (d + 2) + c₃ * (Real.log (d + 2)) ^ 3) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          rw [hc₃_eq, mul_assoc]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hLlog_le (by positivity))
      _ ≤ 1 / 16 := hexp_1536
  exact ⟨hmom1, hmom2, hmom3⟩

end WellDefinedHelpers

/-! ### Main Theorem (`prop:GWT-message-well-definedness-finiteness`) -/

section MainResults

/-- Almost-sure finiteness and positive exponential moment integrability of the Galton–Watson
tree messages `gwTreeMsgX` and `gwTreeMsgY` (`arXiv:2610.25391v2`,
`prop:GWT-message-well-definedness-finiteness`), uniformly over `(R, r)` satisfying
`r ≤ C_r * (Real.log (d + 2)) ^ 2`. -/
theorem gwTree_message_well_definedness_finiteness {η α : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hα0 : 0 < α) (hα1 : α < 1) {C_r : ℝ} (hCr : 0 ≤ C_r) :
    ∃ d₀ : ℝ, 1 < d₀ ∧ ∀ d : ℝ, d₀ ≤ d →
      ∀ R r : ℕ, (r : ℝ) ≤ C_r * (Real.log (d + 2)) ^ 2 →
        let lam : ℝ≥0 := Real.toNNReal (d + 1)
        let D : ℕ := erCutoffD η d
        (∀ᵐ ω ∂gwTreeMeasure (poissonMeasure lam),
          gwTreeMsgX α D R r ω ≠ ⊤ ∧ gwTreeMsgY α D R r ω ≠ ⊤) ∧
        ∃ t₀ : ℝ, 0 < t₀ ∧
          Integrable (fun ω : List ℕ → ℕ ↦
            Real.exp (t₀ * (gwTreeMsgX α D R r ω).toReal))
            (gwTreeMeasure (poissonMeasure lam)) ∧
          Integrable (fun ω : List ℕ → ℕ ↦
            Real.exp (t₀ * (gwTreeMsgY α D R r ω).toReal))
            (gwTreeMeasure (poissonMeasure lam)) := by
  obtain ⟨C_η, hCη_pos, hmom_blk⟩ := moments_block_random_variable hη0 hη1
  let A : ℝ := Real.log (1 / α)
  have hA_pos : 0 < A := Real.log_pos (one_lt_one_div hα0 hα1)
  let C_P : ℝ := max 1 (4 * C_η / A)
  have hCP_pos : 0 < C_P := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCP_bound : 4 * C_η / A ≤ C_P := le_max_right _ _
  let C_L : ℝ := 3 * C_r + 4 * Real.log 4 / A + 1
  have h4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let c₁ : ℝ := (η ^ 2 / 60) / (4 * C_P)
  have hc₁_pos : 0 < c₁ := by positivity
  let c₃ : ℝ := ((4 * C_η + 1) / 2 + 10 * C_η) * C_L
  have hc₃_nn : 0 ≤ c₃ := by positivity
  let M_coeff : ℝ := c₃ + Real.log 1536 + 4 * C_P * c₁
  have hlog1536_pos : 0 < Real.log 1536 := Real.log_pos (by norm_num)
  have hM_pos : 0 < M_coeff := by positivity
  let K : ℝ := (4096 * M_coeff) / c₁
  let d₀ : ℝ := max (60 / η) (max 2 (max (Real.exp (2 / C_P)) (2 * K ^ 2)))
  have hd₀_gt1 : 1 < d₀ :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨d₀, hd₀_gt1, fun d hd R r hr_le ↦ ?_⟩
  dsimp only
  have hd_60 : 60 / η ≤ d := le_trans (le_max_left _ _) hd
  have hd_2 : 2 ≤ d := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hd)
  have hd_exp : Real.exp (2 / C_P) ≤ d :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd))
  have hd_K : 2 * K ^ 2 ≤ d :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd))
  have hd_pos : 0 < d := by linarith only [hd_2]
  let lam : ℝ≥0 := ⟨d + 1, by linarith only [hd_pos]⟩
  let D : ℕ := erCutoffD η d
  have hlam_eq : Real.toNNReal (d + 1) = lam :=
    Subtype.ext (Real.coe_toNNReal (d + 1) (by linarith only [hd_pos]))
  rw [hlam_eq]
  have hlog_ge1 : 1 ≤ Real.log (d + 2) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith only [hd_2, Real.exp_one_lt_three])
  have hlog_pos : 0 < Real.log (d + 2) := by linarith only [hlog_ge1]
  have hCP_log_ge2 : 2 ≤ C_P * Real.log (d + 2) := by
    have h1 : 2 / C_P ≤ Real.log (d + 2) := by
      rw [← Real.log_exp (2 / C_P)]
      exact Real.log_le_log (Real.exp_pos _) (by linarith only [hd_exp])
    calc 2 = C_P * (2 / C_P) := by field_simp [hCP_pos.ne']
      _ ≤ C_P * Real.log (d + 2) := mul_le_mul_of_nonneg_left h1 hCP_pos.le
  let P : ℕ := max 2 (Nat.ceil (C_P * Real.log (d + 2)))
  have hP_ge2 : 2 ≤ P := le_max_left _ _
  have hP_ge_real : C_P * Real.log (d + 2) ≤ (P : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hP_le_real : (P : ℝ) ≤ 2 * C_P * Real.log (d + 2) := by
    have hceil_lt : (Nat.ceil (C_P * Real.log (d + 2)) : ℝ) < C_P * Real.log (d + 2) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2_ceil : 2 ≤ Nat.ceil (C_P * Real.log (d + 2)) :=
      Nat.cast_le (α := ℝ).mp <| by push_cast; exact hCP_log_ge2.trans (Nat.le_ceil _)
    have hP_eq : P = Nat.ceil (C_P * Real.log (d + 2)) := max_eq_right h2_ceil
    rw [hP_eq]
    linarith only [hceil_lt, hCP_log_ge2]
  have hM_bound : M_coeff * (Real.log (d + 2)) ^ 4 ≤ c₁ * d := by
    have h4 := log_pow_four_le_sqrt (by linarith only [hd_2] : 1 ≤ d + 2)
    have hK_sqrt : K * Real.sqrt (d + 2) ≤ d := by
      have hsq : (K * Real.sqrt (d + 2)) ^ 2 ≤ d ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith only [hd_2])]
        calc K ^ 2 * (d + 2)
            ≤ K ^ 2 * (2 * d) := mul_le_mul_of_nonneg_left (by linarith only [hd_2]) (sq_nonneg K)
          _ = (2 * K ^ 2) * d := by ring
          _ ≤ d * d := mul_le_mul_of_nonneg_right hd_K hd_pos.le
          _ = d ^ 2 := by ring
      exact le_of_sq_le_sq hsq hd_pos.le
    calc M_coeff * (Real.log (d + 2)) ^ 4
        ≤ M_coeff * (4096 * Real.sqrt (d + 2)) := mul_le_mul_of_nonneg_left h4 hM_pos.le
      _ = c₁ * (K * Real.sqrt (d + 2)) := by dsimp only [K]; field_simp [hc₁_pos.ne']
      _ ≤ c₁ * d := mul_le_mul_of_nonneg_left hK_sqrt hc₁_pos.le
  have hlog_le_pow4 : Real.log (d + 2) ≤ (Real.log (d + 2)) ^ 4 :=
    le_self_pow₀ hlog_ge1 (by decide)
  have h2P_le_d : 2 * (P : ℝ) ≤ d := by
    have h1 : 4 * C_P * c₁ * Real.log (d + 2) ≤ c₁ * d := by
      calc 4 * C_P * c₁ * Real.log (d + 2)
          ≤ 4 * C_P * c₁ * (Real.log (d + 2)) ^ 4 :=
            mul_le_mul_of_nonneg_left hlog_le_pow4 (by positivity)
        _ ≤ M_coeff * (Real.log (d + 2)) ^ 4 := by
            gcongr; dsimp only [M_coeff]; linarith only [hc₃_nn, hlog1536_pos]
        _ ≤ c₁ * d := hM_bound
    have h2 : 4 * C_P * Real.log (d + 2) ≤ d := by nlinarith only [h1, hc₁_pos]
    linarith only [hP_le_real, h2]
  have hexp_1536 : 96 * Real.exp (-c₁ * d / Real.log (d + 2) +
      c₃ * (Real.log (d + 2)) ^ 3) ≤ 1 / 16 := by
    have hM_le : c₃ * (Real.log (d + 2)) ^ 4 + Real.log 1536 * Real.log (d + 2) ≤ c₁ * d :=
      calc c₃ * (Real.log (d + 2)) ^ 4 + Real.log 1536 * Real.log (d + 2)
          ≤ c₃ * (Real.log (d + 2)) ^ 4 + Real.log 1536 * (Real.log (d + 2)) ^ 4 := by
            gcongr
        _ ≤ M_coeff * (Real.log (d + 2)) ^ 4 := by
            dsimp only [M_coeff]; rw [add_mul, add_mul]
            exact le_add_of_nonneg_right (by positivity)
        _ ≤ c₁ * d := hM_bound
    have hdiv_M : c₃ * (Real.log (d + 2)) ^ 3 + Real.log 1536 ≤ c₁ * d / Real.log (d + 2) := by
      rw [le_div_iff₀ hlog_pos]
      linarith only [hM_le, show (c₃ * (Real.log (d + 2)) ^ 3 + Real.log 1536) * Real.log (d + 2) =
        c₃ * (Real.log (d + 2)) ^ 4 + Real.log 1536 * Real.log (d + 2) by ring]
    have hexp_sub : Real.exp (-c₁ * d / Real.log (d + 2) + c₃ * (Real.log (d + 2)) ^ 3) ≤
        Real.exp (-Real.log 1536) :=
      Real.exp_le_exp.mpr (by
        have hrew : -c₁ * d / Real.log (d + 2) = -(c₁ * d / Real.log (d + 2)) := by ring
        linarith only [hdiv_M, hrew])
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at hexp_sub
    linarith only [hexp_sub]
  let L_b : ℕ := blockLen α r
  have hL : 1 ≤ L_b := blockLen_pos hα0 hα1 r
  have hLb_ub : (L_b : ℝ) ≤ C_L * (Real.log (d + 2)) ^ 2 := by
    have hbl_def : blockLen α r =
        Nat.ceil (max (3 * (r : ℝ)) (4 * Real.log 4 / Real.log (1 / α))) := rfl
    have hmax_nn : 0 ≤ max (3 * (r : ℝ)) (4 * Real.log 4 / A) := le_max_of_le_left (by positivity)
    have hceil : (L_b : ℝ) < max (3 * (r : ℝ)) (4 * Real.log 4 / A) + 1 := by
      change ((blockLen α r : ℕ) : ℝ) < _
      rw [hbl_def]; exact Nat.ceil_lt_add_one hmax_nn
    have hmax_le : max (3 * (r : ℝ)) (4 * Real.log 4 / A) ≤ 3 * (r : ℝ) + 4 * Real.log 4 / A :=
      max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
    have h1_le_sq : 1 ≤ (Real.log (d + 2)) ^ 2 := one_le_pow₀ hlog_ge1
    have hsq_mul := mul_le_mul_of_nonneg_left h1_le_sq (by positivity : 0 ≤ 4 * Real.log 4 / A + 1)
    calc (L_b : ℝ)
        ≤ 3 * (r : ℝ) + 4 * Real.log 4 / A + 1 := by linarith only [hceil, hmax_le]
      _ ≤ 3 * (C_r * (Real.log (d + 2)) ^ 2) +
            (4 * Real.log 4 / A + 1) * (Real.log (d + 2)) ^ 2 := by linarith only [hr_le, hsq_mul]
      _ = C_L * (Real.log (d + 2)) ^ 2 := by dsimp only [C_L]; ring
  let μ_Z : Measure ℕ := blockVarLaw (poissonMeasure lam) D L_b
  have hr_ne : lam ≠ 0 := NNReal.coe_ne_zero.mp (by change d + 1 ≠ 0; linarith only [hd_pos])
  have hprob_Z : IsProbabilityMeasure μ_Z := isProbabilityMeasure_blockVarLaw hr_ne D hL
  obtain ⟨hexpZ, hlog_Z⟩ := hmom_blk d hd_60 α hα0 hα1 r
  obtain ⟨t_Z, ht_Z, hint_Z⟩ := hexpZ
  have hIoo := blockMarkProb_mem_Ioo hr_ne D hL
  let δ : unitInterval := ⟨blockMarkProb (poissonMeasure lam) D L_b, hIoo.1.le, hIoo.2.le⟩
  have hδ_coe : (δ : ℝ) = blockMarkProb (poissonMeasure lam) D L_b := rfl
  have htail := poissonMeasure_tail_le_exp hη0 hη1 d hd_60
  have hD_eq : D = ⌊(1 + η / 3) * d⌋₊ := by dsimp only [D]; rw [erCutoffD_def]
  have hδ_le : (δ : ℝ) ≤ Real.exp (-(η ^ 2 / 60) * d + (L_b : ℝ) * Real.log (d + 2)) := by
    have hsum := blockMarkProb_le_sum_gen lam D L_b
    have hlam : (2 : ℝ) ≤ (lam : ℝ) := by change 2 ≤ d + 1; linarith only [hd_2]
    have hpow_sum : ∑ j ∈ Finset.range L_b, (lam : ℝ) ^ j ≤ (lam : ℝ) ^ L_b :=
      sum_range_pow_le_pow_self hlam L_b
    have htail' : (poissonMeasure lam).real {k : ℕ | D - 3 < k} ≤
        Real.exp (-(η ^ 2 / 60) * d) := hD_eq ▸ htail
    have h1 : (δ : ℝ) ≤ (lam : ℝ) ^ L_b * Real.exp (-(η ^ 2 / 60) * d) := by
      rw [hδ_coe]
      calc blockMarkProb (poissonMeasure lam) D L_b
          ≤ ∑ j ∈ Finset.range L_b,
              (lam : ℝ) ^ j * (poissonMeasure lam).real {k : ℕ | D - 3 < k} := hsum
        _ = (∑ j ∈ Finset.range L_b, (lam : ℝ) ^ j) *
              (poissonMeasure lam).real {k : ℕ | D - 3 < k} := (Finset.sum_mul _ _ _).symm
        _ ≤ (lam : ℝ) ^ L_b * Real.exp (-(η ^ 2 / 60) * d) :=
            mul_le_mul hpow_sum htail' measureReal_nonneg
              (pow_nonneg (by linarith only [hlam]) L_b)
    have h2 : (lam : ℝ) ^ L_b ≤ Real.exp ((L_b : ℝ) * Real.log (d + 2)) := by
      have hlam_pos : 0 < (lam : ℝ) := by change 0 < d + 1; linarith only [hd_pos]
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlam_pos, mul_comm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.log_le_log hlam_pos (by change d + 1 ≤ d + 2; linarith only)) (Nat.cast_nonneg L_b))
    calc (δ : ℝ)
        ≤ Real.exp ((L_b : ℝ) * Real.log (d + 2)) * Real.exp (-(η ^ 2 / 60) * d) :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
      _ = Real.exp (-(η ^ 2 / 60) * d + (L_b : ℝ) * Real.log (d + 2)) := by
          rw [← Real.exp_add]; congr 1; ring
  obtain ⟨hmom1, hmom2, hmom3⟩ := block_moments_satisfy hη0 hα0 hα1 hCη_pos hCP_pos rfl rfl
    hCP_bound hd_2 hlog_pos (four_log_four_div_le_blockLen α r) hLb_ub hP_ge2 hP_ge_real
    hP_le_real h2P_le_d hexp_1536 μ_Z δ hδ_le t_Z ht_Z hint_Z hlog_Z
  obtain ⟨hfin_blk, t₀, ht₀, hintX_blk, hintY_blk⟩ :=
    block_message_bound μ_Z δ hα0 hα1 D R L_b hP_ge2 ⟨t_Z, ht_Z, hint_Z⟩ hmom1 hmom2 hmom3
  have hmp_def : blockMarkProb (poissonMeasure lam) D L_b =
      (gwTreeMeasure (poissonMeasure lam)).real (blockMarkEvent D L_b) := rfl
  have hpos : gwTreeMeasure (poissonMeasure lam) (blockMarkEvent D L_b) ≠ 0 := by
    have h0 := hIoo.1
    rw [hmp_def, Measure.real] at h0
    exact (ENNReal.toReal_pos_iff.mp h0).1.ne'
  have hneg : gwTreeMeasure (poissonMeasure lam) (blockMarkEvent D L_b)ᶜ ≠ 0 := by
    have h1 := hIoo.2
    rw [hmp_def] at h1
    have hcompl : 0 < (gwTreeMeasure (poissonMeasure lam)).real (blockMarkEvent D L_b)ᶜ := by
      rw [probReal_compl_eq_one_sub (measurableSet_blockMarkEvent D L_b)]; linarith only [h1]
    rw [Measure.real] at hcompl
    exact (ENNReal.toReal_pos_iff.mp hcompl).1.ne'
  obtain ⟨hfin_gw, hintX_gw, hintY_gw⟩ := gwTree_le_blockTree_exp_of_bound (poissonMeasure lam)
    hα0 hα1 D R r hpos hneg δ hδ_coe hfin_blk ht₀ hintX_blk hintY_blk
  exact ⟨hfin_gw, t₀, ht₀, hintX_gw, hintY_gw⟩

/-- Fixed-radius version of `gwTree_message_well_definedness_finiteness` for any fixed
`R r : ℕ`. -/
theorem gwTree_message_well_definedness_finiteness_of_fixed {η α : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (R r : ℕ) :
    ∃ d₀ : ℝ, 1 < d₀ ∧ ∀ d : ℝ, d₀ ≤ d →
      let lam : ℝ≥0 := Real.toNNReal (d + 1)
      let D : ℕ := erCutoffD η d
      (∀ᵐ ω ∂gwTreeMeasure (poissonMeasure lam),
        gwTreeMsgX α D R r ω ≠ ⊤ ∧ gwTreeMsgY α D R r ω ≠ ⊤) ∧
      ∃ t₀ : ℝ, 0 < t₀ ∧
        Integrable (fun ω : List ℕ → ℕ ↦
          Real.exp (t₀ * (gwTreeMsgX α D R r ω).toReal))
          (gwTreeMeasure (poissonMeasure lam)) ∧
        Integrable (fun ω : List ℕ → ℕ ↦
          Real.exp (t₀ * (gwTreeMsgY α D R r ω).toReal))
          (gwTreeMeasure (poissonMeasure lam)) := by
  obtain ⟨d₀, hd₀_gt1, hmain⟩ :=
    gwTree_message_well_definedness_finiteness hη0 hη1 hα0 hα1 (C_r := (r : ℝ)) (Nat.cast_nonneg r)
  refine ⟨max d₀ 2, lt_of_lt_of_le hd₀_gt1 (le_max_left _ _), fun d hd ↦ ?_⟩
  have hd_ge : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have hd_2 : 2 ≤ d := le_trans (le_max_right _ _) hd
  have hlog_ge1 : 1 ≤ Real.log (d + 2) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith only [hd_2, Real.exp_one_lt_three])
  have hr_le : (r : ℝ) ≤ (r : ℝ) * (Real.log (d + 2)) ^ 2 :=
    le_mul_of_one_le_right (Nat.cast_nonneg r) (one_le_pow₀ hlog_ge1)
  exact hmain d hd_ge R r hr_le

end MainResults

end Papers.arxiv_2610_25391
