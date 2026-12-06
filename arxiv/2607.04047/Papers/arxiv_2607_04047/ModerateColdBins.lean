module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Han Huang, Boris Hanin, "Top Singular
   Value in Sum-Products of Random Matrices", arXiv:2607.04047,
   https://arxiv.org/abs/2607.04047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04047.CoveringGrid
public import Papers.arxiv_2607_04047.LogChiSqModerateDev

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.Variance

/-!
# Covering-Bin Probabilities, Concentration, and Dominant-Bin Estimates (Section 5.2, Lemmas 11–13)

This module formalizes the first half of Section 5.2 (`52_REM_moderate_proof_body.tex`, lines
1–710) of arXiv:2607.04047 under standard Lean axioms:

1. **Uniform non-asymptotic and asymptotic bin-probability bounds**:
   `remBinProb_pos_bounds_nonasymptotic`, `remBinProb_neg_bounds_nonasymptotic`,
   `remBinProb_zero_lower_nonasymptotic`, and `remBinProb_bounds_uniform` across all covering bins
   $j \in [-K, K]$ with an index-independent log-error budget $\eta = o(\sqrt{\log m})$.
2. **Lemma 11 (`lem:ignore:I:plus`) & remark**: `one_sub_measureReal_remEventAPlus_le`,
   `one_sub_measureReal_remEventAPlus_le_nonasymptotic`, `lem_ignore_I_plus`,
   `tendsto_one_sub_measureReal_remEventAPlus_zero`.
3. **Lemma 12 (`lem:conc:I:minus`)**: `one_sub_measureReal_remEventAEps_le_sum`, `sum_bin_exp_le`,
   `one_sub_measureReal_remEventAEps_le_nonasymptotic`, `lem_conc_I_minus`.
4. **Dominant bin (`j#`, `δ#`)**: `remDomIdx`, `remDeltaSharp`, minimality/tie-breaking,
   `one_le_remDomIdx`, `remDomIdx_eq_K_of_gt`, `remDeltaSharp_le_of_le`.
5. **Lemma 13 (`lem:compute:P:e`)**: exact completion-of-squares identities and `lem_compute_P_e`.

## Source correspondence & errata

* Lemma 11: `52_REM_moderate_proof_body.tex:39-68`; bin bounds & Lemma 12: `:166-438`;
  dominant bin & Lemma 13: `:525-707`.
* Source discrepancies: None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2607_04047

/-! ### 1. Uniform Non-Asymptotic and Asymptotic Covering-Bin Probability Bounds -/

section BinProbBounds

private lemma log_natCast_pos_bins {m : ℕ} (hm : 2 ≤ m) : 0 < log (m : ℝ) :=
  log_pos (by exact_mod_cast hm)

private lemma natCast_mul_sqrt_eq_rpow_three_halves_bins (n : ℕ) :
    (n : ℝ) * sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp [zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rw [sqrt_eq_rpow, ← rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]; norm_num

private lemma isLittleO_one_iff_zero {ι : Type*} {l : Filter ι} {f : ι → ℝ} :
    f =o[l] (fun _ ↦ (1 : ℝ)) ↔ Tendsto f l (𝓝 0) := by
  simpa only [div_one] using isLittleO_iff_tendsto (𝕜 := ℝ) fun _ h ↦ absurd h one_ne_zero

private lemma isLittleO_const_of_atTop {ι : Type*} {l : Filter ι} {g : ι → ℝ} (c : ℝ)
    (hg : Tendsto g l atTop) : (fun _ : ι ↦ c) =o[l] g :=
  isLittleO_const_left.mpr <| Or.inr <| by
    simpa only [Function.comp_def, norm_eq_abs] using tendsto_atTop_mono (fun _ ↦ le_abs_self _) hg

private lemma tendsto_sqrt_log_atTop {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    (hm : Tendsto m l atTop) : Tendsto (fun k ↦ sqrt (log (m k : ℝ))) l atTop :=
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))).congr fun _ ↦ by
      simp [sqrt_eq_rpow]

private lemma one_sub_measureReal_le_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Set Ω) : 1 - P.real s ≤ P.real sᶜ := by
  have h1 : (1 : ℝ≥0∞) ≤ P s + P sᶜ := by
    simpa [union_compl_self, measure_univ] using measure_union_le (μ := P) s sᶜ
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top P s, measure_ne_top P sᶜ⟩) h1
  rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top P s) (measure_ne_top P sᶜ)] at h2
  change 1 - (P s).toReal ≤ (P sᶜ).toReal; linarith

private lemma remBinProb_le_one {m n N : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ} (hY : IsIIDLogChiSq n P Y) (B : Set ℝ) :
    remBinProb n N P Y B ≤ 1 := by
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  rw [remBinProb_of_pos hm]; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

private lemma abs_remAffineShift_sub_le_delta {n N : ℕ} (hn : 1 ≤ n) {M t : ℝ} (ht : |t| ≤ M) :
    |remAffineShift n N t - t| ≤ M / (n : ℝ) + 6 * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 := abs_remAffineShift_sub_le hn N t
  rw [natCast_mul_sqrt_eq_rpow_three_halves_bins] at h0
  linarith [div_le_div_of_nonneg_right ht hn_pos.le,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (by exact_mod_cast Nat.sub_le N 1 : ((N - 1 : ℕ) : ℝ) ≤ N))
      (by norm_num : (0 : ℝ) ≤ 6)) (rpow_nonneg hn_pos.le (3 / 2 : ℝ))]

private lemma abs_remAffineShift_le_two_M_add_six {n N : ℕ} (hn : 1 ≤ n)
    (hsmall : sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1) {M t : ℝ} (ht : |t| ≤ M) :
    |remAffineShift n N t| ≤ 2 * M + 6 := by
  have hΔ := abs_remAffineShift_sub_le_delta hn (N := N) ht
  have h1 : M / (n : ℝ) ≤ M := div_le_self ((abs_nonneg t).trans ht) (by exact_mod_cast hn)
  have htri : |remAffineShift n N t| ≤ |remAffineShift n N t - t| + |t| := by
    simpa [sub_add_cancel] using abs_add_le (remAffineShift n N t - t) t
  linarith [show 6 * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) =
    6 * (sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) by ring]

private lemma log_pert_remAffineShift_le {n N : ℕ} (hn : 1 ≤ n)
    (hsmall : sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1) {M x : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) :
    (1 + |x|) * |remAffineShift n N x - x| + (remAffineShift n N x - x) ^ 2 ≤
      78 * (M * (1 + M) / (n : ℝ) + (1 + M) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set a := |x| / (n : ℝ); set b := sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hb_nn : 0 ≤ b := div_nonneg (sqrt_nonneg _) (rpow_nonneg hn_pos.le _)
  have hΔ : |remAffineShift n N x - x| ≤ a + 6 * b := by
    have h0 := abs_remAffineShift_sub_le_delta hn (N := N) (M := |x|) le_rfl
    linarith [show 6 * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) = 6 * b by dsimp [b]; ring]
  have h1 : (1 + |x|) * |remAffineShift n N x - x| ≤
      |x| * (1 + |x|) / (n : ℝ) + 6 * ((1 + |x|) * b) :=
    (mul_le_mul_of_nonneg_left hΔ (by linarith [abs_nonneg x])).trans_eq (by dsimp [a]; ring)
  have hsq1 : (remAffineShift n N x - x) ^ 2 ≤ 2 * a ^ 2 + 72 * b ^ 2 := by
    have hle : (remAffineShift n N x - x) ^ 2 ≤ (a + 6 * b) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
    nlinarith [sq_nonneg (a - 6 * b)]
  have ha2 : a ^ 2 ≤ |x| * (1 + |x|) / (n : ℝ) :=
    ((show a ^ 2 = |x| ^ 2 / (n : ℝ) ^ 2 by dsimp [a]; ring).trans_le
      (div_le_div_of_nonneg_left (sq_nonneg _) hn_pos
        (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]))).trans
      (div_le_div_of_nonneg_right (by nlinarith [abs_nonneg x]) hn_pos.le)
  have hb2 : b ^ 2 ≤ (1 + |x|) * b := by nlinarith [abs_nonneg x, hsmall]
  have hstep : (1 + |x|) * |remAffineShift n N x - x| + (remAffineShift n N x - x) ^ 2 ≤
      78 * (|x| * (1 + |x|) / (n : ℝ) + (1 + |x|) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [show (1 + |x|) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) = (1 + |x|) * b by dsimp [b]; ring]
    linarith [show 0 ≤ |x| * (1 + |x|) / (n : ℝ) by positivity]
  exact hstep.trans (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul hx (by linarith) (by linarith [abs_nonneg x]) hM)
      hn_pos.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))
      (rpow_nonneg hn_pos.le _))) (by norm_num))

private lemma remBinProb_eq_neg_remEnergy_Icc {m n N K : ℕ} (hm : 2 ≤ m) (hN : 2 ≤ N)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} (hY : IsIIDLogChiSq n P Y) (j : ℤ) :
    remBinProb n N P Y (remBin x₀ K j) =
      P.real {ω | ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ * sqrt (log (m : ℝ)) ≤
            -remEnergy n N Y ⟨0, by omega⟩ ω ∧
          -remEnergy n N Y ⟨0, by omega⟩ ω ≤
            ((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀ * sqrt (log (m : ℝ))} := by
  have hm0 : 0 < m := by omega
  have hsq : 0 < sqrt (log (m : ℝ)) := sqrt_pos.mpr (log_natCast_pos_bins hm)
  set a := ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀
  set b := ((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀
  have hab : a * sqrt (log (m : ℝ)) ≤ b * sqrt (log (m : ℝ)) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) hx₀) hsq.le
  rw [remBinProb_of_pos hm0, remBin_def]
  split_ifs with hj
  · congr 1; ext ω; simp only [mem_ofPred_eq, mem_Icc, le_div_iff₀ hsq, div_le_iff₀ hsq, a, b]
  · rw [show {ω | -remEnergy n N Y ⟨0, hm0⟩ ω / sqrt (log (m : ℝ)) ∈ Ico a b} =
        {ω | a * sqrt (log (m : ℝ)) ≤ -remEnergy n N Y ⟨0, hm0⟩ ω ∧
          -remEnergy n N Y ⟨0, hm0⟩ ω < b * sqrt (log (m : ℝ))} by
      ext ω; simp only [mem_ofPred_eq, mem_Ico, le_div_iff₀ hsq, div_lt_iff₀ hsq]]
    exact hY.measureReal_neg_remEnergy_Ico_eq_Icc hN ⟨0, hm0⟩ hab

private lemma bin_interval_sandwich {p q_s q ε r η₀ M e : ℝ} (hM_nn : 0 ≤ M) (hq_pos : 0 < q)
    (hqs_pos : 0 < q_s) (hε_le : ε ≤ 1 / 4) (hexp_r : exp r ≤ 1 / 3) (hlog : |log q_s - log q| ≤ η₀)
    (hlo_int : q_s * ((1 - ε) - (1 + ε) * exp r) ≤ p) (hhi_int : p ≤ (1 + ε) * q_s)
    (he_lo : 1 / (sqrt (2 * Real.pi) * (M + 1)) * exp (-e) ≤ q)
    (he_hi : q ≤ (1 / 2 : ℝ) * exp (-e)) :
    exp (-e - (η₀ + log (4 * sqrt (2 * Real.pi) * (M + 1)))) ≤ p ∧
      p ≤ exp (-e + (η₀ + log (4 * sqrt (2 * Real.pi) * (M + 1)))) := by
  have hsp_pos : 0 < sqrt (2 * Real.pi) := sqrt_pos.mpr (by positivity)
  have hM1 : 0 < M + 1 := by linarith
  have hC_pos : 0 < 4 * sqrt (2 * Real.pi) * (M + 1) := by positivity
  have hlogC_nn : 0 ≤ log (4 * sqrt (2 * Real.pi) * (M + 1)) :=
    log_nonneg (by nlinarith [one_le_sqrt.mpr (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * π)])
  have hq_lo : q * exp (-η₀) ≤ q_s := by
    simpa [exp_add, exp_log hq_pos, exp_log hqs_pos] using
      exp_le_exp.mpr (show log q + -η₀ ≤ log q_s by linarith [(abs_le.mp hlog).1])
  have hq_hi : q_s ≤ q * exp η₀ := by
    simpa [exp_add, exp_log hq_pos, exp_log hqs_pos] using
      exp_le_exp.mpr (show log q_s ≤ log q + η₀ by linarith [(abs_le.mp hlog).2])
  have hfac_lo : (1 / 4 : ℝ) ≤ (1 - ε) - (1 + ε) * exp r := by
    linarith [mul_le_mul (show 1 + ε ≤ 5 / 4 by linarith) hexp_r (exp_pos _).le (by norm_num)]
  have hp_lo : (1 / 4 : ℝ) * q * exp (-η₀) ≤ p :=
    ((by ring : (1 / 4 : ℝ) * q * exp (-η₀) = (q * exp (-η₀)) * (1 / 4 : ℝ)).trans_le <|
      mul_le_mul hq_lo hfac_lo (by norm_num) hqs_pos.le).trans hlo_int
  have hp_hi : p ≤ (3 / 2 : ℝ) * q * exp η₀ :=
    hhi_int.trans <| (mul_le_mul (show 1 + ε ≤ 3 / 2 by linarith) hq_hi hqs_pos.le
      (by norm_num)).trans_eq (by ring)
  refine ⟨le_trans ?_ hp_lo, hp_hi.trans ?_⟩
  · rw [show -e - (η₀ + log (4 * sqrt (2 * Real.pi) * (M + 1))) =
        (-log (4 * sqrt (2 * Real.pi) * (M + 1)) + -e) + -η₀ by ring,
      exp_add, exp_add, exp_neg, exp_log hC_pos]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    rw [show (4 * sqrt (2 * Real.pi) * (M + 1))⁻¹ * exp (-e) =
      (1 / 4 : ℝ) * (1 / (sqrt (2 * Real.pi) * (M + 1)) * exp (-e)) by
        field_simp [hsp_pos.ne', hM1.ne']]
    exact mul_le_mul_of_nonneg_left he_lo (by norm_num)
  · have hstep1 : (3 / 2 : ℝ) * q * exp η₀ ≤ exp (-e + η₀) := by
      rw [exp_add]
      nlinarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he_hi (by norm_num : (0 : ℝ) ≤ 3 / 2)) (exp_pos η₀).le,
        mul_pos (exp_pos (-e)) (exp_pos η₀)]
    exact hstep1.trans (exp_le_exp.mpr (by linarith))

private lemma stdNormalTail_sandwich_M {M x : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    1 / (sqrt (2 * Real.pi) * (M + 1)) * exp (-x ^ 2 / 2) ≤ stdNormalTail x ∧
      stdNormalTail x ≤ (1 / 2 : ℝ) * exp (-x ^ 2 / 2) := by
  obtain ⟨hlo, hhi⟩ := stdNormalTail_bounds_of_nonneg hx0
  exact ⟨(mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith : x + 1 ≤ M + 1) (sqrt_nonneg _)))
    (exp_pos _).le).trans hlo, hhi⟩

private lemma cramer_cubic_bound {A x M : ℝ} {N : ℕ} (hA : 0 < A) (hx0 : 0 ≤ x)
    (hx : x ≤ 2 * M + 6) (hε : A * (1 + (2 * M + 6) ^ 3) / sqrt ((N - 1 : ℕ) : ℝ) ≤ 1 / 4) :
    A * (1 + x ^ 3) / sqrt ((N - 1 : ℕ) : ℝ) ≤ 1 / 4 :=
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith [pow_le_pow_left₀ hx0 hx 3]) hA.le) (sqrt_nonneg _)).trans hε

/-- **Non-asymptotic uniform probability bounds for positive covering bins** ($1 \le j \le K$):
under explicit Cramér and bin-separation thresholds, $P(\mathcal{B}_j)$ is trapped in
$\exp(-u_j^2 (\log m)/2 \pm \eta)$ with $u_j = \frac{2j - 1}{2K + 1} x_0$ and an
index-independent error $\eta$. -/
theorem remBinProb_pos_bounds_nonasymptotic :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ {m n N K : ℕ}, 2 ≤ m → 2 ≤ N → 1 ≤ K →
        sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1 →
        ∀ {x₀ : ℝ}, 0 < x₀ →
          let M : ℝ := x₀ * sqrt (log (m : ℝ))
          let w : ℝ := x₀ * sqrt (log (m : ℝ)) / (2 * (K : ℝ) + 1)
          let Δ : ℝ := M / (n : ℝ) + 6 * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
          let η₀ : ℝ := 78 * (M * (1 + M) / (n : ℝ) +
            (1 + M) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ))
          let η : ℝ := η₀ + log (4 * sqrt (2 * Real.pi) * (M + 1))
          Δ ≤ w / 2 →
          2 * M + 6 ≤ a * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) →
          A * (1 + (2 * M + 6) ^ 3) / sqrt ((N - 1 : ℕ) : ℝ) ≤ 1 / 4 →
          exp (-(w ^ 2 / 2)) ≤ 1 / 3 →
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ},
            IsIIDLogChiSq n P Y →
            ∀ {j : ℤ}, 1 ≤ j → j ≤ (K : ℤ) →
              let u_j : ℝ := ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀
              exp (-u_j ^ 2 / 2 * log (m : ℝ) - η) ≤ remBinProb n N P Y (remBin x₀ K j) ∧
                remBinProb n N P Y (remBin x₀ K j) ≤ exp (-u_j ^ 2 / 2 * log (m : ℝ) + η) := by
  obtain ⟨A, a, hA, ha, hint⟩ := remEnergy_interval_bounds
  refine ⟨A, a, hA, ha, fun {m n N K} hm hN _ hsmall {x₀} hx₀ hΔ_w hM_cram hε_bd hgap_exp
    {Ω} _ {P} {Y} hY {j} hj1 hjK ↦ ?_⟩
  have hn := hY.one_le_n; have hsq_pos := sqrt_pos.mpr (log_natCast_pos_bins hm)
  have hden_pos : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  set M := x₀ * sqrt (log (m : ℝ)); set w := M / (2 * (K : ℝ) + 1)
  set u_j := ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀
  set u := u_j * sqrt (log (m : ℝ))
  set v := (((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀) * sqrt (log (m : ℝ))
  have hM_pos : 0 < M := mul_pos hx₀ hsq_pos
  have hu_ge_w : w ≤ u :=
    ((by dsimp [w]; ring : w = 1 / (2 * (K : ℝ) + 1) * M).trans_le <|
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (show (1 : ℝ) ≤ 2 * (j : ℝ) - 1 by exact_mod_cast (by omega : (1 : ℤ) ≤ 2 * j - 1))
        hden_pos.le) hM_pos.le).trans_eq (by dsimp [u, u_j, M]; ring)
  have hu_pos : 0 < u := (div_pos hM_pos hden_pos).trans_le hu_ge_w
  have hv_sub_u : v - u = 2 * w := by dsimp [v, u, u_j, w, M]; ring
  have huv : u < v := by linarith [div_pos hM_pos hden_pos]
  have hv_le_M : v ≤ M := by
    simpa [v, M, mul_assoc] using mul_le_mul_of_nonneg_right ((div_le_one hden_pos).mpr
      (by exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * (K : ℤ) + 1))) hM_pos.le
  have hu_le_M : u ≤ M := huv.le.trans hv_le_M
  set u_s := remAffineShift n N (-u); set v_s := remAffineShift n N (-v)
  have hu_s_le : u_s ≤ -(w / 2) := by
    linarith [(abs_le.mp (abs_remAffineShift_sub_le_delta hn (N := N) (M := M) (t := -u)
      (by rw [abs_neg, abs_of_pos hu_pos]; exact hu_le_M))).2]
  have hv_s_abs := abs_remAffineShift_le_two_M_add_six hn hsmall (M := M) (t := -v)
    (by rw [abs_neg, abs_of_pos (hu_pos.trans huv)]; exact hv_le_M)
  obtain ⟨hgap, hlo_int, hhi_int⟩ :=
    hint hN hY ⟨0, by omega⟩ huv (by linarith [div_pos hM_pos hden_pos]) (hv_s_abs.trans hM_cram)
  obtain ⟨hQ_loM, hQ_hi⟩ := stdNormalTail_sandwich_M hu_pos.le hu_le_M
  rw [← stdNormalCdf_neg, show -u ^ 2 / 2 = -(u_j ^ 2 / 2 * log (m : ℝ)) by
    dsimp [u]; rw [mul_pow, sq_sqrt (log_natCast_pos_bins hm).le]; ring] at hQ_loM hQ_hi
  rw [remBinProb_eq_neg_remEnergy_Icc hm hN hx₀.le hY j]
  simpa only [neg_div, neg_mul] using bin_interval_sandwich hM_pos.le (stdNormalCdf_pos _)
    (stdNormalCdf_pos _) (cramer_cubic_bound hA (abs_nonneg v_s) hv_s_abs hε_bd)
    ((exp_le_exp.mpr (by nlinarith)).trans hgap_exp)
    ((abs_log_stdNormalCdf_sub_le_abs (-u) u_s).trans (log_pert_remAffineShift_le hn hsmall
      hM_pos.le (by rw [abs_neg, abs_of_pos hu_pos]; exact hu_le_M)))
    hlo_int hhi_int hQ_loM hQ_hi

/-- **Non-asymptotic uniform probability bounds for negative covering bins** ($-K \le j \le -1$):
symmetric counterpart of `remBinProb_pos_bounds_nonasymptotic` at $v_j = \frac{2j+1}{2K+1} x_0$. -/
theorem remBinProb_neg_bounds_nonasymptotic :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ {m n N K : ℕ}, 2 ≤ m → 2 ≤ N → 1 ≤ K →
        sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1 →
        ∀ {x₀ : ℝ}, 0 < x₀ →
          let M : ℝ := x₀ * sqrt (log (m : ℝ))
          let w : ℝ := x₀ * sqrt (log (m : ℝ)) / (2 * (K : ℝ) + 1)
          let Δ : ℝ := M / (n : ℝ) + 6 * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
          let η : ℝ := 78 * (M * (1 + M) / (n : ℝ) +
            (1 + M) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) + log (4 * sqrt (2 * Real.pi) * (M + 1))
          Δ ≤ w / 2 → 2 * M + 6 ≤ a * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) →
          A * (1 + (2 * M + 6) ^ 3) / sqrt ((N - 1 : ℕ) : ℝ) ≤ 1 / 4 →
          exp (-(w ^ 2 / 2)) ≤ 1 / 3 →
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ},
            IsIIDLogChiSq n P Y → ∀ {j : ℤ}, -(K : ℤ) ≤ j → j ≤ -1 →
              let v_j : ℝ := ((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀
              exp (-v_j ^ 2 / 2 * log (m : ℝ) - η) ≤ remBinProb n N P Y (remBin x₀ K j) ∧
                remBinProb n N P Y (remBin x₀ K j) ≤ exp (-v_j ^ 2 / 2 * log (m : ℝ) + η) := by
  obtain ⟨A, a, hA, ha, hint⟩ := remEnergy_interval_bounds_neg
  refine ⟨A, a, hA, ha, fun {m n N K} hm hN _ hsmall {x₀} hx₀ hΔ_w hM_cram hε_bd hgap_exp
    {Ω} _ {P} {Y} hY {j} hjK hj1 ↦ ?_⟩
  have hn := hY.one_le_n; have hsq_pos := sqrt_pos.mpr (log_natCast_pos_bins hm)
  have hden_pos : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  set M := x₀ * sqrt (log (m : ℝ)); set w := M / (2 * (K : ℝ) + 1)
  set v_j := ((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀
  set u := (((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀) * sqrt (log (m : ℝ))
  set v := v_j * sqrt (log (m : ℝ))
  have hM_pos : 0 < M := mul_pos hx₀ hsq_pos
  have hnv_ge_w : w ≤ -v :=
    ((by dsimp [w]; ring : w = 1 / (2 * (K : ℝ) + 1) * M).trans_le <|
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (show (1 : ℝ) ≤ -(2 * (j : ℝ) + 1) by exact_mod_cast (by omega : (1 : ℤ) ≤ -(2 * j + 1)))
        hden_pos.le) hM_pos.le).trans_eq (by dsimp [v, v_j, M]; ring)
  have hnv_pos : 0 < -v := (div_pos hM_pos hden_pos).trans_le hnv_ge_w
  have hv_sub_u : v - u = 2 * w := by dsimp [v, u, v_j, w, M]; ring
  have huv : u < v := by linarith [div_pos hM_pos hden_pos]
  have hnu_le_M : -u ≤ M :=
    ((by dsimp [u, M]; ring : -u = -(2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1) * M).trans_le <|
      mul_le_mul_of_nonneg_right ((div_le_one hden_pos).mpr
        (by exact_mod_cast (by omega : -(2 * j - 1) ≤ 2 * (K : ℤ) + 1))) hM_pos.le).trans_eq
      (one_mul M)
  have hnv_le_M : -v ≤ M := by linarith
  set a_s := remAffineShift n N (-v); set b_s := remAffineShift n N (-u)
  have ha_s_ge : w / 2 ≤ a_s := by
    linarith [(abs_le.mp (abs_remAffineShift_sub_le_delta hn (N := N) (M := M) (t := -v)
      (by rw [abs_of_pos hnv_pos]; exact hnv_le_M))).1]
  have hb_s_le : b_s ≤ 2 * M + 6 :=
    (le_abs_self b_s).trans <| abs_remAffineShift_le_two_M_add_six hn hsmall
      (by rw [abs_of_pos (by linarith : 0 < -u)]; exact hnu_le_M)
  obtain ⟨hgap, hlo_int, hhi_int⟩ :=
    hint hN hY ⟨0, by omega⟩ huv (by linarith [div_pos hM_pos hden_pos]) (hb_s_le.trans hM_cram)
  obtain ⟨hQ_loM, hQ_hi⟩ := stdNormalTail_sandwich_M hnv_pos.le hnv_le_M
  rw [show -(-v) ^ 2 / 2 = -(v_j ^ 2 / 2 * log (m : ℝ)) by
    dsimp [v]; rw [neg_sq, mul_pow, sq_sqrt (log_natCast_pos_bins hm).le]; ring] at hQ_loM hQ_hi
  rw [remBinProb_eq_neg_remEnergy_Icc hm hN hx₀.le hY j]
  simpa only [neg_div, neg_mul] using bin_interval_sandwich hM_pos.le (stdNormalTail_pos _)
    (stdNormalTail_pos _)
    (cramer_cubic_bound hA (by linarith [div_pos hM_pos hden_pos]) hb_s_le hε_bd)
    ((exp_le_exp.mpr (by nlinarith)).trans hgap_exp)
    ((abs_log_stdNormalTail_sub_le_abs (-v) a_s).trans
      (log_pert_remAffineShift_le hn hsmall hM_pos.le (by rw [abs_of_pos hnv_pos]; exact hnv_le_M)))
    hlo_int hhi_int hQ_loM hQ_hi

/-- **Non-asymptotic upper bound on $1 - P(\mathcal{B}_0)$** (central bin $j = 0$):
provides both the $M$-uniform bound
$1 - P(\mathcal{B}_0) \le 2 \exp(-(x_0/(2K+1))^2 (\log m)/2 + \eta)$ and the direct shifted-tail
bound $1 - P(\mathcal{B}_0) \le \frac{5}{4} \exp(-w^2 / 8)$ (which ensures $P(\mathcal{B}_0) \to 1$
under $K = o(\sqrt{\log m})$ alone). -/
theorem remBinProb_zero_lower_nonasymptotic :
    ∃ A a a' C₁ C₂ : ℝ, 0 < A ∧ 0 < a ∧ 0 < a' ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m n N K : ℕ}, 2 ≤ m → 2 ≤ N →
        sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1 →
        ∀ {x₀ : ℝ}, 0 < x₀ →
          let M : ℝ := x₀ * sqrt (log (m : ℝ))
          let w : ℝ := x₀ * sqrt (log (m : ℝ)) / (2 * (K : ℝ) + 1)
          let Δ : ℝ := M / (n : ℝ) + 6 * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
          let η : ℝ := C₁ * (M * (1 + M) / (n : ℝ) +
            (1 + M) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ))
          Δ ≤ w / 2 →
          2 * M + 6 ≤ a * ((N - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) →
          A * (1 + (2 * M + 6) ^ 3) / sqrt ((N - 1 : ℕ) : ℝ) ≤ 1 / 4 →
          M ≤ a' * (N : ℝ) ^ ((1 : ℝ) / 6) →
          C₂ * (1 + M ^ 3) / sqrt (N : ℝ) ≤ 1 / 2 →
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ},
            IsIIDLogChiSq n P Y →
            1 - remBinProb n N P Y (remBin x₀ K 0) ≤
                2 * exp (-(x₀ / (2 * (K : ℝ) + 1)) ^ 2 / 2 * log (m : ℝ) + η) ∧
              1 - remBinProb n N P Y (remBin x₀ K 0) ≤ (5 / 4 : ℝ) * exp (-(w ^ 2 / 8)) := by
  obtain ⟨A, a, hA, ha, hcmd⟩ := remEnergy_cramer_shifted_abs
  obtain ⟨a', C₁, C₂, ha', hC₁, hC₂, htail⟩ := remEnergy_tail_log_error_uniform
  refine ⟨A, a, a', C₁, C₂, hA, ha, ha', hC₁, hC₂,
    fun {m n N K} hm hN hsmall {x₀} hx₀ hΔ_w hM_cram hε_bd hMa hMcr {Ω} _ {P} {Y} hY ↦ ?_⟩
  have hn := hY.one_le_n; have hsq_pos := sqrt_pos.mpr (log_natCast_pos_bins hm)
  set M := x₀ * sqrt (log (m : ℝ)); set w := (x₀ / (2 * (K : ℝ) + 1)) * sqrt (log (m : ℝ))
  have hw_eq : w = x₀ * sqrt (log (m : ℝ)) / (2 * (K : ℝ) + 1) := by dsimp [w]; ring
  have hw0 : 0 ≤ w := by positivity
  have hwM : w ≤ M := mul_le_mul_of_nonneg_right
    (div_le_self hx₀.le (by linarith [Nat.cast_nonneg (α := ℝ) K])) hsq_pos.le
  have hsplit : 1 - remBinProb n N P Y (remBin x₀ K 0) =
      P.real {ω | remEnergy n N Y ⟨0, by omega⟩ ω > w} +
        P.real {ω | remEnergy n N Y ⟨0, by omega⟩ ω < -w} := by
    have hcc : remBinProb n N P Y (remBin x₀ K 0) =
        P.real {ω | -w ≤ -remEnergy n N Y ⟨0, by omega⟩ ω ∧
          -remEnergy n N Y ⟨0, by omega⟩ ω ≤ w} := by
      simpa only [show ((2 * ((0 : ℤ) : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ *
          sqrt (log (m : ℝ)) = -w by dsimp [w]; ring,
        show ((2 * ((0 : ℤ) : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀ *
          sqrt (log (m : ℝ)) = w by dsimp [w]; ring] using
        remBinProb_eq_neg_remEnergy_Icc hm hN hx₀.le hY (K := K) 0
    rw [hcc, hY.measureReal_neg_remEnergy_Icc_eq_sub_lt hN ⟨0, by omega⟩ (by linarith), neg_neg,
      hY.measureReal_remEnergy_lt_eq_one_sub_gt hN ⟨0, by omega⟩ w]; ring
  rw [hsplit]; constructor
  · obtain ⟨_, _, ⟨_, hup⟩, ⟨_, hlo⟩⟩ :=
      htail hN hsmall (by positivity) hMa hMcr hY ⟨0, by omega⟩ hw0 hwM
    rw [show -w ^ 2 / 2 = -(x₀ / (2 * (K : ℝ) + 1)) ^ 2 / 2 * log (m : ℝ) by
      dsimp [w]; rw [mul_pow, sq_sqrt (log_natCast_pos_bins hm).le]; ring] at hup hlo
    linarith
  · set y₁ := remAffineShift n N w; set y₂ := remAffineShift n N (-w)
    have hy₁_ge : w / 2 ≤ y₁ := by
      have h1 := (abs_le.mp (abs_remAffineShift_sub_le_delta hn (N := N) (M := M) (t := w)
        (by rw [abs_of_nonneg hw0]; exact hwM))).1
      rw [← hw_eq] at hΔ_w; linarith
    have hy₂_le : y₂ ≤ -(w / 2) := by
      have h1 := (abs_le.mp (abs_remAffineShift_sub_le_delta hn (N := N) (M := M) (t := -w)
        (by rw [abs_neg, abs_of_nonneg hw0]; exact hwM))).2
      rw [← hw_eq] at hΔ_w; linarith
    have hy₁_abs := abs_remAffineShift_le_two_M_add_six hn hsmall (M := M) (t := w)
      (by rw [abs_of_nonneg hw0]; exact hwM)
    have hy₂_abs := abs_remAffineShift_le_two_M_add_six hn hsmall (M := M) (t := -w)
      (by rw [abs_neg, abs_of_nonneg hw0]; exact hwM)
    have hp₁ : P.real {ω | remEnergy n N Y ⟨0, by omega⟩ ω > w} ≤ (5 / 4 : ℝ) * stdNormalTail y₁ :=
      ((div_le_iff₀ (stdNormalTail_pos y₁)).mp (show _ / stdNormalTail y₁ ≤ 5 / 4 by
        linarith [(abs_le.mp ((hcmd hN hY ⟨0, by omega⟩ (hy₁_abs.trans hM_cram)).1.trans
          (cramer_cubic_bound hA (abs_nonneg y₁) hy₁_abs hε_bd))).2])).trans_eq (by ring)
    have hp₂ : P.real {ω | remEnergy n N Y ⟨0, by omega⟩ ω < -w} ≤ (5 / 4 : ℝ) * stdNormalCdf y₂ :=
      ((div_le_iff₀ (stdNormalCdf_pos y₂)).mp (show _ / stdNormalCdf y₂ ≤ 5 / 4 by
        linarith [(abs_le.mp ((hcmd hN hY ⟨0, by omega⟩ (hy₂_abs.trans hM_cram)).2.trans
          (cramer_cubic_bound hA (abs_nonneg y₂) hy₂_abs hε_bd))).2])).trans_eq (by ring)
    have hQ₁ : stdNormalTail y₁ ≤ (1 / 2 : ℝ) * exp (-(w ^ 2 / 8)) :=
      (antitone_stdNormalTail hy₁_ge).trans <|
        (stdNormalTail_bounds_of_nonneg (by linarith)).2.trans_eq (by ring_nf)
    have hQ₂ : stdNormalCdf y₂ ≤ (1 / 2 : ℝ) * exp (-(w ^ 2 / 8)) :=
      (monotone_stdNormalCdf hy₂_le).trans <| by
        simpa only [stdNormalCdf_neg] using
          (stdNormalTail_bounds_of_nonneg (by linarith : 0 ≤ w / 2)).2.trans_eq (by ring_nf)
    rw [← hw_eq]; linarith

private lemma scaling_aux_limits {ι : Type*} {l : Filter ι} {m n N : ι → ℕ} {x₀ : ι → ℝ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) (hN : Tendsto N l atTop)
    (hmN : (fun k ↦ log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)))
    (hNn : (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hx₀_ev : ∀ᶠ k in l, c₁ ≤ x₀ k ∧ x₀ k ≤ c₂) :
    let M : ι → ℝ := fun k ↦ x₀ k * sqrt (log (m k : ℝ))
    Tendsto (fun k ↦ sqrt (log (m k : ℝ))) l atTop ∧
      Tendsto (fun k ↦ sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) l (𝓝 0) ∧
      Tendsto (fun k ↦ M k / (n k : ℝ)) l (𝓝 0) ∧
      (M =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 6))) ∧
      ((fun k ↦ 2 * M k + 6) =o[l] (fun k ↦ ((N k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6))) ∧
      Tendsto (fun k ↦ (1 + (2 * M k + 6) ^ 3) / sqrt ((N k - 1 : ℕ) : ℝ)) l (𝓝 0) ∧
      Tendsto (fun k ↦ (1 + M k ^ 3) / sqrt (N k : ℝ)) l (𝓝 0) ∧
      ((fun k ↦ M k * (1 + M k) / (n k : ℝ) +
          (1 + M k) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) =o[l]
        (fun k ↦ sqrt (log (m k : ℝ)))) ∧
      ((fun k ↦ log (4 * sqrt (2 * Real.pi) * (M k + 1))) =o[l]
        (fun k ↦ sqrt (log (m k : ℝ)))) := by
  set M : ι → ℝ := fun k ↦ x₀ k * sqrt (log (m k : ℝ))
  have hsqlog_top := tendsto_sqrt_log_atTop hm
  have hN_top : Tendsto (fun k ↦ (N k : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hN1_top : Tendsto (fun k ↦ ((N k - 1 : ℕ) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp <| tendsto_atTop.mpr fun b ↦
      (tendsto_atTop.mp hN (b + 1)).mono fun _ hk ↦ by omega
  have hratio_zero : Tendsto (fun k ↦ sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) l (𝓝 0) :=
    (by simpa only [Function.comp_def, sqrt_zero] using
      continuous_sqrt.continuousAt.tendsto.comp hNn.tendsto_div_nhds_zero :
      Tendsto (fun k ↦ sqrt ((N k : ℝ) / (n k : ℝ) ^ 3)) l (𝓝 0)).congr' <|
      (hn.eventually (eventually_ge_atTop 1)).mono fun k _ ↦ by
        dsimp only; rw [sqrt_div (Nat.cast_nonneg _), ← natCast_mul_sqrt_eq_rpow_three_halves_bins]
        congr 1; rw [show (n k : ℝ) ^ 3 = (n k : ℝ) ^ 2 * (n k : ℝ) by ring,
          sqrt_mul (sq_nonneg _), sqrt_sq (Nat.cast_nonneg _)]
  have hsqlog_o_N6 : (fun k ↦ sqrt (log (m k : ℝ))) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 6)) := by
    rw [isLittleO_iff_tendsto']
    · exact (by simpa only [Function.comp_def, sqrt_zero] using
        continuous_sqrt.continuousAt.tendsto.comp hmN.tendsto_div_nhds_zero :
        Tendsto (fun k ↦ sqrt (log (m k : ℝ) / (N k : ℝ) ^ ((1 : ℝ) / 3))) l (𝓝 0)).congr'
        ((hN.eventually (eventually_ge_atTop 1)).mono fun k _ ↦ by
          dsimp only; rw [sqrt_div' _ (rpow_nonneg (Nat.cast_nonneg _) _),
            sqrt_eq_rpow ((N k : ℝ) ^ ((1 : ℝ) / 3)), ← rpow_mul (Nat.cast_nonneg _)]; norm_num)
    · exact (hN.eventually (eventually_ge_atTop 1)).mono fun k hNk h0 ↦
        absurd h0 (rpow_pos_of_pos (Nat.cast_pos.mpr hNk) _).ne'
  have hM_O_sqlog : M =O[l] (fun k ↦ sqrt (log (m k : ℝ))) :=
    IsBigO.of_bound c₂ <| hx₀_ev.mono fun k hk ↦ by
      rw [norm_eq_abs, norm_eq_abs, abs_mul, abs_of_pos (hc₁.trans_le hk.1),
        abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right hk.2 (sqrt_nonneg _)
  have hM_o_N6 := hM_O_sqlog.trans_isLittleO hsqlog_o_N6
  have hM_o_N1_6 : M =o[l] (fun k ↦ ((N k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) :=
    hM_o_N6.trans_isBigO <| IsBigO.of_bound 2 <| (hN.eventually (eventually_ge_atTop 2)).mono
      fun k hNk ↦ by
        rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _),
          abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
        exact (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show N k ≤ 2 * (N k - 1) by
            omega) : (N k : ℝ) ≤ 2 * ((N k - 1 : ℕ) : ℝ)) (by norm_num)).trans <|
          (mul_rpow (by norm_num) (Nat.cast_nonneg _)).trans_le <| mul_le_mul_of_nonneg_right
            ((rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (rpow_one 2))
            (rpow_nonneg (Nat.cast_nonneg _) _)
  have h2M6_o : (fun k ↦ 2 * M k + 6) =o[l] (fun k ↦ ((N k - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) :=
    (hM_o_N1_6.const_mul_left 2).add <|
      isLittleO_const_of_atTop 6 ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hN1_top)
  have hcr_of {f g : ι → ℝ} (hg : Tendsto g l atTop) (hfg : f =o[l] (fun k ↦ g k ^ ((1 : ℝ) / 6)))
      (hg_nn : ∀ᶠ k in l, 0 ≤ g k) : Tendsto (fun k ↦ (1 + f k ^ 3) / sqrt (g k)) l (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ 1 / sqrt (g k)) l (𝓝 0) := by
      simpa only [Function.comp_def, one_div, sqrt_eq_rpow] using tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hg)
    have h2 : Tendsto (fun k ↦ f k ^ 3 / sqrt (g k)) l (𝓝 0) :=
      (by simpa only [zero_pow (by decide : 3 ≠ 0)] using hfg.tendsto_div_nhds_zero.pow 3 :
        Tendsto (fun k ↦ (f k / g k ^ ((1 : ℝ) / 6)) ^ 3) l (𝓝 0)).congr'
        (hg_nn.mono fun k hgk ↦ by
          dsimp only; rw [div_pow, ← rpow_mul_natCast hgk, sqrt_eq_rpow]; norm_num)
    simpa only [add_zero, add_div] using h1.add h2
  have hM_div_n : Tendsto (fun k ↦ M k / (n k : ℝ)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa only [Function.comp_def, one_div, sqrt_eq_rpow] using tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (tendsto_natCast_atTop_atTop.comp hn)))
    filter_upwards [hn.eventually (eventually_ge_atTop 1), hM_o_N6.bound zero_lt_one,
      hNn.bound zero_lt_one, hx₀_ev] with k hnk hMNk hNnk hx0k
    have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
    have hM_nn : 0 ≤ M k := mul_nonneg (hc₁.le.trans hx0k.1) (sqrt_nonneg _)
    rw [norm_eq_abs, norm_eq_abs, one_mul, abs_of_nonneg hM_nn,
      abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at hMNk
    rw [norm_eq_abs, norm_eq_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)] at hNnk
    have hM_sn : M k ≤ sqrt (n k : ℝ) :=
      (hMNk.trans (rpow_le_rpow (Nat.cast_nonneg _) hNnk (by norm_num))).trans_eq <| by
        rw [← rpow_natCast (n k : ℝ) 3, ← rpow_mul hnk_pos.le, sqrt_eq_rpow]; norm_num
    rw [norm_eq_abs, abs_of_nonneg (div_nonneg hM_nn hnk_pos.le)]
    exact (div_le_div_of_nonneg_right hM_sn hnk_pos.le).trans_eq <| by
      rw [← one_div (2 : ℝ), ← sqrt_eq_rpow]
      field_simp [(sqrt_pos.mpr hnk_pos).ne', hnk_pos.ne']; linarith [mul_self_sqrt hnk_pos.le]
  have h1M_O : (fun k ↦ 1 + M k) =O[l] (fun k ↦ sqrt (log (m k : ℝ))) :=
    (isLittleO_const_of_atTop 1 hsqlog_top).isBigO.add hM_O_sqlog
  have hη₀_o : (fun k ↦ M k * (1 + M k) / (n k : ℝ) +
      (1 + M k) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) =o[l] (fun k ↦ sqrt (log (m k : ℝ))) :=
    (show (fun k ↦ M k * (1 + M k) / (n k : ℝ)) =o[l] (fun k ↦ sqrt (log (m k : ℝ))) by
      simpa only [one_mul, mul_div_right_comm] using
        (isLittleO_one_iff_zero.mpr hM_div_n).mul_isBigO h1M_O).add
    (show (fun k ↦ (1 + M k) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) =o[l]
        (fun k ↦ sqrt (log (m k : ℝ))) by
      simpa only [mul_one, mul_div_assoc] using
        h1M_O.mul_isLittleO (isLittleO_one_iff_zero.mpr hratio_zero))
  have hlogM_o : (fun k ↦ log (4 * sqrt (2 * Real.pi) * (M k + 1))) =o[l]
      (fun k ↦ sqrt (log (m k : ℝ))) := by
    have hM1_top : Tendsto (fun k ↦ 4 * sqrt (2 * Real.pi) * (M k + 1)) l atTop :=
      Tendsto.const_mul_atTop (by positivity) <|
        (tendsto_atTop_mono' l (hx₀_ev.mono fun k hk ↦ mul_le_mul_of_nonneg_right hk.1
          (sqrt_nonneg _)) (hsqlog_top.const_mul_atTop hc₁)).atTop_add tendsto_const_nhds
    have hM1_O := (h1M_O.congr' (Eventually.of_forall fun _ ↦ add_comm _ _)
      EventuallyEq.rfl).const_mul_left (4 * sqrt (2 * Real.pi))
    exact (isLittleO_log_id_atTop.comp_tendsto hM1_top).trans_isBigO hM1_O
  exact ⟨hsqlog_top, hratio_zero, hM_div_n, hM_o_N6, h2M6_o,
    hcr_of hN1_top h2M6_o (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
    hcr_of hN_top hM_o_N6 (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _), hη₀_o, hlogM_o⟩

/-- **Uniform asymptotic covering-bin probability bounds** across all $j \in [-K, K]$:
there exists an index-independent log-error sequence $\eta = o(\sqrt{\log m})$ such that
eventually for every $j \in [1, K]$, every $j \in [-K, -1]$, and $j = 0$, the exact exponential
enclosures of `52_REM_moderate_proof_body.tex:274-327, 454-496` hold simultaneously, and
$P(\mathcal{B}_0) \to 1$. -/
theorem remBinProb_bounds_uniform {ι : Type*} {l : Filter ι}
    {m n N K : ι → ℕ} {x₀ : ι → ℝ} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {Y : ∀ k, Fin (m k) → Fin (N k - 1) → Ω k → ℝ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) (hN : Tendsto N l atTop)
    (hmN : (fun k ↦ log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)))
    (hNn : (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3))
    (hx₀ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ k in l, c₁ ≤ x₀ k ∧ x₀ k ≤ c₂)
    (hK_o : (fun k ↦ (K k : ℝ)) =o[l] (fun k ↦ sqrt (log (m k : ℝ))))
    (hY : ∀ᶠ k in l, IsIIDLogChiSq (n k) (P k) (Y k)) :
    ∃ η : ι → ℝ, (∀ k, 0 ≤ η k) ∧ (η =o[l] (fun k ↦ sqrt (log (m k : ℝ)))) ∧
      Tendsto (fun k ↦ remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) 0)) l (𝓝 1) ∧
      (∀ᶠ k in l,
        (∀ j : ℤ, 1 ≤ j → j ≤ (K k : ℤ) →
          let u_j : ℝ := ((2 * (j : ℝ) - 1) / (2 * (K k : ℝ) + 1)) * x₀ k
          exp (-u_j ^ 2 / 2 * log (m k : ℝ) - η k) ≤
              remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) j) ∧
            remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) j) ≤
              exp (-u_j ^ 2 / 2 * log (m k : ℝ) + η k)) ∧
        (∀ j : ℤ, -(K k : ℤ) ≤ j → j ≤ -1 →
          let v_j : ℝ := ((2 * (j : ℝ) + 1) / (2 * (K k : ℝ) + 1)) * x₀ k
          exp (-v_j ^ 2 / 2 * log (m k : ℝ) - η k) ≤
              remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) j) ∧
            remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) j) ≤
              exp (-v_j ^ 2 / 2 * log (m k : ℝ) + η k)) ∧
        1 - remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) 0) ≤
          2 * exp (-(x₀ k / (2 * (K k : ℝ) + 1)) ^ 2 / 2 * log (m k : ℝ) + η k) ∧
        (1 / 2 : ℝ) ≤ remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) 0)) := by
  obtain ⟨c₁, _, hc₁, _, hx₀_ev⟩ := hx₀
  obtain ⟨A₁, a₁, _, ha₁, hpos⟩ := remBinProb_pos_bounds_nonasymptotic
  obtain ⟨A₂, a₂, _, ha₂, hneg⟩ := remBinProb_neg_bounds_nonasymptotic
  obtain ⟨A₃, a₃, a', C₁, C₂, _, ha₃, ha', _, _, hzero⟩ := remBinProb_zero_lower_nonasymptotic
  obtain ⟨hsqlog_top, hratio_zero, hM_div_n, hM_o_N6, h2M6_o, hcr1, hcr2, hη₀_o, hlogM_o⟩ :=
    scaling_aux_limits hm hn hN hmN hNn hc₁ hx₀_ev
  set amin := min a₁ (min a₂ a₃); set Amax := max A₁ (max A₂ A₃); set C := max 78 C₁
  set M : ι → ℝ := fun k ↦ x₀ k * sqrt (log (m k : ℝ))
  set w : ι → ℝ := fun k ↦ M k / (2 * (K k : ℝ) + 1)
  let η : ι → ℝ := fun k ↦ max 0 (C * (M k * (1 + M k) / (n k : ℝ) +
    (1 + M k) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) + log (4 * sqrt (2 * π) * (M k + 1)))
  have hη_nn : ∀ k, 0 ≤ η k := fun _ ↦ le_max_left _ _
  have hη_o : η =o[l] (fun k ↦ sqrt (log (m k : ℝ))) :=
    (IsBigO.of_bound 1 <| Eventually.of_forall fun k ↦ by
      rw [one_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (hη_nn k)]
      exact max_le (abs_nonneg _) (le_abs_self _)).trans_isLittleO
      ((hη₀_o.const_mul_left C).add hlogM_o)
  have hw_top : Tendsto w l atTop := by
    have h2K1_o := (hK_o.const_mul_left 2).add (isLittleO_const_of_atTop 1 hsqlog_top)
    have hdiv_top : Tendsto (fun k ↦ sqrt (log (m k : ℝ)) / (2 * (K k : ℝ) + 1)) l atTop :=
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        h2K1_o.tendsto_div_nhds_zero ((hsqlog_top.eventually (eventually_gt_atTop 0)).mono
          fun _ hk ↦ div_pos (by positivity) hk))).congr fun _ ↦ by simp [inv_div]
    refine tendsto_atTop_mono' l (hx₀_ev.mono fun k hx0k ↦ ?_) (hdiv_top.const_mul_atTop hc₁)
    dsimp [w, M]; rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hx0k.1 (div_nonneg (sqrt_nonneg _) (by positivity))
  have hΔ_zero : Tendsto (fun k ↦ M k / (n k : ℝ) +
      6 * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) l (𝓝 0) := by
    simpa only [add_zero, mul_zero, mul_div_assoc] using hM_div_n.add (hratio_zero.const_mul 6)
  have h3_le_exp2 : exp (-2) ≤ 1 / 3 := by
    have h3 : (3 : ℝ) ≤ exp 2 := by
      nlinarith [add_one_le_exp (1 : ℝ), show exp 2 = exp 1 * exp 1 by rw [← exp_add]; norm_num]
    rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) h3
  have hev_all : ∀ᶠ k in l,
      (∀ j : ℤ, 1 ≤ j → j ≤ (K k : ℤ) →
        let u_j : ℝ := ((2 * (j : ℝ) - 1) / (2 * (K k : ℝ) + 1)) * x₀ k
        exp (-u_j ^ 2 / 2 * log (m k : ℝ) - η k) ≤
            remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) j) ∧
          remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) j) ≤
            exp (-u_j ^ 2 / 2 * log (m k : ℝ) + η k)) ∧
      (∀ j : ℤ, -(K k : ℤ) ≤ j → j ≤ -1 →
        let v_j : ℝ := ((2 * (j : ℝ) + 1) / (2 * (K k : ℝ) + 1)) * x₀ k
        exp (-v_j ^ 2 / 2 * log (m k : ℝ) - η k) ≤
            remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) j) ∧
          remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) j) ≤
            exp (-v_j ^ 2 / 2 * log (m k : ℝ) + η k)) ∧
      1 - remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) 0) ≤
        2 * exp (-(x₀ k / (2 * (K k : ℝ) + 1)) ^ 2 / 2 * log (m k : ℝ) + η k) ∧
      1 - remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) 0) ≤
        (5 / 4 : ℝ) * exp (-(w k ^ 2 / 8)) ∧
      (1 / 2 : ℝ) ≤ remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) 0) := by
    have hcrA : Tendsto (fun k ↦ Amax * ((1 + (2 * M k + 6) ^ 3) /
        sqrt ((N k - 1 : ℕ) : ℝ))) l (𝓝 0) := by simpa only [mul_zero] using hcr1.const_mul Amax
    have hcrC2 : Tendsto (fun k ↦ C₂ * ((1 + M k ^ 3) / sqrt (N k : ℝ))) l (𝓝 0) := by
      simpa only [mul_zero] using hcr2.const_mul C₂
    filter_upwards [hm.eventually (eventually_ge_atTop 2), hN.eventually (eventually_ge_atTop 2),
      hratio_zero.eventually (Iio_mem_nhds zero_lt_one),
      hΔ_zero.eventually (Iio_mem_nhds zero_lt_one), hw_top.eventually (eventually_ge_atTop 4),
      h2M6_o.bound (lt_min ha₁ (lt_min ha₂ ha₃)), hM_o_N6.bound ha', hx₀_ev,
      hcrA.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hcrC2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hY] with
      k hmk hNk hsm hΔk hw4 h2Mk hMa'k hx0k hcrAk hcrC2k hYk
    have hx0_pos : 0 < x₀ k := hc₁.trans_le hx0k.1
    have hM_nn : 0 ≤ M k := mul_nonneg hx0_pos.le (sqrt_nonneg _)
    rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at h2Mk
    rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg hM_nn,
      abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at hMa'k
    have hbase_nn : 0 ≤ M k * (1 + M k) / (n k : ℝ) +
        (1 + M k) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ) :=
      add_nonneg (by positivity) (div_nonneg (by positivity) (rpow_nonneg (Nat.cast_nonneg _) _))
    have hlogC_nn : 0 ≤ log (4 * sqrt (2 * π) * (M k + 1)) :=
      log_nonneg (by nlinarith [one_le_sqrt.mpr (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * π)])
    have hη_ge78 : 78 * (M k * (1 + M k) / (n k : ℝ) +
        (1 + M k) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) +
        log (4 * sqrt (2 * π) * (M k + 1)) ≤ η k :=
      (add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left 78 C₁) hbase_nn) _).trans
        (le_max_right 0 _)
    have hη_geC1 : C₁ * (M k * (1 + M k) / (n k : ℝ) +
        (1 + M k) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ)) ≤ η k :=
      ((mul_le_mul_of_nonneg_right (le_max_right 78 C₁) hbase_nn).trans (by linarith)).trans
        (le_max_right 0 _)
    have hc_of {a₀ : ℝ} (h : amin ≤ a₀) :=
      h2Mk.trans (mul_le_mul_of_nonneg_right h (rpow_nonneg (Nat.cast_nonneg _) _))
    have hA_of {A₀ : ℝ} (h : A₀ ≤ Amax) :
        A₀ * (1 + (2 * M k + 6) ^ 3) / sqrt ((N k - 1 : ℕ) : ℝ) ≤ 1 / 4 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
        (sqrt_nonneg _)).trans (by simpa only [mul_div_assoc] using hcrAk.le)
    have hΔ_le_w : M k / (n k : ℝ) + 6 * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ) ≤ w k / 2 := by
      linarith
    have hgapk : exp (-(w k ^ 2 / 2)) ≤ 1 / 3 := (exp_le_exp.mpr (by nlinarith)).trans h3_le_exp2
    obtain ⟨hz1, hz2⟩ := hzero (K := K k) hmk hNk hsm.le hx0_pos hΔ_le_w
      (hc_of ((min_le_right _ _).trans (min_le_right _ _)))
      (hA_of ((le_max_right _ _).trans (le_max_right _ _))) hMa'k
      (by simpa only [mul_div_assoc] using hcrC2k.le) hYk
    have hz_half : (5 / 4 : ℝ) * exp (-(w k ^ 2 / 8)) ≤ 1 / 2 := by
      linarith [(exp_le_exp.mpr (by nlinarith : -(w k ^ 2 / 8) ≤ -2)).trans h3_le_exp2]
    refine ⟨fun j hj1 hjK ↦ ?_, fun j hjK hj1 ↦ ?_, ?_, hz2, by linarith⟩
    · obtain ⟨hlo, hhi⟩ := hpos (K := K k) hmk hNk (by omega) hsm.le hx0_pos hΔ_le_w
        (hc_of (min_le_left _ _)) (hA_of (le_max_left _ _)) hgapk hYk hj1 hjK
      exact ⟨(exp_le_exp.mpr (by linarith)).trans hlo, hhi.trans (exp_le_exp.mpr (by linarith))⟩
    · obtain ⟨hlo, hhi⟩ := hneg (K := K k) hmk hNk (by omega) hsm.le hx0_pos hΔ_le_w
        (hc_of ((min_le_right _ _).trans (min_le_left _ _)))
        (hA_of ((le_max_left _ _).trans (le_max_right _ _))) hgapk hYk hjK hj1
      exact ⟨(exp_le_exp.mpr (by linarith)).trans hlo, hhi.trans (exp_le_exp.mpr (by linarith))⟩
    · exact hz1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num))
  have hP0_one : Tendsto (fun k ↦ remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) 0)) l
      (𝓝 1) := by
    have hw2 : Tendsto (fun k ↦ -(w k ^ 2 / 8)) l atBot := tendsto_atBot.mpr fun b ↦
      (hw_top.eventually (eventually_ge_atTop (max 0 (sqrt (8 * max 0 (-b)))))).mono fun k hk ↦ by
        have hsq := pow_le_pow_left₀ (sqrt_nonneg _) ((le_max_right _ _).trans hk) 2
        rw [sq_sqrt (by positivity)] at hsq; linarith [le_max_right (0 : ℝ) (-b)]
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (by simpa only [Function.comp_def, mul_zero] using
      (tendsto_exp_atBot.comp hw2).const_mul (5 / 4 : ℝ))
    filter_upwards [hev_all, hm.eventually (eventually_ge_atTop 1), hY] with k hke hmk hYk
    have hp_le := remBinProb_le_one hmk hYk (remBin (x₀ k) (K k) 0)
    rw [norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]; exact hke.2.2.2.1
  exact ⟨η, hη_nn, hη_o, hP0_one, hev_all.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩⟩

end BinProbBounds

/-! ### 2. Lemma 11 (`lem:ignore:I:plus`) and Remark -/

section Lemma11

/-- Union bound for the bounded-energy event $A_+$:
$1 - \mathbb{P}(A_+) \le m \big(\mathbb{P}(E_1 > x_0 \sqrt{\log m}) +
\mathbb{P}(E_1 < -x_0 \sqrt{\log m})\big)$. -/
theorem one_sub_measureReal_remEventAPlus_le {m n N : ℕ} (hm : 1 ≤ m) (x₀ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (hY : IsIIDLogChiSq n P Y) : 1 - P.real (remEventAPlus n N x₀ Y) ≤
      (m : ℝ) * (P.real {ω | remEnergy n N Y ⟨0, hm⟩ ω > x₀ * sqrt (log (m : ℝ))} +
        P.real {ω | remEnergy n N Y ⟨0, hm⟩ ω < -(x₀ * sqrt (log (m : ℝ)))}) := by
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  set t := x₀ * sqrt (log (m : ℝ))
  have hcompl : (remEventAPlus n N x₀ Y)ᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin m)),
      ({ω | remEnergy n N Y i ω > t} ∪ {ω | remEnergy n N Y i ω < -t}) := by
    ext ω; simp only [mem_compl_iff, mem_remEventAPlus_iff, not_forall, not_le, mem_iUnion,
      Finset.mem_univ, true_and, mem_union, mem_ofPred_eq, lt_abs, gt_iff_lt, lt_neg, exists_prop,
      t]
  have hi_eq (i : Fin m) :
      P.real {ω | remEnergy n N Y i ω > t} = P.real {ω | remEnergy n N Y ⟨0, hm⟩ ω > t} ∧
      P.real {ω | remEnergy n N Y i ω < -t} = P.real {ω | remEnergy n N Y ⟨0, hm⟩ ω < -t} := by
    have hid := hY.identDistrib_remEnergy i ⟨0, hm⟩
    exact ⟨by simp only [Measure.real, show P {ω | remEnergy n N Y i ω > t} =
        P {ω | remEnergy n N Y ⟨0, hm⟩ ω > t} by
          simpa [Set.preimage] using hid.measure_mem_eq (measurableSet_Ioi (a := t))],
      by simp only [Measure.real, show P {ω | remEnergy n N Y i ω < -t} =
        P {ω | remEnergy n N Y ⟨0, hm⟩ ω < -t} by
          simpa [Set.preimage] using hid.measure_mem_eq (measurableSet_Iio (a := -t))]⟩
  refine (one_sub_measureReal_le_compl _).trans (by
    rw [hcompl]; refine (measureReal_biUnion_finset_le _ _).trans ?_
    exact (Finset.sum_le_sum fun _ _ ↦ measureReal_union_le _ _).trans_eq <| by
      simp_rw [fun i ↦ (hi_eq i).1, fun i ↦ (hi_eq i).2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul])

/-- **Non-asymptotic upper bound for $1 - \mathbb{P}(A_+)$**:
$1 - \mathbb{P}(A_+) \le 2 m \exp(-x_0^2 (\log m)/2 + \eta)$. -/
theorem one_sub_measureReal_remEventAPlus_le_nonasymptotic :
    ∃ a' C₁ C₂ : ℝ, 0 < a' ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {m n N : ℕ}, 2 ≤ m → 2 ≤ N → sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 1 →
        ∀ {x₀ : ℝ}, 0 ≤ x₀ →
          let M : ℝ := x₀ * sqrt (log (m : ℝ))
          let η : ℝ := C₁ * (M * (1 + M) / (n : ℝ) +
            (1 + M) * sqrt (N : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ))
          M ≤ a' * (N : ℝ) ^ ((1 : ℝ) / 6) → C₂ * (1 + M ^ 3) / sqrt (N : ℝ) ≤ 1 / 2 →
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ},
            IsIIDLogChiSq n P Y →
            1 - P.real (remEventAPlus n N x₀ Y) ≤
              2 * (m : ℝ) * exp (-x₀ ^ 2 / 2 * log (m : ℝ) + η) := by
  obtain ⟨a', C₁, C₂, ha', hC₁, hC₂, htail⟩ := remEnergy_tail_log_error_uniform
  refine ⟨a', C₁, C₂, ha', hC₁, hC₂,
    fun {m n N} hm hN hsmall {x₀} hx₀ hMa hMcr {Ω} _ {P} {Y} hY ↦ ?_⟩
  set M := x₀ * sqrt (log (m : ℝ)); have hM0 : 0 ≤ M := mul_nonneg hx₀ (sqrt_nonneg _)
  obtain ⟨_, _, ⟨_, hup⟩, ⟨_, hlo⟩⟩ := htail hN hsmall hM0 hMa hMcr hY ⟨0, by omega⟩ hM0 le_rfl
  rw [show -M ^ 2 / 2 = -x₀ ^ 2 / 2 * log (m : ℝ) by
    dsimp [M]; rw [mul_pow, sq_sqrt (log_natCast_pos_bins hm).le]; ring] at hup hlo
  refine (one_sub_measureReal_remEventAPlus_le (by omega) x₀ hY).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hup hlo) (Nat.cast_nonneg (α := ℝ) m)]

private lemma isLittleO_div_log_of_sqrt_log {ι : Type*} {l : Filter ι} {m : ι → ℕ} {η : ι → ℝ}
    (hm : Tendsto m l atTop) (hη : η =o[l] (fun k ↦ sqrt (log (m k : ℝ)))) :
    (fun k ↦ η k / log (m k : ℝ)) =o[l] (fun k ↦ 1 / sqrt (log (m k : ℝ))) := by
  rw [isLittleO_iff_tendsto']
  · refine hη.tendsto_div_nhds_zero.congr' ((hm.eventually (eventually_ge_atTop 2)).mono
      fun k hmk ↦ ?_)
    have hlog_pos := log_natCast_pos_bins hmk
    field_simp [hlog_pos.ne', (sqrt_pos.mpr hlog_pos).ne']; rw [sq_sqrt hlog_pos.le]
  · exact (hm.eventually (eventually_ge_atTop 2)).mono fun _ hmk h0 ↦
      absurd h0 (one_div_pos.mpr (sqrt_pos.mpr (log_natCast_pos_bins hmk))).ne'

/-- **Lemma 11 (`lem:ignore:I:plus`)** (`52_REM_moderate_proof_body.tex:41-47`):
under the standing scaling assumptions and $x_0 = \Theta(1)$,
$1 - \mathbb{P}(A_+) = O\big(m^{1 - x_0^2/2 + o(1/\sqrt{\log m})}\big)$. -/
theorem lem_ignore_I_plus {ι : Type*} {l : Filter ι}
    {m n N : ι → ℕ} {x₀ : ι → ℝ} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {Y : ∀ k, Fin (m k) → Fin (N k - 1) → Ω k → ℝ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) (hN : Tendsto N l atTop)
    (hmN : (fun k ↦ log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)))
    (hNn : (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3))
    (hx₀ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ k in l, c₁ ≤ x₀ k ∧ x₀ k ≤ c₂)
    (hY : ∀ᶠ k in l, IsIIDLogChiSq (n k) (P k) (Y k)) :
    ∃ r : ι → ℝ, r =o[l] (fun k ↦ 1 / sqrt (log (m k : ℝ))) ∧
      (fun k ↦ 1 - (P k).real (remEventAPlus (n k) (N k) (x₀ k) (Y k))) =O[l]
        (fun k ↦ (m k : ℝ) ^ (1 - (x₀ k) ^ 2 / 2 + r k)) := by
  obtain ⟨c₁, _, hc₁, _, hx₀_ev⟩ := hx₀
  obtain ⟨a', C₁, C₂, ha', _, _, hnon⟩ := one_sub_measureReal_remEventAPlus_le_nonasymptotic
  obtain ⟨_, hratio_zero, _, hM_o_N6, _, _, hcr2, hη₀_o, _⟩ :=
    scaling_aux_limits hm hn hN hmN hNn hc₁ hx₀_ev
  set M : ι → ℝ := fun k ↦ x₀ k * sqrt (log (m k : ℝ))
  let η : ι → ℝ := fun k ↦ C₁ * (M k * (1 + M k) / (n k : ℝ) +
    (1 + M k) * sqrt (N k : ℝ) / (n k : ℝ) ^ (3 / 2 : ℝ))
  let r : ι → ℝ := fun k ↦ η k / log (m k : ℝ)
  have hcrC2 : Tendsto (fun k ↦ C₂ * ((1 + M k ^ 3) / sqrt (N k : ℝ))) l (𝓝 0) := by
    simpa only [mul_zero] using hcr2.const_mul C₂
  refine ⟨r, isLittleO_div_log_of_sqrt_log hm (hη₀_o.const_mul_left C₁), IsBigO.of_bound 2 ?_⟩
  filter_upwards [hm.eventually (eventually_ge_atTop 2), hN.eventually (eventually_ge_atTop 2),
    hratio_zero.eventually (Iio_mem_nhds zero_lt_one), hx₀_ev, hM_o_N6.bound ha',
    hcrC2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hY] with
    k hmk hNk hsm hx0k hMa'k hcrC2k hYk
  let _ : IsProbabilityMeasure (P k) := hYk.isProbabilityMeasure
  have hm_pos : (0 : ℝ) < m k := Nat.cast_pos.mpr (by omega)
  have hlog_pos := log_natCast_pos_bins hmk
  have hp_le1 : (P k).real (remEventAPlus (n k) (N k) (x₀ k) (Y k)) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (mul_nonneg (hc₁.le.trans hx0k.1) (sqrt_nonneg _)),
    abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at hMa'k
  have hbd := hnon hmk hNk hsm.le (hc₁.le.trans hx0k.1) hMa'k
    (by simpa only [mul_div_assoc] using hcrC2k.le) hYk
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_pos (rpow_pos_of_pos hm_pos _)]
  have hrpow : (m k : ℝ) * exp (-(x₀ k) ^ 2 / 2 * log (m k : ℝ) + η k) =
      (m k : ℝ) ^ (1 - (x₀ k) ^ 2 / 2 + r k) := by
    rw [rpow_def_of_pos hm_pos]; conv_lhs => arg 1; rw [← exp_log hm_pos]
    rw [← exp_add]; congr 1; dsimp only [r]; field_simp [hlog_pos.ne']; ring
  linarith

/-- **Remark after Lemma 11** (`52_REM_moderate_proof_body.tex:49-50`):
if $x_0 \ge \sqrt{2} + \delta$ eventually for some $\delta > 0$, then
$1 - \mathbb{P}(A_+) \to 0$. -/
theorem tendsto_one_sub_measureReal_remEventAPlus_zero {ι : Type*} {l : Filter ι}
    {m n N : ι → ℕ} {x₀ : ι → ℝ} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {Y : ∀ k, Fin (m k) → Fin (N k - 1) → Ω k → ℝ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) (hN : Tendsto N l atTop)
    (hmN : (fun k ↦ log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)))
    (hNn : (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3))
    (hx₀ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ k in l, c₁ ≤ x₀ k ∧ x₀ k ≤ c₂)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in l, sqrt 2 + δ ≤ x₀ k)
    (hY : ∀ᶠ k in l, IsIIDLogChiSq (n k) (P k) (Y k)) :
    Tendsto (fun k ↦ 1 - (P k).real (remEventAPlus (n k) (N k) (x₀ k) (Y k))) l (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ_ev⟩ := hδ
  obtain ⟨r, hr_o, hbigO⟩ := lem_ignore_I_plus hm hn hN hmN hNn hx₀ hY
  obtain ⟨C, hC_ev⟩ := hbigO.bound
  have hinv : Tendsto (fun k ↦ 1 / sqrt (log (m k : ℝ))) l (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using
      tendsto_inv_atTop_zero.comp (tendsto_sqrt_log_atTop hm)
  have hr_zero : Tendsto r l (𝓝 0) :=
    isLittleO_one_iff_zero.mp (hr_o.trans_isBigO (isLittleO_one_iff_zero.mpr hinv).isBigO)
  set γ := δ ^ 2 / 4; have hγ_pos : 0 < γ := by positivity
  have hlim : Tendsto (fun k ↦ max 0 C * (m k : ℝ) ^ (-γ)) l (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_rpow_neg_atTop hγ_pos).comp (tendsto_natCast_atTop_atTop.comp hm)).const_mul
        (max 0 C)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hm.eventually (eventually_ge_atTop 2), hδ_ev,
    hr_zero.eventually (Iio_mem_nhds hγ_pos), hC_ev] with k hmk hxk hrk hCk
  have hm_ge1 : (1 : ℝ) ≤ m k := by exact_mod_cast (by omega : 1 ≤ m k)
  have hm_pos : (0 : ℝ) < m k := by linarith
  have hexp_le : 1 - (x₀ k) ^ 2 / 2 + r k ≤ -γ := by
    have hsq := pow_le_pow_left₀ (by positivity) hxk 2
    have hsq_exp : (sqrt 2 + δ) ^ 2 = 2 + 2 * sqrt 2 * δ + δ ^ 2 := by
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp [γ] at hrk ⊢; nlinarith [sqrt_nonneg 2]
  rw [norm_eq_abs] at hCk ⊢; rw [norm_eq_abs, abs_of_pos (rpow_pos_of_pos hm_pos _)] at hCk
  exact hCk.trans <|
    (mul_le_mul_of_nonneg_right (le_max_right 0 C) (rpow_pos_of_pos hm_pos _).le).trans <|
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hm_ge1 hexp_le) (le_max_left 0 C)

end Lemma11

/-! ### 3. Lemma 12 (`lem:conc:I:minus`) -/

section Lemma12

private lemma chebyshev_remEmpMeasure {m n N : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ} (hY : IsIIDLogChiSq n P Y)
    {B : Set ℝ} (hB : MeasurableSet B) {ε : ℝ} (hε : 0 < ε) (hp : 0 < remBinProb n N P Y B) :
    P.real {ω | |remEmpMeasure n N Y B ω - remBinProb n N P Y B| > ε * remBinProb n N P Y B} ≤
      1 / (ε ^ 2 * (m : ℝ) * remBinProb n N P Y B) := by
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let g : ℝ → ℝ := fun e ↦ B.indicator (fun _ ↦ (1 : ℝ)) (-e / sqrt (log (m : ℝ)))
  have hg_meas : Measurable g :=
    (measurable_const.indicator hB).comp (measurable_id.neg.div_const _)
  let Z : Fin m → Ω → ℝ := fun i ω ↦ g (remEnergy n N Y i ω)
  have hZ_meas (i : Fin m) := hg_meas.comp_aemeasurable (hY.aemeasurable_remEnergy i)
  have hZ_bd (i : Fin m) : ∀ᵐ ω ∂P, Z i ω ∈ Icc (0 : ℝ) 1 := Eventually.of_forall fun ω ↦ by
    dsimp [Z, g]; by_cases hmem : -remEnergy n N Y i ω / sqrt (log (m : ℝ)) ∈ B <;>
      simp [Set.indicator, hmem]
  have hZ_Lp (i : Fin m) := memLp_of_bounded (hZ_bd i) (hZ_meas i).aestronglyMeasurable 2
  have hZ_mean (i : Fin m) : ∫ ω, Z i ω ∂P = remBinProb n N P Y B := by
    rw [show (∫ ω, Z i ω ∂P) = ∫ e, g e ∂(P.map (remEnergy n N Y i)) from
      (integral_map (hY.aemeasurable_remEnergy i) hg_meas.aestronglyMeasurable).symm]
    let ψ : ℝ → ℝ := fun e ↦ -e / sqrt (log (m : ℝ))
    have hψ : Measurable ψ := measurable_id.neg.div_const _
    have hpre : g = (ψ ⁻¹' B).indicator (1 : ℝ → ℝ) := funext fun e ↦ by
      dsimp [g, ψ]; by_cases hmem : -e / sqrt (log (m : ℝ)) ∈ B <;> simp [Set.indicator, hmem]
    rw [hpre, integral_indicator_one (hψ hB), Measure.real,
      Measure.map_apply_of_aemeasurable (hY.aemeasurable_remEnergy i) (hψ hB)]
    exact hY.measureReal_rescaled_remEnergy_eq_remBinProb i hB
  have hZ_var (i : Fin m) :
      variance (Z i) P ≤ remBinProb n N P Y B * (1 - remBinProb n N P Y B) := by
    have hbd := variance_le_sub_mul_sub (hZ_bd i) (hZ_meas i); rw [hZ_mean i] at hbd; linarith
  have hF_eq : remEmpMeasure n N Y B = fun ω ↦ (1 / (m : ℝ)) * (∑ i : Fin m, Z i) ω :=
    funext fun ω ↦ by simp [remEmpMeasure_def, Z, g, Finset.sum_apply]
  have hsum_Lp_aux : ∀ s : Finset (Fin m), MemLp (∑ i ∈ s, Z i) 2 P := fun s ↦ by
    classical induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hZ_Lp a).add ih
  have hF_Lp : MemLp (remEmpMeasure n N Y B) 2 P := by
    rw [hF_eq]; exact (hsum_Lp_aux Finset.univ).const_mul (1 / (m : ℝ))
  have hsum_int : ∀ s : Finset (Fin m),
      ∫ ω, (∑ i ∈ s, Z i) ω ∂P = ∑ i ∈ s, ∫ ω, Z i ω ∂P := fun s ↦ by
    classical induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha, Pi.add_apply]
      rw [integral_add ((hZ_Lp a).integrable one_le_two)
        ((hsum_Lp_aux s).integrable one_le_two), ih]
  have hF_mean : ∫ ω, remEmpMeasure n N Y B ω ∂P = remBinProb n N P Y B := by
    simp_rw [hF_eq, integral_const_mul, hsum_int, hZ_mean]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hZ_indep : iIndepFun Z P := hY.iIndepFun_remEnergy.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hF_var : variance (remEmpMeasure n N Y B) P ≤ remBinProb n N P Y B / (m : ℝ) := by
    rw [hF_eq, variance_const_mul,
      IndepFun.variance_sum (fun i _ ↦ hZ_Lp i) (fun i _ j _ hij ↦ hZ_indep.indepFun hij)]
    have hsum_le : ∑ i : Fin m, variance (Z i) P ≤ (m : ℝ) * remBinProb n N P Y B :=
      (Finset.sum_le_sum fun i _ ↦ (hZ_var i).trans
        (show _ ≤ remBinProb n N P Y B by nlinarith [sq_nonneg (remBinProb n N P Y B)])).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq (by field_simp [hm_pos.ne'])
  have hcheb := meas_ge_le_variance_div_sq hF_Lp (mul_pos hε hp); rw [hF_mean] at hcheb
  have hmono : P {ω | |remEmpMeasure n N Y B ω - remBinProb n N P Y B| >
      ε * remBinProb n N P Y B} ≤
      ENNReal.ofReal (variance (remEmpMeasure n N Y B) P / (ε * remBinProb n N P Y B) ^ 2) :=
    (measure_mono fun _ h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; exact le_of_lt h).trans hcheb
  have hreal : P.real {ω | |remEmpMeasure n N Y B ω - remBinProb n N P Y B| >
        ε * remBinProb n N P Y B} ≤
      variance (remEmpMeasure n N Y B) P / (ε * remBinProb n N P Y B) ^ 2 := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmono).trans
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))).le
  exact hreal.trans <| (div_le_div_of_nonneg_right hF_var (sq_nonneg _)).trans_eq <| by
    field_simp [hε.ne', hm_pos.ne', hp.ne']

/-- **Union + Chebyshev bound for $A_\epsilon$** (`52_REM_moderate_proof_body.tex:188-203`):
$1 - \mathbb{P}(A_\epsilon) \le \sum_{j=-K}^K \frac{1}{\epsilon^2 m P(\mathcal{B}_j)}$. -/
theorem one_sub_measureReal_remEventAEps_le_sum {m n N K : ℕ} (hm : 1 ≤ m) (x₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} (hY : IsIIDLogChiSq n P Y)
    (hp : ∀ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), 0 < remBinProb n N P Y (remBin x₀ K j)) :
    1 - P.real (remEventAEps n N K x₀ ε P Y) ≤ ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      1 / (ε ^ 2 * (m : ℝ) * remBinProb n N P Y (remBin x₀ K j)) := by
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hcompl : (remEventAEps n N K x₀ ε P Y)ᶜ = ⋃ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      {ω | |remEmpMeasure n N Y (remBin x₀ K j) ω - remBinProb n N P Y (remBin x₀ K j)| >
        ε * remBinProb n N P Y (remBin x₀ K j)} := by
    ext ω; simp only [mem_compl_iff, mem_remEventAEps_iff, not_forall, not_le, mem_iUnion,
      mem_ofPred_eq, gt_iff_lt, exists_prop]
  refine (one_sub_measureReal_le_compl _).trans ?_
  rw [hcompl]
  exact (measureReal_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun j hj ↦
    chebyshev_remEmpMeasure hm hY (measurableSet_remBin x₀ K j) hε (hp j hj)

/-- **Elementary geometric-series domination of the inverse bin-probability sum**:
when $1 \le K$, $0 < x_0$, $2 \le m$, and $x_0^2 \log m / (5 K) \ge \log 2$, the positive-bin sum
$\sum_{j=1}^K \exp\big(\frac{(2j-1)^2 x_0^2}{2(2K+1)^2} \log m\big)$ is at most twice its top term
$j = K$. -/
theorem sum_bin_exp_le {m K : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ K) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hstep : log 2 ≤ x₀ ^ 2 * log (m : ℝ) / (5 * (K : ℝ))) :
    ∑ j ∈ Finset.Icc (1 : ℤ) (K : ℤ),
        exp (((2 * (j : ℝ) - 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2)) * log (m : ℝ)) ≤
      2 * exp (((2 * (K : ℝ) - 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2)) * log (m : ℝ)) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK_ge1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hlog_pos := log_natCast_pos_bins hm
  set top := ((2 * (K : ℝ) - 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2)) * log (m : ℝ)
  have hterm (j : ℤ) (hj1 : 1 ≤ j) (hjK : j ≤ (K : ℤ)) :
      exp (((2 * (j : ℝ) - 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2)) * log (m : ℝ)) ≤
        exp top * ((1 / 2 : ℝ) ^ (K - j.toNat)) := by
    have hd_nat : ((K - j.toNat : ℕ) : ℝ) = (K : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub (by omega : j.toNat ≤ K)]; congr 1
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ j)
    set d := (K : ℝ) - (j : ℝ)
    have hd_nn : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hjK)
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hdiff_num : 4 * d * (K : ℝ) ≤ (2 * (K : ℝ) - 1) ^ 2 - (2 * (j : ℝ) - 1) ^ 2 := by
      rw [show (2 * (K : ℝ) - 1) ^ 2 - (2 * (j : ℝ) - 1) ^ 2 =
        2 * d * (2 * (K : ℝ) + 2 * (j : ℝ) - 2) by dsimp [d]; ring]; nlinarith
    have hfrac : d / (5 * (K : ℝ)) ≤
        ((2 * (K : ℝ) - 1) ^ 2 - (2 * (j : ℝ) - 1) ^ 2) / (2 * (2 * (K : ℝ) + 1) ^ 2) := by
      rw [show d / (5 * (K : ℝ)) = 4 * d * (K : ℝ) / (20 * (K : ℝ) ^ 2) by
        field_simp [hK_pos.ne']; ring]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)).trans
        (div_le_div_of_nonneg_right hdiff_num (by positivity))
    have hexp_gap : d * log 2 ≤
        top - ((2 * (j : ℝ) - 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2)) * log (m : ℝ) := by
      rw [show top - ((2 * (j : ℝ) - 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2)) * log (m : ℝ) =
          (((2 * (K : ℝ) - 1) ^ 2 - (2 * (j : ℝ) - 1) ^ 2) / (2 * (2 * (K : ℝ) + 1) ^ 2)) *
            (x₀ ^ 2 * log (m : ℝ)) by dsimp [top]; ring]
      exact ((mul_le_mul_of_nonneg_left hstep hd_nn).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hfrac (by positivity))
    have hpow : ((1 / 2 : ℝ) ^ (K - j.toNat)) = exp (-(d * log 2)) := by
      rw [← hd_nat, one_div, inv_pow, ← exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) _),
        log_pow, ← exp_neg]
    rw [hpow, ← exp_add]; exact exp_le_exp.mpr (by linarith)
  have hsum_le1 : ∑ j ∈ Finset.Icc (1 : ℤ) (K : ℤ),
        exp (((2 * (j : ℝ) - 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2)) * log (m : ℝ)) ≤
      exp top * ∑ j ∈ Finset.Icc (1 : ℤ) (K : ℤ), (1 / 2 : ℝ) ^ (K - j.toNat) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  have hbij : ∑ j ∈ Finset.Icc (1 : ℤ) (K : ℤ), (1 / 2 : ℝ) ^ (K - j.toNat) =
      ∑ d ∈ Finset.range K, (1 / 2 : ℝ) ^ d := by
    refine Finset.sum_bij (fun j _ ↦ K - j.toNat) (fun j hj ↦ by
        rw [Finset.mem_range]; rw [Finset.mem_Icc] at hj; omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun d hd ↦ by
        rw [Finset.mem_range] at hd
        exact ⟨((K - d : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  have hgeom : ∑ d ∈ Finset.range K, (1 / 2 : ℝ) ^ d ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
    linarith [show ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ K) by ring]
  exact hsum_le1.trans <| ((mul_le_mul_of_nonneg_left (hbij.symm ▸ hgeom)
    (exp_pos _).le).trans_eq (mul_comm _ _))

/-- **Non-asymptotic upper bound for $1 - \mathbb{P}(A_\epsilon)$** (`lem:conc:I:minus`):
$1 - \mathbb{P}(A_\epsilon) \le 6 \epsilon^{-2} m^{-1}
\exp\big(\frac{x_0^2}{2}\frac{(2K-1)^2}{(2K+1)^2}\log m + \eta\big)$ for every $\epsilon > 0$. -/
theorem one_sub_measureReal_remEventAEps_le_nonasymptotic {m n N K : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ K)
    {x₀ η : ℝ} (hx₀ : 0 < x₀) (hη : 0 ≤ η)
    (hstep : log 2 ≤ x₀ ^ 2 * log (m : ℝ) / (5 * (K : ℝ))) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ} (hY : IsIIDLogChiSq n P Y)
    (hpos : ∀ j : ℤ, 1 ≤ j → j ≤ (K : ℤ) →
      let u_j := ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀
      exp (-u_j ^ 2 / 2 * log (m : ℝ) - η) ≤ remBinProb n N P Y (remBin x₀ K j))
    (hneg : ∀ j : ℤ, -(K : ℤ) ≤ j → j ≤ -1 →
      let v_j := ((2 * (j : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀
      exp (-v_j ^ 2 / 2 * log (m : ℝ) - η) ≤ remBinProb n N P Y (remBin x₀ K j))
    (hzero : (1 / 2 : ℝ) ≤ remBinProb n N P Y (remBin x₀ K 0)) {ε : ℝ} (hε : 0 < ε) :
    1 - P.real (remEventAEps n N K x₀ ε P Y) ≤
      6 * ε ^ (-2 : ℝ) * (m : ℝ) ^ (-1 : ℝ) *
        exp (((2 * (K : ℝ) - 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2)) *
          log (m : ℝ) + η) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hp_pos : ∀ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      0 < remBinProb n N P Y (remBin x₀ K j) := fun j hj ↦ by
    rcases lt_trichotomy j 0 with hlt | rfl | hgt
    · exact (exp_pos _).trans_le (hneg j (Finset.mem_Icc.mp hj).1 (by omega))
    · linarith
    · exact (exp_pos _).trans_le (hpos j (by omega) (Finset.mem_Icc.mp hj).2)
  refine (one_sub_measureReal_remEventAEps_le_sum (by omega) x₀ hε hY hp_pos).trans ?_
  have hsplit : Finset.Icc (-(K : ℤ)) (K : ℤ) =
      (Finset.Icc (-(K : ℤ)) (-1 : ℤ) ∪ {0}) ∪ Finset.Icc (1 : ℤ) (K : ℤ) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  have hdisj1 : Disjoint (Finset.Icc (-(K : ℤ)) (-1 : ℤ)) ({0} : Finset ℤ) :=
    Finset.disjoint_left.mpr fun j hj h0 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hj h0; omega
  have hdisj2 : Disjoint (Finset.Icc (-(K : ℤ)) (-1 : ℤ) ∪ {0}) (Finset.Icc (1 : ℤ) (K : ℤ)) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hj1 hj2; omega
  set c := 1 / (ε ^ 2 * (m : ℝ))
  simp_rw [show ∀ j : ℤ, 1 / (ε ^ 2 * (m : ℝ) * remBinProb n N P Y (remBin x₀ K j)) =
      c * (remBinProb n N P Y (remBin x₀ K j))⁻¹ from fun _ ↦ by
    dsimp [c]; field_simp [hε.ne', hm_pos.ne']]
  rw [← Finset.mul_sum, hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
    Finset.sum_singleton]
  set top := ((2 * (K : ℝ) - 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2)) * log (m : ℝ)
  have htop_nn : 0 ≤ top := mul_nonneg (by positivity) (log_natCast_pos_bins hm).le
  have hden_ne : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
  have hinv_exp (a p : ℝ)
      (h : exp (-((a / (2 * (K : ℝ) + 1)) * x₀) ^ 2 / 2 * log (m : ℝ) - η) ≤ p) :
      p⁻¹ ≤ exp ((a ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2)) * log (m : ℝ)) * exp η := by
    have hinv := inv_anti₀ (exp_pos _) h; rw [← exp_neg] at hinv
    exact hinv.trans_eq (by rw [← exp_add]; congr 1; field_simp [hden_ne]; ring)
  have hsum_pos : ∑ j ∈ Finset.Icc (1 : ℤ) (K : ℤ),
        (remBinProb n N P Y (remBin x₀ K j))⁻¹ ≤ 2 * exp (top + η) :=
    ((Finset.sum_le_sum fun j hj ↦ hinv_exp _ _ (hpos j (Finset.mem_Icc.mp hj).1
      (Finset.mem_Icc.mp hj).2)).trans_eq (Finset.sum_mul _ _ _).symm).trans <|
      (mul_le_mul_of_nonneg_right (sum_bin_exp_le hm hK hx₀ hstep) (exp_pos _).le).trans_eq
        (by rw [exp_add]; ring)
  have hsum_neg : ∑ j ∈ Finset.Icc (-(K : ℤ)) (-1 : ℤ),
        (remBinProb n N P Y (remBin x₀ K j))⁻¹ ≤ 2 * exp (top + η) := by
    have hsym : ∑ j ∈ Finset.Icc (-(K : ℤ)) (-1 : ℤ),
          exp (((2 * (j : ℝ) + 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2)) * log (m : ℝ)) =
        ∑ j ∈ Finset.Icc (1 : ℤ) (K : ℤ),
          exp (((2 * (j : ℝ) - 1) ^ 2 * x₀ ^ 2 / (2 * (2 * (K : ℝ) + 1) ^ 2)) * log (m : ℝ)) := by
      refine Finset.sum_bij (fun j _ ↦ -j) (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun _ _ _ _ _ ↦ by omega) (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj; exact ⟨-j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_neg j⟩)
        (fun j _ ↦ by push_cast; congr 1; ring)
    exact (((Finset.sum_le_sum fun j hj ↦ hinv_exp _ _ (hneg j (Finset.mem_Icc.mp hj).1
      (Finset.mem_Icc.mp hj).2)).trans_eq (by rw [← Finset.sum_mul, hsym])).trans <|
      (mul_le_mul_of_nonneg_right (sum_bin_exp_le hm hK hx₀ hstep) (exp_pos _).le).trans_eq
        (by rw [exp_add]; ring))
  have hzero_inv : (remBinProb n N P Y (remBin x₀ K 0))⁻¹ ≤ 2 * exp (top + η) := by
    have hle2 : (remBinProb n N P Y (remBin x₀ K 0))⁻¹ ≤ 2 := by
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hzero
    linarith [one_le_exp (show 0 ≤ top + η by linarith)]
  have hc_eq : c = ε ^ (-2 : ℝ) * (m : ℝ) ^ (-1 : ℝ) := by
    dsimp [c]; rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hε.le, rpow_natCast,
      rpow_neg_one, one_div, mul_inv]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hsum_neg hzero_inv) hsum_pos) (by positivity)).trans_eq
    (by rw [hc_eq]; ring)

/-- **Lemma 12 (`lem:conc:I:minus`)** (`52_REM_moderate_proof_body.tex:176-183`):
under $x_0 = \Theta(1)$ and $K = o(\sqrt{\log m})$, uniformly in $\epsilon > 0$,
$1 - \mathbb{P}(A_\epsilon) \le C \epsilon^{-2} m^{-1 + \frac{x_0^2}{2}\frac{(2K-1)^2}{(2K+1)^2}
+ o(1/\sqrt{\log m})}$. -/
theorem lem_conc_I_minus {ι : Type*} {l : Filter ι}
    {m n N K : ι → ℕ} {x₀ : ι → ℝ} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {Y : ∀ k, Fin (m k) → Fin (N k - 1) → Ω k → ℝ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) (hN : Tendsto N l atTop)
    (hmN : (fun k ↦ log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)))
    (hNn : (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3))
    (hx₀ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ k in l, c₁ ≤ x₀ k ∧ x₀ k ≤ c₂)
    (hK_o : (fun k ↦ (K k : ℝ)) =o[l] (fun k ↦ sqrt (log (m k : ℝ))))
    (hY : ∀ᶠ k in l, IsIIDLogChiSq (n k) (P k) (Y k)) :
    ∃ C : ℝ, 0 < C ∧ ∃ r : ι → ℝ, r =o[l] (fun k ↦ 1 / sqrt (log (m k : ℝ))) ∧
      ∀ᶠ k in l, ∀ {ε : ℝ}, 0 < ε →
        1 - (P k).real (remEventAEps (n k) (N k) (K k) (x₀ k) ε (P k) (Y k)) ≤
          C * ε ^ (-2 : ℝ) *
            (m k : ℝ) ^ (-1 + (x₀ k) ^ 2 / 2 *
              ((2 * (K k : ℝ) - 1) / (2 * (K k : ℝ) + 1)) ^ 2 + r k) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hx₀_ev⟩ := hx₀
  obtain ⟨η, hη_nn, hη_o, _, hbins⟩ :=
    remBinProb_bounds_uniform hm hn hN hmN hNn ⟨c₁, c₂, hc₁, hc₂, hx₀_ev⟩ hK_o hY
  let r : ι → ℝ := fun k ↦ η k / log (m k : ℝ)
  refine ⟨6, by norm_num, r, isLittleO_div_log_of_sqrt_log hm hη_o, ?_⟩
  filter_upwards [hm.eventually (eventually_ge_atTop 2), hx₀_ev, hbins, hK_o.bound zero_lt_one,
    (tendsto_sqrt_log_atTop hm).eventually (eventually_ge_atTop (5 * log 2 / c₁ ^ 2)), hY] with
    k hmk hx0k hbk hK1 hsqk hYk ε hε
  have hm_pos : (0 : ℝ) < m k := Nat.cast_pos.mpr (by omega)
  have hlog_pos := log_natCast_pos_bins hmk; have hsq_pos := sqrt_pos.mpr hlog_pos
  have hx0_pos : 0 < x₀ k := hc₁.trans_le hx0k.1
  rcases Nat.eq_zero_or_pos (K k) with hK0 | hK1_pos
  · have hP0_half : (1 / 2 : ℝ) ≤ remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) 0 0) := by
      simpa [hK0] using hbk.2.2.2
    have hhp : ∀ j ∈ Finset.Icc (-(K k : ℤ)) (K k : ℤ),
        0 < remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) j) := fun j hj ↦ by
      rw [hK0] at hj; simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.mem_singleton]
        at hj; subst hj; rw [hK0]; linarith
    have hsum := one_sub_measureReal_remEventAEps_le_sum (by omega) (x₀ k) hε hYk hhp
    rw [hK0] at hsum ⊢
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, mul_zero,
      zero_sub, zero_add, div_one, neg_one_sq, mul_one] at hsum ⊢
    have h0_le : 1 / (ε ^ 2 * (m k : ℝ) * remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) 0 0)) ≤
        2 * ε ^ (-2 : ℝ) * (m k : ℝ) ^ (-1 : ℝ) := by
      rw [rpow_neg hε.le, rpow_two, rpow_neg_one,
        show 2 * (ε ^ 2)⁻¹ * (m k : ℝ)⁻¹ = 1 / (ε ^ 2 * (m k : ℝ) * (1 / 2 : ℝ)) by
          field_simp [hε.ne', hm_pos.ne']]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hP0_half (by positivity))
    have hrpow_le : (m k : ℝ) ^ (-1 : ℝ) ≤ (m k : ℝ) ^ (-1 + (x₀ k) ^ 2 / 2 + r k) :=
      rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m k))
        (by linarith [sq_nonneg (x₀ k), div_nonneg (hη_nn k) hlog_pos.le])
    have hεp := rpow_pos_of_pos hε (-2 : ℝ); have hmp := rpow_pos_of_pos hm_pos
      (-1 + (x₀ k) ^ 2 / 2 + r k)
    exact hsum.trans (h0_le.trans <| (mul_le_mul_of_nonneg_left hrpow_le (by positivity)).trans
      (by nlinarith))
  · have hK_pos : (0 : ℝ) < K k := Nat.cast_pos.mpr hK1_pos
    rw [norm_eq_abs, norm_eq_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos hsq_pos] at hK1
    have hstep : log 2 ≤ (x₀ k) ^ 2 * log (m k : ℝ) / (5 * (K k : ℝ)) := by
      have h1 : (x₀ k) ^ 2 * sqrt (log (m k : ℝ)) / 5 ≤
          (x₀ k) ^ 2 * log (m k : ℝ) / (5 * (K k : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hsq_eq := (mul_self_sqrt hlog_pos.le).symm
        nlinarith [mul_le_mul_of_nonneg_left hK1 (mul_nonneg (sq_nonneg (x₀ k)) hsq_pos.le)]
      have h2 : log 2 ≤ c₁ ^ 2 * sqrt (log (m k : ℝ)) / 5 := by
        have hmul := mul_le_mul_of_nonneg_left hsqk (sq_nonneg c₁)
        have hrew : c₁ ^ 2 * (5 * log 2 / c₁ ^ 2) = 5 * log 2 := by field_simp [hc₁.ne']
        linarith
      exact h2.trans ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc₁.le hx0k.1 2) hsq_pos.le)
        (by norm_num)).trans h1)
    have hbd := one_sub_measureReal_remEventAEps_le_nonasymptotic hmk hK1_pos hx0_pos (hη_nn k)
      hstep hYk (fun j hj1 hjK ↦ (hbk.1 j hj1 hjK).1)
      (fun j hjK hj1 ↦ (hbk.2.1 j hjK hj1).1) hbk.2.2.2 hε
    refine hbd.trans_eq ?_
    have hrpow : (m k : ℝ) ^ (-1 : ℝ) *
        exp (((2 * (K k : ℝ) - 1) ^ 2 * (x₀ k) ^ 2 / (2 * (2 * (K k : ℝ) + 1) ^ 2)) *
          log (m k : ℝ) + η k) =
        (m k : ℝ) ^ (-1 + (x₀ k) ^ 2 / 2 *
          ((2 * (K k : ℝ) - 1) / (2 * (K k : ℝ) + 1)) ^ 2 + r k) := by
      rw [rpow_def_of_pos hm_pos, rpow_def_of_pos hm_pos, ← exp_add]
      congr 1; dsimp only [r]; field_simp [hlog_pos.ne']; ring
    rw [mul_assoc (6 * ε ^ (-2 : ℝ)), hrpow]

end Lemma12

/-! ### 4. Dominant Bin Index `remDomIdx` ($j^\#$) and Gap `remDeltaSharp` ($\delta_\#$) -/

section DominantBin

/-- Distance from left endpoint $\frac{2j-1}{2K+1} x_0$ of bin $\mathcal{B}_j$ to $\beta$. -/
@[expose] def remDomDist (K : ℕ) (x₀ β : ℝ) (j : ℤ) : ℝ :=
  |((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ - β|

theorem remDomDist_def (K : ℕ) (x₀ β : ℝ) (j : ℤ) :
    remDomDist K x₀ β j = |((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ - β| := rfl

/-- Minimizers of `remDomDist K x₀ β` over `Finset.Icc (-(K : ℤ)) (K : ℤ)` are nonempty. -/
theorem remDomIdx_set_nonempty (K : ℕ) (x₀ β : ℝ) :
    ((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun j ↦ remDomDist K x₀ β j =
      (Finset.Icc (-(K : ℤ)) (K : ℤ)).inf' (Finset.nonempty_Icc.mpr (by omega))
        (remDomDist K x₀ β))).Nonempty := by
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_Icc.mpr (by omega : -(K : ℤ) ≤ (K : ℤ))) (remDomDist K x₀ β)
  exact ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hmin.symm⟩⟩

/-- Dominant covering-bin index $j^\# = \mathrm{argmin}_{-K \le j \le K}
\big|\frac{2j-1}{2K+1} x_0 - \beta\big|$, breaking ties to the smallest index
(`52_REM_moderate_proof_body.tex:527-536`). -/
@[expose] def remDomIdx (K : ℕ) (x₀ β : ℝ) : ℤ :=
  ((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun j ↦ remDomDist K x₀ β j =
    (Finset.Icc (-(K : ℤ)) (K : ℤ)).inf' (Finset.nonempty_Icc.mpr (by omega))
      (remDomDist K x₀ β))).min' (remDomIdx_set_nonempty K x₀ β)

theorem remDomIdx_def (K : ℕ) (x₀ β : ℝ) : remDomIdx K x₀ β =
    ((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun j ↦ remDomDist K x₀ β j =
      (Finset.Icc (-(K : ℤ)) (K : ℤ)).inf' (Finset.nonempty_Icc.mpr (by omega))
        (remDomDist K x₀ β))).min' (remDomIdx_set_nonempty K x₀ β) := rfl

/-- Dominant-bin approximation gap $\delta_\# = |y_{j^\#,-} - \beta^2 \log m|/(\beta \sqrt{\log m})$
(`52_REM_moderate_proof_body.tex:537-541`). -/
@[expose] def remDeltaSharp (m n N K : ℕ) (x₀ : ℝ) : ℝ :=
  |remBinEndpointNeg m n N K x₀ (remDomIdx K x₀ (remBeta m n N)) -
      remBeta m n N ^ 2 * log (m : ℝ)| / (remBeta m n N * sqrt (log (m : ℝ)))

theorem remDeltaSharp_def (m n N K : ℕ) (x₀ : ℝ) : remDeltaSharp m n N K x₀ =
    |remBinEndpointNeg m n N K x₀ (remDomIdx K x₀ (remBeta m n N)) -
        remBeta m n N ^ 2 * log (m : ℝ)| / (remBeta m n N * sqrt (log (m : ℝ))) := rfl

/-- `remDeltaSharp` is always nonnegative. -/
theorem remDeltaSharp_nonneg (m n N K : ℕ) (x₀ : ℝ) : 0 ≤ remDeltaSharp m n N K x₀ :=
  div_nonneg (abs_nonneg _) (mul_nonneg (remBeta_nonneg m n N) (sqrt_nonneg _))

/-- `remDomIdx K x₀ β` belongs to `Finset.Icc (-(K : ℤ)) (K : ℤ)`. -/
theorem remDomIdx_mem (K : ℕ) (x₀ β : ℝ) : remDomIdx K x₀ β ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (remDomIdx_set_nonempty K x₀ β))).1

/-- Minimality of `remDomIdx` in $u$-coordinates for all $j \in [-K, K]$. -/
theorem remDomIdx_isMin (K : ℕ) (x₀ β : ℝ) {j : ℤ} (hj : j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)) :
    |((2 * ((remDomIdx K x₀ β : ℤ) : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ - β| ≤
      |((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ - β| := by
  change remDomDist K x₀ β (remDomIdx K x₀ β) ≤ remDomDist K x₀ β j
  have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ (remDomIdx_set_nonempty K x₀ β))).2
  rw [remDomIdx_def, hmem]; exact Finset.inf'_le (remDomDist K x₀ β) hj

/-- Minimality of `remDomIdx` in $y_{j,-}$-coordinates for all $j \in [-K, K]$ when $2 \le m$. -/
theorem remDomIdx_isMin_endpoint {m : ℕ} (hm : 2 ≤ m) (n N K : ℕ) (x₀ : ℝ) {j : ℤ}
    (hj : j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)) :
    |remBinEndpointNeg m n N K x₀ (remDomIdx K x₀ (remBeta m n N)) -
        remBeta m n N ^ 2 * log (m : ℝ)| ≤
      |remBinEndpointNeg m n N K x₀ j - remBeta m n N ^ 2 * log (m : ℝ)| := by
  have hfac : 0 ≤ remBeta m n N * log (m : ℝ) :=
    mul_nonneg (remBeta_nonneg m n N) (log_natCast_pos_bins hm).le
  have hrew (i : ℤ) : |remBinEndpointNeg m n N K x₀ i - remBeta m n N ^ 2 * log (m : ℝ)| =
      |((2 * (i : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ - remBeta m n N| *
        (remBeta m n N * log (m : ℝ)) := by
    rw [remBinEndpointNeg_def, show ((2 * (i : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ *
        remBeta m n N * log (m : ℝ) - remBeta m n N ^ 2 * log (m : ℝ) =
      (((2 * (i : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ - remBeta m n N) *
        (remBeta m n N * log (m : ℝ)) by ring, abs_mul, abs_of_nonneg hfac]
  rw [hrew, hrew]
  exact mul_le_mul_of_nonneg_right (remDomIdx_isMin K x₀ (remBeta m n N) hj) hfac

/-- Tie-breaking property: any minimizer $j \in [-K, K]$ satisfies `remDomIdx K x₀ β ≤ j`. -/
theorem remDomIdx_tie_le (K : ℕ) (x₀ β : ℝ) {j : ℤ} (hj : j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ))
    (hmin : |((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ - β| ≤
      |((2 * ((remDomIdx K x₀ β : ℤ) : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ - β|) :
    remDomIdx K x₀ β ≤ j :=
  Finset.min'_le _ j <| Finset.mem_filter.mpr ⟨hj,
    (le_antisymm hmin (remDomIdx_isMin K x₀ β hj)).trans
      (Finset.mem_filter.mp (Finset.min'_mem _ (remDomIdx_set_nonempty K x₀ β))).2⟩

/-- For $1 \le K$, $0 < x_0$, and $0 < \beta$, the dominant bin index satisfies $1 \le j^\#$. -/
theorem one_le_remDomIdx {K : ℕ} (hK : 1 ≤ K) {x₀ β : ℝ} (hx₀ : 0 < x₀) (hβ : 0 < β) :
    (1 : ℤ) ≤ remDomIdx K x₀ β := by
  by_contra hlt; push Not at hlt
  set j := remDomIdx K x₀ β; have hden_pos : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  have hmin := remDomIdx_isMin K x₀ β (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : (1 : ℤ) ∈ _)
  have hj_le0 : (j : ℝ) ≤ 0 := by exact_mod_cast (by omega : j ≤ 0)
  set s := x₀ / (2 * (K : ℝ) + 1); have hs_pos : 0 < s := div_pos hx₀ hden_pos
  have huj_le : ((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ ≤ -s :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (show 2 * (j : ℝ) - 1 ≤ -1 by linarith) hden_pos.le) hx₀.le).trans_eq (by dsimp [s]; ring)
  have hdist_j : s + β ≤ |((2 * (j : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ - β| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hdist_1 : |s - β| < s + β := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [show ((2 * ((1 : ℤ) : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ = s by dsimp [s]; push_cast; ring]
    at hmin
  linarith

/-- For $1 \le K$, $0 < x_0$, and $x_0 < \beta$, the dominant bin index is $j^\# = K$. -/
theorem remDomIdx_eq_K_of_gt {K : ℕ} (hK : 1 ≤ K) {x₀ β : ℝ} (hx₀ : 0 < x₀) (hgt : x₀ < β) :
    remDomIdx K x₀ β = (K : ℤ) := by
  have hj_le := (Finset.mem_Icc.mp (remDomIdx_mem K x₀ β)).2
  by_contra hne
  have hjr : ((remDomIdx K x₀ β : ℤ) : ℝ) < (K : ℝ) := by exact_mod_cast lt_of_le_of_ne hj_le hne
  have hden_pos : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  have hmin := remDomIdx_isMin K x₀ β (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩); push_cast at hmin
  have hlt_u : ((2 * ((remDomIdx K x₀ β : ℤ) : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ <
      ((2 * (K : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hden_pos) hx₀
  have hK_lt_β : ((2 * (K : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ < β := by
    nlinarith [(div_le_one hden_pos).mpr (by linarith : 2 * (K : ℝ) - 1 ≤ 2 * (K : ℝ) + 1)]
  rw [abs_of_neg (sub_neg.mpr (hlt_u.trans hK_lt_β)), abs_of_neg (sub_neg.mpr hK_lt_β)] at hmin
  linarith

/-- For $2 \le m$, $1 \le n$, $2 \le N$, $0 < x_0$, and $\beta \le x_0$,
$\delta_\# \le \frac{2 x_0 \sqrt{\log m}}{2K + 1}$ (`52_REM_moderate_proof_body.tex:728-739`). -/
theorem remDeltaSharp_le_of_le {m n N K : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hN : 2 ≤ N)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hβ_le : remBeta m n N ≤ x₀) :
    remDeltaSharp m n N K x₀ ≤ 2 * x₀ * sqrt (log (m : ℝ)) / (2 * (K : ℝ) + 1) := by
  have hlog_pos := log_natCast_pos_bins hm; have hsq_pos := sqrt_pos.mpr hlog_pos
  have hβ_pos := remBeta_pos hm hn hN
  have hβ_mem : remBeta m n N ∈ Icc (-x₀) x₀ := ⟨by linarith, hβ_le⟩
  rw [← biUnion_remBin_eq_Icc hx₀.le K] at hβ_mem
  obtain ⟨j₀, hj₀, hmem_j₀⟩ := mem_iUnion₂.mp hβ_mem
  have hgap_j₀ : |((2 * (j₀ : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ - remBeta m n N| ≤
      2 * x₀ / (2 * (K : ℝ) + 1) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (lower_le_of_mem_remBin hmem_j₀))]
    linarith [le_upper_of_mem_remBin hmem_j₀,
      show ((2 * (j₀ : ℝ) + 1) / (2 * (K : ℝ) + 1)) * x₀ -
        ((2 * (j₀ : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ = 2 * x₀ / (2 * (K : ℝ) + 1) by ring]
  have hrew : remDeltaSharp m n N K x₀ =
      |((2 * ((remDomIdx K x₀ (remBeta m n N) : ℤ) : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ -
          remBeta m n N| * sqrt (log (m : ℝ)) := by
    rw [remDeltaSharp_def, remBinEndpointNeg_def,
      show ((2 * ((remDomIdx K x₀ (remBeta m n N) : ℤ) : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ *
          remBeta m n N * log (m : ℝ) - remBeta m n N ^ 2 * log (m : ℝ) =
        (((2 * ((remDomIdx K x₀ (remBeta m n N) : ℤ) : ℝ) - 1) / (2 * (K : ℝ) + 1)) * x₀ -
          remBeta m n N) * (remBeta m n N * log (m : ℝ)) by ring,
      abs_mul, abs_of_pos (mul_pos hβ_pos hlog_pos)]
    field_simp [hβ_pos.ne', hsq_pos.ne']; rw [sq_sqrt hlog_pos.le]
  rw [hrew]
  exact (mul_le_mul_of_nonneg_right ((remDomIdx_isMin K x₀ (remBeta m n N) hj₀).trans hgap_j₀)
    hsq_pos.le).trans_eq (by ring)

end DominantBin

/-! ### 5. Lemma 13 (`lem:compute:P:e`) -/

section Lemma13

/-- Exact completion-of-squares algebraic identity for every bin endpoint $y_{j,-}$. -/
theorem remBinEndpointNeg_complete_square {m n N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hN : 2 ≤ N)
    (K : ℕ) (x₀ : ℝ) (j : ℤ) :
    -(remBinEndpointNeg m n N K x₀ j) ^ 2 / (2 * remBeta m n N ^ 2 * log (m : ℝ)) +
        remBinEndpointNeg m n N K x₀ j =
      -(remBinEndpointNeg m n N K x₀ j - remBeta m n N ^ 2 * log (m : ℝ)) ^ 2 /
          (2 * remBeta m n N ^ 2 * log (m : ℝ)) +
        remBeta m n N ^ 2 * log (m : ℝ) / 2 := by
  field_simp [(remBeta_pos hm hn hN).ne', (log_natCast_pos_bins hm).ne']; ring

/-- At $j = j^\#$, the completed-square quadratic penalty equals $-\delta_\#^2/2$. -/
theorem remBinEndpointNeg_domIdx_complete_square {m n N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hN : 2 ≤ N) (K : ℕ) (x₀ : ℝ) :
    -(remBinEndpointNeg m n N K x₀ (remDomIdx K x₀ (remBeta m n N))) ^ 2 /
          (2 * remBeta m n N ^ 2 * log (m : ℝ)) +
        remBinEndpointNeg m n N K x₀ (remDomIdx K x₀ (remBeta m n N)) =
      -(remDeltaSharp m n N K x₀) ^ 2 / 2 + remBeta m n N ^ 2 * log (m : ℝ) / 2 := by
  rw [remBinEndpointNeg_complete_square hm hn hN K x₀ (remDomIdx K x₀ (remBeta m n N))]
  have hlog_pos := log_natCast_pos_bins hm
  congr 1; rw [remDeltaSharp_def, div_pow, sq_abs, mul_pow, sq_sqrt hlog_pos.le]
  field_simp [(remBeta_pos hm hn hN).ne', hlog_pos.ne']

/-- **Lemma 13 (`lem:compute:P:e`)** (`52_REM_moderate_proof_body.tex:558-621`):
uniform-in-$j$ asymptotic estimates for $P(\mathcal{B}_{j^\#}) e^{y_{j^\#,-}}$ and
$P(\mathcal{B}_j) e^{y_{j,-}} / (P(\mathcal{B}_{j^\#}) e^{y_{j^\#,-}})$. -/
theorem lem_compute_P_e {ι : Type*} {l : Filter ι}
    {m n N K : ι → ℕ} {x₀ : ι → ℝ} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {Y : ∀ k, Fin (m k) → Fin (N k - 1) → Ω k → ℝ}
    (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) (hN : Tendsto N l atTop)
    (hmN : (fun k ↦ log (m k : ℝ)) =o[l] (fun k ↦ (N k : ℝ) ^ ((1 : ℝ) / 3)))
    (hNn : (fun k ↦ (N k : ℝ)) =o[l] (fun k ↦ (n k : ℝ) ^ 3))
    (hx₀ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ k in l, c₁ ≤ x₀ k ∧ x₀ k ≤ c₂)
    (hK1 : ∀ᶠ k in l, 1 ≤ K k) (hK_o : (fun k ↦ (K k : ℝ)) =o[l] (fun k ↦ sqrt (log (m k : ℝ))))
    (hY : ∀ᶠ k in l, IsIIDLogChiSq (n k) (P k) (Y k)) :
    ∃ η : ι → ℝ, (∀ k, 0 ≤ η k) ∧ (η =o[l] (fun k ↦ sqrt (log (m k : ℝ)))) ∧
      (∀ᶠ k in l,
        let β := remBeta (m k) (n k) (N k)
        let jS := remDomIdx (K k) (x₀ k) β
        let δS := remDeltaSharp (m k) (n k) (N k) (K k) (x₀ k)
        let dom := remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) jS) *
          exp (remBinEndpointNeg (m k) (n k) (N k) (K k) (x₀ k) jS)
        (exp (-δS ^ 2 / 2 + β ^ 2 * log (m k : ℝ) / 2 - η k) ≤ dom ∧
          dom ≤ exp (-δS ^ 2 / 2 + β ^ 2 * log (m k : ℝ) / 2 + η k)) ∧
        (remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) 0) *
            exp (remBinEndpointNeg (m k) (n k) (N k) (K k) (x₀ k) 0) / dom ≤
          exp (δS ^ 2 / 2 - β ^ 2 * log (m k : ℝ) / 2 + η k)) ∧
        (∀ j : ℤ, -(K k : ℤ) ≤ j → j ≤ -1 →
          remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) j) *
              exp (remBinEndpointNeg (m k) (n k) (N k) (K k) (x₀ k) j) / dom ≤
            exp (-(remBinEndpointPos (m k) (n k) (N k) (K k) (x₀ k) j) ^ 2 /
                (2 * β ^ 2 * log (m k : ℝ)) -
              β ^ 2 * log (m k : ℝ) / 2 + δS ^ 2 / 2 + 2 * η k)) ∧
        (∀ j : ℤ, 1 ≤ j → j ≤ (K k : ℤ) → j ≠ jS →
          exp (-(remBinEndpointNeg (m k) (n k) (N k) (K k) (x₀ k) j -
                β ^ 2 * log (m k : ℝ)) ^ 2 / (2 * β ^ 2 * log (m k : ℝ)) +
              δS ^ 2 / 2 - 2 * η k) ≤
            remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) j) *
              exp (remBinEndpointNeg (m k) (n k) (N k) (K k) (x₀ k) j) / dom ∧
          remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) j) *
              exp (remBinEndpointNeg (m k) (n k) (N k) (K k) (x₀ k) j) / dom ≤
            exp (-(remBinEndpointNeg (m k) (n k) (N k) (K k) (x₀ k) j -
                β ^ 2 * log (m k : ℝ)) ^ 2 / (2 * β ^ 2 * log (m k : ℝ)) +
              δS ^ 2 / 2 + 2 * η k))) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hx₀_ev⟩ := hx₀
  obtain ⟨η, hη_nn, hη_o, _, hbins⟩ :=
    remBinProb_bounds_uniform hm hn hN hmN hNn ⟨c₁, c₂, hc₁, hc₂, hx₀_ev⟩ hK_o hY
  refine ⟨η, hη_nn, hη_o, ?_⟩
  filter_upwards [hm.eventually (eventually_ge_atTop 2), hn.eventually (eventually_ge_atTop 1),
    hN.eventually (eventually_ge_atTop 2), hx₀_ev, hK1, hbins, hY] with
    k hmk hnk hNk hx0k hKk hbk hYk
  have hx0_pos : 0 < x₀ k := hc₁.trans_le hx0k.1
  have hβ_pos := remBeta_pos hmk hnk hNk; have hlog_pos := log_natCast_pos_bins hmk
  set β := remBeta (m k) (n k) (N k); set jS := remDomIdx (K k) (x₀ k) β
  set δS := remDeltaSharp (m k) (n k) (N k) (K k) (x₀ k)
  set yS := remBinEndpointNeg (m k) (n k) (N k) (K k) (x₀ k) jS
  set dom := remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) jS) * exp yS
  have hu_sq (j : ℤ) : -(((2 * (j : ℝ) - 1) / (2 * (K k : ℝ) + 1)) * x₀ k) ^ 2 / 2 *
      log (m k : ℝ) = -(remBinEndpointNeg (m k) (n k) (N k) (K k) (x₀ k) j) ^ 2 /
        (2 * β ^ 2 * log (m k : ℝ)) := by
    rw [remBinEndpointNeg_def]; dsimp [β]; field_simp [(remBeta_pos hmk hnk hNk).ne', hlog_pos.ne']
  have hv_sq (j : ℤ) : -(((2 * (j : ℝ) + 1) / (2 * (K k : ℝ) + 1)) * x₀ k) ^ 2 / 2 *
      log (m k : ℝ) = -(remBinEndpointPos (m k) (n k) (N k) (K k) (x₀ k) j) ^ 2 /
        (2 * β ^ 2 * log (m k : ℝ)) := by
    rw [remBinEndpointPos_def]; dsimp [β]; field_simp [(remBeta_pos hmk hnk hNk).ne', hlog_pos.ne']
  have hpos_prod {j : ℤ} (hj1 : 1 ≤ j) (hjK : j ≤ (K k : ℤ)) :
      let yj := remBinEndpointNeg (m k) (n k) (N k) (K k) (x₀ k) j
      exp (-(yj - β ^ 2 * log (m k : ℝ)) ^ 2 / (2 * β ^ 2 * log (m k : ℝ)) +
          β ^ 2 * log (m k : ℝ) / 2 - η k) ≤
        remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) j) * exp yj ∧
      remBinProb (n k) (N k) (P k) (Y k) (remBin (x₀ k) (K k) j) * exp yj ≤
        exp (-(yj - β ^ 2 * log (m k : ℝ)) ^ 2 / (2 * β ^ 2 * log (m k : ℝ)) +
          β ^ 2 * log (m k : ℝ) / 2 + η k) := by
    set yj := remBinEndpointNeg (m k) (n k) (N k) (K k) (x₀ k) j
    obtain ⟨hp_lo, hp_hi⟩ := hbk.1 j hj1 hjK; rw [hu_sq j] at hp_lo hp_hi
    have hsq := remBinEndpointNeg_complete_square hmk hnk hNk (K k) (x₀ k) j
    have h1 := mul_le_mul_of_nonneg_right hp_lo (exp_pos yj).le; rw [← exp_add] at h1
    have h2 := mul_le_mul_of_nonneg_right hp_hi (exp_pos yj).le; rw [← exp_add] at h2
    exact ⟨(exp_le_exp.mpr (by dsimp [β, yj] at hsq ⊢; linarith)).trans h1,
      h2.trans (exp_le_exp.mpr (by dsimp [β, yj] at hsq ⊢; linarith))⟩
  have hδS_sq : -(yS - β ^ 2 * log (m k : ℝ)) ^ 2 / (2 * β ^ 2 * log (m k : ℝ)) = -δS ^ 2 / 2 := by
    have h1 := remBinEndpointNeg_complete_square hmk hnk hNk (K k) (x₀ k) jS
    have h2 := remBinEndpointNeg_domIdx_complete_square hmk hnk hNk (K k) (x₀ k)
    dsimp [δS, β, jS, yS] at h1 h2 ⊢; linarith
  obtain ⟨hdom_lo, hdom_hi⟩ :=
    hpos_prod (one_le_remDomIdx hKk hx0_pos hβ_pos) (Finset.mem_Icc.mp (remDomIdx_mem _ _ _)).2
  rw [hδS_sq] at hdom_lo hdom_hi
  have hdom_pos : 0 < dom := (exp_pos _).trans_le hdom_lo
  have hy_nonpos {j : ℤ} (hj : j ≤ 0) : remBinEndpointNeg (m k) (n k) (N k) (K k) (x₀ k) j ≤ 0 := by
    rw [remBinEndpointNeg_def]
    have hnum : (2 * (j : ℝ) - 1) ≤ 0 := by exact_mod_cast (by omega : 2 * j - 1 ≤ 0)
    nlinarith [div_nonpos_of_nonpos_of_nonneg hnum (by positivity : (0 : ℝ) ≤ 2 * (K k : ℝ) + 1),
      show 0 ≤ x₀ k * β * log (m k : ℝ) by positivity]
  refine ⟨⟨hdom_lo, hdom_hi⟩, ?_, fun j hjK hj1 ↦ ?_, fun j hj1 hjK _ ↦ ?_⟩
  · have hnum_le1 := (mul_le_mul (remBinProb_le_one (by omega) hYk (remBin (x₀ k) (K k) 0))
      (exp_le_one_iff.mpr (hy_nonpos le_rfl)) (exp_pos _).le zero_le_one).trans_eq (one_mul 1)
    exact (div_le_div₀ zero_le_one hnum_le1 (exp_pos _) hdom_lo).trans_eq <| by
      rw [one_div, ← exp_neg]; congr 1; ring
  · have hp_hi := (hbk.2.1 j hjK hj1).2; rw [hv_sq j] at hp_hi
    have hnum_le := (mul_le_mul hp_hi (exp_le_one_iff.mpr (hy_nonpos (j := j) (by omega)))
      (exp_pos _).le (exp_pos _).le).trans_eq (mul_one _)
    exact (div_le_div₀ (exp_pos _).le hnum_le (exp_pos _) hdom_lo).trans_eq <| by
      rw [← exp_sub]; congr 1; ring
  · obtain ⟨hnum_lo, hnum_hi⟩ := hpos_prod hj1 hjK
    refine ⟨?_, (div_le_div₀ (exp_pos _).le hnum_hi (exp_pos _) hdom_lo).trans_eq <| by
        rw [← exp_sub]; congr 1; ring⟩
    exact (le_of_eq (by rw [← exp_sub]; congr 1; ring)).trans
      (div_le_div₀ ((exp_pos _).le.trans hnum_lo) hnum_lo hdom_pos hdom_hi)

end Lemma13

end Papers.arxiv_2607_04047

end
