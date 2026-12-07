module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Tan, Zhen Zhang, Qing-Long Zhou, "Metric
   Poissonian Pair Correlation Property Part 1: The Case \(n+\log n\)", arXiv:2610.22836 (v2),
   https://arxiv.org/abs/2610.22836. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.MetricPairCorrelation
public import Papers.arxiv_2610_22836.Defs

import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2610_22836.Energy
import Papers.arxiv_2610_22836.FrequencySum
import Papers.arxiv_2610_22836.GapMeanSquare
import Papers.arxiv_2610_22836.MellinLocalization
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Main Analytic Reduction, Mean-Square Estimate, and Metric Poissonian Theorem for $n + \log n$

This module combines all dyadic energy, Mellin localization, third-derivative frequency, and
gap mean-square estimates to prove the three main theorems of Bo Tan, Zhen Zhang, and Qing-Long
Zhou, *Metric Poissonian Pair Correlation Property Part 1: The Case $n + \log n$*
(`arXiv:2610.22836v2`):

1. **Proposition 3.1**:
   `Papers.arxiv_2610_22836.exists_mean_square_smoothPairCorrelation_le`, proving that for every
   compact interval $I = [a, b] \subset (0, \infty)$, every real-valued even
   $g \in C_c^\infty(\mathbb{R})$, and every $N \ge 2$,
   $$\int_a^b \left|R_N(g; \alpha) - \widehat{g}(0)\right|^2 d\alpha \ll_{a, b, g}
     N^{-7/3}\,\#\mathcal{E}_N(2/N) + N^{-2} \log^4(2N).$$
2. **Theorem 1.2**:
   `Papers.arxiv_2610_22836.exists_mean_square_seqNAddLog_le`, combining Proposition 3.1 with
   the critical-scale energy bound $\#\mathcal{E}_N(2/N) \ll N^2 \log^2(2N)$ to obtain
   $$\int_a^b \left|R_N(g; \alpha) - \int_{\mathbb{R}} g(u)\,du\right|^2 d\alpha
     \ll_{a, b, g} N^{-1/3} \log^2(2N).$$
3. **Theorem 1.1**:
   `Papers.arxiv_2610_22836.isMetricPoissonian_seqNAddLog`, deducing from Theorem 1.2 and the
   smooth metric variance criterion `Real.isMetricPoissonian_of_mean_square_rpow` that the
   sequence $a_n = n + \log n$ is metric Poissonian on $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2610_22836.exists_mean_square_smoothPairCorrelation_le`: Proposition 3.1
  analytic reduction on $[a, b]$.
- `Papers.arxiv_2610_22836.exists_mean_square_seqNAddLog_le`: Theorem 1.2 quantitative
  mean-square variance estimate $O_{a, b, g}(N^{-1/3} \log^2(2N))$.
- `Papers.arxiv_2610_22836.isMetricPoissonian_seqNAddLog`: Theorem 1.1 proving
  `Real.IsMetricPoissonian seqNAddLog`.

## Source correspondence

- Section 3, Proposition 3.1 (`\label{prop:reduction}`,
  Subsection 3.1 & Subsection 3.5, `n+logn.tex`, lines 699--756 and 1042--1081):
  `Papers.arxiv_2610_22836.exists_mean_square_smoothPairCorrelation_le`.
- Section 1 & Section 4, Theorem 1.2 (`\label{thm:mean-square}`,
  `n+logn.tex`, lines 347--354 and 1085--1094):
  `Papers.arxiv_2610_22836.exists_mean_square_seqNAddLog_le`.
- Section 1 & Section 4, Theorem 1.1 (`\label{thm:main}`, `n+logn.tex`, lines 327--336 and
  1098--1131): `Papers.arxiv_2610_22836.isMetricPoissonian_seqNAddLog`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff

namespace Papers.arxiv_2610_22836

/-! ### Minkowski's $L^2([a, b])$ inequality and dyadic power sums -/

private lemma sqrt_setIntegral_norm_sq_add_le {a b : ℝ} {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Real.sqrt (∫ α in Set.Icc a b, ‖f α + g α‖ ^ 2) ≤
      Real.sqrt (∫ α in Set.Icc a b, ‖f α‖ ^ 2) +
        Real.sqrt (∫ α in Set.Icc a b, ‖g α‖ ^ 2) := by
  let μ := MeasureTheory.volume.restrict (Set.Icc a b)
  have hf2 : MeasureTheory.MemLp f 2 μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
      (hf.norm.pow 2).continuousOn.integrableOn_Icc
  have hg2 : MeasureTheory.MemLp g 2 μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
      (hg.norm.pow 2).continuousOn.integrableOn_Icc
  have hfg2 : MeasureTheory.MemLp (f + g) 2 μ := hf2.add hg2
  have hnorm : ∀ (h : ℝ → ℂ) (hh : MeasureTheory.MemLp h 2 μ),
      Real.sqrt (∫ α in Set.Icc a b, ‖h α‖ ^ 2) = ‖hh.toLp h‖ := by
    intro h hh
    rw [← hh.norm_toLp_sq, Real.sqrt_sq (norm_nonneg _)]
  change Real.sqrt (∫ α in Set.Icc a b, ‖(f + g) α‖ ^ 2) ≤ _
  rw [hnorm (f + g) hfg2, hnorm f hf2, hnorm g hg2]
  have heq : hfg2.toLp (f + g) = hf2.toLp f + hg2.toLp g :=
    MeasureTheory.MemLp.toLp_add hf2 hg2
  rw [heq]
  exact norm_add_le _ _

private lemma continuous_finset_sum_mem {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun α ↦ ∑ i ∈ s, f i α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
      have hfi : Continuous (f i) := hf i (Finset.mem_insert_self i s)
      have hfs : Continuous (fun α ↦ ∑ j ∈ s, f j α) :=
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hadd : Continuous (fun α ↦ f i α + ∑ j ∈ s, f j α) := hfi.add hfs
      simpa only [Finset.sum_insert hi] using hadd

private lemma sqrt_setIntegral_norm_sq_sum_le {ι : Type*} (a b : ℝ) (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Real.sqrt (∫ α in Set.Icc a b, ‖∑ i ∈ s, f i α‖ ^ 2) ≤
      ∑ i ∈ s, Real.sqrt (∫ α in Set.Icc a b, ‖f i α‖ ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have hfi : Continuous (f i) := hf i (Finset.mem_insert_self i s)
      have hfs : Continuous (fun α ↦ ∑ j ∈ s, f j α) :=
        continuous_finset_sum_mem s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      calc Real.sqrt (∫ α in Set.Icc a b, ‖∑ j ∈ insert i s, f j α‖ ^ 2)
          = Real.sqrt (∫ α in Set.Icc a b, ‖f i α + ∑ j ∈ s, f j α‖ ^ 2) := by
            simp_rw [Finset.sum_insert hi]
        _ ≤ Real.sqrt (∫ α in Set.Icc a b, ‖f i α‖ ^ 2) +
              Real.sqrt (∫ α in Set.Icc a b, ‖∑ j ∈ s, f j α‖ ^ 2) :=
            sqrt_setIntegral_norm_sq_add_le hfi hfs
        _ ≤ Real.sqrt (∫ α in Set.Icc a b, ‖f i α‖ ^ 2) +
              ∑ j ∈ s, Real.sqrt (∫ α in Set.Icc a b, ‖f j α‖ ^ 2) :=
            add_le_add le_rfl (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        _ = ∑ j ∈ insert i s, Real.sqrt (∫ α in Set.Icc a b, ‖f j α‖ ^ 2) := by
            rw [Finset.sum_insert hi]

private lemma sum_dyadicPowers_rpow_pos_le {r : ℝ} (hr : 0 < r) {M : ℕ} (hM : 1 ≤ M) :
    ∑ H ∈ dyadicPowers M, (H : ℝ) ^ r ≤
      ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)) * (M : ℝ) ^ r := by
  rw [sum_dyadicPowers hM]
  set K : ℕ := Nat.log 2 M
  have h2r_gt1 : (1 : ℝ) < (2 : ℝ) ^ r := Real.one_lt_rpow one_lt_two hr
  have h2r_sub_pos : 0 < (2 : ℝ) ^ r - 1 := sub_pos.mpr h2r_gt1
  have hterm : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) ^ r = ((2 : ℝ) ^ r) ^ k := fun k ↦ by
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast ((2 : ℝ) ^ r) k, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  simp_rw [hterm]
  rw [geom_sum_eq h2r_gt1.ne']
  have hnum : ((2 : ℝ) ^ r) ^ (K + 1) - 1 ≤ ((2 : ℝ) ^ r) ^ (K + 1) := by linarith
  have hdiv : (((2 : ℝ) ^ r) ^ (K + 1) - 1) / ((2 : ℝ) ^ r - 1) ≤
      ((2 : ℝ) ^ r) ^ (K + 1) / ((2 : ℝ) ^ r - 1) :=
    div_le_div_of_nonneg_right hnum h2r_sub_pos.le
  have hpowK : ((2 ^ K : ℕ) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hK_rpow : ((2 : ℝ) ^ r) ^ K ≤ (M : ℝ) ^ r := by
    rw [← hterm K]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hpowK hr.le
  calc (((2 : ℝ) ^ r) ^ (K + 1) - 1) / ((2 : ℝ) ^ r - 1)
      ≤ ((2 : ℝ) ^ r) ^ (K + 1) / ((2 : ℝ) ^ r - 1) := hdiv
    _ = ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)) * ((2 : ℝ) ^ r) ^ K := by
        rw [pow_succ']; ring
    _ ≤ ((2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1)) * (M : ℝ) ^ r :=
        mul_le_mul_of_nonneg_left hK_rpow (by positivity)

private lemma sum_dyadicPowers_rpow_neg_le {r : ℝ} (hr : r < 0) (M : ℕ) :
    ∑ H ∈ dyadicPowers M, (H : ℝ) ^ r ≤ 1 / (1 - (2 : ℝ) ^ r) := by
  have h2r_lt1 : (2 : ℝ) ^ r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hr
  have hsub_pos : 0 < 1 - (2 : ℝ) ^ r := sub_pos.mpr h2r_lt1
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [dyadicPowers_zero, Finset.sum_empty]
    positivity
  · rw [sum_dyadicPowers hM]
    have hterm : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) ^ r = ((2 : ℝ) ^ r) ^ k := fun k ↦ by
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ r) k, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    simp_rw [hterm]
    conv_lhs => rw [geom_sum_eq h2r_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hpow_nn : 0 ≤ ((2 : ℝ) ^ r) ^ (Nat.log 2 M + 1) := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hsub_pos.le

private lemma sum_dyadicPowers_tail_rpow_neg_le {q : ℝ} (hq : q < 0) {N : ℕ} (hN : 1 ≤ N) :
    ∑ J ∈ (dyadicPowers (N ^ 2)).filter (N < ·), (J : ℝ) ^ q ≤
      (1 / (1 - (2 : ℝ) ^ q)) * (N : ℝ) ^ q := by
  set k₀ : ℕ := Nat.log 2 N + 1
  set K : ℕ := Nat.log 2 (N ^ 2) + 1
  have h2q_lt1 : (2 : ℝ) ^ q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hq
  have hsub_pos : 0 < 1 - (2 : ℝ) ^ q := sub_pos.mpr h2q_lt1
  have hsub : (dyadicPowers (N ^ 2)).filter (N < ·) ⊆
      (Finset.Ico k₀ K).image (fun k : ℕ ↦ (2 ^ k : ℕ)) := by
    intro J hJ
    rw [Finset.mem_filter, mem_dyadicPowers] at hJ
    obtain ⟨⟨⟨k, rfl⟩, hJN2⟩, hNJ⟩ := hJ
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hk
      push Not at hk
      have hk_le : k ≤ Nat.log 2 N := by omega
      have h1 : 2 ^ k ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) hk_le
      have h2 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
      omega
    · have hN2_ne : N ^ 2 ≠ 0 := by positivity
      exact Nat.lt_succ_of_le ((Nat.le_log_iff_pow_le (by decide) hN2_ne).mpr hJN2)
  have hsum_sub :
      ∑ J ∈ (dyadicPowers (N ^ 2)).filter (N < ·), (J : ℝ) ^ q ≤
        ∑ k ∈ Finset.Ico k₀ K, ((2 ^ k : ℕ) : ℝ) ^ q := by
    calc ∑ J ∈ (dyadicPowers (N ^ 2)).filter (N < ·), (J : ℝ) ^ q
        ≤ ∑ J ∈ (Finset.Ico k₀ K).image (fun k : ℕ ↦ (2 ^ k : ℕ)), (J : ℝ) ^ q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ k ∈ Finset.Ico k₀ K, ((2 ^ k : ℕ) : ℝ) ^ q := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact Nat.pow_right_injective (by decide : 2 ≤ 2) hab
  rcases le_total K k₀ with hle | hlt
  · have hempty : Finset.Ico k₀ K = ∅ := Finset.Ico_eq_empty_of_le hle
    rw [hempty, Finset.sum_empty] at hsum_sub
    exact hsum_sub.trans (by positivity)
  · rw [Finset.sum_Ico_eq_sum_range] at hsum_sub
    have hsplit : ∑ m ∈ Finset.range (K - k₀), ((2 ^ (k₀ + m) : ℕ) : ℝ) ^ q =
        ((2 ^ k₀ : ℕ) : ℝ) ^ q * ∑ m ∈ Finset.range (K - k₀), ((2 : ℝ) ^ q) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      push_cast
      rw [pow_add, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ q) m, ← Real.rpow_mul (by positivity)]
      congr 2
      ring
    have hgeom : ∑ m ∈ Finset.range (K - k₀), ((2 : ℝ) ^ q) ^ m ≤ 1 / (1 - (2 : ℝ) ^ q) := by
      conv_lhs => rw [geom_sum_eq h2q_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      have hpow_nn : 0 ≤ ((2 : ℝ) ^ q) ^ (K - k₀) := by positivity
      exact div_le_div_of_nonneg_right (by linarith) hsub_pos.le
    have hN_lt_k₀ : (N : ℝ) < ((2 ^ k₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have hk₀_le : ((2 ^ k₀ : ℕ) : ℝ) ^ q ≤ (N : ℝ) ^ q :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hN) hN_lt_k₀.le hq.le
    calc ∑ J ∈ (dyadicPowers (N ^ 2)).filter (N < ·), (J : ℝ) ^ q
        ≤ ((2 ^ k₀ : ℕ) : ℝ) ^ q * ∑ m ∈ Finset.range (K - k₀), ((2 : ℝ) ^ q) ^ m := by
          simpa only [hsplit] using hsum_sub
      _ ≤ (N : ℝ) ^ q * (1 / (1 - (2 : ℝ) ^ q)) :=
          mul_le_mul hk₀_le hgeom (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (1 / (1 - (2 : ℝ) ^ q)) * (N : ℝ) ^ q := mul_comm _ _

private lemma sum_dyadicPowers_weight_rpow_le {r : ℝ} (hr1 : 1 / 2 < r) (hr2 : r < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ∑ J ∈ dyadicPowers (N ^ 2),
        ((1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) * (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ)) *
          (J : ℝ) ^ r ≤ C * (N : ℝ) ^ r := by
  have hr_half_pos : 0 < r - 1 / 2 := sub_pos.mpr hr1
  have hr_two_neg : r - 2 < 0 := sub_neg.mpr hr2
  set C₁ : ℝ := Real.sqrt 2 * ((2 : ℝ) ^ (r - 1 / 2) / ((2 : ℝ) ^ (r - 1 / 2) - 1))
  set C₂ : ℝ := Real.sqrt 2 / (1 - (2 : ℝ) ^ (r - 2))
  have h2_pos : 0 < (2 : ℝ) ^ (r - 1 / 2) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two hr_half_pos)
  have h2_neg : 0 < 1 - (2 : ℝ) ^ (r - 2) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hr_two_neg)
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun {N} hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let w : ℕ → ℝ := fun J ↦
    ((1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) * (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ)) * (J : ℝ) ^ r
  have hsplit := (Finset.sum_filter_add_sum_filter_not (dyadicPowers (N ^ 2)) (· ≤ N) w).symm
  have hfilter_eq : (dyadicPowers (N ^ 2)).filter (fun J ↦ ¬ J ≤ N) =
      (dyadicPowers (N ^ 2)).filter (N < ·) := by
    ext J
    simp [not_le]
  have h_le_part : ∑ J ∈ (dyadicPowers (N ^ 2)).filter (· ≤ N), w J ≤ C₁ * (N : ℝ) ^ r := by
    have hsub : (dyadicPowers (N ^ 2)).filter (· ≤ N) ⊆ dyadicPowers N := by
      intro J hJ
      rw [Finset.mem_filter, mem_dyadicPowers] at hJ
      rw [mem_dyadicPowers]
      exact ⟨hJ.1.1, hJ.2⟩
    have hpt : ∀ J ∈ (dyadicPowers (N ^ 2)).filter (· ≤ N),
        w J ≤ Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (J : ℝ) ^ (r - 1 / 2) := by
      intro J hJ
      rw [Finset.mem_filter] at hJ
      have hJ1 : 1 ≤ J := one_le_of_mem_dyadicPowers hJ.1
      have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ1
      have hJN_le : (J : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hJ.2
      have hw1 : (1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) ≤ 1 := by
        rw [zpow_neg, zpow_two, inv_le_one_iff₀]
        right
        have : 0 ≤ (J : ℝ) / (N : ℝ) := by positivity
        nlinarith
      have hw2 : (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ) ≤
          Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (J : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h1_le : 1 ≤ (N : ℝ) / (J : ℝ) := (one_le_div hJ_pos).mpr hJN_le
        have hadd : 1 + (N : ℝ) / (J : ℝ) ≤ 2 * ((N : ℝ) / (J : ℝ)) := by linarith
        calc (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ)
            ≤ (2 * ((N : ℝ) / (J : ℝ))) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hadd (by norm_num)
          _ = (2 : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) * (J : ℝ)⁻¹) ^ (1 / 2 : ℝ) := by
              rw [Real.mul_rpow zero_le_two (by positivity), div_eq_mul_inv (N : ℝ) (J : ℝ)]
          _ = Real.sqrt 2 * ((N : ℝ) ^ (1 / 2 : ℝ) * ((J : ℝ)⁻¹) ^ (1 / 2 : ℝ)) := by
              rw [Real.sqrt_eq_rpow, Real.mul_rpow hN_pos.le (inv_nonneg.mpr hJ_pos.le)]
          _ = Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (J : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.inv_rpow hJ_pos.le, Real.rpow_neg hJ_pos.le]; ring
      calc w J
          = (1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) *
              ((1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ) * (J : ℝ) ^ r) := by dsimp [w]; ring
        _ ≤ 1 * ((Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (J : ℝ) ^ (-(1 / 2 : ℝ))) *
              (J : ℝ) ^ r) :=
            mul_le_mul hw1 (mul_le_mul_of_nonneg_right hw2 (by positivity))
              (by positivity) zero_le_one
        _ = Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ) *
              ((J : ℝ) ^ (-(1 / 2 : ℝ)) * (J : ℝ) ^ r) := by ring
        _ = Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (J : ℝ) ^ (r - 1 / 2) := by
            rw [← Real.rpow_add hJ_pos]
            congr 2
            ring
    calc ∑ J ∈ (dyadicPowers (N ^ 2)).filter (· ≤ N), w J
        ≤ ∑ J ∈ (dyadicPowers (N ^ 2)).filter (· ≤ N),
            Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (J : ℝ) ^ (r - 1 / 2) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ J ∈ dyadicPowers N,
            Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (J : ℝ) ^ (r - 1 / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ) *
            ∑ J ∈ dyadicPowers N, (J : ℝ) ^ (r - 1 / 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt 2 * (N : ℝ) ^ (1 / 2 : ℝ) *
            (((2 : ℝ) ^ (r - 1 / 2) / ((2 : ℝ) ^ (r - 1 / 2) - 1)) * (N : ℝ) ^ (r - 1 / 2)) :=
          mul_le_mul_of_nonneg_left (sum_dyadicPowers_rpow_pos_le hr_half_pos hN) (by positivity)
      _ = C₁ * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (r - 1 / 2)) := by dsimp [C₁]; ring
      _ = C₁ * (N : ℝ) ^ r := by
          rw [← Real.rpow_add hN_pos]
          congr 2
          ring
  have h_gt_part : ∑ J ∈ (dyadicPowers (N ^ 2)).filter (N < ·), w J ≤ C₂ * (N : ℝ) ^ r := by
    have hpt : ∀ J ∈ (dyadicPowers (N ^ 2)).filter (N < ·),
        w J ≤ Real.sqrt 2 * (N : ℝ) ^ 2 * (J : ℝ) ^ (r - 2) := by
      intro J hJ
      rw [Finset.mem_filter] at hJ
      have hJ1 : 1 ≤ J := one_le_of_mem_dyadicPowers hJ.1
      have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ1
      have hNJ_lt : (N : ℝ) < (J : ℝ) := Nat.cast_lt.mpr hJ.2
      have hw1 : (1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) ≤ (N : ℝ) ^ 2 * (J : ℝ) ^ (-2 : ℝ) := by
        have hdiv_pos : 0 < (J : ℝ) / (N : ℝ) := div_pos hJ_pos hN_pos
        have hle : (J : ℝ) / (N : ℝ) ≤ 1 + (J : ℝ) / (N : ℝ) := by linarith
        simp only [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
        calc ((1 + (J : ℝ) / (N : ℝ)) ^ 2)⁻¹
            ≤ (((J : ℝ) / (N : ℝ)) ^ 2)⁻¹ :=
              inv_anti₀ (sq_pos_of_pos hdiv_pos) (pow_le_pow_left₀ hdiv_pos.le hle 2)
          _ = (N : ℝ) ^ 2 * ((J : ℝ) ^ 2)⁻¹ := by
              rw [div_pow, inv_div, div_eq_mul_inv]
          _ = (N : ℝ) ^ 2 * (J : ℝ) ^ (-2 : ℝ) := by
              rw [Real.rpow_neg hJ_pos.le, Real.rpow_two]
      have hw2 : (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 := by
        have hle1 : (N : ℝ) / (J : ℝ) ≤ 1 := (div_le_one hJ_pos).mpr hNJ_lt.le
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      calc w J
          ≤ ((N : ℝ) ^ 2 * (J : ℝ) ^ (-2 : ℝ) * Real.sqrt 2) * (J : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hw1 hw2 (by positivity) (by positivity)) (by positivity)
        _ = Real.sqrt 2 * (N : ℝ) ^ 2 * ((J : ℝ) ^ (-2 : ℝ) * (J : ℝ) ^ r) := by ring
        _ = Real.sqrt 2 * (N : ℝ) ^ 2 * (J : ℝ) ^ (r - 2) := by
            rw [← Real.rpow_add hJ_pos]
            congr 2
            ring
    calc ∑ J ∈ (dyadicPowers (N ^ 2)).filter (N < ·), w J
        ≤ ∑ J ∈ (dyadicPowers (N ^ 2)).filter (N < ·),
            Real.sqrt 2 * (N : ℝ) ^ 2 * (J : ℝ) ^ (r - 2) := Finset.sum_le_sum hpt
      _ = Real.sqrt 2 * (N : ℝ) ^ 2 *
            ∑ J ∈ (dyadicPowers (N ^ 2)).filter (N < ·), (J : ℝ) ^ (r - 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt 2 * (N : ℝ) ^ 2 *
            ((1 / (1 - (2 : ℝ) ^ (r - 2))) * (N : ℝ) ^ (r - 2)) :=
          mul_le_mul_of_nonneg_left (sum_dyadicPowers_tail_rpow_neg_le hr_two_neg hN)
            (by positivity)
      _ = C₂ * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (r - 2)) := by
          dsimp [C₂]; rw [Real.rpow_two]; ring
      _ = C₂ * (N : ℝ) ^ r := by
          rw [← Real.rpow_add hN_pos]
          congr 2
          ring
  calc ∑ J ∈ dyadicPowers (N ^ 2), w J
      = ∑ J ∈ (dyadicPowers (N ^ 2)).filter (· ≤ N), w J +
          ∑ J ∈ (dyadicPowers (N ^ 2)).filter (N < ·), w J := by
        rw [hsplit, hfilter_eq]
    _ ≤ C₁ * (N : ℝ) ^ r + C₂ * (N : ℝ) ^ r := add_le_add h_le_part h_gt_part
    _ = (C₁ + C₂) * (N : ℝ) ^ r := by ring

/-! ### Proposition 3.1: Localized Mellin analytic reduction -/

private lemma exists_sqrt_setIntegral_truncFreqErrorSum_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      Real.sqrt (∫ α in Set.Icc a b, ‖truncFreqErrorSum g N α‖ ^ 2) ≤
        C * ((N : ℝ) ^ (-(7 / 6 : ℝ)) *
          Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
          (N : ℝ) ^ (-1 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) := by
  have hg_int : MeasureTheory.Integrable g :=
    hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp
  obtain ⟨C_M, hC_M_pos, hM⟩ := exists_sqrt_setIntegral_norm_sq_dyadicBlockSum_le a b ha hab hg_int
  obtain ⟨C_D, hC_D_pos, hD⟩ := exists_norm_freqDirichletSum_le ha hab hg_smooth hg_supp
  obtain ⟨C_Z, hC_Z_pos, hZ⟩ := exists_setIntegral_norm_sq_gapDirichletSum_le ha hab
  obtain ⟨C_J1, hC_J1_pos, hJ1⟩ :=
    sum_dyadicPowers_weight_rpow_le (r := 2 / 3) (by norm_num) (by norm_num)
  obtain ⟨C_J2, hC_J2_pos, hJ2⟩ :=
    sum_dyadicPowers_weight_rpow_le (r := 5 / 6) (by norm_num) (by norm_num)
  let C_H1 : ℝ := (2 : ℝ) ^ (1 / 6 : ℝ) / ((2 : ℝ) ^ (1 / 6 : ℝ) - 1)
  let C_H2 : ℝ := 1 / (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))
  have hC_H1_pos : 0 < C_H1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (1 / 6 : ℝ) := Real.one_lt_rpow one_lt_two (by norm_num)
    exact div_pos (by positivity) (sub_pos.mpr this)
  have hC_H2_pos : 0 < C_H2 := by
    have : (2 : ℝ) ^ (-(1 / 6 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    exact div_pos one_pos (sub_pos.mpr this)
  let K_blk : ℝ := C_M * (C_D * Real.sqrt C_Z + 1)
  have hK_blk_pos : 0 < K_blk := by positivity
  let C : ℝ := max (4 * K_blk * (C_J1 * C_H1 + C_J2 * C_H2)) (72 * K_blk)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun N hN2 ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hblock : ∀ H ∈ dyadicPowers N, ∀ J ∈ dyadicPowers (N ^ 2),
      Real.sqrt (∫ α in Set.Icc a b, ‖dyadicBlockSum g N H J α‖ ^ 2) ≤
        K_blk * (((1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) *
            (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ)) *
          ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) +
            (J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ))) *
          Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) + (N : ℝ)) := by
    intro H hH J hJ
    have hH1 : 1 ≤ H := one_le_of_mem_dyadicPowers hH
    have hHN : H ≤ N := le_of_mem_dyadicPowers hH
    have hJ1 : 1 ≤ J := one_le_of_mem_dyadicPowers hJ
    have hJN2 : J ≤ N ^ 2 := le_of_mem_dyadicPowers hJ
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
    have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ1
    set T_JH : Set ℝ :=
      Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2) (64 * Real.pi * b * (J : ℝ) * (H : ℝ))
    set A_D : ℝ := C_D * ((1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) *
      ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) +
        (J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ))))
    have hA_D_nn : 0 ≤ A_D := by positivity
    have hDZ_pt : ∀ t ∈ T_JH, ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2 ≤
        A_D ^ 2 * ‖gapDirichletSum N H t‖ ^ 2 := by
      intro t ht
      have htD := hD N H J hN2 hH1 hHN hJ1 hJN2 t ht
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) htD 2) (sq_nonneg _)
    have hDZ_int : MeasureTheory.IntegrableOn
        (fun t ↦ ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2) T_JH :=
      (((continuous_freqDirichletSum g N J).mul
        (continuous_gapDirichletSum N H)).norm.pow 2).continuousOn.integrableOn_Icc
    have hZ_int : MeasureTheory.IntegrableOn
        (fun t ↦ A_D ^ 2 * ‖gapDirichletSum N H t‖ ^ 2) T_JH :=
      (((continuous_gapDirichletSum N H).norm.pow 2).const_mul _).continuousOn.integrableOn_Icc
    have hI_DZ_le : Real.sqrt (∫ t in T_JH,
        ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2) ≤
        A_D * Real.sqrt (∫ t in T_JH, ‖gapDirichletSum N H t‖ ^ 2) := by
      have hmono := MeasureTheory.setIntegral_mono_on hDZ_int hZ_int measurableSet_Icc hDZ_pt
      rw [MeasureTheory.integral_const_mul] at hmono
      calc Real.sqrt (∫ t in T_JH, ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2)
          ≤ Real.sqrt (A_D ^ 2 * ∫ t in T_JH, ‖gapDirichletSum N H t‖ ^ 2) :=
            Real.sqrt_le_sqrt hmono
        _ = Real.sqrt (A_D ^ 2) * Real.sqrt (∫ t in T_JH, ‖gapDirichletSum N H t‖ ^ 2) :=
            Real.sqrt_mul (sq_nonneg _) _
        _ = A_D * Real.sqrt (∫ t in T_JH, ‖gapDirichletSum N H t‖ ^ 2) := by
            rw [Real.sqrt_sq hA_D_nn]
    have hZ_bd := hZ N H J hN2 hH1 hHN hJ1 hJN2
    have hI_Z_le : ((J : ℝ) * (H : ℝ)) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (∫ t in T_JH, ‖gapDirichletSum N H t‖ ^ 2) ≤
        Real.sqrt C_Z * (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ) *
          Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) := by
      have hsqrt_Z : Real.sqrt (∫ t in T_JH, ‖gapDirichletSum N H t‖ ^ 2) ≤
          Real.sqrt C_Z * Real.sqrt ((H : ℝ) * ((J : ℝ) + (N : ℝ))) *
            Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) := by
        calc Real.sqrt (∫ t in T_JH, ‖gapDirichletSum N H t‖ ^ 2)
            ≤ Real.sqrt (C_Z * ((H : ℝ) * ((J : ℝ) + (N : ℝ))) *
                ((approxEnergySet N (2 / (N : ℝ))).card : ℝ)) := by
              refine Real.sqrt_le_sqrt ?_
              simpa only [T_JH, mul_assoc] using hZ_bd
          _ = Real.sqrt C_Z * Real.sqrt ((H : ℝ) * ((J : ℝ) + (N : ℝ))) *
                Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC_Z_pos.le]
      have hJH_cancel : ((J : ℝ) * (H : ℝ)) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt ((H : ℝ) * ((J : ℝ) + (N : ℝ))) =
          (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [hJ_pos.ne', hH_pos.ne']
      calc ((J : ℝ) * (H : ℝ)) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (∫ t in T_JH, ‖gapDirichletSum N H t‖ ^ 2)
          ≤ ((J : ℝ) * (H : ℝ)) ^ (-(1 / 2 : ℝ)) *
              (Real.sqrt C_Z * Real.sqrt ((H : ℝ) * ((J : ℝ) + (N : ℝ))) *
                Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_Z (by positivity)
        _ = Real.sqrt C_Z * (((J : ℝ) * (H : ℝ)) ^ (-(1 / 2 : ℝ)) *
              Real.sqrt ((H : ℝ) * ((J : ℝ) + (N : ℝ)))) *
              Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) := by ring
        _ = Real.sqrt C_Z * (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ) *
              Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) := by rw [hJH_cancel]
    have hM_bd := hM N H J hN1 hH1 hJ1
    have hcomb : ((J : ℝ) * (H : ℝ)) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (∫ t in T_JH, ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2) ≤
        (C_D * Real.sqrt C_Z) * (((1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) *
            (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ)) *
          ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) +
            (J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ))) *
          Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ)) := by
      calc ((J : ℝ) * (H : ℝ)) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (∫ t in T_JH, ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2)
          ≤ ((J : ℝ) * (H : ℝ)) ^ (-(1 / 2 : ℝ)) *
              (A_D * Real.sqrt (∫ t in T_JH, ‖gapDirichletSum N H t‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hI_DZ_le (by positivity)
        _ = A_D * (((J : ℝ) * (H : ℝ)) ^ (-(1 / 2 : ℝ)) *
              Real.sqrt (∫ t in T_JH, ‖gapDirichletSum N H t‖ ^ 2)) := by ring
        _ ≤ A_D * (Real.sqrt C_Z * (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ) *
              Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hI_Z_le hA_D_nn
        _ = (C_D * Real.sqrt C_Z) * (((1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) *
              (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ)) *
            ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) +
              (J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ))) *
            Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ)) := by dsimp [A_D]; ring
    have hC_M_le1 : C_M ≤ K_blk := by
      dsimp [K_blk]
      have h1 : 1 ≤ C_D * Real.sqrt C_Z + 1 := by
        linarith [mul_nonneg hC_D_pos.le (Real.sqrt_nonneg C_Z)]
      nlinarith
    have hC_M_le2 : C_M * (C_D * Real.sqrt C_Z) ≤ K_blk := by
      dsimp [K_blk]
      nlinarith
    calc Real.sqrt (∫ α in Set.Icc a b, ‖dyadicBlockSum g N H J α‖ ^ 2)
        ≤ C_M * (((J : ℝ) * (H : ℝ)) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (∫ t in T_JH,
              ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2) + (N : ℝ)) := hM_bd
      _ ≤ C_M * ((C_D * Real.sqrt C_Z) * (((1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) *
              (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ)) *
            ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) +
              (J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ))) *
            Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ)) + (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hcomb le_rfl) hC_M_pos.le
      _ = (C_M * (C_D * Real.sqrt C_Z)) * (((1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) *
              (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ)) *
            ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) +
              (J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ))) *
            Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ)) + C_M * (N : ℝ) := by ring
      _ ≤ K_blk * (((1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) *
              (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ)) *
            ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) +
              (J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ))) *
            Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ)) + K_blk * (N : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right hC_M_le2 (by positivity))
            (mul_le_mul_of_nonneg_right hC_M_le1 (Nat.cast_nonneg N))
      _ = K_blk * (((1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) *
              (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ)) *
            ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) +
              (J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ))) *
            Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) + (N : ℝ)) := by ring
  let W : ℕ → ℝ := fun J ↦
    (1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) * (1 + (N : ℝ) / (J : ℝ)) ^ (1 / 2 : ℝ)
  have hsum_H1 : ∑ H ∈ dyadicPowers N, (H : ℝ) ^ (1 / 6 : ℝ) ≤ C_H1 * (N : ℝ) ^ (1 / 6 : ℝ) :=
    sum_dyadicPowers_rpow_pos_le (r := 1 / 6) (by norm_num) hN1
  have hsum_H2 : ∑ H ∈ dyadicPowers N, (H : ℝ) ^ (-(1 / 6 : ℝ)) ≤ C_H2 :=
    sum_dyadicPowers_rpow_neg_le (r := -(1 / 6)) (by norm_num) N
  have hsum_J1 : ∑ J ∈ dyadicPowers (N ^ 2), W J * (J : ℝ) ^ (2 / 3 : ℝ) ≤
      C_J1 * (N : ℝ) ^ (2 / 3 : ℝ) := hJ1 hN1
  have hsum_J2 : ∑ J ∈ dyadicPowers (N ^ 2), W J * (J : ℝ) ^ (5 / 6 : ℝ) ≤
      C_J2 * (N : ℝ) ^ (5 / 6 : ℝ) := hJ2 hN1
  have hcard_N : ((dyadicPowers N).card : ℝ) ≤ 3 * Real.log (2 * (N : ℝ)) :=
    card_dyadicPowers_le_three_mul_log hN1
  have hcard_N2 : ((dyadicPowers (N ^ 2)).card : ℝ) ≤ 6 * Real.log (2 * (N : ℝ)) := by
    have hN2_pos : 1 ≤ N ^ 2 := by nlinarith
    have h1 := card_dyadicPowers_le_three_mul_log hN2_pos
    have hlog_le : Real.log (2 * ((N ^ 2 : ℕ) : ℝ)) ≤ 2 * Real.log (2 * (N : ℝ)) := by
      have harg_le : 2 * ((N ^ 2 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ 2 := by
        push_cast; nlinarith
      calc Real.log (2 * ((N ^ 2 : ℕ) : ℝ))
          ≤ Real.log ((2 * (N : ℝ)) ^ 2) := Real.log_le_log (by positivity) harg_le
        _ = 2 * Real.log (2 * (N : ℝ)) := by rw [Real.log_pow]; norm_num
    linarith
  have hN_sum : ∑ _H ∈ dyadicPowers N, ∑ _J ∈ dyadicPowers (N ^ 2), (N : ℝ) ≤
      18 * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
    calc ((dyadicPowers N).card : ℝ) * (((dyadicPowers (N ^ 2)).card : ℝ) * (N : ℝ))
        ≤ (3 * Real.log (2 * (N : ℝ))) * ((6 * Real.log (2 * (N : ℝ))) * (N : ℝ)) :=
          mul_le_mul hcard_N (mul_le_mul_of_nonneg_right hcard_N2 hN_pos.le)
            (by positivity) (by positivity)
      _ = 18 * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by ring
  have hdbl_sum : ∑ p ∈ dyadicPowers N ×ˢ dyadicPowers (N ^ 2),
      Real.sqrt (∫ α in Set.Icc a b, ‖dyadicBlockSum g N p.1 p.2 α‖ ^ 2) ≤
      K_blk * (C_J1 * C_H1 + C_J2 * C_H2) * (N : ℝ) ^ (5 / 6 : ℝ) *
        Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
      18 * K_blk * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by
    rw [Finset.sum_product]
    set S_E : ℝ := Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ)
    have hS_E_nn : 0 ≤ S_E := Real.sqrt_nonneg _
    have h1 : ∑ H ∈ dyadicPowers N, ∑ J ∈ dyadicPowers (N ^ 2),
          Real.sqrt (∫ α in Set.Icc a b, ‖dyadicBlockSum g N H J α‖ ^ 2) ≤
        ∑ H ∈ dyadicPowers N, ∑ J ∈ dyadicPowers (N ^ 2),
          K_blk * (W J * ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) +
            (J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ))) * S_E + (N : ℝ)) :=
      Finset.sum_le_sum fun H hH ↦ Finset.sum_le_sum fun J hJ ↦ hblock H hH J hJ
    have h_alg :
        ∑ H ∈ dyadicPowers N, ∑ J ∈ dyadicPowers (N ^ 2),
          K_blk * (W J * ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) +
            (J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ))) * S_E + (N : ℝ)) =
        K_blk * S_E *
            ((∑ J ∈ dyadicPowers (N ^ 2), W J * (J : ℝ) ^ (2 / 3 : ℝ)) *
              (∑ H ∈ dyadicPowers N, (H : ℝ) ^ (1 / 6 : ℝ)) +
            (∑ J ∈ dyadicPowers (N ^ 2), W J * (J : ℝ) ^ (5 / 6 : ℝ)) *
              (∑ H ∈ dyadicPowers N, (H : ℝ) ^ (-(1 / 6 : ℝ)))) +
          K_blk * ∑ _H ∈ dyadicPowers N, ∑ _J ∈ dyadicPowers (N ^ 2), (N : ℝ) := by
      have h_inner : ∀ H ∈ dyadicPowers N,
          ∑ J ∈ dyadicPowers (N ^ 2),
            K_blk * (W J * ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) +
              (J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ))) * S_E + (N : ℝ)) =
          K_blk * S_E * ((∑ J ∈ dyadicPowers (N ^ 2), W J * (J : ℝ) ^ (2 / 3 : ℝ)) *
              (H : ℝ) ^ (1 / 6 : ℝ) +
            (∑ J ∈ dyadicPowers (N ^ 2), W J * (J : ℝ) ^ (5 / 6 : ℝ)) *
              (H : ℝ) ^ (-(1 / 6 : ℝ))) +
          K_blk * ∑ _J ∈ dyadicPowers (N ^ 2), (N : ℝ) := by
        intro H _
        have hterm_eq : ∀ J : ℕ,
            K_blk * (W J * ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) +
              (J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ))) * S_E + (N : ℝ)) =
            ((K_blk * S_E * (H : ℝ) ^ (1 / 6 : ℝ)) * (W J * (J : ℝ) ^ (2 / 3 : ℝ)) +
              (K_blk * S_E * (H : ℝ) ^ (-(1 / 6 : ℝ))) * (W J * (J : ℝ) ^ (5 / 6 : ℝ))) +
              K_blk * (N : ℝ) :=
          fun J ↦ by ring
        simp_rw [hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [Finset.sum_congr rfl h_inner, Finset.sum_add_distrib]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h_N56 : (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) = (N : ℝ) ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_add hN_pos]
      norm_num
    have h_prod1 : (∑ J ∈ dyadicPowers (N ^ 2), W J * (J : ℝ) ^ (2 / 3 : ℝ)) *
        (∑ H ∈ dyadicPowers N, (H : ℝ) ^ (1 / 6 : ℝ)) ≤
        (C_J1 * C_H1) * (N : ℝ) ^ (5 / 6 : ℝ) := by
      calc (∑ J ∈ dyadicPowers (N ^ 2), W J * (J : ℝ) ^ (2 / 3 : ℝ)) *
            (∑ H ∈ dyadicPowers N, (H : ℝ) ^ (1 / 6 : ℝ))
          ≤ (C_J1 * (N : ℝ) ^ (2 / 3 : ℝ)) * (C_H1 * (N : ℝ) ^ (1 / 6 : ℝ)) :=
            mul_le_mul hsum_J1 hsum_H1 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = (C_J1 * C_H1) * ((N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ)) := by ring
        _ = (C_J1 * C_H1) * (N : ℝ) ^ (5 / 6 : ℝ) := by rw [h_N56]
    have h_prod2 : (∑ J ∈ dyadicPowers (N ^ 2), W J * (J : ℝ) ^ (5 / 6 : ℝ)) *
        (∑ H ∈ dyadicPowers N, (H : ℝ) ^ (-(1 / 6 : ℝ))) ≤
        (C_J2 * C_H2) * (N : ℝ) ^ (5 / 6 : ℝ) :=
      (mul_le_mul hsum_J2 hsum_H2 (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (by positivity)).trans_eq (by ring)
    calc ∑ H ∈ dyadicPowers N, ∑ J ∈ dyadicPowers (N ^ 2),
          Real.sqrt (∫ α in Set.Icc a b, ‖dyadicBlockSum g N H J α‖ ^ 2)
        ≤ K_blk * S_E *
            ((∑ J ∈ dyadicPowers (N ^ 2), W J * (J : ℝ) ^ (2 / 3 : ℝ)) *
              (∑ H ∈ dyadicPowers N, (H : ℝ) ^ (1 / 6 : ℝ)) +
            (∑ J ∈ dyadicPowers (N ^ 2), W J * (J : ℝ) ^ (5 / 6 : ℝ)) *
              (∑ H ∈ dyadicPowers N, (H : ℝ) ^ (-(1 / 6 : ℝ)))) +
          K_blk * ∑ _H ∈ dyadicPowers N, ∑ _J ∈ dyadicPowers (N ^ 2), (N : ℝ) :=
          h1.trans_eq h_alg
      _ ≤ K_blk * S_E * ((C_J1 * C_H1) * (N : ℝ) ^ (5 / 6 : ℝ) +
            (C_J2 * C_H2) * (N : ℝ) ^ (5 / 6 : ℝ)) +
          K_blk * (18 * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (add_le_add h_prod1 h_prod2) (by positivity))
            (mul_le_mul_of_nonneg_left hN_sum hK_blk_pos.le)
      _ = K_blk * (C_J1 * C_H1 + C_J2 * C_H2) * (N : ℝ) ^ (5 / 6 : ℝ) * S_E +
            18 * K_blk * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by ring
  have hE_eq : ∀ α : ℝ, truncFreqErrorSum g N α =
      (4 / ((N : ℝ) ^ 2) : ℂ) *
        ∑ p ∈ dyadicPowers N ×ˢ dyadicPowers (N ^ 2), dyadicBlockSum g N p.1 p.2 α := by
    intro α
    rw [truncFreqErrorSum_eq_sum_dyadicBlockSum g hN1 α, Finset.sum_product]
  have hE_pull : Real.sqrt (∫ α in Set.Icc a b, ‖truncFreqErrorSum g N α‖ ^ 2) =
      (4 / ((N : ℝ) ^ 2)) * Real.sqrt (∫ α in Set.Icc a b,
        ‖∑ p ∈ dyadicPowers N ×ˢ dyadicPowers (N ^ 2), dyadicBlockSum g N p.1 p.2 α‖ ^ 2) := by
    have hfn : (fun α : ℝ ↦ ‖truncFreqErrorSum g N α‖ ^ 2) = fun α : ℝ ↦
        (4 / ((N : ℝ) ^ 2)) ^ 2 *
          ‖∑ p ∈ dyadicPowers N ×ˢ dyadicPowers (N ^ 2), dyadicBlockSum g N p.1 p.2 α‖ ^ 2 := by
      ext α
      rw [hE_eq α, norm_mul, mul_pow]
      congr 1
      rw [show (4 / ((N : ℝ) ^ 2) : ℂ) = ((4 / ((N : ℝ) ^ 2) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hfn, MeasureTheory.integral_const_mul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
  have hmink := sqrt_setIntegral_norm_sq_sum_le a b (dyadicPowers N ×ˢ dyadicPowers (N ^ 2))
    (fun p α ↦ dyadicBlockSum g N p.1 p.2 α) fun p _ ↦ continuous_dyadicBlockSum g N p.1 p.2
  have h_pow_76 : (4 / ((N : ℝ) ^ 2)) * (N : ℝ) ^ (5 / 6 : ℝ) = 4 * (N : ℝ) ^ (-(7 / 6 : ℝ)) := by
    have h1 : ((N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hN_pos.le, Real.rpow_two]
    calc (4 / ((N : ℝ) ^ 2)) * (N : ℝ) ^ (5 / 6 : ℝ)
        = 4 * (((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ (5 / 6 : ℝ)) := by ring
      _ = 4 * ((N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ)) := by rw [h1]
      _ = 4 * (N : ℝ) ^ (-(7 / 6 : ℝ)) := by
          rw [← Real.rpow_add hN_pos]
          congr 2
          norm_num
  have h_pow_1 : (4 / ((N : ℝ) ^ 2)) * (N : ℝ) = 4 * (N : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    field_simp [hN_pos.ne']
  have hK_le1 : 4 * K_blk * (C_J1 * C_H1 + C_J2 * C_H2) ≤ C := le_max_left _ _
  have hK_le2 : 72 * K_blk ≤ C := le_max_right _ _
  calc Real.sqrt (∫ α in Set.Icc a b, ‖truncFreqErrorSum g N α‖ ^ 2)
      ≤ (4 / ((N : ℝ) ^ 2)) * ∑ p ∈ dyadicPowers N ×ˢ dyadicPowers (N ^ 2),
          Real.sqrt (∫ α in Set.Icc a b, ‖dyadicBlockSum g N p.1 p.2 α‖ ^ 2) := by
        rw [hE_pull]
        exact mul_le_mul_of_nonneg_left hmink (by positivity)
    _ ≤ (4 / ((N : ℝ) ^ 2)) * (K_blk * (C_J1 * C_H1 + C_J2 * C_H2) * (N : ℝ) ^ (5 / 6 : ℝ) *
          Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
          18 * K_blk * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hdbl_sum (by positivity)
    _ = K_blk * (C_J1 * C_H1 + C_J2 * C_H2) * ((4 / ((N : ℝ) ^ 2)) * (N : ℝ) ^ (5 / 6 : ℝ)) *
          Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
        18 * K_blk * ((4 / ((N : ℝ) ^ 2)) * (N : ℝ)) * Real.log (2 * (N : ℝ)) ^ 2 := by ring
    _ = (4 * K_blk * (C_J1 * C_H1 + C_J2 * C_H2)) * ((N : ℝ) ^ (-(7 / 6 : ℝ)) *
          Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ)) +
        (72 * K_blk) * ((N : ℝ) ^ (-1 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) := by
        rw [h_pow_76, h_pow_1]; ring
    _ ≤ C * ((N : ℝ) ^ (-(7 / 6 : ℝ)) *
          Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ)) +
        C * ((N : ℝ) ^ (-1 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_right hK_le1 (by positivity))
          (mul_le_mul_of_nonneg_right hK_le2 (by positivity))
    _ = C * ((N : ℝ) ^ (-(7 / 6 : ℝ)) *
          Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
          (N : ℝ) ^ (-1 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) := by ring

private lemma one_le_log_two_mul {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ Real.log (2 * (N : ℝ)) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have h4_le : (4 : ℝ) ≤ 2 * (N : ℝ) := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  calc (1 : ℝ) = 2 * (1 / 2 : ℝ) := by norm_num
    _ ≤ 2 * Real.log 2 := by linarith
    _ = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
    _ ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by norm_num) (by linarith)

/-- **Localized Mellin analytic reduction**: for every compact interval
$I = [a, b] \subset (0, \infty)$ and every real-valued even $g \in C_c^\infty(\mathbb{R})$, there
exists $C > 0$ such that for all integers $N \ge 2$,
$$\int_a^b \left|R_N(g; \alpha) - \int_{\mathbb{R}} g(u)\,du\right|^2 d\alpha \le
  C \left(N^{-7/3}\,\#\mathcal{E}_N(2/N) + N^{-2}\log^4(2N)\right).$$ -/
theorem exists_mean_square_smoothPairCorrelation_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_even : Function.Even g) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∫ α in Set.Icc a b,
        |Real.smoothPairCorrelation (fun n ↦ α * seqNAddLog n) g N - (∫ u : ℝ, g u)| ^ 2 ≤
        C * ((N : ℝ) ^ (-(7 / 3 : ℝ)) * ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
          (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4) := by
  obtain ⟨C_E, hC_E_pos, hE⟩ :=
    exists_sqrt_setIntegral_truncFreqErrorSum_le a b ha hab hg_smooth hg_supp
  obtain ⟨C_t, hC_t_nn, ht⟩ :=
    Real.exists_abs_smoothPairCorrelation_sub_re_trunc_le hg_smooth hg_supp hg_even
  let M_cent : ℝ := |∫ u : ℝ, g u| + C_t
  have hM_cent_nn : 0 ≤ M_cent := add_nonneg (abs_nonneg _) hC_t_nn
  let C : ℝ := 4 * C_E ^ 2 + 2 * (b - a) * M_cent ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun N hN2 ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hlog1 : 1 ≤ Real.log (2 * (N : ℝ)) := one_le_log_two_mul hN2
  have hlog4 : 1 ≤ Real.log (2 * (N : ℝ)) ^ 4 := one_le_pow₀ hlog1
  have h_pt : ∀ α : ℝ,
      |Real.smoothPairCorrelation (fun n ↦ α * seqNAddLog n) g N - (∫ u : ℝ, g u)| ^ 2 ≤
        2 * ‖truncFreqErrorSum g N α‖ ^ 2 + 2 * M_cent ^ 2 * (N : ℝ) ^ (-2 : ℝ) := by
    intro α
    have hcent := ht N hN1 (fun n ↦ α * seqNAddLog n)
    have hre_eq : ((4 / ((N : ℝ) ^ 2) : ℂ) *
        ∑ j ∈ Finset.Icc 1 (N ^ 2),
          (∫ u : ℝ, (g u : ℂ) * CircleMethod.stdExp (-(j : ℝ) / (N : ℝ) * u)) *
            ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N),
              CircleMethod.stdExp ((j : ℝ) *
                (α * seqNAddLog (p.1 + p.2) - α * seqNAddLog p.1))).re =
        (truncFreqErrorSum g N α).re := by
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hf_eq : (∫ u : ℝ, (g u : ℂ) * CircleMethod.stdExp (-(j : ℝ) / (N : ℝ) * u)) =
          fourierReal g ((j : ℝ) / (N : ℝ)) := by
        rw [fourierReal_def]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        rw [neg_div]
      rw [hf_eq]
      congr 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp hp).1).1).1
      rw [gapNAddLog_natCast_eq_sub hp1 p.2]
      congr 1
      ring
    rw [hre_eq] at hcent
    have h1 : |Real.smoothPairCorrelation (fun n ↦ α * seqNAddLog n) g N - (∫ u : ℝ, g u)| ≤
        |((truncFreqErrorSum g N α).re - (∫ u : ℝ, g u) / (N : ℝ))| + C_t / (N : ℝ) ^ 2 := by
      have := abs_add_le (Real.smoothPairCorrelation (fun n ↦ α * seqNAddLog n) g N -
        (∫ u : ℝ, g u) - ((truncFreqErrorSum g N α).re - (∫ u : ℝ, g u) / (N : ℝ)))
        ((truncFreqErrorSum g N α).re - (∫ u : ℝ, g u) / (N : ℝ))
      rw [sub_add_cancel] at this
      linarith
    have h2 : |((truncFreqErrorSum g N α).re - (∫ u : ℝ, g u) / (N : ℝ))| ≤
        ‖truncFreqErrorSum g N α‖ + |∫ u : ℝ, g u| / (N : ℝ) := by
      calc |((truncFreqErrorSum g N α).re - (∫ u : ℝ, g u) / (N : ℝ))|
          ≤ |(truncFreqErrorSum g N α).re| + |(∫ u : ℝ, g u) / (N : ℝ)| := abs_sub _ _
        _ ≤ ‖truncFreqErrorSum g N α‖ + |∫ u : ℝ, g u| / (N : ℝ) := by
            rw [abs_div, abs_of_pos hN_pos]
            exact add_le_add (Complex.abs_re_le_norm _) le_rfl
    have hCt_le : C_t / (N : ℝ) ^ 2 ≤ C_t / (N : ℝ) := by
      have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left hC_t_nn hN_pos hN_le_sq
    have hsum : |Real.smoothPairCorrelation (fun n ↦ α * seqNAddLog n) g N - (∫ u : ℝ, g u)| ≤
        ‖truncFreqErrorSum g N α‖ + M_cent / (N : ℝ) := by
      have hM_eq : |∫ u : ℝ, g u| / (N : ℝ) + C_t / (N : ℝ) = M_cent / (N : ℝ) := by
        dsimp [M_cent]; ring
      linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsum 2
    have hquad : (‖truncFreqErrorSum g N α‖ + M_cent / (N : ℝ)) ^ 2 ≤
        2 * ‖truncFreqErrorSum g N α‖ ^ 2 + 2 * (M_cent / (N : ℝ)) ^ 2 := by
      have : 0 ≤ (‖truncFreqErrorSum g N α‖ - M_cent / (N : ℝ)) ^ 2 := sq_nonneg _
      linarith
    have h_rpow : (M_cent / (N : ℝ)) ^ 2 = M_cent ^ 2 * (N : ℝ) ^ (-2 : ℝ) := by
      rw [div_pow, div_eq_mul_inv, Real.rpow_neg hN_pos.le, Real.rpow_two]
    linarith [hsq.trans hquad, h_rpow]
  have h_lhs_int : MeasureTheory.IntegrableOn
      (fun α : ℝ ↦
        |Real.smoothPairCorrelation (fun n ↦ α * seqNAddLog n) g N - (∫ u : ℝ, g u)| ^ 2)
      (Set.Icc a b) :=
    Real.integrableOn_sq_smoothPairCorrelation_dilate_sub seqNAddLog hg_supp hg_smooth.continuous
      N (∫ u : ℝ, g u) a b
  have hEnorm_int : MeasureTheory.IntegrableOn
      (fun α : ℝ ↦ ‖truncFreqErrorSum g N α‖ ^ 2) (Set.Icc a b) :=
    ((continuous_truncFreqErrorSum g N).norm.pow 2).continuousOn.integrableOn_Icc
  have h_rhs_int : MeasureTheory.IntegrableOn
      (fun α : ℝ ↦ 2 * ‖truncFreqErrorSum g N α‖ ^ 2 + 2 * M_cent ^ 2 * (N : ℝ) ^ (-2 : ℝ))
      (Set.Icc a b) :=
    (hEnorm_int.const_mul 2).add (MeasureTheory.integrableOn_const (by simp))
  have h_mono : ∫ α in Set.Icc a b,
        |Real.smoothPairCorrelation (fun n ↦ α * seqNAddLog n) g N - (∫ u : ℝ, g u)| ^ 2 ≤
      2 * (∫ α in Set.Icc a b, ‖truncFreqErrorSum g N α‖ ^ 2) +
        (b - a) * (2 * M_cent ^ 2 * (N : ℝ) ^ (-2 : ℝ)) := by
    calc ∫ α in Set.Icc a b,
          |Real.smoothPairCorrelation (fun n ↦ α * seqNAddLog n) g N - (∫ u : ℝ, g u)| ^ 2
        ≤ ∫ α in Set.Icc a b,
            (2 * ‖truncFreqErrorSum g N α‖ ^ 2 + 2 * M_cent ^ 2 * (N : ℝ) ^ (-2 : ℝ)) :=
          MeasureTheory.setIntegral_mono_on h_lhs_int h_rhs_int measurableSet_Icc
            fun α _ ↦ h_pt α
      _ = (∫ α in Set.Icc a b, 2 * ‖truncFreqErrorSum g N α‖ ^ 2) +
            ∫ _α in Set.Icc a b, 2 * M_cent ^ 2 * (N : ℝ) ^ (-2 : ℝ) :=
          MeasureTheory.integral_add (hEnorm_int.const_mul 2)
            (MeasureTheory.integrableOn_const (by simp))
      _ = 2 * (∫ α in Set.Icc a b, ‖truncFreqErrorSum g N α‖ ^ 2) +
            (b - a) * (2 * M_cent ^ 2 * (N : ℝ) ^ (-2 : ℝ)) := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const,
            Real.volume_real_Icc_of_le hab, smul_eq_mul]
  have hE_sq : ∫ α in Set.Icc a b, ‖truncFreqErrorSum g N α‖ ^ 2 ≤
      2 * C_E ^ 2 * ((N : ℝ) ^ (-(7 / 3 : ℝ)) * ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
        (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4) := by
    have hI_nn : 0 ≤ ∫ α in Set.Icc a b, ‖truncFreqErrorSum g N α‖ ^ 2 :=
      MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hsq1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hE N hN2) 2
    rw [Real.sq_sqrt hI_nn] at hsq1
    set A₁ : ℝ := (N : ℝ) ^ (-(7 / 6 : ℝ)) *
      Real.sqrt ((approxEnergySet N (2 / (N : ℝ))).card : ℝ)
    set A₂ : ℝ := (N : ℝ) ^ (-1 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2
    have hquad : (C_E * (A₁ + A₂)) ^ 2 ≤ 2 * C_E ^ 2 * (A₁ ^ 2 + A₂ ^ 2) := by
      have : 0 ≤ (A₁ - A₂) ^ 2 := sq_nonneg _
      have h1 : (A₁ + A₂) ^ 2 ≤ 2 * (A₁ ^ 2 + A₂ ^ 2) := by linarith
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg C_E)).trans_eq (by ring)
    have hA₁_sq : A₁ ^ 2 =
        (N : ℝ) ^ (-(7 / 3 : ℝ)) * ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) := by
      dsimp [A₁]
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(7 / 6 : ℝ))) 2,
        ← Real.rpow_mul hN_pos.le, Real.sq_sqrt (Nat.cast_nonneg _)]
      congr 2
      norm_num
    have hA₂_sq : A₂ ^ 2 = (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4 := by
      dsimp [A₂]
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-1 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
      ring_nf
    calc ∫ α in Set.Icc a b, ‖truncFreqErrorSum g N α‖ ^ 2
        ≤ (C_E * (A₁ + A₂)) ^ 2 := hsq1
      _ ≤ 2 * C_E ^ 2 * (A₁ ^ 2 + A₂ ^ 2) := hquad
      _ = 2 * C_E ^ 2 *
            ((N : ℝ) ^ (-(7 / 3 : ℝ)) * ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
              (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4) := by rw [hA₁_sq, hA₂_sq]
  have hN_neg2_le : (N : ℝ) ^ (-2 : ℝ) ≤ (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4 := by
    calc (N : ℝ) ^ (-2 : ℝ) = (N : ℝ) ^ (-2 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_left hlog4 (by positivity)
  have h_cent_le : (b - a) * (2 * M_cent ^ 2 * (N : ℝ) ^ (-2 : ℝ)) ≤
      (2 * (b - a) * M_cent ^ 2) * ((N : ℝ) ^ (-(7 / 3 : ℝ)) *
        ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
        (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4) := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hE_nn : 0 ≤ (N : ℝ) ^ (-(7 / 3 : ℝ)) * ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) := by
      positivity
    calc (b - a) * (2 * M_cent ^ 2 * (N : ℝ) ^ (-2 : ℝ))
        = (2 * (b - a) * M_cent ^ 2) * (N : ℝ) ^ (-2 : ℝ) := by ring
      _ ≤ (2 * (b - a) * M_cent ^ 2) * ((N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hN_neg2_le (by positivity)
      _ ≤ (2 * (b - a) * M_cent ^ 2) * ((N : ℝ) ^ (-(7 / 3 : ℝ)) *
            ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
            (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hRHS_nn : 0 ≤ (N : ℝ) ^ (-(7 / 3 : ℝ)) * ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
      (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4 := by positivity
  calc ∫ α in Set.Icc a b,
        |Real.smoothPairCorrelation (fun n ↦ α * seqNAddLog n) g N - (∫ u : ℝ, g u)| ^ 2
      ≤ 2 * (∫ α in Set.Icc a b, ‖truncFreqErrorSum g N α‖ ^ 2) +
          (b - a) * (2 * M_cent ^ 2 * (N : ℝ) ^ (-2 : ℝ)) := h_mono
    _ ≤ 2 * (2 * C_E ^ 2 * ((N : ℝ) ^ (-(7 / 3 : ℝ)) *
            ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
            (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4)) +
          (2 * (b - a) * M_cent ^ 2) * ((N : ℝ) ^ (-(7 / 3 : ℝ)) *
            ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
            (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4) :=
        add_le_add (mul_le_mul_of_nonneg_left hE_sq (by norm_num)) h_cent_le
    _ = (4 * C_E ^ 2 + 2 * (b - a) * M_cent ^ 2) *
          ((N : ℝ) ^ (-(7 / 3 : ℝ)) * ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
            (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4) := by ring
    _ ≤ C * ((N : ℝ) ^ (-(7 / 3 : ℝ)) * ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
          (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4) := by
        refine mul_le_mul_of_nonneg_right ?_ hRHS_nn
        dsimp [C]; linarith

/-! ### Theorem 1.2 and Theorem 1.1: Mean-square bound and metric Poissonian property -/

/-- **Mean-square variance bound for $n + \log n$**: for $0 < a < b$ and any
real-valued even smooth compactly supported test function $g : \mathbb{R} \to \mathbb{R}$, there
exists $C > 0$ such that for all integers $N \ge 2$,
$$\int_a^b \left|R_N(g; \alpha) - \int_{\mathbb{R}} g(u)\,du\right|^2 d\alpha \le
  C\, N^{-1/3} \log^2(2N).$$ -/
theorem exists_mean_square_seqNAddLog_le (a b : ℝ) (ha : 0 < a) (hab : a < b)
    {g : ℝ → ℝ} (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_even : Function.Even g) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∫ α in Set.Icc a b,
        |Real.smoothPairCorrelation (fun n ↦ α * seqNAddLog n) g N - (∫ u : ℝ, g u)| ^ 2 ≤
        C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (2 * (N : ℝ)) ^ 2) := by
  obtain ⟨C_red, hC_red_pos, hred⟩ :=
    exists_mean_square_smoothPairCorrelation_le a b ha hab.le hg_smooth hg_supp hg_even
  obtain ⟨C_en, hC_en_pos, hen⟩ := exists_card_approxEnergySet_two_div_le
  let C : ℝ := C_red * (C_en + 8)
  refine ⟨C, by positivity, fun N hN2 ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_sq_le : Real.log (2 * (N : ℝ)) ^ 2 ≤ 8 * (N : ℝ) := by
    have hlog_half : (1 / 2 : ℝ) * Real.log (2 * (N : ℝ)) =
        Real.log ((2 * (N : ℝ)) ^ (1 / 2 : ℝ)) :=
      (Real.log_rpow h2N_pos (1 / 2 : ℝ)).symm
    have hlog_le : Real.log ((2 * (N : ℝ)) ^ (1 / 2 : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2N_pos _)).trans (by linarith)
    have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
    have hbound : Real.log (2 * (N : ℝ)) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by linarith
    calc Real.log (2 * (N : ℝ)) ^ 2
        ≤ (2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hbound 2
      _ = 4 * ((2 * (N : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by ring
      _ = 4 * (2 * (N : ℝ)) := by
          rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul h2N_pos.le,
            show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      _ = 8 * (N : ℝ) := by ring
  have h_term1 : (N : ℝ) ^ (-(7 / 3 : ℝ)) * ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) ≤
      C_en * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (2 * (N : ℝ)) ^ 2) := by
    calc (N : ℝ) ^ (-(7 / 3 : ℝ)) * ((approxEnergySet N (2 / (N : ℝ))).card : ℝ)
        ≤ (N : ℝ) ^ (-(7 / 3 : ℝ)) * (C_en * ((N : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hen N hN2) (by positivity)
      _ = C_en * (((N : ℝ) ^ (-(7 / 3 : ℝ)) * (N : ℝ) ^ (2 : ℝ)) *
            Real.log (2 * (N : ℝ)) ^ 2) := by rw [Real.rpow_two]; ring
      _ = C_en * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (2 * (N : ℝ)) ^ 2) := by
          rw [← Real.rpow_add hN_pos]
          congr 3
          norm_num
  have h_term2 : (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4 ≤
      8 * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (2 * (N : ℝ)) ^ 2) := by
    have hpow_le : (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    calc (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4
        = ((N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) * Real.log (2 * (N : ℝ)) ^ 2 := by
          ring
      _ ≤ ((N : ℝ) ^ (-2 : ℝ) * (8 * (N : ℝ))) * Real.log (2 * (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)) (sq_nonneg _)
      _ = 8 * (((N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ (1 : ℝ)) * Real.log (2 * (N : ℝ)) ^ 2) := by
          rw [Real.rpow_one]; ring
      _ = 8 * ((N : ℝ) ^ (-1 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) := by
          rw [← Real.rpow_add hN_pos]
          congr 3
          norm_num
      _ ≤ 8 * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (2 * (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _))
            (by norm_num)
  calc ∫ α in Set.Icc a b,
        |Real.smoothPairCorrelation (fun n ↦ α * seqNAddLog n) g N - (∫ u : ℝ, g u)| ^ 2
      ≤ C_red * ((N : ℝ) ^ (-(7 / 3 : ℝ)) * ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) +
          (N : ℝ) ^ (-2 : ℝ) * Real.log (2 * (N : ℝ)) ^ 4) := hred N hN2
    _ ≤ C_red * (C_en * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (2 * (N : ℝ)) ^ 2) +
          8 * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (2 * (N : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h_term1 h_term2) hC_red_pos.le
    _ = C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (2 * (N : ℝ)) ^ 2) := by
        dsimp [C]; ring

/-- **Metric Poissonian pair correlation for $n + \log n$**: for Lebesgue almost
every $\alpha \in \mathbb{R}$, simultaneously for every $s \ge 0$,
$$\lim_{N \to \infty} \frac{\#\{1 \le m \ne n \le N :
  \|\alpha (a_n - a_m)\|_{\mathbb{R}/\mathbb{Z}} \le s / N\}}{N} = 2 s,$$
where $a_n = n + \log n$. -/
theorem isMetricPoissonian_seqNAddLog : Real.IsMetricPoissonian seqNAddLog := by
  refine Real.isMetricPoissonian_of_mean_square_rpow (δ := 1 / 3) (p := 2)
    (by norm_num) (by norm_num) fun a₀ b₀ ha₀ hab g hg_smooth hg_supp hg_even ↦ ?_
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_mean_square_seqNAddLog_le a₀ b₀ ha₀ hab hg_smooth hg_supp hg_even
  refine ⟨C, hC_pos.le, fun N hN ↦ ?_⟩
  simpa only [Real.rpow_two] using hC N hN

end Papers.arxiv_2610_22836
