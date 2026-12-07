module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961v1,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Papers.arxiv_2609_03961.BruedernPerelliDefs

import PaperLib.NumberTheory.Farey.Dissection
import PaperLib.NumberTheory.Farey.Mediant
import PaperLib.NumberTheory.Farey.Sequence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2609_03961.BruedernPerelliPlancherel

/-!
# Major-Arc and Full $[0, 1]$ Discrepancy Mean-Square Estimates (`[BP, Lemma 4]`)

This module proves the conditional second-moment bounds on `majorArcDiscrepancy`
($\Xi(\alpha; N) = \tilde S(\alpha; N) - \tilde S^*(\alpha; N)$) over the major arcs
$\mathfrak{M}(Q)$ and the full unit interval $[0, 1]$ used in Section 6 (`sec:three`) of
Nicolas Robles, Alexandru Zaharescu, and Dirk Zeindler, *On the exponential sum over squarefree
integers* (`arXiv:2609.03961v1`), conditional on `GeneralizedRiemannHypothesis` with standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2609_03961.integrableOn_majorArcDiscrepancy_norm_sq`
- `Papers.arxiv_2609_03961.intervalIntegrable_majorArcDiscrepancy_norm_sq`
- `Papers.arxiv_2609_03961.exists_integral_majorArcs_majorArcDiscrepancy_sq_le`
- `Papers.arxiv_2609_03961.exists_integral_zero_one_majorArcDiscrepancy_sq_le`

## Source correspondence

- `squarefree_rzz_arxiv.tex` (Section 6, `sec:three`,
  `[BP, Lemma 4]`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03961

open Complex Filter MeasureTheory Real Set
open scoped BigOperators Topology

/-! ### Integrability of `‖majorArcDiscrepancy N α‖ ^ 2` -/

section DiscrepancyIntegrability

private lemma norm_majorArcApprox_le_two_mul {N : ℝ} (hN : 1 ≤ N) (α : ℝ) :
    ‖majorArcApprox N α‖ ≤ 2 * N := by
  have hN_pos : 0 < N := by linarith only [hN]
  have hq : (1 : ℝ) ≤ (fareyCenter N α).den := by exact_mod_cast (fareyCenter N α).den_pos
  have hden : (1 : ℝ) ≤ 1 + N * |Int.fract α - (fareyCenter N α : ℝ)| := by
    linarith [mul_nonneg hN_pos.le (abs_nonneg (Int.fract α - (fareyCenter N α : ℝ)))]
  exact (norm_majorArcApprox_le_on_arc hN α).trans <| by
    calc 2 * (N / (fareyCenter N α).den) / (1 + N * |Int.fract α - (fareyCenter N α : ℝ)|)
        ≤ 2 * (N / 1) / 1 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hN_pos.le zero_lt_one hq)
            zero_le_two)
          zero_lt_one hden
      _ = 2 * N := by ring

private lemma norm_majorArcDiscrepancy_le_three_mul {N : ℝ} (hN : 1 ≤ N) (α : ℝ) :
    ‖majorArcDiscrepancy N α‖ ≤ 3 * N := by
  rw [majorArcDiscrepancy_def]
  calc ‖abelSqfreeExpSum α N - majorArcApprox N α‖
      ≤ ‖abelSqfreeExpSum α N‖ + ‖majorArcApprox N α‖ := norm_sub_le _ _
    _ ≤ N + 2 * N :=
        add_le_add (norm_abelSqfreeExpSum_le α (by linarith only [hN]))
          (norm_majorArcApprox_le_two_mul hN α)
    _ = 3 * N := by ring

/-- For $N \ge 1$, $\|\Xi(\alpha; N)\|^2$ is integrable on $[0, 1]$. -/
theorem integrableOn_majorArcDiscrepancy_norm_sq {N : ℝ} (hN : 1 ≤ N) :
    IntegrableOn (fun α : ℝ ↦ ‖majorArcDiscrepancy N α‖ ^ 2) (Set.Icc 0 1) := by
  have hS_approx := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegrable_majorArcApprox hN)).aestronglyMeasurable
  have hS_abel : AEStronglyMeasurable (fun α : ℝ ↦ abelSqfreeExpSum α N)
      (MeasureTheory.volume.restrict (Set.Ioc 0 1)) :=
    (continuous_abelSqfreeExpSum N).aestronglyMeasurable.restrict
  have hS_disc : AEStronglyMeasurable (fun α : ℝ ↦ ‖majorArcDiscrepancy N α‖ ^ 2)
      (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
    have hfun : (fun α : ℝ ↦ ‖majorArcDiscrepancy N α‖ ^ 2) =
        fun α ↦ ‖abelSqfreeExpSum α N - majorArcApprox N α‖ ^ 2 :=
      funext fun α ↦ by rw [majorArcDiscrepancy_def]
    rw [hfun]
    exact (hS_abel.sub hS_approx).norm.pow 2
  have hIoc : IntegrableOn (fun α : ℝ ↦ ‖majorArcDiscrepancy N α‖ ^ 2) (Set.Ioc 0 1) := by
    refine (integrableOn_const (C := (3 * N) ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
      hS_disc ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_majorArcDiscrepancy_le_three_mul hN α) 2
  exact hIoc.congr_set_ae Ioc_ae_eq_Icc.symm

/-- For $N \ge 1$, $\|\Xi(\alpha; N)\|^2$ is interval integrable on $[0, 1]$. -/
theorem intervalIntegrable_majorArcDiscrepancy_norm_sq {N : ℝ} (hN : 1 ≤ N) :
    IntervalIntegrable (fun α : ℝ ↦ ‖majorArcDiscrepancy N α‖ ^ 2) MeasureTheory.volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((integrableOn_majorArcDiscrepancy_norm_sq hN).mono_set Set.Ioc_subset_Icc_self)

end DiscrepancyIntegrability

/-! ### Local shifted-arc integrand, Farey identities, and Plancherel sum aggregation -/

section Helpers

private noncomputable def arcSubNormSq (q a : ℕ) (N β : ℝ) : ℝ :=
  ‖abelSqfreeExpSum ((a : ℝ) / q + β) N -
    ((6 / Real.pi ^ 2 : ℝ) : ℂ) * (bpMultG q : ℂ) *
      ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ))⁻¹‖ ^ 2

private lemma arcSubNormSq_nonneg (q a : ℕ) (N β : ℝ) : 0 ≤ arcSubNormSq q a N β := by
  dsimp [arcSubNormSq]; positivity

private lemma continuous_arcSubNormSq (q a : ℕ) {N : ℝ} (hN : 0 < N) :
    Continuous (arcSubNormSq q a N) :=
  Continuous.pow (Continuous.norm <|
    ((continuous_abelSqfreeExpSum N).comp (continuous_const.add continuous_id)).sub
      (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun β h ↦ by
        have hre := congrArg Complex.re h
        simp [one_div] at hre
        linarith [inv_pos.mpr hN]))) 2

private lemma intervalIntegrable_arcSubNormSq (q a : ℕ) {N : ℝ} (hN : 0 < N) (c d : ℝ) :
    IntervalIntegrable (arcSubNormSq q a N) MeasureTheory.volume c d :=
  (continuous_arcSubNormSq q a hN).intervalIntegrable c d

private lemma majorArcDiscrepancy_norm_sq_eq_arcSubNormSq_of_mem_Ioo {N : ℝ} (hN : 1 ≤ N)
    {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q)
    (hr : ((a : ℚ) / q) ∈ Rat.fareyFinset ⌊Real.sqrt N⌋₊)
    {α : ℝ} (hα : α ∈ Set.Ioo (Rat.fareyLeftCut ⌊Real.sqrt N⌋₊ ((a : ℚ) / q) : ℝ)
      (Rat.fareyRightCut ⌊Real.sqrt N⌋₊ ((a : ℚ) / q) : ℝ)) :
    ‖majorArcDiscrepancy N α‖ ^ 2 = arcSubNormSq q a N (α - (a : ℝ) / q) := by
  have hden : ((a : ℚ) / (q : ℚ)).den = q := Int.ofNat_inj.mp <| by
    simpa using Rat.den_div_eq_of_isCoprime (a := (a : ℤ)) (b := (q : ℤ)) (by exact_mod_cast hq)
      (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop))
  have hIcc := Rat.fareyArc_subset_Icc hr (Rat.mem_fareyArc.mpr (Set.Ioo_subset_Icc_self hα))
  have hab : (Rat.fareyLeftCut ⌊Real.sqrt N⌋₊ ((a : ℚ) / q) : ℝ) ≤
      (Rat.fareyRightCut ⌊Real.sqrt N⌋₊ ((a : ℚ) / q) : ℝ) := Rat.cast_le.mpr
    ((Rat.fareyLeftCut_le_self hr).trans (Rat.self_le_fareyRightCut hr))
  have hb_le1 : (Rat.fareyRightCut ⌊Real.sqrt N⌋₊ ((a : ℚ) / q) : ℝ) ≤ 1 :=
    (Rat.fareyArc_subset_Icc hr (Rat.mem_fareyArc.mpr ⟨hab, le_rfl⟩)).2
  have hcent := fareyCenter_eq_of_mem_Ioo hN hr hα
  have hfract := Int.fract_eq_self.mpr ⟨hIcc.1, lt_of_lt_of_le hα.2 hb_le1⟩
  have hr_cast : (((a : ℚ) / (q : ℚ) : ℚ) : ℝ) = (a : ℝ) / (q : ℝ) := by push_cast; rfl
  simp only [majorArcDiscrepancy_def, majorArcApprox_def, hN, ↓reduceIte, hcent, hden, hfract,
    hr_cast, arcSubNormSq, add_sub_cancel]

private lemma majorArcDiscrepancy_norm_sq_eq_arcSubNormSq_one_of_mem_Ioo {N : ℝ} (hN : 1 ≤ N)
    {α : ℝ} (hα : α ∈ Set.Ioo (Rat.fareyLeftCut ⌊Real.sqrt N⌋₊ 1 : ℝ)
      (Rat.fareyRightCut ⌊Real.sqrt N⌋₊ 1 : ℝ)) :
    ‖majorArcDiscrepancy N α‖ ^ 2 = arcSubNormSq 1 0 N (α - 1) := by
  have hM₀ : 1 ≤ ⌊Real.sqrt N⌋₊ := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hN)
  have hr := Rat.one_mem_fareyFinset hM₀
  have hIcc := Rat.fareyArc_subset_Icc hr (Rat.mem_fareyArc.mpr (Set.Ioo_subset_Icc_self hα))
  have hR1 : (Rat.fareyRightCut ⌊Real.sqrt N⌋₊ 1 : ℝ) = 1 := by simp
  have hcent := fareyCenter_eq_of_mem_Ioo hN hr hα
  have hfract := Int.fract_eq_self.mpr ⟨hIcc.1, hR1 ▸ hα.2⟩
  have habel :
      abelSqfreeExpSum α N = abelSqfreeExpSum (((0 : ℕ) : ℝ) / (1 : ℕ) + (α - 1)) N := by
    rw [Nat.cast_zero, zero_div, zero_add, ← abelSqfreeExpSum_add_one (α - 1) N, sub_add_cancel]
  simp only [majorArcDiscrepancy_def, majorArcApprox_def, hN, ↓reduceIte, hcent, hfract,
    arcSubNormSq, habel]
  norm_num

private lemma den_natCast_div_eq {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q) :
    ((a : ℚ) / (q : ℚ)).den = q := Int.ofNat_inj.mp <| by
  simpa using Rat.den_div_eq_of_isCoprime (a := (a : ℤ)) (b := (q : ℤ)) (by exact_mod_cast hq)
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop))

private lemma sum_fareyHalfOpenFinset_eq_sum_coprime {E : Type*} [AddCommMonoid E]
    (M₀ : ℕ) (Φ : ℚ → E) : ∑ r ∈ Rat.fareyHalfOpenFinset M₀, Φ r =
      ∑ q ∈ Finset.Icc 1 M₀, ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
        Φ ((a : ℚ) / (q : ℚ)) := by
  rw [Rat.fareyHalfOpenFinset_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hq).1)
    exact Finset.sum_image fun a₁ _ a₂ _ h ↦ Nat.cast_inj.mp ((div_left_inj₀ hq_ne).mp h)
  · intro q₁ hq₁ q₂ hq₂ hne; refine Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ hne ?_
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_image.mp hr₂
    have hd₁ := den_natCast_div_eq (Finset.mem_Icc.mp hq₁).1 (Finset.mem_filter.mp ha₁).2
    have hd₂ := den_natCast_div_eq (Finset.mem_Icc.mp hq₂).1 (Finset.mem_filter.mp ha₂).2
    rw [heq] at hd₂; exact hd₁.symm.trans hd₂

private lemma setIntegral_union_le {A₁ A₂ : Set ℝ} {f : ℝ → ℝ}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hf₁ : IntegrableOn f A₁) (hf₂ : IntegrableOn f A₂) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x in A₁ ∪ A₂, f x ≤ (∫ x in A₁, f x) + ∫ x in A₂, f x := by
  rw [← integral_indicator (hA₁.union hA₂), ← integral_indicator hA₁, ← integral_indicator hA₂,
    ← integral_add (hf₁.integrable_indicator hA₁) (hf₂.integrable_indicator hA₂)]
  refine integral_mono ((hf₁.union hf₂).integrable_indicator (hA₁.union hA₂))
    ((hf₁.integrable_indicator hA₁).add (hf₂.integrable_indicator hA₂)) fun x ↦ ?_
  by_cases h1 : x ∈ A₁ <;> by_cases h2 : x ∈ A₂ <;> simp [Set.indicator, h1, h2, hf_nn x]

private lemma setIntegral_biUnion_finset_le {ι : Type*} (s : Finset ι) {A : ι → Set ℝ}
    {f : ℝ → ℝ} (hA_meas : ∀ i ∈ s, MeasurableSet (A i))
    (hA_int : ∀ i ∈ s, IntegrableOn f (A i)) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x in ⋃ i ∈ s, A i, f x ≤ ∑ i ∈ s, ∫ x in A i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hi_meas := hA_meas i (Finset.mem_insert_self i s)
    have hs_meas : ∀ j ∈ s, MeasurableSet (A j) := fun j hj ↦
      hA_meas j (Finset.mem_insert_of_mem hj)
    have hi_int := hA_int i (Finset.mem_insert_self i s)
    have hs_int : ∀ j ∈ s, IntegrableOn f (A j) := fun j hj ↦
      hA_int j (Finset.mem_insert_of_mem hj)
    rw [Finset.set_biUnion_insert, Finset.sum_insert his]
    refine (setIntegral_union_le hi_meas (Finset.measurableSet_biUnion s hs_meas)
      hi_int (integrableOn_finset_iUnion.mpr hs_int) hf_nn).trans ?_
    exact add_le_add le_rfl (ih hs_meas hs_int)

private lemma sum_Icc_coprime_integral_arcSubNormSq_le
    (hGRH : GeneralizedRiemannHypothesis) {δ η : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (hη : 0 < η) (hα_nn : 0 ≤ 3 / 2 - 2 * δ + 4 * η) (hα_le : 3 / 2 - 2 * δ + 4 * η ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℕ} {N K : ℝ} {B : ℕ → ℝ},
      2 ≤ N → 1 ≤ K → (M : ℝ) ≤ K → (∀ q ∈ Finset.Icc 1 M, 0 < B q ∧ N * B q ≤ K / (q : ℝ)) →
      ∑ q ∈ Finset.Icc 1 M, ∑ a ∈ (Finset.range q).filter (·.Coprime q),
          ∫ β in (-B q)..(B q), arcSubNormSq q a N β ≤
        4 * C * N ^ (-1 / 2 + 2 * δ) * K ^ (5 / 2 - 2 * δ + 5 * η) := by
  obtain ⟨C₀, hC₀, hPlanch⟩ :=
    exists_sum_coprime_integral_abelSqfreeExpSum_sub_approx_sq_le hGRH hδ0 hδ4 hη
  refine ⟨C₀, hC₀, fun {M N K B} hN2 hK1 hMK hB ↦ ?_⟩
  have hK_pos : 0 < K := by positivity
  set α : ℝ := 3 / 2 - 2 * δ + 4 * η
  have h2α : (2 : ℝ) ^ α ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_le).trans_eq (by norm_num)
  have hterm : ∀ q ∈ Finset.Icc 1 M,
      ∑ a ∈ (Finset.range q).filter (·.Coprime q), ∫ β in (-B q)..(B q), arcSubNormSq q a N β ≤
        4 * C₀ * N ^ (-1 / 2 + 2 * δ) * K ^ α * (q : ℝ) ^ η := fun q hq ↦ by
    have hq1 := (Finset.mem_Icc.mp hq).1
    have hq_le_K : (q : ℝ) ≤ K := (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans hMK
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have : NeZero q := ⟨Nat.ne_of_gt hq1⟩
    obtain ⟨hB_pos, hNB⟩ := hB q hq
    have h1NB_nn : 0 ≤ 1 + N * B q := by linarith [mul_nonneg (by linarith : 0 ≤ N) hB_pos.le]
    have h1_le_Kq : 1 ≤ K / (q : ℝ) := (one_le_div hq_pos).mpr hq_le_K
    have h1NB_le : 1 + N * B q ≤ 2 * (K / (q : ℝ)) := by linarith
    have hpow : (1 + N * B q) ^ α ≤ 4 * K ^ α * (q : ℝ) ^ (-α) := by
      calc (1 + N * B q) ^ α
          ≤ (2 * (K / (q : ℝ))) ^ α := Real.rpow_le_rpow h1NB_nn h1NB_le hα_nn
        _ = (2 : ℝ) ^ α * (K / (q : ℝ)) ^ α := Real.mul_rpow (by positivity) (by positivity)
        _ = (2 : ℝ) ^ α * (K ^ α / (q : ℝ) ^ α) := by
            rw [Real.div_rpow hK_pos.le hq_pos.le]
        _ ≤ 4 * (K ^ α / (q : ℝ) ^ α) := mul_le_mul_of_nonneg_right h2α (by positivity)
        _ = 4 * K ^ α * (q : ℝ) ^ (-α) := by
            rw [div_eq_mul_inv, Real.rpow_neg hq_pos.le]; ring
    have hq_exp : (q : ℝ) ^ (3 / 2 - 2 * δ + 5 * η) * (q : ℝ) ^ (-α) = (q : ℝ) ^ η := by
      rw [← Real.rpow_add hq_pos]; congr 1; dsimp [α]; ring
    refine (hPlanch (q := q) hN2 hB_pos).trans ?_
    calc C₀ * N ^ (-1 / 2 + 2 * δ) * (q : ℝ) ^ (3 / 2 - 2 * δ + 5 * η) * (1 + N * B q) ^ α
        ≤ C₀ * N ^ (-1 / 2 + 2 * δ) * (q : ℝ) ^ (3 / 2 - 2 * δ + 5 * η) *
            (4 * K ^ α * (q : ℝ) ^ (-α)) := by gcongr
      _ = 4 * C₀ * N ^ (-1 / 2 + 2 * δ) * K ^ α *
            ((q : ℝ) ^ (3 / 2 - 2 * δ + 5 * η) * (q : ℝ) ^ (-α)) := by ring
      _ = _ := by rw [hq_exp]
  have hsum_q : ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ η ≤ K ^ (1 + η) := by
    calc ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ η
        ≤ ∑ _q ∈ Finset.Icc 1 M, K ^ η := Finset.sum_le_sum fun q hq ↦
          Real.rpow_le_rpow (Nat.cast_nonneg q)
            ((Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans hMK) hη.le
      _ = (M : ℝ) * K ^ η := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ K * K ^ η := mul_le_mul_of_nonneg_right hMK (by positivity)
      _ = K ^ (1 + η) := by
          calc K * K ^ η = K ^ (1 : ℝ) * K ^ η := by rw [Real.rpow_one]
            _ = K ^ (1 + η) := (Real.rpow_add hK_pos 1 η).symm
  have hK_exp : K ^ α * K ^ (1 + η) = K ^ (5 / 2 - 2 * δ + 5 * η) := by
    rw [← Real.rpow_add hK_pos]; congr 1; dsimp [α]; ring
  calc ∑ q ∈ Finset.Icc 1 M, ∑ a ∈ (Finset.range q).filter (·.Coprime q),
          ∫ β in (-B q)..(B q), arcSubNormSq q a N β
      ≤ ∑ q ∈ Finset.Icc 1 M, 4 * C₀ * N ^ (-1 / 2 + 2 * δ) * K ^ α * (q : ℝ) ^ η :=
        Finset.sum_le_sum hterm
    _ = 4 * C₀ * N ^ (-1 / 2 + 2 * δ) * K ^ α * ∑ q ∈ Finset.Icc 1 M, (q : ℝ) ^ η := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * C₀ * N ^ (-1 / 2 + 2 * δ) * K ^ α * K ^ (1 + η) :=
        mul_le_mul_of_nonneg_left hsum_q (by positivity)
    _ = 4 * C₀ * N ^ (-1 / 2 + 2 * δ) * (K ^ α * K ^ (1 + η)) := by ring
    _ = _ := by rw [hK_exp]

end Helpers

/-! ### Conditional major-arc and full $[0, 1]$ discrepancy second moments -/

section MajorArcDiscrepancyMoment

private lemma integral_Icc_zero_add_one_sub_le {N Q : ℝ} (hN : 4 ≤ N) (hQ : 1 ≤ Q)
    (hQ_le : Q ≤ (1 / 2) * Real.sqrt N) :
    (∫ α in Set.Icc (0 : ℝ) (Q / N), ‖majorArcDiscrepancy N α‖ ^ 2) +
        (∫ α in Set.Icc (1 - Q / N) 1, ‖majorArcDiscrepancy N α‖ ^ 2) =
      ∫ β in (-Q / N)..(Q / N), arcSubNormSq 1 0 N β := by
  have hN₁ : 1 ≤ N := by linarith only [hN]
  have hN_pos : 0 < N := by linarith only [hN]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  set M₀ : ℕ := ⌊Real.sqrt N⌋₊
  have hsqrt2 : 2 ≤ Real.sqrt N := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_le_sqrt (by norm_num; exact hN)
  have hM₀ : 2 ≤ M₀ := Nat.le_floor hsqrt2
  have hM₀1 : 1 ≤ M₀ := by omega
  have hQN_lt : Q / N < 1 / ((M₀ : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hN_pos (by positivity)]
    have hM₀_le : (M₀ : ℝ) ≤ Real.sqrt N := Nat.floor_le (Real.sqrt_nonneg N)
    have hM1 : (M₀ : ℝ) + 1 ≤ (3 / 2) * Real.sqrt N := by linarith
    have hmul : Q * ((M₀ : ℝ) + 1) ≤ (3 / 4) * N := by
      calc Q * ((M₀ : ℝ) + 1)
          ≤ ((1 / 2) * Real.sqrt N) * ((3 / 2) * Real.sqrt N) :=
            mul_le_mul hQ_le hM1 (by positivity) (by positivity)
        _ = (3 / 4) * (Real.sqrt N) ^ 2 := by ring
        _ = (3 / 4) * N := by rw [Real.sq_sqrt hN_pos.le]
    linarith
  have hQN_le_one : Q / N ≤ 1 := by
    have hM_ge : (1 : ℝ) ≤ (M₀ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le M₀)
    exact hQN_lt.le.trans ((one_div_le_one_div_of_le zero_lt_one hM_ge).trans_eq one_div_one)
  have h0_eq : ∫ α in Set.Icc (0 : ℝ) (Q / N), ‖majorArcDiscrepancy N α‖ ^ 2 =
      ∫ β in (0 : ℝ)..(Q / N), arcSubNormSq 1 0 N β := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (div_nonneg hQ_pos.le hN_pos.le)]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ α ∂MeasureTheory.volume, α ≠ Q / N := by
      rw [ae_iff, show {α : ℝ | ¬ α ≠ Q / N} = {Q / N} by ext α; simp]; exact measure_singleton _
    filter_upwards [hne] with α hα_ne hαI
    rw [Set.uIoc_of_le (div_nonneg hQ_pos.le hN_pos.le)] at hαI
    have hα_lt : α < Q / N := lt_of_le_of_ne hαI.2 hα_ne
    have hR0 : (Rat.fareyRightCut M₀ 0 : ℝ) = 1 / ((M₀ : ℝ) + 1) := by
      rw [Rat.fareyRightCut_zero_right hM₀1]; push_cast; rfl
    have hIoo : α ∈ Set.Ioo (Rat.fareyLeftCut M₀ ((0 : ℕ) / (1 : ℕ)) : ℝ)
        (Rat.fareyRightCut M₀ ((0 : ℕ) / (1 : ℕ)) : ℝ) := by
      simp only [Nat.cast_zero, Nat.cast_one, zero_div, Rat.fareyLeftCut_zero, Rat.cast_zero, hR0]
      exact ⟨hαI.1, hα_lt.trans hQN_lt⟩
    have h := majorArcDiscrepancy_norm_sq_eq_arcSubNormSq_of_mem_Ioo hN₁ le_rfl
      (Nat.coprime_one_right 0)
      (by rw [Nat.cast_zero, zero_div]; exact Rat.zero_mem_fareyFinset hM₀1) hIoo
    simpa using h
  have h1_eq : ∫ α in Set.Icc (1 - Q / N) 1, ‖majorArcDiscrepancy N α‖ ^ 2 =
      ∫ β in (-Q / N)..0, arcSubNormSq 1 0 N β := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith [div_nonneg hQ_pos.le hN_pos.le])]
    have hcongr : ∫ α in (1 - Q / N)..1, ‖majorArcDiscrepancy N α‖ ^ 2 =
        ∫ α in (1 - Q / N)..1, arcSubNormSq 1 0 N (α - 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ (α : ℝ) ∂MeasureTheory.volume, α ≠ 1 := by
        rw [ae_iff, show {α : ℝ | ¬ α ≠ (1 : ℝ)} = {(1 : ℝ)} by ext α; simp]
        exact measure_singleton _
      filter_upwards [hne] with α hα_ne hαI
      rw [Set.uIoc_of_le (by linarith [div_nonneg hQ_pos.le hN_pos.le])] at hαI
      have hL1 : (Rat.fareyLeftCut M₀ 1 : ℝ) = 1 - 1 / ((M₀ : ℝ) + 1) := by
        rw [Rat.fareyLeftCut_one_right hM₀1]; push_cast
        have hne0 : (M₀ : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne0]; ring
      have hR1 : (Rat.fareyRightCut M₀ 1 : ℝ) = 1 := by simp
      exact majorArcDiscrepancy_norm_sq_eq_arcSubNormSq_one_of_mem_Ioo hN₁
        ⟨hL1 ▸ by linarith [hαI.1, hQN_lt], hR1 ▸ lt_of_le_of_ne hαI.2 hα_ne⟩
    rw [hcongr, intervalIntegral.integral_comp_sub_right (arcSubNormSq 1 0 N) (1 : ℝ)]
    simp [neg_div, sub_eq_add_neg, add_comm]
  rw [h0_eq, h1_eq, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_arcSubNormSq 1 0 hN_pos (-Q / N) 0)
    (intervalIntegrable_arcSubNormSq 1 0 hN_pos 0 (Q / N))

private lemma integral_Icc_interior_arc_eq {N Q : ℝ} (hN : 4 ≤ N) (hQ : 1 ≤ Q)
    (hQ_le : Q ≤ (1 / 2) * Real.sqrt N) {q a : ℕ} (hq2 : 2 ≤ q) (hqQ : (q : ℝ) ≤ Q)
    (haq : a < q) (hcop : a.Coprime q) :
    ∫ α in Set.Icc ((a : ℝ) / q - Q / (q * N)) ((a : ℝ) / q + Q / (q * N)),
        ‖majorArcDiscrepancy N α‖ ^ 2 =
      ∫ β in (-Q / (q * N))..(Q / (q * N)), arcSubNormSq q a N β := by
  have hN₁ : 1 ≤ N := by linarith only [hN]
  have hN_pos : 0 < N := by linarith only [hN]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  set M₀ : ℕ := ⌊Real.sqrt N⌋₊
  have hsqrt2 : 2 ≤ Real.sqrt N := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_le_sqrt (by norm_num; exact hN)
  have hM₀_ge1 : 1 ≤ M₀ := Nat.floor_pos.mpr (by linarith)
  have hM₀_le : (M₀ : ℝ) ≤ Real.sqrt N := Nat.floor_le (Real.sqrt_nonneg N)
  have hq_le_sqrt : (q : ℝ) ≤ (1 / 2) * Real.sqrt N := hqQ.trans hQ_le
  have hr_den : ((a : ℚ) / (q : ℚ)).den = q := den_natCast_div_eq hq1 hcop
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have ha_eq : a = 0 := by omega
    subst ha_eq; simp at hcop; omega
  have hr_pos : (0 : ℚ) < (a : ℚ) / q := div_pos (by exact_mod_cast ha1) (by exact_mod_cast hq1)
  have hr_lt1 : (a : ℚ) / q < 1 :=
    (div_lt_one (by exact_mod_cast hq1)).mpr (by exact_mod_cast haq)
  have hr_mem : ((a : ℚ) / q) ∈ Rat.fareyFinset M₀ := Rat.mem_fareyFinset.mpr
    ⟨⟨hr_pos.le, hr_lt1.le⟩, hr_den.symm ▸ Nat.le_floor (hq_le_sqrt.trans (by linarith))⟩
  have hwidth_lt : Q / ((q : ℝ) * N) < 1 / ((q : ℝ) * ((q : ℝ) + (M₀ : ℝ))) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hqM : (q : ℝ) + (M₀ : ℝ) ≤ (3 / 2) * Real.sqrt N := by linarith
    have hmul : Q * ((q : ℝ) + (M₀ : ℝ)) ≤ (3 / 4) * N := by
      calc Q * ((q : ℝ) + (M₀ : ℝ))
          ≤ ((1 / 2) * Real.sqrt N) * ((3 / 2) * Real.sqrt N) :=
            mul_le_mul hQ_le hqM (by positivity) (by positivity)
        _ = (3 / 4) * (Real.sqrt N) ^ 2 := by ring
        _ = (3 / 4) * N := by rw [Real.sq_sqrt hN_pos.le]
    nlinarith [hq_pos]
  have hL_lt : (Rat.fareyLeftCut M₀ ((a : ℚ) / q) : ℝ) < (a : ℝ) / q - Q / (q * N) := by
    have h1 := Rat.cast_le (K := ℝ).mpr (Rat.le_sub_fareyLeftCut hr_mem hr_pos)
    push_cast at h1; rw [hr_den] at h1; linarith
  have hR_lt : (a : ℝ) / q + Q / (q * N) < (Rat.fareyRightCut M₀ ((a : ℚ) / q) : ℝ) := by
    have h1 := Rat.cast_le (K := ℝ).mpr (Rat.le_fareyRightCut_sub hr_mem hr_lt1)
    push_cast at h1; rw [hr_den] at h1; linarith
  have hle_ends : (a : ℝ) / q - Q / (q * N) ≤ (a : ℝ) / q + Q / (q * N) := by
    have hnn : 0 ≤ Q / (q * N) := by positivity
    linarith
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hle_ends]
  have hcongr : ∫ α in ((a : ℝ) / q - Q / (q * N))..((a : ℝ) / q + Q / (q * N)),
        ‖majorArcDiscrepancy N α‖ ^ 2 =
      ∫ α in ((a : ℝ) / q - Q / (q * N))..((a : ℝ) / q + Q / (q * N)),
        arcSubNormSq q a N (α - (a : ℝ) / q) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ α ∂MeasureTheory.volume, α ≠ (a : ℝ) / q + Q / (q * N) := by
      rw [ae_iff, show {α : ℝ | ¬ α ≠ (a : ℝ) / q + Q / (q * N)} =
          {(a : ℝ) / q + Q / (q * N)} by ext α; simp]
      exact measure_singleton _
    filter_upwards [hne] with α hα_ne hαI
    rw [Set.uIoc_of_le hle_ends] at hαI
    exact majorArcDiscrepancy_norm_sq_eq_arcSubNormSq_of_mem_Ioo hN₁ hq1 hcop hr_mem
      ⟨lt_trans hL_lt hαI.1, lt_trans (lt_of_le_of_ne hαI.2 hα_ne) hR_lt⟩
  rw [hcongr, intervalIntegral.integral_comp_sub_right (arcSubNormSq q a N) ((a : ℝ) / q)]
  congr 1 <;> ring

private lemma majorArcs_subset_finite_union {N Q : ℝ} (hN : 4 ≤ N) (hQ : 1 ≤ Q)
    (hQ_le : Q ≤ (1 / 2) * Real.sqrt N) :
    majorArcs Q N ⊆
      Set.Icc (0 : ℝ) (Q / N) ∪ Set.Icc (1 - Q / N) 1 ∪
        ⋃ q ∈ Finset.Icc 2 ⌊Q⌋₊, ⋃ a ∈ (Finset.range q).filter (·.Coprime q),
          Set.Icc ((a : ℝ) / q - Q / (q * N)) ((a : ℝ) / q + Q / (q * N)) := by
  have hN_pos : 0 < N := by linarith only [hN]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hsqrt2 : 2 ≤ Real.sqrt N := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_le_sqrt (by norm_num; exact hN)
  have hQN_le : Q / N ≤ 1 / 4 := by
    rw [div_le_iff₀ hN_pos]
    have h1 : Q * 4 ≤ 2 * Real.sqrt N := by linarith
    have h2 : 2 * Real.sqrt N ≤ (Real.sqrt N) ^ 2 := by nlinarith
    rw [Real.sq_sqrt hN_pos.le] at h2
    linarith
  intro α hα
  rcases mem_majorArcs_iff.mp hα with ⟨⟨hα0, hα1⟩, r, hr1, hrQ, b, hcop, hdist⟩
  have hr_pos : 1 ≤ r := by exact_mod_cast hr1
  have hr_le : r ≤ ⌊Q⌋₊ := Nat.le_floor hrQ
  rcases eq_or_lt_of_le hr_pos with rfl | hr2
  · left
    simp only [Nat.cast_one, one_mul] at hdist
    have hdist_r : |α - (b : ℝ)| ≤ 1 / 4 := hdist.trans hQN_le
    have hb_lo : -(1 / 4 : ℝ) ≤ α - (b : ℝ) := (abs_le.mp hdist_r).1
    have hb_hi : α - (b : ℝ) ≤ 1 / 4 := (abs_le.mp hdist_r).2
    have hb_gt : (-1 : ℝ) < b := by linarith
    have hb_lt : (b : ℝ) < 2 := by linarith
    have hbZ : -1 < b ∧ b < 2 := ⟨by exact_mod_cast hb_gt, by exact_mod_cast hb_lt⟩
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · left; refine ⟨hα0, ?_⟩; simpa [abs_of_nonneg hα0] using hdist
    · right; refine ⟨?_, hα1⟩
      rw [Int.cast_one, abs_sub_comm, abs_of_nonneg (by linarith)] at hdist; linarith
  · right
    have hrR_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
    have hdist' : |α - (b : ℝ) / r| ≤ Q / (r * N) := by
      have heq : (r : ℝ) * α - (b : ℝ) = (r : ℝ) * (α - (b : ℝ) / r) := by
        field_simp [hrR_pos.ne']
      rw [heq, abs_mul, abs_of_pos hrR_pos] at hdist
      calc |α - (b : ℝ) / r| = ((r : ℝ) * |α - (b : ℝ) / r|) / r := by field_simp [hrR_pos.ne']
        _ ≤ (Q / N) / r := div_le_div_of_nonneg_right hdist hrR_pos.le
        _ = Q / (r * N) := by ring
    have hdist_r : |(r : ℝ) * α - (b : ℝ)| ≤ 1 / 4 := hdist.trans hQN_le
    have hb_lo : -(1 / 4 : ℝ) ≤ (r : ℝ) * α - (b : ℝ) := (abs_le.mp hdist_r).1
    have hb_hi : (r : ℝ) * α - (b : ℝ) ≤ 1 / 4 := (abs_le.mp hdist_r).2
    have hb_gt : (-1 : ℝ) < b := by nlinarith
    have hb_lt : (b : ℝ) < (r : ℝ) + 1 := by nlinarith
    have hb_gtZ : (-1 : ℤ) < b := by exact_mod_cast hb_gt
    have hb_ltZ : b < (r : ℤ) + 1 := by exact_mod_cast hb_lt
    have hb_ge0 : 0 ≤ b := by omega
    have hb_le_r : b ≤ r := by omega
    have hb_ne0 : b ≠ 0 := by
      rintro rfl
      have hunit := Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop)
      omega
    have hb_ner : b ≠ r := by
      intro hbr; subst hbr
      have hunit : IsUnit (r : ℤ) := by
        have h := hcop; rw [isCoprime_self] at h; exact h
      have := Int.isUnit_iff.mp hunit
      omega
    set a : ℕ := b.toNat
    have ha_eq : (a : ℤ) = b := Int.toNat_of_nonneg hb_ge0
    have ha_lt : a < r := by omega
    have ha_cop : a.Coprime r := by
      have h1 := Int.isCoprime_iff_nat_coprime.mp (ha_eq ▸ hcop)
      simpa only [Int.natAbs_natCast] using h1
    rw [← ha_eq, Int.cast_natCast] at hdist'
    refine Set.mem_iUnion₂.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr2, hr_le⟩,
      Set.mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, ha_cop⟩, ?_⟩⟩
    exact Set.mem_Icc.mpr ⟨by linarith [(abs_le.mp hdist').1], by linarith [(abs_le.mp hdist').2]⟩

/-- Conditional major-arc mean-square discrepancy bound (`[BP, Lemma 4]`, major-arc part):
assuming `GeneralizedRiemannHypothesis`, for every $\varepsilon > 0$ there exists $C > 0$ such
that for all $N \ge 2$ and $1 \le Q \le \frac{1}{2} N^{1/2}$,
$$\int_{\mathfrak{M}(Q)} \|\Xi(\alpha; N)\|^2\,d\alpha \le C N^{\varepsilon - 1/2} Q^{5/2}.$$ -/
theorem exists_integral_majorArcs_majorArcDiscrepancy_sq_le
    (hGRH : GeneralizedRiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N Q : ℝ}, 2 ≤ N → 1 ≤ Q → Q ≤ (1 / 2) * Real.sqrt N →
      ∫ α in majorArcs Q N, ‖majorArcDiscrepancy N α‖ ^ 2 ≤
        C * N ^ (ε - 1 / 2) * Q ^ (5 / 2 : ℝ) := by
  let δ : ℝ := min (1 / 8) (ε / 2)
  let η : ℝ := δ / 3
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ4 : δ < 1 / 4 := hδ8.trans_lt (by norm_num)
  have hη : 0 < η := div_pos hδ0 (by norm_num)
  have hα_nn : 0 ≤ 3 / 2 - 2 * δ + 4 * η := by dsimp [η]; linarith
  have hα_le : 3 / 2 - 2 * δ + 4 * η ≤ 2 := by dsimp [η]; linarith
  obtain ⟨C₀, hC₀, hPlanch⟩ := sum_Icc_coprime_integral_arcSubNormSq_le hGRH hδ0 hδ4 hη
    hα_nn hα_le
  refine ⟨4 * C₀, by positivity, fun {N Q} hN2 hQ hQ_le ↦ ?_⟩
  have hN4 : 4 ≤ N := by
    by_contra hlt; push Not at hlt
    have hsq : Real.sqrt N < 2 := by
      rw [← Real.sqrt_sq zero_le_two]
      exact Real.sqrt_lt_sqrt (by linarith) (by norm_num; exact hlt)
    linarith
  have hN₁ : 1 ≤ N := by linarith only [hN4]
  have hN_pos : 0 < N := by linarith only [hN4]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  set Q₀ : ℕ := ⌊Q⌋₊
  have hQ₀ : 1 ≤ Q₀ := Nat.floor_pos.mpr hQ
  have hQ₀_le : (Q₀ : ℝ) ≤ Q := Nat.floor_le hQ_pos.le
  let A_q : ℕ → Set ℝ := fun q ↦
    ⋃ a ∈ (Finset.range q).filter (·.Coprime q),
      Set.Icc ((a : ℝ) / q - Q / (q * N)) ((a : ℝ) / q + Q / (q * N))
  let U_tail : Set ℝ := ⋃ q ∈ Finset.Icc 2 Q₀, A_q q
  let U : Set ℝ := Set.Icc (0 : ℝ) (Q / N) ∪ Set.Icc (1 - Q / N) 1 ∪ U_tail
  have hU_sub : U ⊆ Set.Icc (0 : ℝ) 1 := by
    have hQN_le : Q / N ≤ 1 / 4 := by
      rw [div_le_iff₀ hN_pos]
      have hsqrt2 : 2 ≤ Real.sqrt N := by
        rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num; exact hN4)
      have h1 : Q * 4 ≤ 2 * Real.sqrt N := by linarith
      have h2 : 2 * Real.sqrt N ≤ (Real.sqrt N) ^ 2 := by nlinarith
      rw [Real.sq_sqrt hN_pos.le] at h2
      linarith
    intro α hα
    rcases hα with (⟨h0, h1⟩ | ⟨h0, h1⟩) | hα_tail
    · exact ⟨h0, by linarith⟩
    · exact ⟨by linarith, h1⟩
    · rcases Set.mem_iUnion₂.mp hα_tail with ⟨q, hq, hαq⟩
      rcases Set.mem_iUnion₂.mp hαq with ⟨a, ha, hlo, hhi⟩
      have hq2 := (Finset.mem_Icc.mp hq).1
      have haq := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hcop := (Finset.mem_filter.mp ha).2
      have ha1 : 1 ≤ a := by
        by_contra ha0
        have ha_eq : a = 0 := by omega
        subst ha_eq; simp at hcop; omega
      have hq_pos : (0 : ℝ) < q := by positivity
      have ha_lo : (1 : ℝ) / q ≤ (a : ℝ) / q :=
        div_le_div_of_nonneg_right (by exact_mod_cast ha1) hq_pos.le
      have ha_hi : (a : ℝ) / q ≤ 1 - 1 / (q : ℝ) := by
        have haq' : (a : ℝ) + 1 ≤ q := by exact_mod_cast haq
        rw [show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / q by field_simp [hq_pos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hq_pos.le
      have hQNq : Q / ((q : ℝ) * N) ≤ 1 / (4 * (q : ℝ)) := by
        rw [show Q / ((q : ℝ) * N) = (Q / N) / q by ring,
          show 1 / (4 * (q : ℝ)) = (1 / 4 : ℝ) / q by ring]
        exact div_le_div_of_nonneg_right hQN_le hq_pos.le
      have h4q : 1 / (4 * (q : ℝ)) ≤ 1 / (q : ℝ) :=
        one_div_le_one_div_of_le hq_pos (by linarith)
      exact ⟨by linarith, by linarith⟩
  have hf_int_Icc : IntegrableOn (fun α : ℝ ↦ ‖majorArcDiscrepancy N α‖ ^ 2) (Set.Icc 0 1) :=
    integrableOn_majorArcDiscrepancy_norm_sq hN₁
  have hf_int_U : IntegrableOn (fun α : ℝ ↦ ‖majorArcDiscrepancy N α‖ ^ 2) U :=
    hf_int_Icc.mono_set hU_sub
  have hAq_meas : ∀ q : ℕ, MeasurableSet (A_q q) := fun q ↦
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Icc
  have hAq_int : ∀ q ∈ Finset.Icc 2 Q₀,
      IntegrableOn (fun α : ℝ ↦ ‖majorArcDiscrepancy N α‖ ^ 2) (A_q q) := fun q hq ↦
    hf_int_U.mono_set
      (Set.Subset.trans (Set.subset_iUnion₂ (s := fun q _ ↦ A_q q) q hq) Set.subset_union_right)
  have hf_int_0 : IntegrableOn (fun α : ℝ ↦ ‖majorArcDiscrepancy N α‖ ^ 2) (Set.Icc 0 (Q / N)) :=
    hf_int_U.mono_set (Set.subset_union_left.trans Set.subset_union_left)
  have hf_int_1 :
      IntegrableOn (fun α : ℝ ↦ ‖majorArcDiscrepancy N α‖ ^ 2) (Set.Icc (1 - Q / N) 1) :=
    hf_int_U.mono_set (Set.subset_union_right.trans Set.subset_union_left)
  have hf_int_tail : IntegrableOn (fun α : ℝ ↦ ‖majorArcDiscrepancy N α‖ ^ 2) U_tail :=
    integrableOn_finset_iUnion.mpr hAq_int
  have hUtail_meas : MeasurableSet U_tail :=
    Finset.measurableSet_biUnion _ fun q _ ↦ hAq_meas q
  have hmaj_le_U : ∫ α in majorArcs Q N, ‖majorArcDiscrepancy N α‖ ^ 2 ≤
      (∫ α in Set.Icc (0 : ℝ) (Q / N), ‖majorArcDiscrepancy N α‖ ^ 2) +
        (∫ α in Set.Icc (1 - Q / N) 1, ‖majorArcDiscrepancy N α‖ ^ 2) +
        ∑ q ∈ Finset.Icc 2 Q₀, ∫ α in A_q q, ‖majorArcDiscrepancy N α‖ ^ 2 := by
    have hmono := setIntegral_mono_set hf_int_U (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (majorArcs_subset_finite_union hN4 hQ hQ_le))
    have hsplit1 := setIntegral_union_le (measurableSet_Icc.union measurableSet_Icc) hUtail_meas
      (hf_int_0.union hf_int_1) hf_int_tail fun _ ↦ sq_nonneg _
    have hsplit0 := setIntegral_union_le measurableSet_Icc measurableSet_Icc hf_int_0 hf_int_1
      fun _ ↦ sq_nonneg _
    have hsplit_tail := setIntegral_biUnion_finset_le (Finset.Icc 2 Q₀)
      (fun q _ ↦ hAq_meas q) hAq_int fun _ ↦ sq_nonneg _
    linarith
  have hAq_bd : ∀ q ∈ Finset.Icc 2 Q₀,
      ∫ α in A_q q, ‖majorArcDiscrepancy N α‖ ^ 2 ≤
        ∑ a ∈ (Finset.range q).filter (·.Coprime q),
          ∫ β in (-Q / (q * N))..(Q / (q * N)), arcSubNormSq q a N β := fun q hq ↦ by
    have hq2 := (Finset.mem_Icc.mp hq).1
    have hqQ : (q : ℝ) ≤ Q := (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans hQ₀_le
    have hsub := setIntegral_biUnion_finset_le ((Finset.range q).filter (·.Coprime q))
      (fun _ _ ↦ measurableSet_Icc)
      (fun a ha ↦ (hAq_int q hq).mono_set fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨a, ha, hx⟩)
      fun _ ↦ sq_nonneg _
    refine hsub.trans_eq (Finset.sum_congr rfl fun a ha ↦ ?_)
    exact integral_Icc_interior_arc_eq hN4 hQ hQ_le hq2 hqQ
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) (Finset.mem_filter.mp ha).2
  have hIcc1_eq : Finset.Icc 1 Q₀ = insert 1 (Finset.Icc 2 Q₀) := by
    ext q; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 Q₀ := by simp
  have hsum_all :
      (∫ α in Set.Icc (0 : ℝ) (Q / N), ‖majorArcDiscrepancy N α‖ ^ 2) +
          (∫ α in Set.Icc (1 - Q / N) 1, ‖majorArcDiscrepancy N α‖ ^ 2) +
          ∑ q ∈ Finset.Icc 2 Q₀, ∫ α in A_q q, ‖majorArcDiscrepancy N α‖ ^ 2 ≤
        ∑ q ∈ Finset.Icc 1 Q₀, ∑ a ∈ (Finset.range q).filter (·.Coprime q),
          ∫ β in (-Q / (q * N))..(Q / (q * N)), arcSubNormSq q a N β := by
    rw [integral_Icc_zero_add_one_sub_le hN4 hQ hQ_le, hIcc1_eq, Finset.sum_insert hnot1]
    refine add_le_add ?_ (Finset.sum_le_sum hAq_bd)
    simp [Nat.cast_one, one_mul]
  have hB_spec : ∀ q ∈ Finset.Icc 1 Q₀, 0 < Q / ((q : ℝ) * N) ∧ N * (Q / ((q : ℝ) * N)) ≤ Q / q :=
    fun q hq ↦ by
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
      refine ⟨by positivity, le_of_eq (by field_simp [hN_pos.ne', hq_pos.ne'])⟩
  have hpl_bd := hPlanch (M := Q₀) (N := N) (K := Q) (B := fun q ↦ Q / ((q : ℝ) * N))
    hN2 hQ hQ₀_le hB_spec
  have hneg_eq : ∀ q : ℕ, -(Q / ((q : ℝ) * N)) = -Q / ((q : ℝ) * N) := fun q ↦ by ring
  simp_rw [hneg_eq] at hpl_bd
  have hN_exp : N ^ (-1 / 2 + 2 * δ) ≤ N ^ (ε - 1 / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN₁
      (by dsimp [δ]; linarith [min_le_right (1 / 8 : ℝ) (ε / 2)])
  have hQ_exp : Q ^ (5 / 2 - 2 * δ + 5 * η) ≤ Q ^ (5 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hQ (by dsimp [η]; linarith)
  calc ∫ α in majorArcs Q N, ‖majorArcDiscrepancy N α‖ ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 Q₀, ∑ a ∈ (Finset.range q).filter (·.Coprime q),
          ∫ β in (-Q / (q * N))..(Q / (q * N)), arcSubNormSq q a N β := hmaj_le_U.trans hsum_all
    _ ≤ 4 * C₀ * N ^ (-1 / 2 + 2 * δ) * Q ^ (5 / 2 - 2 * δ + 5 * η) := hpl_bd
    _ ≤ 4 * C₀ * N ^ (ε - 1 / 2) * Q ^ (5 / 2 : ℝ) := by gcongr

private lemma integral_zero_one_discrepancy_eq_sum_fareyHalfOpen {N : ℝ} (hN : 1 ≤ N) :
    ∫ α in (0 : ℝ)..1, ‖majorArcDiscrepancy N α‖ ^ 2 =
      (∫ β in (-1 / ((⌊Real.sqrt N⌋₊ : ℝ) + 1))..(1 / ((⌊Real.sqrt N⌋₊ : ℝ) + 1)),
          arcSubNormSq 1 0 N β) +
        ∑ r ∈ (Rat.fareyHalfOpenFinset ⌊Real.sqrt N⌋₊).erase 0,
          ∫ β in ((Rat.fareyLeftCut ⌊Real.sqrt N⌋₊ r : ℝ) - (r : ℝ))..
              ((Rat.fareyRightCut ⌊Real.sqrt N⌋₊ r : ℝ) - (r : ℝ)),
            arcSubNormSq r.den r.num.natAbs N β := by
  set M₀ : ℕ := ⌊Real.sqrt N⌋₊
  have hN_pos : 0 < N := by linarith only [hN]
  have hM₀ : 1 ≤ M₀ := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hN)
  have h0_mem := Rat.zero_mem_fareyHalfOpenFinset hM₀
  conv_lhs =>
    rw [Rat.intervalIntegral_volume_zero_one_eq_sum_fareyCut hM₀
        (intervalIntegrable_majorArcDiscrepancy_norm_sq hN),
      Rat.fareyFinset_eq_insert_one hM₀,
      Finset.sum_insert (Rat.not_one_mem_fareyHalfOpenFinset M₀),
      ← Finset.insert_erase h0_mem, Finset.sum_insert (Finset.notMem_erase 0 _), ← add_assoc]
  have h1_eq : ∫ α in (Rat.fareyLeftCut M₀ 1 : ℝ)..(Rat.fareyRightCut M₀ 1 : ℝ),
        ‖majorArcDiscrepancy N α‖ ^ 2 =
      ∫ β in (-1 / ((M₀ : ℝ) + 1))..0, arcSubNormSq 1 0 N β := by
    have hL1 : (Rat.fareyLeftCut M₀ 1 : ℝ) = 1 - 1 / ((M₀ : ℝ) + 1) := by
      rw [Rat.fareyLeftCut_one_right hM₀]; push_cast
      have hne : (M₀ : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    have hR1 : (Rat.fareyRightCut M₀ 1 : ℝ) = 1 := by simp
    have hle : (Rat.fareyLeftCut M₀ 1 : ℝ) ≤ (Rat.fareyRightCut M₀ 1 : ℝ) := by
      rw [hL1, hR1]; linarith [show (0 : ℝ) < 1 / ((M₀ : ℝ) + 1) by positivity]
    have hcongr : ∫ α in (Rat.fareyLeftCut M₀ 1 : ℝ)..(Rat.fareyRightCut M₀ 1 : ℝ),
          ‖majorArcDiscrepancy N α‖ ^ 2 =
        ∫ α in (Rat.fareyLeftCut M₀ 1 : ℝ)..(Rat.fareyRightCut M₀ 1 : ℝ),
          arcSubNormSq 1 0 N (α - 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ α ∂MeasureTheory.volume, α ≠ (Rat.fareyRightCut M₀ 1 : ℝ) := by
        rw [ae_iff, show {α : ℝ | ¬ α ≠ (Rat.fareyRightCut M₀ 1 : ℝ)} =
            {(Rat.fareyRightCut M₀ 1 : ℝ)} by ext α; simp]
        exact measure_singleton _
      filter_upwards [hne] with α hα_ne hαI
      rw [Set.uIoc_of_le hle] at hαI
      exact majorArcDiscrepancy_norm_sq_eq_arcSubNormSq_one_of_mem_Ioo hN
        ⟨hαI.1, lt_of_le_of_ne hαI.2 hα_ne⟩
    rw [hcongr, intervalIntegral.integral_comp_sub_right (arcSubNormSq 1 0 N) (1 : ℝ), hL1, hR1]
    congr 1 <;> ring
  have h0_eq : ∫ α in (Rat.fareyLeftCut M₀ 0 : ℝ)..(Rat.fareyRightCut M₀ 0 : ℝ),
        ‖majorArcDiscrepancy N α‖ ^ 2 =
      ∫ β in (0 : ℝ)..(1 / ((M₀ : ℝ) + 1)), arcSubNormSq 1 0 N β := by
    have hL0 : (Rat.fareyLeftCut M₀ 0 : ℝ) = 0 := by simp
    have hR0 : (Rat.fareyRightCut M₀ 0 : ℝ) = 1 / ((M₀ : ℝ) + 1) := by
      rw [Rat.fareyRightCut_zero_right hM₀]; push_cast; rfl
    have hle : (Rat.fareyLeftCut M₀ 0 : ℝ) ≤ (Rat.fareyRightCut M₀ 0 : ℝ) := by
      rw [hL0, hR0]; positivity
    have hcongr : ∫ α in (Rat.fareyLeftCut M₀ 0 : ℝ)..(Rat.fareyRightCut M₀ 0 : ℝ),
          ‖majorArcDiscrepancy N α‖ ^ 2 =
        ∫ α in (Rat.fareyLeftCut M₀ 0 : ℝ)..(Rat.fareyRightCut M₀ 0 : ℝ),
          arcSubNormSq 1 0 N α := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ α ∂MeasureTheory.volume, α ≠ (Rat.fareyRightCut M₀ 0 : ℝ) := by
        rw [ae_iff, show {α : ℝ | ¬ α ≠ (Rat.fareyRightCut M₀ 0 : ℝ)} =
            {(Rat.fareyRightCut M₀ 0 : ℝ)} by ext α; simp]
        exact measure_singleton _
      filter_upwards [hne] with α hα_ne hαI
      rw [Set.uIoc_of_le hle] at hαI
      have h := majorArcDiscrepancy_norm_sq_eq_arcSubNormSq_of_mem_Ioo hN le_rfl
        (Nat.coprime_one_right 0)
        (by rw [Nat.cast_zero, zero_div]; exact Rat.zero_mem_fareyFinset hM₀)
        (by simpa using And.intro hαI.1 (lt_of_le_of_ne hαI.2 hα_ne))
      simpa using h
    rw [hcongr, hL0, hR0]
  have h10_eq :
      (∫ α in (Rat.fareyLeftCut M₀ 1 : ℝ)..(Rat.fareyRightCut M₀ 1 : ℝ),
          ‖majorArcDiscrepancy N α‖ ^ 2) +
        (∫ α in (Rat.fareyLeftCut M₀ 0 : ℝ)..(Rat.fareyRightCut M₀ 0 : ℝ),
          ‖majorArcDiscrepancy N α‖ ^ 2) =
      ∫ β in (-1 / ((M₀ : ℝ) + 1))..(1 / ((M₀ : ℝ) + 1)), arcSubNormSq 1 0 N β := by
    rw [h1_eq, h0_eq]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_arcSubNormSq 1 0 hN_pos (-1 / ((M₀ : ℝ) + 1)) 0)
      (intervalIntegrable_arcSubNormSq 1 0 hN_pos 0 (1 / ((M₀ : ℝ) + 1)))
  have hrest_eq : ∀ r ∈ (Rat.fareyHalfOpenFinset M₀).erase 0,
      ∫ α in (Rat.fareyLeftCut M₀ r : ℝ)..(Rat.fareyRightCut M₀ r : ℝ),
          ‖majorArcDiscrepancy N α‖ ^ 2 =
        ∫ β in ((Rat.fareyLeftCut M₀ r : ℝ) - (r : ℝ))..
            ((Rat.fareyRightCut M₀ r : ℝ) - (r : ℝ)),
          arcSubNormSq r.den r.num.natAbs N β := fun r hr ↦ by
    have hr_ho := (Finset.mem_erase.mp hr).2
    have hr_fin := Rat.fareyHalfOpenFinset_subset_fareyFinset M₀ hr_ho
    obtain ⟨⟨hr_nn, _⟩, _⟩ := Rat.mem_fareyHalfOpenFinset.mp hr_ho
    have ha_nn : 0 ≤ r.num := Rat.num_nonneg.mpr hr_nn
    have ha_eq : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg ha_nn
    have hrat_eq : ((r.num.natAbs : ℚ) / (r.den : ℚ)) = r := by
      rw [← Int.cast_natCast, ha_eq, Rat.num_div_den]
    have hratR : (r.num.natAbs : ℝ) / (r.den : ℝ) = (r : ℝ) := by
      have h := congrArg (Rat.cast : ℚ → ℝ) hrat_eq
      push_cast at h; exact h
    have hle : (Rat.fareyLeftCut M₀ r : ℝ) ≤ (Rat.fareyRightCut M₀ r : ℝ) := Rat.cast_le.mpr
      ((Rat.fareyLeftCut_le_self hr_fin).trans (Rat.self_le_fareyRightCut hr_fin))
    have hcongr : ∫ α in (Rat.fareyLeftCut M₀ r : ℝ)..(Rat.fareyRightCut M₀ r : ℝ),
          ‖majorArcDiscrepancy N α‖ ^ 2 =
        ∫ α in (Rat.fareyLeftCut M₀ r : ℝ)..(Rat.fareyRightCut M₀ r : ℝ),
          arcSubNormSq r.den r.num.natAbs N (α - (r : ℝ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ α ∂MeasureTheory.volume, α ≠ (Rat.fareyRightCut M₀ r : ℝ) := by
        rw [ae_iff, show {α : ℝ | ¬ α ≠ (Rat.fareyRightCut M₀ r : ℝ)} =
            {(Rat.fareyRightCut M₀ r : ℝ)} by ext α; simp]
        exact measure_singleton _
      filter_upwards [hne] with α hα_ne hαI
      rw [Set.uIoc_of_le hle] at hαI
      have h := majorArcDiscrepancy_norm_sq_eq_arcSubNormSq_of_mem_Ioo hN r.den_pos r.reduced
        (by rw [hrat_eq]; exact hr_fin)
        (by rw [hrat_eq]; exact ⟨hαI.1, lt_of_le_of_ne hαI.2 hα_ne⟩)
      rwa [hratR] at h
    rw [hcongr, intervalIntegral.integral_comp_sub_right (arcSubNormSq r.den r.num.natAbs N)
      (r : ℝ)]
  rw [h10_eq, Finset.sum_congr rfl hrest_eq]

/-- Conditional full $[0, 1]$ mean-square discrepancy bound (`[BP, Lemma 4]`, full-interval
bound): assuming `GeneralizedRiemannHypothesis`, for every $\varepsilon > 0$ there exists $C > 0$
such that for all $N \ge 2$,
$$\int_0^1 \|\Xi(\alpha; N)\|^2\,d\alpha \le C N^{3/4 + \varepsilon}.$$ -/
theorem exists_integral_zero_one_majorArcDiscrepancy_sq_le
    (hGRH : GeneralizedRiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℝ}, 2 ≤ N →
      ∫ α in (0 : ℝ)..1, ‖majorArcDiscrepancy N α‖ ^ 2 ≤ C * N ^ (3 / 4 + ε) := by
  let δ : ℝ := min (1 / 8) (ε / 2)
  let η : ℝ := δ / 5
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ4 : δ < 1 / 4 := hδ8.trans_lt (by norm_num)
  have hη : 0 < η := div_pos hδ0 (by norm_num)
  have hα_nn : 0 ≤ 3 / 2 - 2 * δ + 4 * η := by dsimp [η]; linarith
  have hα_le : 3 / 2 - 2 * δ + 4 * η ≤ 2 := by dsimp [η]; linarith
  obtain ⟨C₀, hC₀, hPlanch⟩ := sum_Icc_coprime_integral_arcSubNormSq_le hGRH hδ0 hδ4 hη
    hα_nn hα_le
  refine ⟨4 * C₀, by positivity, fun {N} hN2 ↦ ?_⟩
  have hN₁ : 1 ≤ N := by linarith only [hN2]
  have hN_pos : 0 < N := by linarith only [hN2]
  set M₀ : ℕ := ⌊Real.sqrt N⌋₊
  have hM₀ : 1 ≤ M₀ := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hN₁)
  have hM₀_le : (M₀ : ℝ) ≤ Real.sqrt N := Nat.floor_le (Real.sqrt_nonneg N)
  have hsqrt1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN₁
  let B : ℕ → ℝ := fun q ↦ 1 / ((q : ℝ) * ((M₀ : ℝ) + 1))
  let Φ : ℚ → ℝ := fun r ↦ ∫ β in (-B r.den)..(B r.den), arcSubNormSq r.den r.num.natAbs N β
  have hterm_le : ∀ r ∈ Rat.fareyHalfOpenFinset M₀,
      (if r = 0 then ∫ β in (-1 / ((M₀ : ℝ) + 1))..(1 / ((M₀ : ℝ) + 1)), arcSubNormSq 1 0 N β
       else ∫ β in ((Rat.fareyLeftCut M₀ r : ℝ) - (r : ℝ))..
           ((Rat.fareyRightCut M₀ r : ℝ) - (r : ℝ)),
         arcSubNormSq r.den r.num.natAbs N β) ≤ Φ r := fun r hr ↦ by
    by_cases hr0 : r = 0
    · subst hr0; dsimp [Φ, B]; simp [neg_div]
    · simp only [hr0, ↓reduceIte]; dsimp [Φ]
      have hr_fin := Rat.fareyHalfOpenFinset_subset_fareyFinset M₀ hr
      obtain ⟨⟨hr_nn, hr_lt1⟩, _⟩ := Rat.mem_fareyHalfOpenFinset.mp hr
      have hr_pos := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      have hL_le : -B r.den ≤ (Rat.fareyLeftCut M₀ r : ℝ) - (r : ℝ) := by
        have h1 := Rat.cast_le (K := ℝ).mpr (Rat.sub_fareyLeftCut_le hr_fin hr_pos)
        push_cast at h1; dsimp [B]; linarith
      have hR_le : (Rat.fareyRightCut M₀ r : ℝ) - (r : ℝ) ≤ B r.den := by
        have h1 := Rat.cast_le (K := ℝ).mpr (Rat.fareyRightCut_sub_le hr_fin hr_lt1)
        push_cast at h1; dsimp [B]; exact h1
      have hle_mid : (Rat.fareyLeftCut M₀ r : ℝ) - (r : ℝ) ≤
          (Rat.fareyRightCut M₀ r : ℝ) - (r : ℝ) := by
        have h1 := Rat.cast_le (K := ℝ).mpr
          ((Rat.fareyLeftCut_le_self hr_fin).trans (Rat.self_le_fareyRightCut hr_fin))
        linarith
      exact intervalIntegral.integral_mono_interval hL_le hle_mid hR_le
        (Eventually.of_forall fun β ↦ arcSubNormSq_nonneg r.den r.num.natAbs N β)
        (intervalIntegrable_arcSubNormSq r.den r.num.natAbs hN_pos (-B r.den) (B r.den))
  have hsum_farey :
      (∫ β in (-1 / ((M₀ : ℝ) + 1))..(1 / ((M₀ : ℝ) + 1)), arcSubNormSq 1 0 N β) +
          ∑ r ∈ (Rat.fareyHalfOpenFinset M₀).erase 0,
            ∫ β in ((Rat.fareyLeftCut M₀ r : ℝ) - (r : ℝ))..
                ((Rat.fareyRightCut M₀ r : ℝ) - (r : ℝ)),
              arcSubNormSq r.den r.num.natAbs N β ≤
        ∑ r ∈ Rat.fareyHalfOpenFinset M₀, Φ r := by
    have hsplit_if :
        (∫ β in (-1 / ((M₀ : ℝ) + 1))..(1 / ((M₀ : ℝ) + 1)), arcSubNormSq 1 0 N β) +
            ∑ r ∈ (Rat.fareyHalfOpenFinset M₀).erase 0,
              ∫ β in ((Rat.fareyLeftCut M₀ r : ℝ) - (r : ℝ))..
                  ((Rat.fareyRightCut M₀ r : ℝ) - (r : ℝ)),
                arcSubNormSq r.den r.num.natAbs N β =
          ∑ r ∈ Rat.fareyHalfOpenFinset M₀,
            (if r = 0 then
                ∫ β in (-1 / ((M₀ : ℝ) + 1))..(1 / ((M₀ : ℝ) + 1)), arcSubNormSq 1 0 N β
             else ∫ β in ((Rat.fareyLeftCut M₀ r : ℝ) - (r : ℝ))..
                 ((Rat.fareyRightCut M₀ r : ℝ) - (r : ℝ)),
               arcSubNormSq r.den r.num.natAbs N β) := by
      have h0_mem := Rat.zero_mem_fareyHalfOpenFinset hM₀
      conv_rhs => rw [← Finset.insert_erase h0_mem, Finset.sum_insert (Finset.notMem_erase 0 _)]
      simp only [↓reduceIte, add_right_inj]
      exact (Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_erase.mp hr).1]).symm
    rw [hsplit_if]
    exact Finset.sum_le_sum hterm_le
  have hsum_coprime : ∑ r ∈ Rat.fareyHalfOpenFinset M₀, Φ r =
      ∑ q ∈ Finset.Icc 1 M₀, ∑ a ∈ (Finset.range q).filter (·.Coprime q),
        ∫ β in (-B q)..(B q), arcSubNormSq q a N β := by
    rw [sum_fareyHalfOpenFinset_eq_sum_coprime M₀ Φ]
    refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun a ha ↦ ?_
    have hq1 := (Finset.mem_Icc.mp hq).1
    have hcop := (Finset.mem_filter.mp ha).2
    have hden := den_natCast_div_eq hq1 hcop
    have hnum_eq : (((a : ℚ) / (q : ℚ)).num.natAbs) = a := by
      have hnumZ : ((a : ℚ) / (q : ℚ)).num = (a : ℤ) := by
        simpa using Rat.num_div_eq_of_coprime (a := (a : ℤ)) (b := (q : ℤ))
          (by exact_mod_cast hq1) (by simpa using hcop)
      rw [hnumZ]; simp
    dsimp [Φ]; rw [hden, hnum_eq]
  have hB_spec : ∀ q ∈ Finset.Icc 1 M₀, 0 < B q ∧ N * B q ≤ Real.sqrt N / (q : ℝ) :=
    fun q hq ↦ by
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
      have hne_m : (M₀ : ℝ) + 1 ≠ 0 := by positivity
      have hlt : Real.sqrt N < (M₀ : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt N)
      have hN_div : N / ((M₀ : ℝ) + 1) ≤ Real.sqrt N := by
        calc N / ((M₀ : ℝ) + 1) ≤ N / Real.sqrt N :=
              div_le_div_of_nonneg_left hN_pos.le (by positivity) hlt.le
          _ = Real.sqrt N := by
              rw [div_eq_iff (by positivity), Real.mul_self_sqrt hN_pos.le]
      refine ⟨by dsimp [B]; positivity, ?_⟩
      dsimp [B]
      rw [show N * (1 / ((q : ℝ) * ((M₀ : ℝ) + 1))) = (N / ((M₀ : ℝ) + 1)) / (q : ℝ) by
        field_simp [hq_pos.ne', hne_m]]
      exact div_le_div_of_nonneg_right hN_div hq_pos.le
  have hpl_bd := hPlanch (M := M₀) (N := N) (K := Real.sqrt N) (B := B) hN2 hsqrt1 hM₀_le hB_spec
  have hN_exp_eq : N ^ (-1 / 2 + 2 * δ) * (Real.sqrt N) ^ (5 / 2 - 2 * δ + 5 * η) =
      N ^ (3 / 4 + δ + (5 / 2) * η) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
    congr 1; ring
  have hN_exp_le : N ^ (3 / 4 + δ + (5 / 2) * η) ≤ N ^ (3 / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN₁
      (by dsimp [δ, η]; linarith [min_le_right (1 / 8 : ℝ) (ε / 2)])
  calc ∫ α in (0 : ℝ)..1, ‖majorArcDiscrepancy N α‖ ^ 2
      = (∫ β in (-1 / ((M₀ : ℝ) + 1))..(1 / ((M₀ : ℝ) + 1)), arcSubNormSq 1 0 N β) +
          ∑ r ∈ (Rat.fareyHalfOpenFinset M₀).erase 0,
            ∫ β in ((Rat.fareyLeftCut M₀ r : ℝ) - (r : ℝ))..
                ((Rat.fareyRightCut M₀ r : ℝ) - (r : ℝ)),
              arcSubNormSq r.den r.num.natAbs N β :=
        integral_zero_one_discrepancy_eq_sum_fareyHalfOpen hN₁
    _ ≤ ∑ r ∈ Rat.fareyHalfOpenFinset M₀, Φ r := hsum_farey
    _ = ∑ q ∈ Finset.Icc 1 M₀, ∑ a ∈ (Finset.range q).filter (·.Coprime q),
          ∫ β in (-B q)..(B q), arcSubNormSq q a N β := hsum_coprime
    _ ≤ 4 * C₀ * N ^ (-1 / 2 + 2 * δ) * (Real.sqrt N) ^ (5 / 2 - 2 * δ + 5 * η) := hpl_bd
    _ = 4 * C₀ * (N ^ (-1 / 2 + 2 * δ) * (Real.sqrt N) ^ (5 / 2 - 2 * δ + 5 * η)) := by ring
    _ = 4 * C₀ * N ^ (3 / 4 + δ + (5 / 2) * η) := by rw [hN_exp_eq]
    _ ≤ 4 * C₀ * N ^ (3 / 4 + ε) := mul_le_mul_of_nonneg_left hN_exp_le (by positivity)

end MajorArcDiscrepancyMoment

end Papers.arxiv_2609_03961
