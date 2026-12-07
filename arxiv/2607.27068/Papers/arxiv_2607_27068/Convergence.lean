module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Bačák, "The Kaplan-Meier estimator
   as a limit function of Efron's self-consistency iterations", arXiv:2607.27068v2,
   https://arxiv.org/abs/2607.27068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27068.Defs

import Papers.arxiv_2607_27068.AffineIteration

/-!
# Uniform Convergence of Efron's Self-Consistency Iterations to the Kaplan–Meier Estimator

Positivity, global self-consistency, uniqueness on `(-∞, maxObservedTime t)`, ordered-sample
tie-block formulas, and uniform convergence of Efron's iterative self-consistency scheme on
`(-∞, maxObservedTime t)` to the Kaplan–Meier product-limit survival estimator for any starting
survival function, together with a concrete tied mixed-censoring witness.

## Main declarations

- `Papers.arxiv_2607_27068.kaplanMeier_pos_of_censored`,
  `Papers.arxiv_2607_27068.kaplanMeier_pos_of_lt_maxObservedTime`: strict positivity of
  `kaplanMeier` at censored observation times and everywhere strictly below `maxObservedTime t`.
- `Papers.arxiv_2607_27068.efronMap_kaplanMeier`,
  `Papers.arxiv_2607_27068.isSelfConsistentEstimator_kaplanMeier`: global fixed-point and
  self-consistency properties of `kaplanMeier`.
- `Papers.arxiv_2607_27068.firstTieIndex`, `Papers.arxiv_2607_27068.lastTieIndex`,
  `Papers.arxiv_2607_27068.atRiskCount_eq_card_sub_add_ties_of_monotone`,
  `Papers.arxiv_2607_27068.kaplanMeier_apply_eq_one_sub_mul_prev_of_monotone`: ordered-sample
  tie-block bounds, at-risk decomposition, and multiplicative Kaplan–Meier recursion.
- `Papers.arxiv_2607_27068.eqOn_kaplanMeier_of_efronMap_eq_on_Iio`,
  `Papers.arxiv_2607_27068.eqOn_kaplanMeier_of_isSelfConsistentEstimator`: uniqueness of fixed
  points of `efronMap` and self-consistent estimators on `(-∞, maxObservedTime t)`.
- `Papers.arxiv_2607_27068.tendstoUniformlyOn_efronIter_kaplanMeier`,
  `Papers.arxiv_2607_27068.tendstoUniformlyOn_efronIter_kaplanMeier_fin`,
  `Papers.arxiv_2607_27068.efron_selfConsistency_convergence`: uniform convergence of `efronIter`
  to `kaplanMeier` on `(-∞, maxObservedTime t)` from any starting survival function, plus
  ordered-sample existence and uniqueness.
- `Papers.arxiv_2607_27068.efron_convergence_tied_mixed_witness`: concrete `Fin 4` tied
  mixed-censoring non-vacuity witness starting from `logisticSurvival`.

## Source correspondence

Cited from `selfconsistency.tex`:
- `\label{thm:main}` (Steps 2, 2a, 2b, 3, 4, `\label{eq:bk-notation}`, `\label{eq:iter-bk}`,
  `\label{eq:adhoc}`, `\label{eq:estim1}`, `\label{eq:adhoc-limit2}`):
  `tendstoUniformlyOn_efronIter_kaplanMeier`, `tendstoUniformlyOn_efronIter_kaplanMeier_fin`,
  `efron_selfConsistency_convergence`.
- `\label{thm:main}` (Step 5): `eqOn_kaplanMeier_of_efronMap_eq_on_Iio`,
  `eqOn_kaplanMeier_of_isSelfConsistentEstimator`.
- `\label{thm:main}` (Step 6 and tie-block indices): `firstTieIndex`, `lastTieIndex`,
  `atRiskCount_eq_card_sub_add_ties_of_monotone`,
  `kaplanMeier_apply_eq_one_sub_mul_prev_of_monotone`, `kaplanMeier_pos_of_censored`,
  `kaplanMeier_pos_of_lt_maxObservedTime`, `efronMap_kaplanMeier`,
  `isSelfConsistentEstimator_kaplanMeier`.
-/

public section

open Filter Function ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2607_27068

/-! ### Positivity and global self-consistency of `kaplanMeier` -/

section GlobalSelfConsistency

private lemma eventCountAt_lt_atRiskCount_of_mem_gt {ι : Type*} [Fintype ι]
    {t : ι → ℝ} (δ : ι → Bool) {u : ℝ} {j : ι} (hgt : u < t j) :
    eventCountAt t δ u < atRiskCount t u := by
  rw [eventCountAt_def, atRiskCount_def]
  refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.1.ge
  · have hj : j ∈ Finset.univ.filter fun k ↦ u ≤ t k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt.le⟩
    have hj' := Finset.mem_filter.mp (hsub hj)
    exact hgt.ne' hj'.2.1

/-- The Kaplan–Meier estimator is strictly positive at any observed censored time `t i`
(`δ i = false`). -/
theorem kaplanMeier_pos_of_censored {ι : Type*} [Fintype ι] {t : ι → ℝ} {δ : ι → Bool} {i : ι}
    (hδ : δ i = false) :
    0 < kaplanMeier t δ (t i) := by
  rw [kaplanMeier_pos_iff]
  intro u _ hux
  rw [eventCountAt_def, atRiskCount_def]
  refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.1.ge
  · have hi : i ∈ Finset.univ.filter fun k ↦ u ≤ t k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hux⟩
    have hi' := Finset.mem_filter.mp (hsub hi)
    simp [hδ] at hi'

/-- Strictly below `maxObservedTime t`, the Kaplan–Meier estimator is strictly positive. -/
theorem kaplanMeier_pos_of_lt_maxObservedTime {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ι → ℝ} (δ : ι → Bool) {x : ℝ} (hx : x < maxObservedTime t) :
    0 < kaplanMeier t δ x := by
  obtain ⟨j, hj⟩ := exists_eq_maxObservedTime t
  rw [kaplanMeier_pos_iff]
  intro u _ hux
  exact eventCountAt_lt_atRiskCount_of_mem_gt δ (hux.trans_lt (hj ▸ hx))

private lemma filter_image_le_max_props {ι : Type*} [Fintype ι] (t : ι → ℝ) {x : ℝ}
    (hF : ((Finset.univ.image t).filter (· ≤ x)).Nonempty) :
    let F := (Finset.univ.image t).filter (· ≤ x)
    let u := F.max' hF
    (Finset.univ.image t).filter (· ≤ u) = F ∧
      (Finset.univ.filter fun i ↦ x < t i) = Finset.univ.filter fun i ↦ u < t i := by
  classical
  dsimp only
  set F := (Finset.univ.image t).filter (· ≤ x)
  set u := F.max' hF
  have huF : u ∈ F := F.max'_mem hF
  have hux : u ≤ x := (Finset.mem_filter.mp huF).2
  refine ⟨?_, ?_⟩
  · ext w
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hwD, hwu⟩ ↦ ⟨hwD, hwu.trans hux⟩,
      fun ⟨hwD, hwx⟩ ↦ ⟨hwD, F.le_max' w (Finset.mem_filter.mpr ⟨hwD, hwx⟩)⟩⟩
  · ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hxi ↦ hux.trans_lt hxi, fun hui ↦ lt_of_not_ge fun hle ↦ ?_⟩
    have htiF : t i ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem t (Finset.mem_univ i), hle⟩
    exact hui.not_ge (F.le_max' (t i) htiF)

private lemma lt_minObservedTime_of_filter_image_le_empty {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ι → ℝ} {x : ℝ} (hemp : (Finset.univ.image t).filter (· ≤ x) = ∅) :
    x < minObservedTime t := by
  rw [lt_minObservedTime_iff]
  intro i
  refine lt_of_not_ge fun hle ↦ ?_
  have hmem : t i ∈ (Finset.univ.image t).filter (· ≤ x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem t (Finset.mem_univ i), hle⟩
  simp [hemp] at hmem

private lemma efronMap_kaplanMeier_invariant {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) (δ : ι → Bool) :
    ∀ n : ℕ, ∀ x : ℝ,
      ((Finset.univ.image t).filter (· ≤ x)).card = n →
      0 < kaplanMeier t δ x →
      1 - (∑ u ∈ (Finset.univ.image t).filter (· ≤ x),
        (censoredCountAt t δ u : ℝ) / kaplanMeier t δ u) / (Fintype.card ι : ℝ) =
          empiricalSurvival t x / kaplanMeier t δ x := by
  classical
  have hm_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm_ne : (Fintype.card ι : ℝ) ≠ 0 := hm_pos.ne'
  intro n
  induction n with
  | zero =>
    intro x hcard _
    have hF_empty : (Finset.univ.image t).filter (· ≤ x) = ∅ := Finset.card_eq_zero.mp hcard
    have hx_lt : x < minObservedTime t := lt_minObservedTime_of_filter_image_le_empty hF_empty
    have hKx : kaplanMeier t δ x = 1 := by
      rw [kaplanMeier_eq_prod_image, hF_empty, Finset.prod_empty]
    rw [hF_empty, Finset.sum_empty, zero_div, sub_zero, hKx,
      empiricalSurvival_eq_one_of_lt_minObservedTime hx_lt, div_one]
  | succ k ih =>
    intro x hcard hKx_pos
    set F : Finset ℝ := (Finset.univ.image t).filter (· ≤ x)
    have hF : F.Nonempty := Finset.card_pos.mp (by omega)
    set u : ℝ := F.max' hF
    set G : Finset ℝ := F.erase u
    have huF : u ∈ F := F.max'_mem hF
    have hux : u ≤ x := (Finset.mem_filter.mp huF).2
    have huD : u ∈ Finset.univ.image t := (Finset.mem_filter.mp huF).1
    have hKu_pos : 0 < kaplanMeier t δ u := hKx_pos.trans_le (antitone_kaplanMeier t δ hux)
    obtain ⟨hFilter_u, hgt_u⟩ := filter_image_le_max_props t hF
    have hKx_eq_Ku : kaplanMeier t δ x = kaplanMeier t δ u := by
      rw [kaplanMeier_eq_prod_image, kaplanMeier_eq_prod_image, hFilter_u]
    have he_x : empiricalSurvival t x =
        ((Finset.univ.filter fun i ↦ u < t i).card : ℝ) / (Fintype.card ι : ℝ) := by
      rw [empiricalSurvival_def, hgt_u]
    have hcardG : G.card = k := by
      rw [Finset.card_erase_of_mem huF, hcard]
      rfl
    have hPart : (atRiskCount t u : ℝ) =
        (eventCountAt t δ u : ℝ) + (censoredCountAt t δ u : ℝ) +
          ((Finset.univ.filter fun i ↦ u < t i).card : ℝ) := by
      exact_mod_cast atRiskCount_eq_eventCountAt_add_censoredCountAt_add_card_gt t δ u
    rcases G.eq_empty_or_nonempty with hGe | hGne
    · have hF_eq : F = {u} := by
        dsimp only [G] at hGe
        rw [← Finset.insert_erase huF, hGe]
        rfl
      have hYu : atRiskCount t u = Fintype.card ι := by
        rw [atRiskCount_def, ← Finset.card_univ]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine le_of_not_gt fun htiu ↦ ?_
        have htiF : t i ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem t (Finset.mem_univ i), htiu.le.trans hux⟩
        have htiG : t i ∈ G := Finset.mem_erase.mpr ⟨htiu.ne, htiF⟩
        simp [hGe] at htiG
      have hKu_val : kaplanMeier t δ u =
          (censoredCountAt t δ u : ℝ) / (Fintype.card ι : ℝ) + empiricalSurvival t x := by
        have hprod : kaplanMeier t δ u = 1 - (eventCountAt t δ u : ℝ) / (Fintype.card ι : ℝ) := by
          rw [kaplanMeier_eq_prod_image, show (Finset.univ.image t).filter (· ≤ x) = F from rfl,
            hF_eq, Finset.prod_singleton] at hKx_eq_Ku
          rw [← hKx_eq_Ku, hYu]
        have hm_eq : (Fintype.card ι : ℝ) = (eventCountAt t δ u : ℝ) + (censoredCountAt t δ u : ℝ) +
            ((Finset.univ.filter fun i ↦ u < t i).card : ℝ) := by
          simpa [hYu] using hPart
        rw [hprod, he_x]
        field_simp [hm_ne]
        linarith
      rw [hF_eq, Finset.sum_singleton, hKx_eq_Ku]
      have hKu_ne : kaplanMeier t δ u ≠ 0 := hKu_pos.ne'
      have hmul_val : kaplanMeier t δ u * (Fintype.card ι : ℝ) =
          (censoredCountAt t δ u : ℝ) + (Fintype.card ι : ℝ) * empiricalSurvival t x := by
        rw [hKu_val]
        field_simp [hm_ne]
      field_simp [hm_ne, hKu_ne]
      linarith [hmul_val]
    · set v : ℝ := G.max' hGne
      have hvG : v ∈ G := G.max'_mem hGne
      have hvu : v < u :=
        lt_of_le_of_ne (F.le_max' v (Finset.mem_of_mem_erase hvG)) (Finset.ne_of_mem_erase hvG)
      have hKv_pos : 0 < kaplanMeier t δ v := hKu_pos.trans_le (antitone_kaplanMeier t δ hvu.le)
      have hFilter_v : (Finset.univ.image t).filter (· ≤ v) = G := by
        ext w
        dsimp only [G, F]
        simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun ⟨hwD, hwv⟩ ↦ ⟨(hwv.trans_lt hvu).ne, hwD, (hwv.trans hvu.le).trans hux⟩,
          fun ⟨hwu, hwD, hwx⟩ ↦ ⟨hwD, G.le_max' w (Finset.mem_erase.mpr
            ⟨hwu, Finset.mem_filter.mpr ⟨hwD, hwx⟩⟩)⟩⟩
      have hgt_v : (Finset.univ.filter fun i ↦ v < t i).card = atRiskCount t u := by
        rw [atRiskCount_def]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hvi ↦ le_of_not_gt fun htiu ↦ ?_, fun hui ↦ hvu.trans_le hui⟩
        have htiF : t i ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem t (Finset.mem_univ i), htiu.le.trans hux⟩
        have htiG : t i ∈ G := Finset.mem_erase.mpr ⟨htiu.ne, htiF⟩
        exact hvi.not_ge (G.le_max' (t i) htiG)
      have he_v : empiricalSurvival t v = (atRiskCount t u : ℝ) / (Fintype.card ι : ℝ) := by
        rw [empiricalSurvival_def, hgt_v]
      have hYu_pos : 0 < (atRiskCount t u : ℝ) := by
        obtain ⟨i, _, hti⟩ := Finset.mem_image.mp huD
        rw [atRiskCount_def]
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, hti.ge⟩⟩)
      have hKu_mul : kaplanMeier t δ u = kaplanMeier t δ v *
          (((censoredCountAt t δ u : ℝ) + ((Finset.univ.filter fun i ↦ u < t i).card : ℝ)) /
            (atRiskCount t u : ℝ)) := by
        have hprod_u : kaplanMeier t δ u =
            (1 - (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)) * kaplanMeier t δ v := by
          rw [kaplanMeier_eq_prod_image, hFilter_u,
            show (Finset.univ.image t).filter (· ≤ x) = F from rfl,
            ← Finset.insert_erase huF, Finset.prod_insert (Finset.notMem_erase u F),
            kaplanMeier_eq_prod_image, hFilter_v]
        have hfac : 1 - (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ) =
            ((censoredCountAt t δ u : ℝ) + ((Finset.univ.filter fun i ↦ u < t i).card : ℝ)) /
              (atRiskCount t u : ℝ) := by
          field_simp [hYu_pos.ne']
          linarith [hPart]
        rw [hprod_u, hfac, mul_comm]
      have hih := ih v (by rw [hFilter_v]; exact hcardG) hKv_pos
      rw [hFilter_v, he_v] at hih
      rw [← Finset.insert_erase huF, Finset.sum_insert (Finset.notMem_erase u F), add_div,
        sub_add_eq_sub_sub_swap, hih, hKx_eq_Ku, he_x]
      have hKu_ne : kaplanMeier t δ u ≠ 0 := hKu_pos.ne'
      have hKv_ne : kaplanMeier t δ v ≠ 0 := hKv_pos.ne'
      have hYu_ne : (atRiskCount t u : ℝ) ≠ 0 := hYu_pos.ne'
      have hsum_ne :
          (censoredCountAt t δ u : ℝ) + ((Finset.univ.filter fun i ↦ u < t i).card : ℝ) ≠ 0 := by
        intro h0
        rw [h0, zero_div, mul_zero] at hKu_mul
        exact hKu_ne hKu_mul
      rw [hKu_mul]
      field_simp [hm_ne, hKu_ne, hKv_ne, hYu_ne, hsum_ne]
      ring

/-- The Kaplan–Meier estimator is a global fixed point of Efron's self-consistency operator
`efronMap t δ` on all of `ℝ`. -/
theorem efronMap_kaplanMeier {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    efronMap t δ (kaplanMeier t δ) x = kaplanMeier t δ x := by
  by_cases hpos : 0 < kaplanMeier t δ x
  · have hinv := efronMap_kaplanMeier_invariant t δ _ x rfl hpos
    have hK_ne : kaplanMeier t δ x ≠ 0 := hpos.ne'
    have hmul := congrArg (· * kaplanMeier t δ x) hinv
    rw [div_mul_cancel₀ _ hK_ne, sub_mul, one_mul, div_mul_eq_mul_div, Finset.sum_mul] at hmul
    rw [efronMap_eq_sum_image]
    have hsum : ∑ u ∈ (Finset.univ.image t).filter (· ≤ x),
        (censoredCountAt t δ u : ℝ) * (kaplanMeier t δ x / kaplanMeier t δ u) =
        ∑ u ∈ (Finset.univ.image t).filter (· ≤ x),
          ((censoredCountAt t δ u : ℝ) / kaplanMeier t δ u) * kaplanMeier t δ x :=
      Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hsum]
    linarith
  · have hK0 : kaplanMeier t δ x = 0 :=
      le_antisymm (not_lt.mp hpos) (kaplanMeier_nonneg t δ x)
    have hmax : maxObservedTime t ≤ x :=
      not_lt.mp fun hlt ↦ hpos (kaplanMeier_pos_of_lt_maxObservedTime δ hlt)
    rw [efronMap_eq_sum_image, empiricalSurvival_eq_zero_of_maxObservedTime_le hmax, hK0]
    simp

/-- For every nonempty finite right-censored sample `(t, δ)`, `kaplanMeier t δ` is a
self-consistent estimator. -/
theorem isSelfConsistentEstimator_kaplanMeier {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) (δ : ι → Bool) :
    IsSelfConsistentEstimator t δ (kaplanMeier t δ) := by
  rw [isSelfConsistentEstimator_iff]
  exact ⟨antitone_kaplanMeier t δ, rightContinuous_kaplanMeier t δ,
    tendsto_kaplanMeier_atBot t δ, kaplanMeier_nonneg t δ, efronMap_kaplanMeier t δ⟩

/-! ### Ordered-sample tie-block index bounds and Step 6 recursion -/

/-- Least index `i : Fin m` sharing the observed value `t n`. -/
noncomputable def firstTieIndex {m : ℕ} (t : Fin m → ℝ) (n : Fin m) : Fin m :=
  (Finset.univ.filter fun i : Fin m ↦ t i = t n).min'
    ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, rfl⟩⟩

/-- Definitional expansion of `firstTieIndex`. -/
theorem firstTieIndex_def {m : ℕ} (t : Fin m → ℝ) (n : Fin m) :
    firstTieIndex t n =
      (Finset.univ.filter fun i : Fin m ↦ t i = t n).min'
        ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, rfl⟩⟩ := by rfl

/-- Greatest index `i : Fin m` sharing the observed value `t n`. -/
noncomputable def lastTieIndex {m : ℕ} (t : Fin m → ℝ) (n : Fin m) : Fin m :=
  (Finset.univ.filter fun i : Fin m ↦ t i = t n).max'
    ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, rfl⟩⟩

/-- Definitional expansion of `lastTieIndex`. -/
theorem lastTieIndex_def {m : ℕ} (t : Fin m → ℝ) (n : Fin m) :
    lastTieIndex t n =
      (Finset.univ.filter fun i : Fin m ↦ t i = t n).max'
        ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, rfl⟩⟩ := by rfl

/-- `firstTieIndex t n` satisfies `t (firstTieIndex t n) = t n`. -/
theorem apply_firstTieIndex {m : ℕ} (t : Fin m → ℝ) (n : Fin m) :
    t (firstTieIndex t n) = t n := by
  rw [firstTieIndex_def]
  exact (Finset.mem_filter.mp
    ((Finset.univ.filter fun i : Fin m ↦ t i = t n).min'_mem _)).2

/-- `lastTieIndex t n` satisfies `t (lastTieIndex t n) = t n`. -/
theorem apply_lastTieIndex {m : ℕ} (t : Fin m → ℝ) (n : Fin m) :
    t (lastTieIndex t n) = t n := by
  rw [lastTieIndex_def]
  exact (Finset.mem_filter.mp
    ((Finset.univ.filter fun i : Fin m ↦ t i = t n).max'_mem _)).2

/-- `firstTieIndex t n ≤ n`. -/
theorem firstTieIndex_le {m : ℕ} (t : Fin m → ℝ) (n : Fin m) :
    firstTieIndex t n ≤ n := by
  rw [firstTieIndex_def]
  exact (Finset.univ.filter fun i : Fin m ↦ t i = t n).min'_le n
    (Finset.mem_filter.mpr ⟨Finset.mem_univ n, rfl⟩)

/-- `n ≤ lastTieIndex t n`. -/
theorem le_lastTieIndex {m : ℕ} (t : Fin m → ℝ) (n : Fin m) :
    n ≤ lastTieIndex t n := by
  rw [lastTieIndex_def]
  exact (Finset.univ.filter fun i : Fin m ↦ t i = t n).le_max' n
    (Finset.mem_filter.mpr ⟨Finset.mem_univ n, rfl⟩)

/-- `firstTieIndex t n ≤ lastTieIndex t n`. -/
theorem firstTieIndex_le_lastTieIndex {m : ℕ} (t : Fin m → ℝ) (n : Fin m) :
    firstTieIndex t n ≤ lastTieIndex t n :=
  (firstTieIndex_le t n).trans (le_lastTieIndex t n)

/-- For a monotone sample `t : Fin m → ℝ`, `t i = t n` if and only if
`firstTieIndex t n ≤ i ∧ i ≤ lastTieIndex t n`. -/
theorem apply_eq_iff_firstTieIndex_le_and_le_lastTieIndex {m : ℕ} {t : Fin m → ℝ}
    (ht : Monotone t) (n i : Fin m) :
    t i = t n ↔ firstTieIndex t n ≤ i ∧ i ≤ lastTieIndex t n := by
  constructor
  · intro hti
    rw [firstTieIndex_def, lastTieIndex_def]
    exact ⟨Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hti⟩),
      Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hti⟩)⟩
  · rintro ⟨h1, h2⟩
    have hle1 : t n ≤ t i := (apply_firstTieIndex t n).symm.trans_le (ht h1)
    have hle2 : t i ≤ t n := (ht h2).trans_eq (apply_lastTieIndex t n)
    exact le_antisymm hle2 hle1

/-- For a monotone sample `t : Fin m → ℝ`, `t i < t n` if and only if `i < firstTieIndex t n`. -/
theorem apply_lt_iff_lt_firstTieIndex {m : ℕ} {t : Fin m → ℝ}
    (ht : Monotone t) (n i : Fin m) :
    t i < t n ↔ i < firstTieIndex t n := by
  constructor
  · intro hlt
    refine lt_of_not_ge fun hle ↦ ?_
    exact hlt.not_ge ((apply_firstTieIndex t n).symm.trans_le (ht hle))
  · intro hi
    refine lt_of_le_of_ne ((ht hi.le).trans_eq (apply_firstTieIndex t n)) fun heq ↦ ?_
    exact hi.not_ge ((apply_eq_iff_firstTieIndex_le_and_le_lastTieIndex ht n i).mp heq).1

/-- For a monotone sample `t : Fin m → ℝ`, `t n < t i` if and only if `lastTieIndex t n < i`. -/
theorem lt_apply_iff_lastTieIndex_lt {m : ℕ} {t : Fin m → ℝ}
    (ht : Monotone t) (n i : Fin m) :
    t n < t i ↔ lastTieIndex t n < i := by
  constructor
  · intro hlt
    refine lt_of_not_ge fun hle ↦ ?_
    exact hlt.not_ge ((ht hle).trans_eq (apply_lastTieIndex t n))
  · intro hi
    refine lt_of_le_of_ne ((apply_lastTieIndex t n).symm.trans_le (ht hi.le)) fun heq ↦ ?_
    exact hi.not_ge ((apply_eq_iff_firstTieIndex_le_and_le_lastTieIndex ht n i).mp heq.symm).2

/-- At-risk cardinality at `t n` for a monotone ordered sample `t : Fin m → ℝ`, decomposing
`atRiskCount t (t n)` into strictly larger indices `m - (lastTieIndex t n + 1)`, censored ties,
and event ties. -/
theorem atRiskCount_eq_card_sub_add_ties_of_monotone {m : ℕ} {t : Fin m → ℝ}
    (ht : Monotone t) (δ : Fin m → Bool) (n : Fin m) :
    atRiskCount t (t n) =
      m - ((lastTieIndex t n : ℕ) + 1) +
        censoredCountAt t δ (t n) + eventCountAt t δ (t n) := by
  have hgt : (Finset.univ.filter fun i : Fin m ↦ t n < t i).card =
      m - ((lastTieIndex t n : ℕ) + 1) := by
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ t n < t i) =
        Finset.univ.filter fun i : Fin m ↦ (lastTieIndex t n : ℕ) + 1 ≤ (i : ℕ) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [lt_apply_iff_lastTieIndex_lt ht n i, Fin.lt_def]
      omega
    rw [hfilt]
    have hbij : (Finset.univ.filter fun i : Fin m ↦ (lastTieIndex t n : ℕ) + 1 ≤ (i : ℕ)).card =
        (Finset.range (m - ((lastTieIndex t n : ℕ) + 1))).card := by
      refine Finset.card_bij
        (fun i _ ↦ (i : ℕ) - ((lastTieIndex t n : ℕ) + 1))
        (fun i hi ↦ ?_)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
        (fun k hk ↦ ?_)
      · have hi' : (lastTieIndex t n : ℕ) + 1 ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_range]
        omega
      · have h₁ : (lastTieIndex t n : ℕ) + 1 ≤ (i₁ : ℕ) := (Finset.mem_filter.mp hi₁).2
        have h₂ : (lastTieIndex t n : ℕ) + 1 ≤ (i₂ : ℕ) := (Finset.mem_filter.mp hi₂).2
        ext
        omega
      · rw [Finset.mem_range] at hk
        refine ⟨⟨(lastTieIndex t n : ℕ) + 1 + k, by omega⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    rw [hbij, Finset.card_range]
  rw [atRiskCount_eq_eventCountAt_add_censoredCountAt_add_card_gt t δ (t n), hgt]
  omega

private lemma atRiskCount_cast_eq_sub_add_ties_of_monotone {m : ℕ} {t : Fin m → ℝ}
    (ht : Monotone t) (δ : Fin m → Bool) (n : Fin m) :
    (atRiskCount t (t n) : ℝ) =
      (m : ℝ) - ((lastTieIndex t n : ℕ) + 1) +
        (censoredCountAt t δ (t n) : ℝ) + (eventCountAt t δ (t n) : ℝ) := by
  have hnat := atRiskCount_eq_card_sub_add_ties_of_monotone ht δ n
  have hle : (lastTieIndex t n : ℕ) + 1 ≤ m := (lastTieIndex t n).isLt
  have hcast := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast [hle] at hcast
  exact hcast

/-- Multiplicative tie-block recursion for `kaplanMeier` at `t n` when
`0 < (firstTieIndex t n : ℕ)`, expressing `kaplanMeier t δ (t n)` in terms of
`kaplanMeier t δ (t (firstTieIndex t n - 1))`. -/
theorem kaplanMeier_apply_eq_one_sub_mul_prev_of_monotone {m : ℕ} {t : Fin m → ℝ}
    (ht : Monotone t) (δ : Fin m → Bool) {n : Fin m}
    (h0 : 0 < (firstTieIndex t n : ℕ)) :
    kaplanMeier t δ (t n) =
      (1 - (eventCountAt t δ (t n) : ℝ) /
        ((m : ℝ) - ((lastTieIndex t n : ℕ) + 1) +
          (censoredCountAt t δ (t n) : ℝ) + (eventCountAt t δ (t n) : ℝ))) *
        kaplanMeier t δ
          (t ⟨(firstTieIndex t n : ℕ) - 1,
            (Nat.sub_le _ 1).trans_lt (firstTieIndex t n).isLt⟩) := by
  let prev : Fin m :=
    ⟨(firstTieIndex t n : ℕ) - 1,
      (Nat.sub_le _ 1).trans_lt (firstTieIndex t n).isLt⟩
  have hfilt : (eventTimeFinset t δ).filter (· < t n) =
      (eventTimeFinset t δ).filter (· ≤ t prev) := by
    ext u
    simp only [Finset.mem_filter, mem_eventTimeFinset_iff]
    constructor
    · rintro ⟨⟨i, hδ, rfl⟩, hti⟩
      refine ⟨⟨i, hδ, rfl⟩, ht ?_⟩
      have hi_lt : i < firstTieIndex t n := (apply_lt_iff_lt_firstTieIndex ht n i).mp hti
      rw [Fin.le_def]
      change (i : ℕ) ≤ (firstTieIndex t n : ℕ) - 1
      rw [Fin.lt_def] at hi_lt
      omega
    · rintro ⟨⟨i, hδ, rfl⟩, hle⟩
      refine ⟨⟨i, hδ, rfl⟩, lt_of_le_of_lt hle ?_⟩
      rw [apply_lt_iff_lt_firstTieIndex ht n prev, Fin.lt_def]
      change (firstTieIndex t n : ℕ) - 1 < (firstTieIndex t n : ℕ)
      omega
  have hleft : leftLim (kaplanMeier t δ) (t n) = kaplanMeier t δ (t prev) := by
    rw [leftLim_kaplanMeier, kaplanMeier_def, hfilt]
  rw [kaplanMeier_eq_leftLim_mul, hleft,
    atRiskCount_cast_eq_sub_add_ties_of_monotone ht δ n, mul_comm]

/-- When `firstTieIndex t n = 0`, `kaplanMeier t δ (t n)` equals the single tie-block factor
`1 - eventCountAt t δ (t n) / (m - (lastTieIndex t n + 1) + censoredCountAt + eventCountAt)`. -/
theorem kaplanMeier_apply_eq_one_sub_of_firstTieIndex_eq_zero {m : ℕ} {t : Fin m → ℝ}
    (ht : Monotone t) (δ : Fin m → Bool) {n : Fin m}
    (h0 : (firstTieIndex t n : ℕ) = 0) :
    kaplanMeier t δ (t n) =
      1 - (eventCountAt t δ (t n) : ℝ) /
        ((m : ℝ) - ((lastTieIndex t n : ℕ) + 1) +
          (censoredCountAt t δ (t n) : ℝ) + (eventCountAt t δ (t n) : ℝ)) := by
  have hemp : (eventTimeFinset t δ).filter (· < t n) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro u hu hlt
    obtain ⟨i, _, rfl⟩ := mem_eventTimeFinset_iff.mp hu
    have hi_lt : i < firstTieIndex t n := (apply_lt_iff_lt_firstTieIndex ht n i).mp hlt
    rw [Fin.lt_def, h0] at hi_lt
    omega
  have hleft : leftLim (kaplanMeier t δ) (t n) = 1 := by
    rw [leftLim_kaplanMeier, hemp, Finset.prod_empty]
  rw [kaplanMeier_eq_leftLim_mul, hleft, one_mul,
    atRiskCount_cast_eq_sub_add_ties_of_monotone ht δ n]

end GlobalSelfConsistency

/-! ### Affine fixed-point helpers and uniqueness on `(-∞, maxObservedTime t)` -/

section Uniqueness

private lemma efronMap_eq_affine_at_mem {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (f : ℝ → ℝ) {w : ℝ}
    (hwD : w ∈ Finset.univ.image t) (hfw : f w ≠ 0) :
    efronMap t δ f w =
      (empiricalSurvival t w + (censoredCountAt t δ w : ℝ) / (Fintype.card ι : ℝ)) +
        ((∑ v ∈ (Finset.univ.image t).filter (· < w),
          (censoredCountAt t δ v : ℝ) / f v) / (Fintype.card ι : ℝ)) * f w := by
  have hfilt : (Finset.univ.image t).filter (· ≤ w) =
      insert w ((Finset.univ.image t).filter (· < w)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hv, hvw⟩ ↦ hvw.eq_or_lt.imp id fun hlt ↦ ⟨hv, hlt⟩,
      by rintro (rfl | ⟨hv, hlt⟩) <;> [exact ⟨hwD, le_rfl⟩; exact ⟨hv, hlt.le⟩]⟩
  have hnot : w ∉ (Finset.univ.image t).filter (· < w) := by simp
  rw [efronMap_eq_sum_image, hfilt, Finset.sum_insert hnot, div_self hfw, mul_one, add_div,
    ← add_assoc]
  congr 1
  have hsum : ∑ v ∈ (Finset.univ.image t).filter (· < w),
      (censoredCountAt t δ v : ℝ) * (f w / f v) =
      (∑ v ∈ (Finset.univ.image t).filter (· < w),
        (censoredCountAt t δ v : ℝ) / f v) * f w := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsum, div_mul_eq_mul_div, mul_div_right_comm]

private lemma efronMap_eq_affine_of_filter_eq {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (f : ℝ → ℝ) {w x : ℝ}
    (hfilt : (Finset.univ.image t).filter (· ≤ x) = (Finset.univ.image t).filter (· ≤ w))
    (he : empiricalSurvival t x = empiricalSurvival t w) :
    efronMap t δ f x =
      empiricalSurvival t w +
        ((∑ v ∈ (Finset.univ.image t).filter (· ≤ w),
          (censoredCountAt t δ v : ℝ) / f v) / (Fintype.card ι : ℝ)) * f x := by
  rw [efronMap_eq_sum_image, hfilt, he]
  congr 1
  have hsum : ∑ v ∈ (Finset.univ.image t).filter (· ≤ w),
      (censoredCountAt t δ v : ℝ) * (f x / f v) =
      (∑ v ∈ (Finset.univ.image t).filter (· ≤ w),
        (censoredCountAt t δ v : ℝ) / f v) * f x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsum, div_mul_eq_mul_div, mul_div_right_comm]

private lemma pos_of_efronMap_eq_on_Iio {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ι → ℝ} {δ : ι → Bool} {S : ℝ → ℝ}
    (hnonneg : ∀ x < maxObservedTime t, 0 ≤ S x)
    (heq : ∀ x < maxObservedTime t, efronMap t δ S x = S x)
    {x : ℝ} (hx : x < maxObservedTime t) :
    0 < S x := by
  rw [← heq x hx, efronMap_def]
  have he_pos : 0 < empiricalSurvival t x := empiricalSurvival_pos_of_lt_maxObservedTime hx
  have hsum_nn : 0 ≤
      (∑ i ∈ Finset.univ.filter (fun i ↦ t i ≤ x ∧ δ i = false), S x / S (t i)) /
        (Fintype.card ι : ℝ) := by
    refine div_nonneg (Finset.sum_nonneg fun i hi ↦ ?_) (Nat.cast_nonneg _)
    have hti : t i < maxObservedTime t := (Finset.mem_filter.mp hi).2.1.trans_lt hx
    exact div_nonneg (hnonneg x hx) (hnonneg (t i) hti)
  linarith

private lemma eq_of_affine_fixed {a b x y : ℝ} (ha : a ≠ 0)
    (hx : x = a + b * x) (hy : y = a + b * y) : x = y := by
  have h1x : (1 - b) * x = a := by linarith
  have h1y : (1 - b) * y = a := by linarith
  have h1b : 1 - b ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1y
    exact ha h1y.symm
  exact (mul_left_cancel₀ h1b (h1x.trans h1y.symm))

/-- Any nonnegative fixed point of `efronMap t δ` on `(-∞, maxObservedTime t)` agrees with
`kaplanMeier t δ` on `(-∞, maxObservedTime t)`. -/
theorem eqOn_kaplanMeier_of_efronMap_eq_on_Iio {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) (δ : ι → Bool) {S : ℝ → ℝ}
    (hnonneg : ∀ x < maxObservedTime t, 0 ≤ S x)
    (heq : ∀ x < maxObservedTime t, efronMap t δ S x = S x) :
    Set.EqOn S (kaplanMeier t δ) (Set.Iio (maxObservedTime t)) := by
  classical
  let D : Finset ℝ := Finset.univ.image t
  let K : ℝ → ℝ := kaplanMeier t δ
  have hmain : ∀ n : ℕ, ∀ x < maxObservedTime t, (D.filter (· ≤ x)).card = n → S x = K x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx hcard
      rcases eq_or_ne n 0 with rfl | hn0
      · have hemp : D.filter (· ≤ x) = ∅ := Finset.card_eq_zero.mp hcard
        have hx_lt : x < minObservedTime t := lt_minObservedTime_of_filter_image_le_empty hemp
        have hS1 : S x = 1 := by
          rw [← heq x hx]
          exact efronMap_eq_one_of_lt_minObservedTime hx_lt
        have hK1 : K x = 1 :=
          kaplanMeier_eq_one_of_forall_gt fun i _ ↦ lt_minObservedTime_iff.mp hx_lt i
        exact hS1.trans hK1.symm
      · set F : Finset ℝ := D.filter (· ≤ x)
        have hF : F.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hn0 |>.trans_eq hcard.symm)
        set u : ℝ := F.max' hF
        set G : Finset ℝ := F.erase u
        have huF : u ∈ F := F.max'_mem hF
        have hux : u ≤ x := (Finset.mem_filter.mp huF).2
        have huD : u ∈ D := (Finset.mem_filter.mp huF).1
        have hu_lt : u < maxObservedTime t := hux.trans_lt hx
        have hSu_pos : 0 < S u := pos_of_efronMap_eq_on_Iio hnonneg heq hu_lt
        have hKu_pos : 0 < K u := kaplanMeier_pos_of_lt_maxObservedTime δ hu_lt
        obtain ⟨hFilter_u, _⟩ := filter_image_le_max_props t hF
        have hih_G : ∀ w ∈ G, S w = K w := by
          intro w hw
          have hwF : w ∈ F := Finset.mem_of_mem_erase hw
          have hwu : w < u :=
            lt_of_le_of_ne (F.le_max' w hwF) (Finset.ne_of_mem_erase hw)
          have hw_lt : w < maxObservedTime t := hwu.trans hu_lt
          have hsub : D.filter (· ≤ w) ⊆ G := by
            intro z hz
            obtain ⟨hzD, hzw⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_erase.mpr
              ⟨(hzw.trans_lt hwu).ne, Finset.mem_filter.mpr ⟨hzD, (hzw.trans hwu.le).trans hux⟩⟩
          have hcard_w : (D.filter (· ≤ w)).card < n := by
            have hle_G : (D.filter (· ≤ w)).card ≤ G.card := Finset.card_le_card hsub
            have hG_lt : G.card < F.card := by
              rw [Finset.card_erase_of_mem huF]
              exact Nat.sub_lt (Finset.card_pos.mpr hF) Nat.zero_lt_one
            omega
          exact ih _ hcard_w w hw_lt rfl
        have hSu_eq_Ku : S u = K u := by
          have hS_rec := efronMap_eq_affine_at_mem t δ S huD hSu_pos.ne'
          rw [heq u hu_lt] at hS_rec
          have hK_rec := efronMap_eq_affine_at_mem t δ K huD hKu_pos.ne'
          rw [efronMap_kaplanMeier] at hK_rec
          have hsum_eq :
              ∑ v ∈ D.filter (· < u), (censoredCountAt t δ v : ℝ) / S v =
                ∑ v ∈ D.filter (· < u), (censoredCountAt t δ v : ℝ) / K v := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            obtain ⟨hvD, hvu⟩ := Finset.mem_filter.mp hv
            have hvG : v ∈ G := Finset.mem_erase.mpr
              ⟨hvu.ne, Finset.mem_filter.mpr ⟨hvD, hvu.le.trans hux⟩⟩
            rw [hih_G v hvG]
          rw [hsum_eq] at hS_rec
          have ha_pos : 0 < empiricalSurvival t u +
              (censoredCountAt t δ u : ℝ) / (Fintype.card ι : ℝ) := by
            linarith [empiricalSurvival_pos_of_lt_maxObservedTime hu_lt,
              show (0 : ℝ) ≤ (censoredCountAt t δ u : ℝ) / (Fintype.card ι : ℝ) by positivity]
          exact eq_of_affine_fixed ha_pos.ne' hS_rec hK_rec
        have hih_F : ∀ w ∈ F, S w = K w := by
          intro w hw
          rcases eq_or_ne w u with rfl | hwu
          · exact hSu_eq_Ku
          · exact hih_G w (Finset.mem_erase.mpr ⟨hwu, hw⟩)
        have hSx_rec := efronMap_eq_affine_of_filter_eq t δ S (w := x) (x := x) rfl rfl
        rw [heq x hx] at hSx_rec
        have hKx_rec := efronMap_eq_affine_of_filter_eq t δ K (w := x) (x := x) rfl rfl
        rw [efronMap_kaplanMeier] at hKx_rec
        have hsumF_eq :
            ∑ v ∈ F, (censoredCountAt t δ v : ℝ) / S v =
              ∑ v ∈ F, (censoredCountAt t δ v : ℝ) / K v :=
          Finset.sum_congr rfl fun v hv ↦ by rw [hih_F v hv]
        rw [hsumF_eq] at hSx_rec
        exact eq_of_affine_fixed (empiricalSurvival_pos_of_lt_maxObservedTime hx).ne'
          hSx_rec hKx_rec
  intro x hx
  exact hmain _ x hx rfl

/-- Every self-consistent estimator for `(t, δ)` coincides with `kaplanMeier t δ` on
`(-∞, maxObservedTime t)`. -/
theorem eqOn_kaplanMeier_of_isSelfConsistentEstimator {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ι → ℝ} {δ : ι → Bool} {S : ℝ → ℝ} (hS : IsSelfConsistentEstimator t δ S) :
    Set.EqOn S (kaplanMeier t δ) (Set.Iio (maxObservedTime t)) :=
  eqOn_kaplanMeier_of_efronMap_eq_on_Iio t δ (fun x _ ↦ hS.nonneg x) (fun x _ ↦ hS.efronMap_eq x)

end Uniqueness

/-! ### Uniform convergence on `(-∞, maxObservedTime t)` and main theorem -/

section UniformConvergence

private lemma tendstoUniformlyOn_union {α β ι : Type*} [UniformSpace β]
    {F : ι → α → β} {f : α → β} {p : Filter ι} {s₁ s₂ : Set α}
    (h₁ : TendstoUniformlyOn F f p s₁) (h₂ : TendstoUniformlyOn F f p s₂) :
    TendstoUniformlyOn F f p (s₁ ∪ s₂) := fun u hu ↦
  ((h₁ u hu).and (h₂ u hu)).mono fun _ ⟨hs₁, hs₂⟩ _ hx ↦ hx.elim (hs₁ _) (hs₂ _)

private lemma filter_image_lt_max_props {ι : Type*} [Fintype ι] (t : ι → ℝ) {u : ℝ}
    (hL : ((Finset.univ.image t).filter (· < u)).Nonempty) :
    let D := Finset.univ.image t
    let L := D.filter (· < u)
    let w := L.max' hL
    D.filter (· < w) = L.erase w ∧
      (∀ x ∈ Set.Ioo w u, D.filter (· ≤ x) = D.filter (· ≤ w)) ∧
      (∀ x ∈ Set.Ioo w u, empiricalSurvival t x = empiricalSurvival t w) ∧
      (∀ x ∈ Set.Ioo w u, ∀ δ : ι → Bool, kaplanMeier t δ x = kaplanMeier t δ w) := by
  classical
  dsimp only
  set D := Finset.univ.image t
  set L := D.filter (· < u)
  set w := L.max' hL
  have hwL : w ∈ L := L.max'_mem hL
  have hwu : w < u := (Finset.mem_filter.mp hwL).2
  have hLw : D.filter (· < w) = L.erase w := by
    ext z
    simp only [Finset.mem_filter, L, Finset.mem_erase]
    exact ⟨fun ⟨hzD, hzw⟩ ↦ ⟨hzw.ne, hzD, hzw.trans hwu⟩,
      fun ⟨hzw, hzD, hzu⟩ ↦
        ⟨hzD, lt_of_le_of_ne (L.le_max' z (Finset.mem_filter.mpr ⟨hzD, hzu⟩)) hzw⟩⟩
  have hIoo_filt : ∀ x ∈ Set.Ioo w u, D.filter (· ≤ x) = D.filter (· ≤ w) := by
    intro x ⟨hwx, hxu⟩
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hzD, hzx⟩ ↦ ⟨hzD, L.le_max' z (Finset.mem_filter.mpr ⟨hzD, hzx.trans_lt hxu⟩)⟩,
      fun ⟨hzD, hzw⟩ ↦ ⟨hzD, hzw.trans hwx.le⟩⟩
  have hIoo_emp : ∀ x ∈ Set.Ioo w u, empiricalSurvival t x = empiricalSurvival t w := by
    intro x ⟨hwx, hxu⟩
    have hgt : (Finset.univ.filter fun i ↦ x < t i) = Finset.univ.filter fun i ↦ w < t i := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hxi ↦ hwx.trans hxi, fun hwi ↦ lt_of_not_ge fun hle ↦ ?_⟩
      have htiL : t i ∈ L :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem t (Finset.mem_univ i), hle.trans_lt hxu⟩
      exact hwi.not_ge (L.le_max' (t i) htiL)
    rw [empiricalSurvival_def, empiricalSurvival_def, hgt]
  refine ⟨hLw, hIoo_filt, hIoo_emp, fun x hx δ ↦ ?_⟩
  rw [kaplanMeier_eq_prod_image, kaplanMeier_eq_prod_image, hIoo_filt x hx]

private lemma tendstoUniformlyOn_efronIter_step {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) (δ : ι → Bool) {S₁ : ℝ → ℝ} (hS₁ : IsSurvivalFunction S₁) {u : ℝ}
    (huD : u ∈ Finset.univ.image t)
    (hL : ((Finset.univ.image t).filter (· < u)).Nonempty)
    (hunif_lt : TendstoUniformlyOn (efronIter t δ S₁) (kaplanMeier t δ) atTop
      (Set.Iio (((Finset.univ.image t).filter (· < u)).max' hL))) :
    TendstoUniformlyOn (efronIter t δ S₁) (kaplanMeier t δ) atTop (Set.Iio u) := by
  classical
  let D : Finset ℝ := Finset.univ.image t
  let L : Finset ℝ := D.filter (· < u)
  let w : ℝ := L.max' hL
  let s : ℕ → ℝ → ℝ := efronIter t δ S₁
  let K : ℝ → ℝ := kaplanMeier t δ
  let m : ℝ := (Fintype.card ι : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hwL : w ∈ L := L.max'_mem hL
  have hwD : w ∈ D := (Finset.mem_filter.mp hwL).1
  have hwu : w < u := (Finset.mem_filter.mp hwL).2
  have hu_le : u ≤ maxObservedTime t := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huD
    exact le_maxObservedTime t i
  have hw_lt : w < maxObservedTime t := hwu.trans_le hu_le
  have hKw_pos : 0 < K w := kaplanMeier_pos_of_lt_maxObservedTime δ hw_lt
  obtain ⟨_, hIoo_filt, hIoo_emp, hIoo_K⟩ := filter_image_lt_max_props t hL
  have hs_bdd_all : ∀ k : ℕ, ∀ x : ℝ, 0 ≤ s k x ∧ s k x ≤ 1 := fun k x ↦
    ⟨(isSurvivalFunction_efronIter t δ hS₁ k).nonneg x,
      (isSurvivalFunction_efronIter t δ hS₁ k).le_one x⟩
  let a : ℝ := empiricalSurvival t w + (censoredCountAt t δ w : ℝ) / m
  let b : ℕ → ℝ := fun j ↦
    (∑ v ∈ D.filter (· < w), (censoredCountAt t δ v : ℝ) / s j v) / m
  let bLim : ℝ := (∑ v ∈ D.filter (· < w), (censoredCountAt t δ v : ℝ) / K v) / m
  have ha_pos : 0 < a := by
    have he_pos : 0 < empiricalSurvival t w := empiricalSurvival_pos_of_lt_maxObservedTime hw_lt
    have hc_nn : 0 ≤ (censoredCountAt t δ w : ℝ) / m := by positivity
    linarith
  have hb : Tendsto b atTop (𝓝 bLim) := by
    refine (tendsto_finsetSum (D.filter (· < w)) fun v hv ↦ ?_).div_const m
    have hvw : v < w := (Finset.mem_filter.mp hv).2
    have hKv_ne : K v ≠ 0 := (kaplanMeier_pos_of_lt_maxObservedTime δ (hvw.trans hw_lt)).ne'
    exact tendsto_const_nhds.div (hunif_lt.tendsto_at hvw) hKv_ne
  have hb_nonneg : ∀ᶠ j in atTop, 0 ≤ b j := Eventually.of_forall fun j ↦
    div_nonneg (Finset.sum_nonneg fun v _ ↦
      div_nonneg (Nat.cast_nonneg _) (hs_bdd_all j v).1) hm_pos.le
  have hrec_w : ∀ᶠ j in atTop, s (j + 1) w = a + b j * s j w := by
    refine eventually_atTop.mpr ⟨1, fun j hj ↦ ?_⟩
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hsj_pos : 0 < s (p + 1) w := efronIter_succ_pos_of_lt_maxObservedTime hS₁ p hw_lt
    dsimp only [s]
    rw [efronIter_succ]
    exact efronMap_eq_affine_at_mem t δ (s (p + 1)) hwD hsj_pos.ne'
  obtain ⟨hb_lt, hs_lim⟩ := tendsto_of_bdd_affine ha_pos hb hb_nonneg
    (Eventually.of_forall fun j ↦ hs_bdd_all j w) hrec_w
  have hKw_eq : a / (1 - bLim) = K w := by
    have hK_rec := efronMap_eq_affine_at_mem t δ K hwD hKw_pos.ne'
    rw [efronMap_kaplanMeier] at hK_rec
    have hmul : a = K w * (1 - bLim) := by
      change K w = a + bLim * K w at hK_rec
      linarith
    exact div_eq_of_eq_mul (sub_ne_zero.mpr hb_lt.ne') hmul
  have htend_w : Tendsto (fun j ↦ s j w) atTop (𝓝 (K w)) := by
    simpa [hKw_eq] using hs_lim
  have hunif_le : TendstoUniformlyOn s K atTop (Set.Iio w ∪ {w}) :=
    tendstoUniformlyOn_union hunif_lt (tendstoUniformlyOn_singleton_iff_tendsto.mpr htend_w)
  let a' : ℝ := empiricalSurvival t w
  let b' : ℕ → ℝ := fun j ↦
    (∑ v ∈ D.filter (· ≤ w), (censoredCountAt t δ v : ℝ) / s j v) / m
  let b'Lim : ℝ := (∑ v ∈ D.filter (· ≤ w), (censoredCountAt t δ v : ℝ) / K v) / m
  have ha'_pos : 0 < a' := empiricalSurvival_pos_of_lt_maxObservedTime hw_lt
  have hb' : Tendsto b' atTop (𝓝 b'Lim) := by
    refine (tendsto_finsetSum (D.filter (· ≤ w)) fun v hv ↦ ?_).div_const m
    have hvw : v ≤ w := (Finset.mem_filter.mp hv).2
    have hKv_ne : K v ≠ 0 := (kaplanMeier_pos_of_lt_maxObservedTime δ (hvw.trans_lt hw_lt)).ne'
    have hv_mem : v ∈ Set.Iio w ∪ {w} := hvw.eq_or_lt.elim (fun h ↦ Or.inr h) Or.inl
    exact tendsto_const_nhds.div (hunif_le.tendsto_at hv_mem) hKv_ne
  have hb'_nonneg : ∀ᶠ j in atTop, 0 ≤ b' j := Eventually.of_forall fun j ↦
    div_nonneg (Finset.sum_nonneg fun v _ ↦
      div_nonneg (Nat.cast_nonneg _) (hs_bdd_all j v).1) hm_pos.le
  have hrec_Ioo : ∀ᶠ j in atTop, ∀ x ∈ Set.Ioo w u, s (j + 1) x = a' + b' j * s j x := by
    refine Eventually.of_forall fun j x hx ↦ ?_
    dsimp only [s]
    rw [efronIter_succ]
    exact efronMap_eq_affine_of_filter_eq t δ (s j) (hIoo_filt x hx) (hIoo_emp x hx)
  obtain ⟨hb'_lt, hunif_const⟩ :=
    tendstoUniformlyOn_const_of_nonempty_of_bdd_affine (Set.nonempty_Ioo.mpr hwu)
      ha'_pos hb' hb'_nonneg (Eventually.of_forall fun j x _ ↦ hs_bdd_all j x) hrec_Ioo
  have hKw_eq' : a' / (1 - b'Lim) = K w := by
    have hK_rec := efronMap_eq_affine_of_filter_eq t δ K (w := w) (x := w) rfl rfl
    rw [efronMap_kaplanMeier] at hK_rec
    have hmul : a' = K w * (1 - b'Lim) := by
      change K w = a' + b'Lim * K w at hK_rec
      linarith
    exact div_eq_of_eq_mul (sub_ne_zero.mpr hb'_lt.ne') hmul
  have hunif_Ioo : TendstoUniformlyOn s K atTop (Set.Ioo w u) :=
    hunif_const.congr_right fun x hx ↦ by
      dsimp only
      rw [hKw_eq']
      exact (hIoo_K x hx δ).symm
  have hset : Set.Iio u = (Set.Iio w ∪ {w}) ∪ Set.Ioo w u := by
    ext x; simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo]
    exact ⟨fun hxu ↦ (lt_trichotomy x w).elim (fun h ↦ Or.inl (Or.inl h))
      (fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr h)) fun h ↦ Or.inr ⟨h, hxu⟩),
      by rintro ((hlt | rfl) | ⟨_, hxu⟩) <;> linarith⟩
  rw [hset]
  exact tendstoUniformlyOn_union hunif_le hunif_Ioo

/-- Main uniform convergence theorem on arbitrary nonempty finite samples: starting from any
survival function `S₁`, the Efron iterates `efronIter t δ S₁ k` converge uniformly on
`(-∞, maxObservedTime t)` to `kaplanMeier t δ`. -/
theorem tendstoUniformlyOn_efronIter_kaplanMeier {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) (δ : ι → Bool) {S₁ : ℝ → ℝ} (hS₁ : IsSurvivalFunction S₁) :
    TendstoUniformlyOn (efronIter t δ S₁) (kaplanMeier t δ) atTop
      (Set.Iio (maxObservedTime t)) := by
  classical
  let D : Finset ℝ := Finset.univ.image t
  have hstep : ∀ n : ℕ, ∀ u ∈ D, (D.filter (· < u)).card = n →
      TendstoUniformlyOn (efronIter t δ S₁) (kaplanMeier t δ) atTop (Set.Iio u) := by
    intro n
    induction n with
    | zero =>
      intro u _ hcard
      have hemp : D.filter (· < u) = ∅ := Finset.card_eq_zero.mp hcard
      have hu_le : u ≤ minObservedTime t := by
        rw [minObservedTime_def]
        refine Finset.le_inf' Finset.univ_nonempty t fun i _ ↦ le_of_not_gt fun htiu ↦ ?_
        have hmem : t i ∈ D.filter (· < u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem t (Finset.mem_univ i), htiu⟩
        simp [hemp] at hmem
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      refine eventually_atTop.mpr ⟨1, fun k hk x hx ↦ ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hx_lt : x < minObservedTime t := lt_of_lt_of_le hx hu_le
      have hs1 : efronIter t δ S₁ (j + 1) x = 1 :=
        efronIter_succ_eq_one_of_lt_minObservedTime hx_lt
      have hK1 : kaplanMeier t δ x = 1 :=
        kaplanMeier_eq_one_of_forall_gt fun i _ ↦ lt_minObservedTime_iff.mp hx_lt i
      rw [Real.dist_eq, hK1, hs1, sub_self, abs_zero]
      exact hε
    | succ k ih =>
      intro u huD hcard
      have hL : ((Finset.univ.image t).filter (· < u)).Nonempty :=
        Finset.card_pos.mp (by change 0 < (D.filter (· < u)).card; omega)
      set w : ℝ := ((Finset.univ.image t).filter (· < u)).max' hL
      have hwL : w ∈ (Finset.univ.image t).filter (· < u) := Finset.max'_mem _ hL
      have hwD : w ∈ D := (Finset.mem_filter.mp hwL).1
      have hLw := (filter_image_lt_max_props t hL).1
      have hcard_w : (D.filter (· < w)).card = k := by
        dsimp only [D]
        rw [hLw, Finset.card_erase_of_mem hwL, hcard]
        rfl
      exact tendstoUniformlyOn_efronIter_step t δ hS₁ huD hL (ih w hwD hcard_w)
  obtain ⟨i_max, hi_max⟩ := exists_eq_maxObservedTime t
  have hmaxD : maxObservedTime t ∈ D := hi_max ▸ Finset.mem_image_of_mem t (Finset.mem_univ i_max)
  exact hstep _ (maxObservedTime t) hmaxD rfl

/-- Ordered-sample uniform convergence theorem on `Fin m` (`0 < m`, monotone `t`): starting from
any survival function `S₁`, `efronIter t δ S₁ k` converges uniformly on `(-∞, t (m - 1))` to
`kaplanMeier t δ`. -/
theorem tendstoUniformlyOn_efronIter_kaplanMeier_fin {m : ℕ} (hm : 0 < m)
    {t : Fin m → ℝ} (ht : Monotone t) (δ : Fin m → Bool) {S₁ : ℝ → ℝ}
    (hS₁ : IsSurvivalFunction S₁) :
    TendstoUniformlyOn (efronIter t δ S₁) (kaplanMeier t δ) atTop
      (Set.Iio (t ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  rw [← maxObservedTime_eq_last_of_monotone ht]
  exact tendstoUniformlyOn_efronIter_kaplanMeier t δ hS₁

/-- Main convergence, existence, and uniqueness theorem for Efron's self-consistency iterations on a
monotone ordered sample `t : Fin m → ℝ` (`0 < m`): for any starting survival function `S₁`,
`efronIter t δ S₁` converges uniformly on `(-∞, t (m - 1))` to `kaplanMeier t δ`, which is a
self-consistent estimator and is the unique self-consistent estimator on `(-∞, t (m - 1))`. -/
theorem efron_selfConsistency_convergence {m : ℕ} (hm : 0 < m)
    {t : Fin m → ℝ} (ht : Monotone t) (δ : Fin m → Bool) {S₁ : ℝ → ℝ}
    (hS₁ : IsSurvivalFunction S₁) :
    TendstoUniformlyOn (efronIter t δ S₁) (kaplanMeier t δ) atTop
        (Set.Iio (t ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) ∧
      IsSelfConsistentEstimator t δ (kaplanMeier t δ) ∧
      ∀ S : ℝ → ℝ, IsSelfConsistentEstimator t δ S →
        Set.EqOn S (kaplanMeier t δ) (Set.Iio (t ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  refine ⟨tendstoUniformlyOn_efronIter_kaplanMeier_fin hm ht δ hS₁,
    isSelfConsistentEstimator_kaplanMeier t δ, fun S hS ↦ ?_⟩
  rw [← maxObservedTime_eq_last_of_monotone ht]
  exact eqOn_kaplanMeier_of_isSelfConsistentEstimator hS

end UniformConvergence

/-! ### Concrete tied mixed-censoring non-vacuity witness -/

section Witnesses

/-- Concrete `Fin 4` tied mixed-censoring witness with `t = ![1, 2, 2, 4]`,
`δ = ![true, true, false, false]`, and starting survival function `logisticSurvival`: verifies
monotonicity, survival-function validity, uniform convergence of Efron's iterations on `(-∞, 4)`,
and exact Kaplan–Meier evaluations `1`, `3 / 4`, and `1 / 2` at `0`, `3 / 2`, and `3`. -/
theorem efron_convergence_tied_mixed_witness :
    Monotone (![1, 2, 2, 4] : Fin 4 → ℝ) ∧
      IsSurvivalFunction logisticSurvival ∧
      TendstoUniformlyOn
        (efronIter ![1, 2, 2, 4] ![true, true, false, false] logisticSurvival)
        (kaplanMeier ![1, 2, 2, 4] ![true, true, false, false]) atTop (Set.Iio 4) ∧
      kaplanMeier ![1, 2, 2, 4] ![true, true, false, false] 0 = 1 ∧
      kaplanMeier ![1, 2, 2, 4] ![true, true, false, false] (3 / 2) = 3 / 4 ∧
      kaplanMeier ![1, 2, 2, 4] ![true, true, false, false] 3 = 1 / 2 := by
  let t : Fin 4 → ℝ := ![1, 2, 2, 4]
  let δ : Fin 4 → Bool := ![true, true, false, false]
  have ht : Monotone t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢ <;> norm_num
  have hev : eventTimeFinset t δ = {1, 2} := by
    ext u
    simp only [mem_eventTimeFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hδ, rfl⟩; fin_cases i <;> simp [t, δ] at hδ ⊢
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [δ], by simp [t]⟩
      · exact ⟨1, by simp [δ], by simp [t]⟩
  have hd1 : eventCountAt t δ 1 = 1 := by
    rw [eventCountAt_def]
    have hset : (Finset.univ.filter fun i : Fin 4 ↦ t i = 1 ∧ δ i = true) = {0} := by
      ext j; fin_cases j <;> norm_num [t, δ]
    simp [hset]
  have hd2 : eventCountAt t δ 2 = 1 := by
    rw [eventCountAt_def]
    have hset : (Finset.univ.filter fun i : Fin 4 ↦ t i = 2 ∧ δ i = true) = {1} := by
      ext j; fin_cases j <;> norm_num [t, δ]
    simp [hset]
  have hY1 : atRiskCount t 1 = 4 := by
    rw [atRiskCount_def]
    have hset : (Finset.univ.filter fun i : Fin 4 ↦ (1 : ℝ) ≤ t i) = Finset.univ := by
      ext j; fin_cases j <;> norm_num [t]
    simp [hset]
  have hY2 : atRiskCount t 2 = 3 := by
    rw [atRiskCount_def]
    have hset : (Finset.univ.filter fun i : Fin 4 ↦ (2 : ℝ) ≤ t i) = {1, 2, 3} := by
      ext j; fin_cases j <;> norm_num [t]
    simp [hset]
  have hF32 : (eventTimeFinset t δ).filter (· ≤ (3 / 2 : ℝ)) = {1} := by
    rw [hev]; ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨rfl | rfl, hle⟩ <;> [rfl; norm_num at hle],
      by rintro rfl; exact ⟨Or.inl rfl, by norm_num⟩⟩
  have hF3 : (eventTimeFinset t δ).filter (· ≤ (3 : ℝ)) = {1, 2} := by
    rw [hev]; ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hmem, _⟩ ↦ hmem,
      by rintro (rfl | rfl) <;> [exact ⟨Or.inl rfl, by norm_num⟩; exact ⟨Or.inr rfl, by norm_num⟩]⟩
  have hconv : TendstoUniformlyOn (efronIter t δ logisticSurvival) (kaplanMeier t δ) atTop
      (Set.Iio 4) := by
    simpa [t] using tendstoUniformlyOn_efronIter_kaplanMeier_fin (by decide : 0 < 4) ht δ
      isSurvivalFunction_logisticSurvival
  refine ⟨ht, isSurvivalFunction_logisticSurvival, hconv, ?_, ?_, ?_⟩
  · exact kaplanMeier_eq_one_of_forall_gt fun i _ ↦ by fin_cases i <;> norm_num [t]
  · rw [kaplanMeier_def, hF32, Finset.prod_singleton, hd1, hY1]; norm_num
  · rw [kaplanMeier_def, hF3, Finset.prod_pair (by norm_num), hd1, hY1, hd2, hY2]; norm_num

end Witnesses

end Papers.arxiv_2607_27068
