module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Sajani Vithana, Carol Xuan
   Long, Oliver Kosut, Lalitha Sankar, Flavio P. Calmon, "ArcMark: Distortion-Free Multi-Byte
   LLM Watermark via Optimal Transport", arXiv:2602.07235 (v2),
   https://arxiv.org/abs/2602.07235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Inverse-CDF Sampling from the Canonical Unit Interval

Provides inverse-CDF sampling `samplePMF` mapping `unitInterval` (with the canonical probability
measure `(volume : Measure unitInterval)`) to any finite nonempty type `X` according to a given
`PMF X`, together with parametric joint measurability and pushforward-law theorems.

## Main declarations

- `pmfPrefixSum`, `samplePMF`: prefix cumulative distribution function and inverse-CDF sampler.
- `samplePMF_eq_iff`, `samplePMF_eq_of_mem_Ico`: exact interval characterization of `samplePMF`.
- `measurable_samplePMF`, `measurable_samplePMF_param`: single-PMF and parametric joint
  measurability of `samplePMF`.
- `map_samplePMF_volume`: `(volume : Measure unitInterval).map (samplePMF p) = p.toMeasure`.

## Source correspondence

- Helper construction supporting Section 2 and Appendix C
  (`mydraft.tex:679-685`) of `arXiv:2602.07235v2`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_07235

open MeasureTheory Set
open scoped ENNReal

section InverseCdfSampling

/-- Cumulative prefix probability sum of `p : PMF X` along the canonical `Fin` enumeration of
`X`. -/
@[nolint defsWithUnderscore]
noncomputable def pmfPrefixSum {X : Type*} [Fintype X]
    (p : PMF X) (k : ℕ) : ℝ :=
  ∑ j : Fin (Fintype.card X),
    if j.1 < k then (p ((Fintype.equivFin X).symm j)).toReal else 0

lemma pmfPrefixSum_def {X : Type*} [Fintype X] (p : PMF X) (k : ℕ) :
    pmfPrefixSum p k = ∑ j : Fin (Fintype.card X),
      if j.1 < k then (p ((Fintype.equivFin X).symm j)).toReal else 0 := by
  rfl

lemma pmfPrefixSum_zero {X : Type*} [Fintype X] (p : PMF X) :
    pmfPrefixSum p 0 = 0 := by
  simp [pmfPrefixSum]

lemma pmfPrefixSum_card {X : Type*} [Fintype X] (p : PMF X) :
    pmfPrefixSum p (Fintype.card X) = 1 := by
  simp only [pmfPrefixSum, Fin.isLt, ↓reduceIte]
  rw [Equiv.sum_comp (Fintype.equivFin X).symm (fun x ↦ (p x).toReal)]
  exact PMF.sum_toReal_eq_one p

lemma pmfPrefixSum_succ {X : Type*} [Fintype X] (p : PMF X) (k : ℕ)
    (hk : k < Fintype.card X) :
    pmfPrefixSum p (k + 1) =
      pmfPrefixSum p k + (p ((Fintype.equivFin X).symm ⟨k, hk⟩)).toReal := by
  classical
  simp only [pmfPrefixSum]
  have hsplit : (∑ j : Fin (Fintype.card X),
      if j.1 < k + 1 then (p ((Fintype.equivFin X).symm j)).toReal else 0) =
      ∑ j : Fin (Fintype.card X),
        ((if j.1 < k then (p ((Fintype.equivFin X).symm j)).toReal else 0) +
          if j = ⟨k, hk⟩ then (p ((Fintype.equivFin X).symm ⟨k, hk⟩)).toReal else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j.1 < k
    · have hjne : j ≠ ⟨k, hk⟩ := fun h ↦ by
        have hv : j.1 = k := congrArg Fin.val h
        omega
      simp [hjk, Nat.lt_succ_of_lt hjk, hjne]
    · by_cases hje : j.1 = k
      · have hj : j = ⟨k, hk⟩ := Fin.ext hje
        simp [hj]
      · have hjne : j ≠ ⟨k, hk⟩ := fun h ↦ hje (congrArg Fin.val h)
        have hnot : ¬ j.1 < k + 1 := by omega
        simp [hjk, hnot, hjne]
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma pmfPrefixSum_mono {X : Type*} [Fintype X] (p : PMF X) :
    Monotone (pmfPrefixSum p) := by
  intro a b hab
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with ha hb hb
  · exact le_rfl
  · omega
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

lemma pmfPrefixSum_nonneg {X : Type*} [Fintype X] (p : PMF X) (k : ℕ) :
    0 ≤ pmfPrefixSum p k := by
  rw [← pmfPrefixSum_zero p]
  exact pmfPrefixSum_mono p (Nat.zero_le k)

lemma pmfPrefixSum_le_one {X : Type*} [Fintype X] (p : PMF X) (k : ℕ) :
    pmfPrefixSum p k ≤ 1 := by
  calc pmfPrefixSum p k
      ≤ pmfPrefixSum p (max k (Fintype.card X)) := pmfPrefixSum_mono p (le_max_left _ _)
    _ = ∑ j : Fin (Fintype.card X), (p ((Fintype.equivFin X).symm j)).toReal := by
        simp only [pmfPrefixSum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · rfl
        · exact False.elim (hj (lt_of_lt_of_le j.2 (le_max_right _ _)))
    _ = 1 := by
        rw [Equiv.sum_comp (Fintype.equivFin X).symm (fun x ↦ (p x).toReal)]
        exact PMF.sum_toReal_eq_one p

/-- Inverse-CDF sampler mapping `u : unitInterval` (`[0, 1]`) to `X` so that
`(volume : Measure unitInterval)` pushes forward to `p`. -/
@[nolint defsWithUnderscore]
noncomputable def samplePMF {X : Type*} [Fintype X] [Nonempty X]
    (p : PMF X) (u : unitInterval) : X :=
  let inst : DecidablePred (fun j : Fin (Fintype.card X) ↦ (u : ℝ) < pmfPrefixSum p (j.1 + 1)) :=
    Classical.decPred _
  let s := @Finset.filter (Fin (Fintype.card X))
    (fun j ↦ (u : ℝ) < pmfPrefixSum p (j.1 + 1)) inst Finset.univ
  if hs : s.Nonempty then
    (Fintype.equivFin X).symm (s.min' hs)
  else
    (Fintype.equivFin X).symm ⟨Fintype.card X - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

theorem samplePMF_eq_iff {X : Type*} [Fintype X] [Nonempty X]
    (p : PMF X) (u : unitInterval) (hu : (u : ℝ) < 1) (x : X) :
    samplePMF p u = x ↔
      pmfPrefixSum p (Fintype.equivFin X x).1 ≤ (u : ℝ) ∧
        (u : ℝ) < pmfPrefixSum p ((Fintype.equivFin X x).1 + 1) := by
  classical
  set k := Fintype.equivFin X x
  let P : Fin (Fintype.card X) → Prop := fun j ↦ (u : ℝ) < pmfPrefixSum p (j.1 + 1)
  let s : Finset (Fin (Fintype.card X)) := Finset.univ.filter P
  have hlast_lt : Fintype.card X - 1 < Fintype.card X :=
    Nat.sub_lt Fintype.card_pos Nat.one_pos
  have hlast_mem : (⟨Fintype.card X - 1, hlast_lt⟩ : Fin (Fintype.card X)) ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, P]
    rw [show (Fintype.card X - 1) + 1 = Fintype.card X by omega, pmfPrefixSum_card]
    exact hu
  have hs : s.Nonempty := ⟨_, hlast_mem⟩
  have hdef : samplePMF p u = (Fintype.equivFin X).symm (s.min' hs) := by
    dsimp [samplePMF]
    split_ifs with h
    · rfl
    · exact False.elim (h hs)
  rw [hdef]
  have heq : (Fintype.equivFin X).symm (s.min' hs) = x ↔ s.min' hs = k := by
    constructor
    · intro h; simpa [k] using congrArg (Fintype.equivFin X) h
    · intro h; rw [h]; simp [k]
  rw [heq]
  constructor
  · intro hmin
    have hk_mem : k ∈ s := hmin ▸ Finset.min'_mem s hs
    have hupper : (u : ℝ) < pmfPrefixSum p (k.1 + 1) := (Finset.mem_filter.mp hk_mem).2
    have hlower : pmfPrefixSum p k.1 ≤ (u : ℝ) := by
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · rw [hk0, pmfPrefixSum_zero]
        exact u.2.1
      · by_contra hnot
        have hlt : (u : ℝ) < pmfPrefixSum p ((k.1 - 1) + 1) := by
          rw [show (k.1 - 1) + 1 = k.1 by omega]
          exact lt_of_not_ge hnot
        let k_prev : Fin (Fintype.card X) := ⟨k.1 - 1, by omega⟩
        have hprev_mem : k_prev ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle := Finset.min'_le s k_prev hprev_mem
        rw [hmin] at hle
        exact absurd hle (not_le.mpr (by change k.1 - 1 < k.1; omega))
    exact ⟨hlower, hupper⟩
  · rintro ⟨hlower, hupper⟩
    have hk_mem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hupper⟩
    refine le_antisymm (Finset.min'_le s k hk_mem) ?_
    by_contra hlt
    have hmin_lt : (s.min' hs).1 < k.1 := not_le.mp hlt
    have hmin_mem := Finset.min'_mem s hs
    have hmin_prop : (u : ℝ) < pmfPrefixSum p ((s.min' hs).1 + 1) :=
      (Finset.mem_filter.mp hmin_mem).2
    have hmono : pmfPrefixSum p ((s.min' hs).1 + 1) ≤ pmfPrefixSum p k.1 :=
      pmfPrefixSum_mono p hmin_lt
    linarith

lemma samplePMF_eq_last_of_coe_eq_one {X : Type*} [Fintype X] [Nonempty X]
    (p : PMF X) (u : unitInterval) (hu : (u : ℝ) = 1) :
    samplePMF p u =
      (Fintype.equivFin X).symm ⟨Fintype.card X - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  classical
  dsimp [samplePMF]
  split_ifs with hs
  · exfalso
    obtain ⟨j, hj⟩ := hs
    have hj' := (Finset.mem_filter.mp hj).2
    rw [hu] at hj'
    exact not_lt.mpr (pmfPrefixSum_le_one p _) hj'
  · rfl

theorem samplePMF_eq_of_mem_Ico {X : Type*} [Fintype X] [Nonempty X]
    (p : PMF X) (u : unitInterval) (x : X)
    (hlo : pmfPrefixSum p (Fintype.equivFin X x).1 ≤ (u : ℝ))
    (hhi : (u : ℝ) < pmfPrefixSum p ((Fintype.equivFin X x).1 + 1)) :
    samplePMF p u = x := by
  have hu : (u : ℝ) < 1 := lt_of_lt_of_le hhi (pmfPrefixSum_le_one p _)
  exact (samplePMF_eq_iff p u hu x).mpr ⟨hlo, hhi⟩

theorem measurable_samplePMF_param {X α : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSpace α]
    (q : α → PMF X) (hq : ∀ x : X, Measurable (fun a ↦ (q a x).toReal)) :
    Measurable (fun p : α × unitInterval ↦ samplePMF (q p.1) p.2) := by
  classical
  refine measurable_to_countable' fun x ↦ ?_
  let lastX : X :=
    (Fintype.equivFin X).symm ⟨Fintype.card X - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hpref_meas : ∀ k : ℕ, Measurable (fun p : α × unitInterval ↦ pmfPrefixSum (q p.1) k) :=
    fun k ↦ by
      simp only [pmfPrefixSum]
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      split_ifs
      · exact (hq _).comp measurable_fst
      · exact measurable_const
  have hrval : Measurable (fun p : α × unitInterval ↦ (p.2 : ℝ)) :=
    continuous_subtype_val.measurable.comp measurable_snd
  have hpre : (fun p : α × unitInterval ↦ samplePMF (q p.1) p.2) ⁻¹' {x} =
      ({p : α × unitInterval | (p.2 : ℝ) < 1} ∩
        {p : α × unitInterval | pmfPrefixSum (q p.1) (Fintype.equivFin X x).1 ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) < pmfPrefixSum (q p.1) ((Fintype.equivFin X x).1 + 1)}) ∪
      ({p : α × unitInterval | (p.2 : ℝ) = 1} ∩ {p : α × unitInterval | lastX = x}) := by
    ext ⟨a, u⟩
    rcases lt_or_eq_of_le u.2.2 with hu | hu
    · have hne : (u : ℝ) ≠ 1 := hu.ne
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq, hu, true_and, hne, false_and, or_false]
      exact samplePMF_eq_iff (q a) u hu x
    · have hu1 : u = 1 := Subtype.coe_inj.mp hu
      subst hu1
      simp [lastX, samplePMF_eq_last_of_coe_eq_one (q a) 1 rfl]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · refine MeasurableSet.inter (measurableSet_lt hrval measurable_const) ?_
    exact MeasurableSet.inter (measurableSet_le (hpref_meas _) hrval)
      (measurableSet_lt hrval (hpref_meas _))
  · exact MeasurableSet.inter ((measurableSet_singleton 1).preimage hrval) (MeasurableSet.const _)

theorem measurable_samplePMF {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] (p : PMF X) :
    Measurable (samplePMF p) := by
  have hm := measurable_samplePMF_param (fun _ : Unit ↦ p) (fun _ ↦ measurable_const)
  exact hm.comp ((measurable_const (a := ())).prodMk measurable_id)

theorem map_samplePMF_volume {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p : PMF X) :
    (volume : Measure unitInterval).map (samplePMF p) = p.toMeasure := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.map_apply (measurable_samplePMF p) (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)]
  set k := Fintype.equivFin X x
  have hlo0 : 0 ≤ pmfPrefixSum p k.1 := pmfPrefixSum_nonneg p k.1
  have hlo1 : pmfPrefixSum p k.1 ≤ 1 := pmfPrefixSum_le_one p k.1
  have hhi0 : 0 ≤ pmfPrefixSum p (k.1 + 1) := pmfPrefixSum_nonneg p (k.1 + 1)
  have hhi1 : pmfPrefixSum p (k.1 + 1) ≤ 1 := pmfPrefixSum_le_one p (k.1 + 1)
  let uLo : unitInterval := ⟨pmfPrefixSum p k.1, hlo0, hlo1⟩
  let uHi : unitInterval := ⟨pmfPrefixSum p (k.1 + 1), hhi0, hhi1⟩
  let A : Set unitInterval := Set.Ico uLo uHi
  have hAe : samplePMF p ⁻¹' {x} =ᵐ[(volume : Measure unitInterval)] A := by
    have hae : ∀ᵐ u ∂(volume : Measure unitInterval), u ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hae] with u hu
    have hult : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 (fun h ↦ hu (Subtype.ext h))
    simp only [Set.mem_preimage, Set.mem_singleton_iff, A, Set.mem_Ico]
    exact samplePMF_eq_iff p u hult x
  rw [measure_congr hAe, unitInterval.volume_Ico]
  change ENNReal.ofReal (pmfPrefixSum p (k.1 + 1) - pmfPrefixSum p k.1) = p x
  rw [pmfPrefixSum_succ p k.1 k.2, add_sub_cancel_left, ENNReal.ofReal_toReal (p.apply_ne_top _)]
  simp [k]

end InverseCdfSampling

end Papers.arxiv_2602_07235
