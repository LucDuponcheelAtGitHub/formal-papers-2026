module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunbin Cho, Junki Cho, Hakjin Lee, Jaehoon
   Sim, Junghoon Seo, "Scalable No-Stockout Charging Scheduling for Battery Swapping Under
   Time-of-Use Prices", arXiv:2607.23922 (v2), https://arxiv.org/abs/2607.23922. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23922.PathDecomposition

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Reverse Path Reconstruction and Full Set-Partitioning Master Equivalence

This module completes Section 5.2 of Cho, Cho, Lee, Sim, and Seo (`arXiv:2607.23922v2`), proving
that every feasible solution `(y, A, sigma)` of the reduced formulation Model R decomposes into
one feasible physical battery path per battery `b in B` with identical objective value. Combining
this with `PathDecomposition.lean` and `Reduction.lean` establishes exact equivalence of the
feasible objective image and optimal objective value across Model F, Model R, and the path master
problem (`prob:path-master-paper`).

## Main declarations

- `StationInstance.feasibleR_to_feasiblePathMaster`: every Model R feasible solution `(y, A, sigma)`
  induces a feasible path assignment `pathOf` for `prob:path-master-paper` with
  `pathMasterObj pathOf = objR sigma`.
- `StationInstance.pathMaster_obj_image_eq`: the set of achievable objective values of the path
  master problem equals that of Model R (and hence of Model F).
- `StationInstance.sInf_pathMaster_obj_eq`: the optimal objective value of the path master problem
  equals the optimal objective value of Model R (`sInf_obj_eq`).

## Source correspondence

- Per-battery path decomposition and exact master equivalence (`sec:price-guided-bpd`,
  `prob:path-master-paper`, `eq:448`--`eq:pm-domain-paper`):
  `feasibleR_to_feasiblePathMaster`, `pathMaster_obj_image_eq`, `sInf_pathMaster_obj_eq`.
-/

public section

namespace Papers.arxiv_2607_23922

open Finset

section PathEquivalence

variable {B C K Pool Class : Type*}
  [DecidableEq B] [DecidableEq C] [DecidableEq K] [DecidableEq Pool] [DecidableEq Class]

namespace StationInstance

private lemma sameEpochService_le_one_of_isFeasibleR
    (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hR : inst.IsFeasibleR y A sigma)
    {b : B} (hb : b ∈ inst.batteries) (t : ℕ) :
    inst.sameEpochService b t y ≤ 1 := by
  by_cases ht : t < inst.Tmax
  · have ht_op : t ∈ inst.opSlots := (inst.mem_opSlots).mpr ht
    have ht_st : t ∈ inst.stateEpochs := (inst.mem_stateEpochs).mpr (le_of_lt ht)
    have h1 := hR.serve b hb t ht_op
    have h2 := (hR.availBounds b hb t ht_st).2
    have hreal : ((inst.sameEpochService b t y : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hreal
  · have hge : inst.Tmax ≤ t := Nat.le_of_not_gt ht
    rw [sameEpochService_def]
    refine le_trans (Nat.le_zero.mpr (Finset.sum_eq_zero fun k hk ↦ ?_)) (Nat.zero_le 1)
    simp only [mem_filter] at hk
    have harr := inst.hArrival k hk.1
    omega

private lemma arrival_inj_on_served
    (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hR : inst.IsFeasibleR y A sigma)
    {b : B} (hb : b ∈ inst.batteries)
    {k₁ k₂ : K} (hk₁ : k₁ ∈ inst.compatibleEvents b) (hy₁ : y k₁ b = 1)
    (hk₂ : k₂ ∈ inst.compatibleEvents b) (hy₂ : y k₂ b = 1)
    (harr : inst.arrival k₁ = inst.arrival k₂) :
    k₁ = k₂ := by
  by_contra hne
  rw [mem_compatibleEvents] at hk₁ hk₂
  have hle := sameEpochService_le_one_of_isFeasibleR inst hR hb (inst.arrival k₁)
  rw [sameEpochService_def] at hle
  let S := inst.events.filter
    (fun k ↦ inst.arrival k = inst.arrival k₁ ∧ b ∈ inst.compatBatteries k)
  have hm₁ : k₁ ∈ S := by
    simp only [S, mem_filter]
    exact ⟨hk₁.1, trivial, hk₁.2⟩
  have hm₂ : k₂ ∈ S := by
    simp only [S, mem_filter]
    exact ⟨hk₂.1, harr.symm, hk₂.2⟩
  have hsum_le : ∑ k ∈ S, y k b ≤ 1 := hle
  have hsum_ge : 2 ≤ ∑ k ∈ S, y k b := by
    have hsub : ({k₁, k₂} : Finset K) ⊆ S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc
      2 = y k₁ b + y k₂ b := by omega
      _ = ∑ k ∈ ({k₁, k₂} : Finset K), y k b := by rw [Finset.sum_pair hne]
      _ ≤ ∑ k ∈ S, y k b := Finset.sum_le_sum_of_subset hsub
  omega

private lemma exists_unique_charge_of_returnJob
    (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {sigma : K → B → C → ℕ → ℕ}
    (hStart : ∀ kb ∈ inst.returnJobs,
      ∑ c ∈ inst.compatChargers kb.2, ∑ s ∈ inst.feasibleStarts kb.1 kb.2 c,
        sigma kb.1 kb.2 c s = y kb.1 kb.2)
    {k : K} {b : B} (hk : k ∈ inst.compatibleEvents b)
    (hret : inst.returnEpoch k ≤ inst.Tmax) (hy : y k b = 1) :
    ∃ c ∈ inst.compatChargers b, ∃ s ∈ inst.feasibleStarts k b c,
      sigma k b c s = 1 ∧
      ∀ c' ∈ inst.compatChargers b, ∀ s' ∈ inst.feasibleStarts k b c',
        sigma k b c' s' = 1 → c' = c ∧ s' = s := by
  have hkb : (k, b) ∈ inst.returnJobs := by
    rw [mem_returnJobs, mem_feasiblePairs]
    exact ⟨(mem_compatibleEvents inst).mp hk, hret⟩
  have hsum := hStart (k, b) hkb
  rw [hy] at hsum
  have hsum_one :
      ∑ c ∈ inst.compatChargers b, ∑ s ∈ inst.feasibleStarts k b c, sigma k b c s = 1 := hsum
  obtain ⟨c₀, hc₀, hsum_c⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ c ∈ inst.compatChargers b, ∑ s ∈ inst.feasibleStarts k b c, sigma k b c s ≠ 0)
  obtain ⟨s₀, hs₀, hsig₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_c
  have hsig₀_eq : sigma k b c₀ s₀ = 1 := by
    have hle : sigma k b c₀ s₀ ≤ 1 := by
      calc
        sigma k b c₀ s₀ ≤ ∑ s ∈ inst.feasibleStarts k b c₀, sigma k b c₀ s :=
          Finset.single_le_sum (f := fun s ↦ sigma k b c₀ s) (fun _ _ ↦ Nat.zero_le _) hs₀
        _ ≤ ∑ c ∈ inst.compatChargers b, ∑ s ∈ inst.feasibleStarts k b c, sigma k b c s :=
          Finset.single_le_sum
            (f := fun c ↦ ∑ s ∈ inst.feasibleStarts k b c, sigma k b c s)
            (fun _ _ ↦ Nat.zero_le _) hc₀
        _ = 1 := hsum_one
    omega
  refine ⟨c₀, hc₀, s₀, hs₀, hsig₀_eq, fun c' hc' s' hs' hsig' ↦ ?_⟩
  by_cases hceq : c' = c₀
  · subst hceq
    refine ⟨rfl, ?_⟩
    by_contra hsne
    have hge : 2 ≤ ∑ s ∈ inst.feasibleStarts k b c', sigma k b c' s := by
      calc
        2 = sigma k b c' s' + sigma k b c' s₀ := by omega
        _ = ∑ s ∈ ({s', s₀} : Finset ℕ), sigma k b c' s := by rw [Finset.sum_pair hsne]
        _ ≤ ∑ s ∈ inst.feasibleStarts k b c', sigma k b c' s := by
            refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
    have hle : ∑ s ∈ inst.feasibleStarts k b c', sigma k b c' s ≤ 1 := by
      calc
        ∑ s ∈ inst.feasibleStarts k b c', sigma k b c' s
          ≤ ∑ c ∈ inst.compatChargers b, ∑ s ∈ inst.feasibleStarts k b c, sigma k b c s :=
            Finset.single_le_sum
              (f := fun c ↦ ∑ s ∈ inst.feasibleStarts k b c, sigma k b c s)
              (fun _ _ ↦ Nat.zero_le _) hc'
        _ = 1 := hsum_one
    omega
  · exfalso
    have hge :
        2 ≤ ∑ c ∈ inst.compatChargers b, ∑ s ∈ inst.feasibleStarts k b c, sigma k b c s := by
      have h1 : 1 ≤ ∑ s ∈ inst.feasibleStarts k b c', sigma k b c' s := by
        calc
          1 = sigma k b c' s' := hsig'.symm
          _ ≤ ∑ s ∈ inst.feasibleStarts k b c', sigma k b c' s :=
            Finset.single_le_sum (f := fun s ↦ sigma k b c' s) (fun _ _ ↦ Nat.zero_le _) hs'
      have h2 : 1 ≤ ∑ s ∈ inst.feasibleStarts k b c₀, sigma k b c₀ s := by
        calc
          1 = sigma k b c₀ s₀ := hsig₀_eq.symm
          _ ≤ ∑ s ∈ inst.feasibleStarts k b c₀, sigma k b c₀ s :=
            Finset.single_le_sum (f := fun s ↦ sigma k b c₀ s) (fun _ _ ↦ Nat.zero_le _) hs₀
      calc
        2 ≤ (∑ s ∈ inst.feasibleStarts k b c', sigma k b c' s) +
              (∑ s ∈ inst.feasibleStarts k b c₀, sigma k b c₀ s) := by omega
        _ = ∑ c ∈ ({c', c₀} : Finset C), ∑ s ∈ inst.feasibleStarts k b c, sigma k b c s := by
            rw [Finset.sum_pair hceq]
        _ ≤ ∑ c ∈ inst.compatChargers b, ∑ s ∈ inst.feasibleStarts k b c, sigma k b c s := by
            refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
    omega

private lemma initReady_eq_one_of_nonempty_served
    (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hR : inst.IsFeasibleR y A sigma)
    {b : B} (hb : b ∈ inst.batteries)
    {k₀ : K} (hk₀ : k₀ ∈ inst.compatibleEvents b) (hy₀ : y k₀ b = 1) :
    inst.initReady b = 1 := by
  let S := (inst.compatibleEvents b).filter (fun k ↦ y k b = 1)
  have hSne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, hy₀⟩⟩
  let Tset := S.image inst.arrival
  have hTne : Tset.Nonempty := hSne.image inst.arrival
  let tmin := Tset.min' hTne
  have htmin_mem : tmin ∈ Tset := Finset.min'_mem Tset hTne
  obtain ⟨kmin, hkmin_S, hkmin_arr⟩ := Finset.mem_image.mp htmin_mem
  simp only [S, mem_filter, mem_compatibleEvents] at hkmin_S
  have htmin_lt : tmin < inst.Tmax := hkmin_arr ▸ inst.hArrival kmin hkmin_S.1.1
  have htmin_st : tmin ∈ inst.stateEpochs := (inst.mem_stateEpochs).mpr (le_of_lt htmin_lt)
  have hThrough_ge : 1 ≤ inst.throughServiceCount b tmin y := by
    rw [throughServiceCount_def]
    let Sthr := inst.feasiblePairs.filter (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 ≤ tmin)
    have hmem_thr : (kmin, b) ∈ Sthr := by
      simp only [Sthr, mem_filter, mem_feasiblePairs]
      exact ⟨hkmin_S.1, trivial, le_of_eq hkmin_arr⟩
    calc
      1 = y kmin b := hkmin_S.2.symm
      _ ≤ ∑ kb ∈ Sthr, y kb.1 b :=
          Finset.single_le_sum (s := Sthr) (f := fun kb : K × B ↦ y kb.1 b)
            (fun _ _ ↦ Nat.zero_le _) hmem_thr
  have hComp_zero : inst.cumCompletions b tmin sigma = 0 := by
    rw [cumCompletions_def]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [chargingComp_def]
    refine Finset.sum_eq_zero fun kb hkb ↦ ?_
    have hkb_filt := Finset.mem_filter.mp hkb
    have hkb_rj : kb ∈ inst.returnJobs := hkb_filt.1
    have hkb_b : kb.2 = b := hkb_filt.2
    have hkb_fp : kb ∈ inst.feasiblePairs := (inst.mem_returnJobs.mp hkb_rj).1
    have hkb_ev : kb.1 ∈ inst.events := (inst.mem_feasiblePairs.mp hkb_fp).1
    simp only [Finset.mem_Icc] at hu
    refine Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun s hs ↦ ?_
    have hs_filt := Finset.mem_filter.mp hs
    rw [← hkb_b] at hs_filt
    have hs_fs : s ∈ inst.feasibleStarts kb.1 kb.2 c := hs_filt.1
    have hs_eq : s + inst.duration kb.1 kb.2 c = u := hs_filt.2
    by_contra hne
    have hsig_le : sigma kb.1 kb.2 c s ≤ y kb.1 kb.2 := by
      calc
        sigma kb.1 kb.2 c s ≤ ∑ s' ∈ inst.feasibleStarts kb.1 kb.2 c, sigma kb.1 kb.2 c s' :=
          Finset.single_le_sum (f := fun s' ↦ sigma kb.1 kb.2 c s')
            (fun _ _ ↦ Nat.zero_le _) hs_fs
        _ ≤ ∑ c' ∈ inst.compatChargers kb.2,
              ∑ s' ∈ inst.feasibleStarts kb.1 kb.2 c', sigma kb.1 kb.2 c' s' :=
          Finset.single_le_sum
            (f := fun c' ↦ ∑ s' ∈ inst.feasibleStarts kb.1 kb.2 c', sigma kb.1 kb.2 c' s')
            (fun _ _ ↦ Nat.zero_le _) (hkb_b ▸ hc)
        _ = y kb.1 kb.2 := hR.start kb hkb_rj
    have hy_le := hR.yBinary kb hkb_fp
    have hy_eq : y kb.1 b = 1 := by rw [← hkb_b] at hne ⊢; omega
    have hkb_S : kb.1 ∈ S := by
      simp only [S, mem_filter, mem_compatibleEvents]
      have hfp' := (inst.mem_feasiblePairs.mp hkb_fp)
      exact ⟨⟨hfp'.1, hkb_b ▸ hfp'.2⟩, hy_eq⟩
    have harr_ge : tmin ≤ inst.arrival kb.1 :=
      Finset.min'_le Tset (inst.arrival kb.1) (Finset.mem_image_of_mem _ hkb_S)
    have harr_lt := inst.arrival_lt_returnEpoch hkb_ev
    have hv := (inst.mem_feasibleStarts.mp hs_fs).2.1
    have hdur := inst.hDuration kb.1 hkb_ev b hb c (inst.mem_compatChargers.mp hc).1
    rw [hkb_b] at hs_eq
    omega
  have hBound := inst.throughService_le_initReady_add_cumCompletions
    hR.serve hR.init hR.availDyn hR.availBounds hb htmin_st
  have hInitLe := inst.hInitReady b hb
  omega

private lemma avail_eq_one_at_served_arrival
    (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hR : inst.IsFeasibleR y A sigma)
    {b : B} (hb : b ∈ inst.batteries)
    {k : K} (hk : k ∈ inst.compatibleEvents b) (hy : y k b = 1) :
    inst.initReady b + inst.cumCompletions b (inst.arrival k) sigma =
      inst.preServiceCount b (inst.arrival k) y + 1 := by
  rw [mem_compatibleEvents] at hk
  have ht_lt : inst.arrival k < inst.Tmax := inst.hArrival k hk.1
  have ht_op : inst.arrival k ∈ inst.opSlots := (inst.mem_opSlots).mpr ht_lt
  have ht_st : inst.arrival k ∈ inst.stateEpochs := (inst.mem_stateEpochs).mpr (le_of_lt ht_lt)
  have hSame_ge : 1 ≤ inst.sameEpochService b (inst.arrival k) y := by
    rw [sameEpochService_def]
    let Ssame := inst.events.filter
      (fun k' ↦ inst.arrival k' = inst.arrival k ∧ b ∈ inst.compatBatteries k')
    have hmem_same : k ∈ Ssame := by
      simp only [Ssame, mem_filter]
      exact ⟨hk.1, trivial, hk.2⟩
    calc
      1 = y k b := hy.symm
      _ ≤ ∑ k' ∈ Ssame, y k' b :=
          Finset.single_le_sum (s := Ssame) (f := fun k' ↦ y k' b)
            (fun _ _ ↦ Nat.zero_le _) hmem_same
  have hSame_le := sameEpochService_le_one_of_isFeasibleR inst hR hb (inst.arrival k)
  have hSame_eq : inst.sameEpochService b (inst.arrival k) y = 1 := by omega
  have hServe := hR.serve b hb (inst.arrival k) ht_op
  have hBounds := (hR.availBounds b hb (inst.arrival k) ht_st).2
  have hA := inst.avail_eq_closed_form hR.init hR.availDyn hb ht_st
  have hA_eq : A b (inst.arrival k) = 1 := by
    rw [hSame_eq] at hServe
    norm_num at hServe
    linarith
  rw [hA_eq] at hA
  have hnat : ((1 + inst.preServiceCount b (inst.arrival k) y : ℕ) : ℝ) =
      ((inst.initReady b + inst.cumCompletions b (inst.arrival k) sigma : ℕ) : ℝ) := by
    push_cast
    linarith
  have hnat_eq := Nat.cast_injective hnat
  omega

private lemma preService_eq_cumCompletions_at_served_arrival
    (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hR : inst.IsFeasibleR y A sigma)
    {b : B} (hb : b ∈ inst.batteries)
    {k : K} (hk : k ∈ inst.compatibleEvents b) (hy : y k b = 1) :
    inst.cumCompletions b (inst.arrival k) sigma = inst.preServiceCount b (inst.arrival k) y := by
  have h1 := initReady_eq_one_of_nonempty_served inst hR hb hk hy
  have h2 := avail_eq_one_at_served_arrival inst hR hb hk hy
  omega

private lemma preServiceCount_eq_card_served
    (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} (hyBin : ∀ kb ∈ inst.feasiblePairs, y kb.1 kb.2 ≤ 1)
    (b : B) (t : ℕ) :
    inst.preServiceCount b t y =
      (inst.feasiblePairs.filter
        (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 < t ∧ y kb.1 b = 1)).card := by
  rw [preServiceCount_def, Finset.sum_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun kb hkb ↦ ?_
  have hle := hyBin kb hkb
  by_cases hcond : kb.2 = b ∧ inst.arrival kb.1 < t
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hcond hnot)]
    by_cases hy1 : y kb.1 b = 1
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hcond.1, hcond.2, hy1⟩ hnot), hy1]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2 hy1)]
      rw [hcond.1] at hle
      omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
      ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.1, h.2.1⟩ hcond)]

private lemma cumCompletions_eq_card_completed
    (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hR : inst.IsFeasibleR y A sigma)
    {b : B} (hb : b ∈ inst.batteries) (t : ℕ) :
    inst.cumCompletions b t sigma =
      ((inst.returnJobs.filter (fun kb ↦ kb.2 = b)).sigma fun kb ↦
        (inst.compatChargers b).sigma fun c ↦
          (inst.feasibleStarts kb.1 b c).filter
            (fun s ↦ sigma kb.1 b c s = 1 ∧ s + inst.duration kb.1 b c ≤ t)).card := by
  rw [cumCompletions_def]
  simp only [chargingComp_def]
  have hcomm :
      (∑ u ∈ Finset.Icc 1 t,
        ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b),
          ∑ c ∈ inst.compatChargers b,
            ∑ s ∈ (inst.feasibleStarts kb.1 b c).filter
              (fun s ↦ s + inst.duration kb.1 b c = u),
              sigma kb.1 b c s) =
      ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b),
        ∑ c ∈ inst.compatChargers b,
          ∑ s ∈ inst.feasibleStarts kb.1 b c,
            if s + inst.duration kb.1 b c ≤ t then sigma kb.1 b c s else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kb hkb ↦ ?_
    simp only [mem_filter, mem_returnJobs, mem_feasiblePairs] at hkb
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp only [mem_compatChargers] at hc
    have hdur : 0 < inst.duration kb.1 b c := inst.hDuration kb.1 hkb.1.1.1 b hb c hc.1
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_Icc]
    split_ifs with h1 h2 h3 <;> simp_all
  rw [hcomm, Finset.card_sigma]
  refine Finset.sum_congr rfl fun kb hkb ↦ ?_
  have hkb_filt := Finset.mem_filter.mp hkb
  have hkb_rj : kb ∈ inst.returnJobs := hkb_filt.1
  have hkb_b : kb.2 = b := hkb_filt.2
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsig_le := hR.sigmaBinary kb hkb_rj c (hkb_b ▸ hc) s (hkb_b ▸ hs)
  rw [hkb_b] at hsig_le
  split_ifs with h1 h2 <;> simp_all; omega

private lemma adjacent_served_charge_bounds
    (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hR : inst.IsFeasibleR y A sigma)
    {b : B} (hb : b ∈ inst.batteries)
    {k₁ k₂ : K} (hk₁ : k₁ ∈ inst.compatibleEvents b) (hy₁ : y k₁ b = 1)
    (hk₂ : k₂ ∈ inst.compatibleEvents b) (hy₂ : y k₂ b = 1)
    (hlt : inst.arrival k₁ < inst.arrival k₂)
    (hadj : ∀ k' ∈ inst.compatibleEvents b, y k' b = 1 →
      inst.arrival k' ≤ inst.arrival k₁ ∨ inst.arrival k₂ ≤ inst.arrival k') :
    ∃ (_ : inst.returnEpoch k₁ ≤ inst.Tmax) (c₁ : C) (s₁ : ℕ),
      c₁ ∈ inst.compatChargers b ∧ s₁ ∈ inst.feasibleStarts k₁ b c₁ ∧
      sigma k₁ b c₁ s₁ = 1 ∧ s₁ + inst.duration k₁ b c₁ ≤ inst.arrival k₂ := by
  have hPreEq₁ := preService_eq_cumCompletions_at_served_arrival inst hR hb hk₁ hy₁
  have hPreEq₂ := preService_eq_cumCompletions_at_served_arrival inst hR hb hk₂ hy₂
  let F₁ := inst.feasiblePairs.filter
    (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 < inst.arrival k₁ ∧ y kb.1 b = 1)
  let F₂ := inst.feasiblePairs.filter
    (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 < inst.arrival k₂ ∧ y kb.1 b = 1)
  have hF₂_eq : F₂ = insert (k₁, b) F₁ := by
    ext kb
    simp only [F₂, F₁, mem_insert, mem_filter, mem_feasiblePairs]
    constructor
    · rintro ⟨hfp, hkb_b, hlt₂, hykb⟩
      by_cases hkeq : kb = (k₁, b)
      · exact Or.inl hkeq
      · refine Or.inr ⟨hfp, hkb_b, ?_, hykb⟩
        have hk_comp : kb.1 ∈ inst.compatibleEvents b := by
          rw [mem_compatibleEvents]
          exact ⟨hfp.1, hkb_b ▸ hfp.2⟩
        rcases hadj kb.1 hk_comp hykb with hle₁ | hge₂
        · have hne_k : kb.1 ≠ k₁ := fun h ↦ hkeq (Prod.ext h hkb_b)
          have harr_ne : inst.arrival kb.1 ≠ inst.arrival k₁ := fun h ↦
            hne_k (arrival_inj_on_served inst hR hb hk_comp hykb hk₁ hy₁ h)
          omega
        · omega
    · rintro (rfl | ⟨hfp, hkb_b, hlt₁, hykb⟩)
      · exact ⟨(mem_compatibleEvents inst).mp hk₁, rfl, hlt, hy₁⟩
      · exact ⟨hfp, hkb_b, by omega, hykb⟩
  have hnot_mem_F₁ : (k₁, b) ∉ F₁ := by
    simp only [F₁, mem_filter]
    omega
  have hPreStep :
      inst.preServiceCount b (inst.arrival k₂) y =
      inst.preServiceCount b (inst.arrival k₁) y + 1 := by
    rw [preServiceCount_eq_card_served inst hR.yBinary b (inst.arrival k₂),
      preServiceCount_eq_card_served inst hR.yBinary b (inst.arrival k₁)]
    change F₂.card = F₁.card + 1
    rw [hF₂_eq, Finset.card_insert_of_notMem hnot_mem_F₁]
  let C1 := (inst.returnJobs.filter (fun kb ↦ kb.2 = b)).sigma fun kb ↦
    (inst.compatChargers b).sigma fun c ↦
      (inst.feasibleStarts kb.1 b c).filter
        (fun s ↦ sigma kb.1 b c s = 1 ∧ s + inst.duration kb.1 b c ≤ inst.arrival k₁)
  let C2 := (inst.returnJobs.filter (fun kb ↦ kb.2 = b)).sigma fun kb ↦
    (inst.compatChargers b).sigma fun c ↦
      (inst.feasibleStarts kb.1 b c).filter
        (fun s ↦ sigma kb.1 b c s = 1 ∧ s + inst.duration kb.1 b c ≤ inst.arrival k₂)
  have hC1_sub_C2 : C1 ⊆ C2 := by
    intro p hp
    simp only [C1, C2, Finset.mem_sigma, mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, by omega⟩
  have hC_card : C2.card = C1.card + 1 := by
    rw [← cumCompletions_eq_card_completed inst hR hb (inst.arrival k₂),
      ← cumCompletions_eq_card_completed inst hR hb (inst.arrival k₁)]
    omega
  have hdiff_pos : 0 < (C2 \ C1).card := by
    rw [Finset.card_sdiff_of_subset hC1_sub_C2]
    omega
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff] at hp₀
  simp only [C2, C1, Finset.mem_sigma, mem_filter] at hp₀
  rcases hp₀ with ⟨⟨hkb₀, hc₀, hs₀, hsig₀, hfin₂⟩, hnot_C1⟩
  have hret₀ : inst.returnEpoch p₀.1.1 ≤ inst.Tmax := (inst.mem_returnJobs.mp hkb₀.1).2
  have hk₀_comp : p₀.1.1 ∈ inst.compatibleEvents b := by
    rw [mem_compatibleEvents]
    have hfp := (inst.mem_returnJobs.mp hkb₀.1).1
    rw [mem_feasiblePairs] at hfp
    exact ⟨hfp.1, hkb₀.2 ▸ hfp.2⟩
  have hy₀ : y p₀.1.1 b = 1 := by
    have hle1 : sigma p₀.1.1 p₀.1.2 p₀.2.1 p₀.2.2 ≤ y p₀.1.1 p₀.1.2 := by
      calc
        sigma p₀.1.1 p₀.1.2 p₀.2.1 p₀.2.2
          ≤ ∑ s ∈ inst.feasibleStarts p₀.1.1 p₀.1.2 p₀.2.1,
              sigma p₀.1.1 p₀.1.2 p₀.2.1 s :=
            Finset.single_le_sum
              (f := fun s ↦ sigma p₀.1.1 p₀.1.2 p₀.2.1 s)
              (fun _ _ ↦ Nat.zero_le _) (hkb₀.2 ▸ hs₀)
        _ ≤ ∑ c ∈ inst.compatChargers p₀.1.2,
              ∑ s ∈ inst.feasibleStarts p₀.1.1 p₀.1.2 c, sigma p₀.1.1 p₀.1.2 c s :=
            Finset.single_le_sum
              (f := fun c ↦ ∑ s ∈ inst.feasibleStarts p₀.1.1 p₀.1.2 c, sigma p₀.1.1 p₀.1.2 c s)
              (fun _ _ ↦ Nat.zero_le _) (hkb₀.2 ▸ hc₀)
        _ = y p₀.1.1 p₀.1.2 := hR.start p₀.1 hkb₀.1
    have hle2 := hR.yBinary p₀.1 (inst.mem_returnJobs.mp hkb₀.1).1
    rw [hkb₀.2] at hle1 hle2
    omega
  have harr₀_le : inst.arrival p₀.1.1 ≤ inst.arrival k₁ := by
    have hv := (inst.mem_feasibleStarts.mp hs₀).2.1
    have harr_lt := inst.arrival_lt_returnEpoch ((mem_compatibleEvents inst).mp hk₀_comp).1
    have hdur := inst.hDuration p₀.1.1 ((mem_compatibleEvents inst).mp hk₀_comp).1 b hb
      p₀.2.1 (inst.mem_compatChargers.mp hc₀).1
    rcases hadj p₀.1.1 hk₀_comp hy₀ with hle₁ | hge₂
    · exact hle₁
    · omega
  have harr₀_ge : inst.arrival k₁ ≤ inst.arrival p₀.1.1 := by
    by_contra hlt₀
    have hlt₀' : inst.arrival p₀.1.1 < inst.arrival k₁ := Nat.lt_of_not_ge hlt₀
    have hk₀_F1 : (p₀.1.1, b) ∈ F₁ := by
      simp only [F₁, mem_filter]
      exact ⟨(inst.mem_feasiblePairs).mpr ((mem_compatibleEvents inst).mp hk₀_comp),
        trivial, hlt₀', hy₀⟩
    have hmaps : ∀ q ∈ C1, (q.1.1, b) ∈ F₁ := by
      intro q hq
      simp only [C1, F₁, Finset.mem_sigma, mem_filter] at hq ⊢
      have hfp := (inst.mem_returnJobs.mp hq.1.1).1
      have hfp_m := (inst.mem_feasiblePairs.mp hfp)
      have hv := (inst.mem_feasibleStarts.mp hq.2.2.1).2.1
      have harr_lt := inst.arrival_lt_returnEpoch hfp_m.1
      have hdur := inst.hDuration q.1.1 hfp_m.1 b hb q.2.1 (inst.mem_compatChargers.mp hq.2.1).1
      have hyq : y q.1.1 b = 1 := by
        have hle1 : sigma q.1.1 q.1.2 q.2.1 q.2.2 ≤ y q.1.1 q.1.2 := by
          calc
            sigma q.1.1 q.1.2 q.2.1 q.2.2
              ≤ ∑ s ∈ inst.feasibleStarts q.1.1 q.1.2 q.2.1,
                  sigma q.1.1 q.1.2 q.2.1 s :=
                Finset.single_le_sum
                  (f := fun s ↦ sigma q.1.1 q.1.2 q.2.1 s)
                  (fun _ _ ↦ Nat.zero_le _) (hq.1.2 ▸ hq.2.2.1)
            _ ≤ ∑ c ∈ inst.compatChargers q.1.2,
                  ∑ s ∈ inst.feasibleStarts q.1.1 q.1.2 c, sigma q.1.1 q.1.2 c s :=
                Finset.single_le_sum
                  (f := fun c ↦ ∑ s ∈ inst.feasibleStarts q.1.1 q.1.2 c, sigma q.1.1 q.1.2 c s)
                  (fun _ _ ↦ Nat.zero_le _) (hq.1.2 ▸ hq.2.1)
            _ = y q.1.1 q.1.2 := hR.start q.1 hq.1.1
        have hle2 := hR.yBinary q.1 hfp
        rw [hq.1.2] at hle1 hle2
        omega
      exact ⟨(inst.mem_feasiblePairs).mpr ⟨hfp_m.1, hq.1.2 ▸ hfp_m.2⟩, trivial, by omega, hyq⟩
    have hinj :
        Set.InjOn (fun q : Σ _ : K × B, Σ _ : C, ℕ ↦ (q.1.1, b)) (C1 : Set _) := by
      intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_coe, C1, Finset.mem_sigma, mem_filter] at hq₁ hq₂
      have hk_eq : q₁.1.1 = q₂.1.1 := (Prod.mk.inj heq).1
      have hkb_eq : q₁.1 = q₂.1 := Prod.ext hk_eq (hq₁.1.2.trans hq₂.1.2.symm)
      have hfp := (inst.mem_returnJobs.mp hq₁.1.1).1
      have hfp_m := (inst.mem_feasiblePairs.mp hfp)
      have hk₁_comp : q₁.1.1 ∈ inst.compatibleEvents b :=
        (mem_compatibleEvents inst).mpr ⟨hfp_m.1, hq₁.1.2 ▸ hfp_m.2⟩
      have hret₁ : inst.returnEpoch q₁.1.1 ≤ inst.Tmax := (inst.mem_returnJobs.mp hq₁.1.1).2
      have hy_q1 : y q₁.1.1 b = 1 := by
        have hle1 : sigma q₁.1.1 q₁.1.2 q₁.2.1 q₁.2.2 ≤ y q₁.1.1 q₁.1.2 := by
          calc
            sigma q₁.1.1 q₁.1.2 q₁.2.1 q₁.2.2
              ≤ ∑ s ∈ inst.feasibleStarts q₁.1.1 q₁.1.2 q₁.2.1,
                  sigma q₁.1.1 q₁.1.2 q₁.2.1 s :=
                Finset.single_le_sum
                  (f := fun s ↦ sigma q₁.1.1 q₁.1.2 q₁.2.1 s)
                  (fun _ _ ↦ Nat.zero_le _) (hq₁.1.2 ▸ hq₁.2.2.1)
            _ ≤ ∑ c ∈ inst.compatChargers q₁.1.2,
                  ∑ s ∈ inst.feasibleStarts q₁.1.1 q₁.1.2 c, sigma q₁.1.1 q₁.1.2 c s :=
                Finset.single_le_sum
                  (f := fun c ↦ ∑ s ∈ inst.feasibleStarts q₁.1.1 q₁.1.2 c, sigma q₁.1.1 q₁.1.2 c s)
                  (fun _ _ ↦ Nat.zero_le _) (hq₁.1.2 ▸ hq₁.2.1)
            _ = y q₁.1.1 q₁.1.2 := hR.start q₁.1 hq₁.1.1
        have hle2 := hR.yBinary q₁.1 hfp
        rw [hq₁.1.2] at hle1 hle2
        omega
      obtain ⟨c_u, _, s_u, _, _, huniq⟩ :=
        exists_unique_charge_of_returnJob inst hR.start hk₁_comp hret₁ hy_q1
      have h1 := huniq q₁.2.1 hq₁.2.1 q₁.2.2 hq₁.2.2.1 (hq₁.1.2 ▸ hq₁.2.2.2.1)
      have h2 := huniq q₂.2.1 hq₂.2.1 q₂.2.2 (hk_eq ▸ hq₂.2.2.1)
        (hk_eq ▸ hq₂.1.2 ▸ hq₂.2.2.2.1)
      rcases q₁ with ⟨kb₁, c₁, s₁⟩
      rcases q₂ with ⟨kb₂, c₂, s₂⟩
      dsimp only at hkb_eq h1 h2
      subst hkb_eq
      rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩
      rfl
    have hcard_le : F₁.card ≤ C1.card := by
      rw [← cumCompletions_eq_card_completed inst hR hb (inst.arrival k₁),
        ← preServiceCount_eq_card_served inst hR.yBinary b (inst.arrival k₁)]
      omega
    have himg_sub : C1.image (fun q : Σ _ : K × B, Σ _ : C, ℕ ↦ (q.1.1, b)) ⊆ F₁ := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact hmaps q hq
    have himg_eq : C1.image (fun q : Σ _ : K × B, Σ _ : C, ℕ ↦ (q.1.1, b)) = F₁ :=
      Finset.eq_of_subset_of_card_le himg_sub
        (by rw [Finset.card_image_of_injOn hinj]; exact hcard_le)
    have hk₀_img : (p₀.1.1, b) ∈ C1.image (fun q : Σ _ : K × B, Σ _ : C, ℕ ↦ (q.1.1, b)) :=
      himg_eq ▸ hk₀_F1
    obtain ⟨q₀, hq₀_C1, hq₀_eq⟩ := Finset.mem_image.mp hk₀_img
    have hk_eq : q₀.1.1 = p₀.1.1 := (Prod.mk.inj hq₀_eq).1
    simp only [C1, Finset.mem_sigma, mem_filter] at hq₀_C1
    obtain ⟨c_u, _, s_u, _, _, huniq⟩ :=
      exists_unique_charge_of_returnJob inst hR.start hk₀_comp hret₀ hy₀
    have h1 := huniq p₀.2.1 hc₀ p₀.2.2 hs₀ (hkb₀.2 ▸ hsig₀)
    have h2 := huniq q₀.2.1 hq₀_C1.2.1 q₀.2.2 (hk_eq ▸ hq₀_C1.2.2.1)
      (hk_eq ▸ hq₀_C1.1.2 ▸ hq₀_C1.2.2.2.1)
    apply hnot_C1
    refine ⟨hkb₀, hc₀, hs₀, hsig₀, ?_⟩
    rw [h1.1, ← h2.1, h1.2, ← h2.2, ← hk_eq]
    exact hq₀_C1.2.2.2.2
  have hk₀_eq_k₁ : p₀.1.1 = k₁ :=
    arrival_inj_on_served inst hR hb hk₀_comp hy₀ hk₁ hy₁ (Nat.le_antisymm harr₀_le harr₀_ge)
  subst hk₀_eq_k₁
  exact ⟨hret₀, p₀.2.1, p₀.2.2, hc₀, hs₀, hkb₀.2 ▸ hsig₀, hfin₂⟩

private lemma suffix_chains_of_sorted_served
    (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hR : inst.IsFeasibleR y A sigma)
    {b : B} (hb : b ∈ inst.batteries)
    (charger : K → C) (startSlot : K → ℕ)
    (hPick : ∀ k ∈ inst.compatibleEvents b, inst.returnEpoch k ≤ inst.Tmax → y k b = 1 →
      charger k ∈ inst.compatChargers b ∧ startSlot k ∈ inst.feasibleStarts k b (charger k) ∧
      sigma k b (charger k) (startSlot k) = 1)
    {full : List K}
    (hFullSorted : full.Pairwise (fun k₁ k₂ ↦ inst.arrival k₁ < inst.arrival k₂))
    (hFullMem : ∀ k ∈ full, k ∈ inst.compatibleEvents b ∧ y k b = 1)
    (hFullComplete : ∀ k' ∈ inst.compatibleEvents b, y k' b = 1 → k' ∈ full) :
    ∀ {pref L : List K}, full = pref ++ L →
      L.IsChain (fun k₁ _ ↦ inst.returnEpoch k₁ ≤ inst.Tmax) ∧
      L.IsChain (fun k₁ k₂ ↦
        startSlot k₁ + inst.duration k₁ b (charger k₁) ≤ inst.arrival k₂)
  | _, [], _ => ⟨List.isChain_nil, List.isChain_nil⟩
  | _, [_], _ => ⟨List.isChain_singleton _, List.isChain_singleton _⟩
  | pref, k₁ :: k₂ :: tl, hEq => by
    have hP_full : (pref ++ (k₁ :: k₂ :: tl)).Pairwise
        (fun k₁ k₂ ↦ inst.arrival k₁ < inst.arrival k₂) := hEq ▸ hFullSorted
    rw [List.pairwise_append] at hP_full
    have hP_suf := hP_full.2.1
    rw [List.pairwise_cons] at hP_suf
    have hlt : inst.arrival k₁ < inst.arrival k₂ := hP_suf.1 k₂ (by simp)
    have hm₁ := hFullMem k₁ (hEq ▸ by simp)
    have hm₂ := hFullMem k₂ (hEq ▸ by simp)
    have hadj : ∀ k' ∈ inst.compatibleEvents b, y k' b = 1 →
        inst.arrival k' ≤ inst.arrival k₁ ∨ inst.arrival k₂ ≤ inst.arrival k' := by
      intro k' hk' hy'
      have hmem_full : k' ∈ pref ++ (k₁ :: k₂ :: tl) := hEq ▸ hFullComplete k' hk' hy'
      rw [List.mem_append] at hmem_full
      rcases hmem_full with hpref | hsuf
      · exact Or.inl (le_of_lt (hP_full.2.2 k' hpref k₁ (by simp)))
      · simp only [List.mem_cons] at hsuf
        rcases hsuf with rfl | rfl | htl
        · exact Or.inl le_rfl
        · exact Or.inr le_rfl
        · exact Or.inr (le_of_lt ((List.pairwise_cons.mp hP_suf.2).1 k' htl))
    obtain ⟨hret₁, c₁, s₁, hc₁, hs₁, hsig₁, hfin₁⟩ :=
      adjacent_served_charge_bounds inst hR hb hm₁.1 hm₁.2 hm₂.1 hm₂.2 hlt hadj
    obtain ⟨_, _, _, _, _, huniq⟩ :=
      exists_unique_charge_of_returnJob inst hR.start hm₁.1 hret₁ hm₁.2
    obtain ⟨hc_pick, hs_pick, hsig_pick⟩ := hPick k₁ hm₁.1 hret₁ hm₁.2
    have hu1 := huniq c₁ hc₁ s₁ hs₁ hsig₁
    have hu2 := huniq (charger k₁) hc_pick (startSlot k₁) hs_pick hsig_pick
    have hc_eq : charger k₁ = c₁ := hu2.1.trans hu1.1.symm
    have hs_eq : startSlot k₁ = s₁ := hu2.2.trans hu1.2.symm
    have hEq' : full = (pref ++ [k₁]) ++ (k₂ :: tl) := by
      rw [hEq, List.append_assoc, List.singleton_append]
    have ih := suffix_chains_of_sorted_served inst hR hb charger startSlot hPick
      hFullSorted hFullMem hFullComplete hEq'
    refine ⟨List.isChain_cons_cons.mpr ⟨hret₁, ih.1⟩,
      List.isChain_cons_cons.mpr ⟨?_, ih.2⟩⟩
    rw [hc_eq, hs_eq]
    exact hfin₁

/-- Reverse equivalence (`Section 5.2`): every feasible solution `(y, A, sigma)` of Model R
decomposes into a feasible path assignment `pathOf` for `prob:path-master-paper` with identical
objective value `pathMasterObj pathOf = objR sigma`. -/
theorem feasibleR_to_feasiblePathMaster (inst : StationInstance B C K Pool Class) [Nonempty C]
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hR : inst.IsFeasibleR y A sigma) :
    ∃ pathOf : ∀ b, BatteryPath inst b,
      inst.IsFeasiblePathMaster pathOf ∧ inst.pathMasterObj pathOf = inst.objR sigma := by
  classical
  let servedSet : B → Finset K := fun b ↦ (inst.compatibleEvents b).filter (fun k ↦ y k b = 1)
  let timeSet : B → Finset ℕ := fun b ↦ (servedSet b).image inst.arrival
  let hasAtTime : B → ℕ → Prop := fun b t ↦ ∃ k ∈ servedSet b, inst.arrival k = t
  have hmem_time : ∀ b (t : ℕ), t ∈ (timeSet b).sort → hasAtTime b t := by
    intro b t ht
    rw [(timeSet b).mem_sort (· ≤ ·)] at ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨k, hk, rfl⟩
  let seqOf : B → List K := fun b ↦
    ((timeSet b).sort).attach.map fun t ↦ Classical.choose (hmem_time b t.1 t.2)
  have heventAt_spec : ∀ b (hb : b ∈ inst.batteries) (t : {t : ℕ // t ∈ (timeSet b).sort}) k',
      k' ∈ servedSet b → inst.arrival k' = t.1 →
      Classical.choose (hmem_time b t.1 t.2) = k' := by
    intro b hb t k' hk' harr
    have hsp := Classical.choose_spec (hmem_time b t.1 t.2)
    have hk'_m := Finset.mem_filter.mp hk'
    have hsp_m := Finset.mem_filter.mp hsp.1
    exact arrival_inj_on_served inst hR hb hsp_m.1 hsp_m.2 hk'_m.1 hk'_m.2 (hsp.2.trans harr.symm)
  have hmem_seq : ∀ b (hb : b ∈ inst.batteries) k,
      k ∈ seqOf b ↔ k ∈ inst.compatibleEvents b ∧ y k b = 1 := by
    intro b hb k
    simp only [seqOf, List.mem_map]
    constructor
    · rintro ⟨t, _, rfl⟩
      have hsp := Classical.choose_spec (hmem_time b t.1 t.2)
      exact Finset.mem_filter.mp hsp.1
    · intro hk
      have hk_S : k ∈ servedSet b := Finset.mem_filter.mpr hk
      have ht_mem : inst.arrival k ∈ (timeSet b).sort :=
        ((timeSet b).mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ hk_S)
      exact ⟨⟨inst.arrival k, ht_mem⟩, List.mem_attach _ _,
        heventAt_spec b hb ⟨inst.arrival k, ht_mem⟩ k hk_S rfl⟩
  have hSorted : ∀ b (hb : b ∈ inst.batteries),
      (seqOf b).Pairwise (fun k₁ k₂ ↦ inst.arrival k₁ < inst.arrival k₂) := by
    intro b hb
    have hpw_lt : ((timeSet b).sort).Pairwise (· < ·) := (timeSet b).sortedLT_sort.pairwise
    have hpw_att : ((timeSet b).sort).attach.Pairwise (fun t₁ t₂ ↦ t₁.1 < t₂.1) := by
      rw [← List.pairwise_map]
      simpa [List.attach_map_val] using hpw_lt
    simp only [seqOf]
    rw [List.pairwise_map]
    refine hpw_att.imp fun {t₁ t₂} hlt ↦ ?_
    obtain ⟨k₁, hk₁, harr₁⟩ := hmem_time b t₁.1 t₁.2
    obtain ⟨k₂, hk₂, harr₂⟩ := hmem_time b t₂.1 t₂.2
    rw [heventAt_spec b hb t₁ k₁ hk₁ harr₁, heventAt_spec b hb t₂ k₂ hk₂ harr₂, harr₁, harr₂]
    exact hlt
  let hasJob : B → K → Prop := fun b k ↦
    k ∈ inst.compatibleEvents b ∧ inst.returnEpoch k ≤ inst.Tmax ∧ y k b = 1
  have hjob_ex : ∀ b k, hasJob b k →
      ∃ c ∈ inst.compatChargers b, ∃ s ∈ inst.feasibleStarts k b c, sigma k b c s = 1 := by
    intro b k ⟨hk, hret, hy⟩
    obtain ⟨c, hc, s, hs, hsig, _⟩ :=
      exists_unique_charge_of_returnJob inst hR.start hk hret hy
    exact ⟨c, hc, s, hs, hsig⟩
  let chargerOf : B → K → C := fun b k ↦
    if h : hasJob b k then Classical.choose (hjob_ex b k h) else Classical.arbitrary C
  let startOf : B → K → ℕ := fun b k ↦
    if h : hasJob b k then Classical.choose (Classical.choose_spec (hjob_ex b k h)).2 else 0
  have hpick : ∀ b k, hasJob b k →
      chargerOf b k ∈ inst.compatChargers b ∧
      startOf b k ∈ inst.feasibleStarts k b (chargerOf b k) ∧
      sigma k b (chargerOf b k) (startOf b k) = 1 := by
    intro b k h
    simp only [chargerOf, startOf, h, ↓reduceDIte]
    have hc := (Classical.choose_spec (hjob_ex b k h)).1
    have hs := (Classical.choose_spec (Classical.choose_spec (hjob_ex b k h)).2).1
    have hsig := (Classical.choose_spec (Classical.choose_spec (hjob_ex b k h)).2).2
    exact ⟨hc, hs, hsig⟩
  let pathOf : ∀ b, BatteryPath inst b := fun b ↦
    if hb : b ∈ inst.batteries then
      if hne : seqOf b ≠ [] then
        let k₀ := List.head (seqOf b) hne
        have hk₀_mem : k₀ ∈ seqOf b := List.head_mem hne
        have hk₀_prop := (hmem_seq b hb k₀).mp hk₀_mem
        have hInit : inst.initReady b = 1 :=
          initReady_eq_one_of_nonempty_served inst hR hb hk₀_prop.1 hk₀_prop.2
        have hChains := suffix_chains_of_sorted_served inst hR hb (chargerOf b) (startOf b)
          (fun k hk hret hy ↦ hpick b k ⟨hk, hret, hy⟩) (hSorted b hb)
          (fun k hk ↦ (hmem_seq b hb k).mp hk)
          (fun k' hk' hy' ↦ (hmem_seq b hb k').mpr ⟨hk', hy'⟩)
          (pref := []) (L := seqOf b) (by simp)
        BatteryPath.nonempty hInit (seqOf b) hne
          (fun k hk ↦ ((hmem_seq b hb k).mp hk).1) (hSorted b hb)
          (chargerOf b) (startOf b) hChains.1
          (fun k hk hret ↦
            let hp := hpick b k ⟨((hmem_seq b hb k).mp hk).1, hret, ((hmem_seq b hb k).mp hk).2⟩
            ⟨hp.1, hp.2.1⟩)
          hChains.2
      else BatteryPath.empty
    else BatteryPath.empty
  have heventList_eq : ∀ b ∈ inst.batteries, (pathOf b).eventList = seqOf b := by
    intro b hb
    simp only [pathOf, hb, ↓reduceDIte]
    split_ifs with hne
    · exact BatteryPath.eventList_nonempty ..
    · push Not at hne
      rw [BatteryPath.eventList_empty, hne]
  have hPM : inst.IsFeasiblePathMaster pathOf := by
    refine ⟨?_, ?_⟩
    · intro k hk
      rw [← hR.assign k hk]
      have hsub :
          (∑ b ∈ inst.compatBatteries k, y k b) =
          ∑ b ∈ inst.batteries, if b ∈ inst.compatBatteries k then y k b else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext b
        simp only [mem_filter, mem_compatBatteries]
        exact ⟨fun h ↦ ⟨h.1, h⟩, fun h ↦ h.2⟩
      rw [hsub]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [pathDelta_def, heventList_eq b hb]
      have hfp : (k, b) ∈ inst.feasiblePairs ↔ b ∈ inst.compatBatteries k := by
        rw [mem_feasiblePairs]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hk, h⟩⟩
      by_cases h1 : k ∈ seqOf b <;> by_cases h2 : b ∈ inst.compatBatteries k
      · simp only [h1, h2, ↓reduceIte]
        exact ((hmem_seq b hb k).mp h1).2.symm
      · exact False.elim (h2 ((mem_compatibleEvents inst).mp ((hmem_seq b hb k).mp h1).1).2)
      · simp only [h1, h2, ↓reduceIte]
        have hle := hR.yBinary (k, b) (hfp.mpr h2)
        dsimp only at hle
        have hcomp : k ∈ inst.compatibleEvents b := (mem_compatibleEvents inst).mpr ⟨hk, h2⟩
        have hne1 : y k b ≠ 1 := fun hy1 ↦ h1 ((hmem_seq b hb k).mpr ⟨hcomp, hy1⟩)
        omega
      · simp only [h1, h2, ↓reduceIte]
    · intro c hc t ht
      refine le_trans ?_ (hR.chargerCap c hc t ht)
      have hsigma :
          (∑ b ∈ inst.batteries,
            ∑ k ∈ inst.events.filter (fun k ↦ (k, b) ∈ inst.returnJobs ∧
              c ∈ inst.compatChargers b),
              inst.xHat sigma k b c t) =
          ∑ p ∈ inst.batteries.sigma (fun b ↦ inst.events.filter (fun k ↦
            (k, b) ∈ inst.returnJobs ∧ c ∈ inst.compatChargers b)),
            inst.xHat sigma p.2 p.1 c t := by
        rw [Finset.sum_sigma]
      have hsplit :
          (∑ kb ∈ inst.returnJobs.filter (fun kb ↦ c ∈ inst.compatChargers kb.2),
            inst.xHat sigma kb.1 kb.2 c t) =
          ∑ b ∈ inst.batteries,
            ∑ k ∈ inst.events.filter (fun k ↦ (k, b) ∈ inst.returnJobs ∧
              c ∈ inst.compatChargers b),
              inst.xHat sigma k b c t := by
        rw [hsigma]
        symm
        refine Finset.sum_bij (fun (p : Σ _ : B, K) _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, mem_filter] at hp ⊢
          exact ⟨hp.2.2.1, hp.2.2.2⟩
        · intro p₁ _ p₂ _ heq
          cases p₁; cases p₂
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          rfl
        · intro kb hkb
          simp only [mem_filter, mem_returnJobs, mem_feasiblePairs] at hkb
          refine ⟨⟨kb.2, kb.1⟩, ?_, rfl⟩
          simp only [Finset.mem_sigma, mem_filter, mem_returnJobs, mem_feasiblePairs]
          exact ⟨(inst.mem_compatBatteries.mp hkb.1.1.2).1, hkb.1.1.1, hkb.1, hkb.2⟩
        · intro p _
          rfl
      rw [hsplit]
      refine Finset.sum_le_sum fun b hb ↦ ?_
      simp only [pathOf, hb, ↓reduceDIte]
      by_cases hne : seqOf b ≠ []
      · rw [dite_eq_left_of_eq_true (eq_true hne), pathOcc_nonempty]
        split_ifs with hex
        · rcases hex with ⟨k₀, hk₀_seq, hk₀_ret, hk₀_c, hk₀_s1, hk₀_s2⟩
          have hk₀_prop := (hmem_seq b hb k₀).mp hk₀_seq
          have hp := hpick b k₀ ⟨hk₀_prop.1, hk₀_ret, hk₀_prop.2⟩
          have hk₀_mem : k₀ ∈ inst.events.filter (fun k ↦ (k, b) ∈ inst.returnJobs ∧
              c ∈ inst.compatChargers b) := by
            simp only [mem_filter, mem_returnJobs, mem_feasiblePairs]
            exact ⟨((mem_compatibleEvents inst).mp hk₀_prop.1).1,
              ⟨(mem_compatibleEvents inst).mp hk₀_prop.1, hk₀_ret⟩, hk₀_c ▸ hp.1⟩
          calc
            1 = sigma k₀ b (chargerOf b k₀) (startOf b k₀) := hp.2.2.symm
            _ ≤ ∑ s ∈ (inst.feasibleStarts k₀ b c).filter
                  (fun s ↦ s ≤ t ∧ t < s + inst.duration k₀ b c), sigma k₀ b c s := by
                subst hk₀_c
                refine Finset.single_le_sum
                  (f := fun s ↦ sigma k₀ b (chargerOf b k₀) s)
                  (fun _ _ ↦ Nat.zero_le _) ?_
                simp only [mem_filter]
                exact ⟨hp.2.1, hk₀_s1, hk₀_s2⟩
            _ = inst.xHat sigma k₀ b c t := (xHat_def inst sigma k₀ b c t).symm
            _ ≤ ∑ k ∈ inst.events.filter (fun k ↦ (k, b) ∈ inst.returnJobs ∧
                  c ∈ inst.compatChargers b), inst.xHat sigma k b c t :=
                Finset.single_le_sum
                  (f := fun k ↦ inst.xHat sigma k b c t)
                  (fun _ _ ↦ Nat.zero_le _) hk₀_mem
        · exact Nat.zero_le _
      · rw [dite_eq_right_of_eq_false (eq_false hne), pathOcc_empty]
        exact Nat.zero_le _
  have hobj_eq : inst.pathMasterObj pathOf = inst.objR sigma := by
    rw [inst.pathMasterObj_eq_objR_pathToSigma, objR_def, objR_def]
    refine Finset.sum_congr rfl fun kb hkb ↦ ?_
    have hkb_fp := (inst.mem_returnJobs.mp hkb).1
    have hkb_ret := (inst.mem_returnJobs.mp hkb).2
    have hkb_ev := (inst.mem_feasiblePairs.mp hkb_fp).1
    have hkb_cb := (inst.mem_feasiblePairs.mp hkb_fp).2
    have hb : kb.2 ∈ inst.batteries := (inst.mem_compatBatteries.mp hkb_cb).1
    refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    congr 2
    rw [pathToSigma_def]
    simp only [pathOf, hb, ↓reduceDIte]
    by_cases hne : seqOf kb.2 ≠ []
    · rw [dite_eq_left_of_eq_true (eq_true hne)]
      dsimp only
      split_ifs with hcond
      · obtain ⟨hk_seq, hk_ret, hc_eq, hs_eq⟩ := hcond
        have hk_prop := (hmem_seq kb.2 hb kb.1).mp hk_seq
        have hp := hpick kb.2 kb.1 ⟨hk_prop.1, hk_ret, hk_prop.2⟩
        rw [← hc_eq, ← hs_eq, hp.2.2]
      · by_cases hsig1 : sigma kb.1 kb.2 c s = 1
        · exfalso
          apply hcond
          have hy_le : sigma kb.1 kb.2 c s ≤ y kb.1 kb.2 := by
            calc
              sigma kb.1 kb.2 c s ≤ ∑ s' ∈ inst.feasibleStarts kb.1 kb.2 c, sigma kb.1 kb.2 c s' :=
                Finset.single_le_sum (f := fun s' ↦ sigma kb.1 kb.2 c s')
                  (fun _ _ ↦ Nat.zero_le _) hs
              _ ≤ ∑ c' ∈ inst.compatChargers kb.2,
                    ∑ s' ∈ inst.feasibleStarts kb.1 kb.2 c', sigma kb.1 kb.2 c' s' :=
                Finset.single_le_sum
                  (f := fun c' ↦ ∑ s' ∈ inst.feasibleStarts kb.1 kb.2 c', sigma kb.1 kb.2 c' s')
                  (fun _ _ ↦ Nat.zero_le _) hc
              _ = y kb.1 kb.2 := hR.start kb hkb
          have hy_bin := hR.yBinary kb hkb_fp
          have hy1 : y kb.1 kb.2 = 1 := by omega
          have hk_comp : kb.1 ∈ inst.compatibleEvents kb.2 :=
            (mem_compatibleEvents inst).mpr ⟨hkb_ev, hkb_cb⟩
          have hk_seq : kb.1 ∈ seqOf kb.2 := (hmem_seq kb.2 hb kb.1).mpr ⟨hk_comp, hy1⟩
          obtain ⟨_, _, _, _, _, huniq⟩ :=
            exists_unique_charge_of_returnJob inst hR.start hk_comp hkb_ret hy1
          have hp := hpick kb.2 kb.1 ⟨hk_comp, hkb_ret, hy1⟩
          have hu1 := huniq c hc s hs hsig1
          have hu2 := huniq (chargerOf kb.2 kb.1) hp.1 (startOf kb.2 kb.1) hp.2.1 hp.2.2
          exact ⟨hk_seq, hkb_ret, hu2.1.trans hu1.1.symm, hu2.2.trans hu1.2.symm⟩
        · have hsig_bin := hR.sigmaBinary kb hkb c hc s hs
          omega
    · rw [dite_eq_right_of_eq_false (eq_false hne)]
      dsimp only
      have hnil : seqOf kb.2 = [] := Classical.not_not.mp hne
      by_cases hsig1 : sigma kb.1 kb.2 c s = 1
      · exfalso
        have hy_le : sigma kb.1 kb.2 c s ≤ y kb.1 kb.2 := by
          calc
            sigma kb.1 kb.2 c s ≤ ∑ s' ∈ inst.feasibleStarts kb.1 kb.2 c, sigma kb.1 kb.2 c s' :=
              Finset.single_le_sum (f := fun s' ↦ sigma kb.1 kb.2 c s')
                (fun _ _ ↦ Nat.zero_le _) hs
            _ ≤ ∑ c' ∈ inst.compatChargers kb.2,
                  ∑ s' ∈ inst.feasibleStarts kb.1 kb.2 c', sigma kb.1 kb.2 c' s' :=
              Finset.single_le_sum
                (f := fun c' ↦ ∑ s' ∈ inst.feasibleStarts kb.1 kb.2 c', sigma kb.1 kb.2 c' s')
                (fun _ _ ↦ Nat.zero_le _) hc
            _ = y kb.1 kb.2 := hR.start kb hkb
        have hy_bin := hR.yBinary kb hkb_fp
        have hy1 : y kb.1 kb.2 = 1 := by omega
        have hk_comp : kb.1 ∈ inst.compatibleEvents kb.2 :=
          (mem_compatibleEvents inst).mpr ⟨hkb_ev, hkb_cb⟩
        have hk_seq : kb.1 ∈ seqOf kb.2 := (hmem_seq kb.2 hb kb.1).mpr ⟨hk_comp, hy1⟩
        rw [hnil] at hk_seq
        cases hk_seq
      · have hsig_bin := hR.sigmaBinary kb hkb c hc s hs
        omega
  exact ⟨pathOf, hPM, hobj_eq⟩

/-- Exact objective-image equivalence (`Section 5.2`): the set of achievable objective values of
the path master problem (`prob:path-master-paper`) equals that of Model R (and hence of Model F). -/
theorem pathMaster_obj_image_eq (inst : StationInstance B C K Pool Class) [Nonempty C] :
    {z : ℝ | ∃ pathOf : ∀ b, BatteryPath inst b,
      inst.IsFeasiblePathMaster pathOf ∧ inst.pathMasterObj pathOf = z} =
    {z : ℝ | ∃ (y : K → B → ℕ) (A : B → ℕ → ℝ) (sigma : K → B → C → ℕ → ℕ),
      inst.IsFeasibleR y A sigma ∧ inst.objR sigma = z} := by
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨pathOf, hPM, rfl⟩
    exact ⟨pathToY pathOf, inst.pathToAvail pathOf, inst.pathToSigma pathOf,
      inst.feasiblePathMaster_to_feasibleR hPM,
      (inst.pathMasterObj_eq_objR_pathToSigma pathOf).symm⟩
  · rintro ⟨y, A, sigma, hR, rfl⟩
    exact inst.feasibleR_to_feasiblePathMaster hR

/-- Optimal value equivalence (`Section 5.2`): the optimal objective value of the path master
problem (`prob:path-master-paper`) equals the optimal objective value of Model R (and Model F). -/
theorem sInf_pathMaster_obj_eq (inst : StationInstance B C K Pool Class) [Nonempty C] :
    sInf {z : ℝ | ∃ pathOf : ∀ b, BatteryPath inst b,
      inst.IsFeasiblePathMaster pathOf ∧ inst.pathMasterObj pathOf = z} =
    sInf {z : ℝ | ∃ (y : K → B → ℕ) (A : B → ℕ → ℝ) (sigma : K → B → C → ℕ → ℕ),
      inst.IsFeasibleR y A sigma ∧ inst.objR sigma = z} := by
  rw [inst.pathMaster_obj_image_eq]

end StationInstance

end PathEquivalence

end Papers.arxiv_2607_23922
