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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2607_23922.Model

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of Full Model F and Reduced Model R

This module formalizes the derivation and equivalence theorem (`Proposition 1`) between the full
five-family mixed-integer linear program (Model F) and the reduced formulation (Model R) in
Cho, Cho, Lee, Sim, and Seo (`arXiv:2607.23922v2`, Section 4.3), together with the rolling-horizon
source-job augmentation invariance (`Section 5.5`).

## Main declarations

- `StationInstance.avail_eq_closed_form`: telescoping availability identity
  `A_{bt} = A_b^0 + H_{bt}(sigma) - n^-_{bt}(y)`.
- `StationInstance.gHat_eq_sub`: active charging count identity
  `gHat_{bt}(sigma) = varsigma_{bt}(sigma) - H_{bt}(sigma)`.
- `StationInstance.partition_algebraic_identity`: algebraic identity showing the omitted
  station-side state partition row holds identically from the reduced constraints.
- `StationInstance.avail_binary_of_isFeasibleR`, `StationInstance.wHat_le_one`,
  `StationInstance.xHat_le_one`: implied integrality of `A`, `wHat`, and `xHat` for every
  R-feasible point.
- `StationInstance.feasibleR_to_feasibleF`, `StationInstance.feasibleF_to_feasibleR`,
  `StationInstance.same_feasible_projection`, `StationInstance.obj_image_eq`,
  `StationInstance.sInf_obj_eq`: Proposition 1 (`prop:equivalence`), establishing identical
  feasible projections onto `(y, sigma)` and equal optimal objective values.
- `CarryInState`, `RollingWindowModel`, `rolling_window_equivalence`: extension of Proposition 1
  to rolling-horizon re-plans with source-job carry-in augmentation (`sec:controllers`).

## Source correspondence

- Derivation identities (`eq:cumulative-proof-paper`, `eq:partition-derived-paper`):
  `sameEpochService_eq_sub`, `avail_eq_closed_form`, `gHat_eq_sub`,
  `partition_algebraic_identity`.
- Implied integrality and objective equivalence (`sec:reduced`):
  `xHat_le_one`, `wHat_le_one`, `avail_binary_of_isFeasibleR`, `netPresence_and_gHat_bounds`,
  `objF_xHat_eq_objR`.
- Proposition 1 (`prop:equivalence`):
  `feasibleR_to_feasibleF`, `feasibleF_to_feasibleR`, `same_feasible_projection`,
  `obj_image_eq`, `sInf_obj_eq`.
- Online controllers (`sec:controllers`):
  `CarryInState`, `RollingWindowModel`, `rolling_window_equivalence`.
-/

public section

namespace Papers.arxiv_2607_23922

open Finset

section Reduction

variable {B C K Pool Class : Type*}
  [DecidableEq B] [DecidableEq C] [DecidableEq K] [DecidableEq Pool] [DecidableEq Class]

namespace StationInstance

/-- Pre-service issue count at epoch `0` vanishes: `n^-_{b,0}(y) = 0`. -/
lemma preServiceCount_zero (inst : StationInstance B C K Pool Class) (b : B)
    (y : K → B → ℕ) : inst.preServiceCount b 0 y = 0 := by
  rw [preServiceCount_def]
  simp

/-- Pre-service count at `t + 1` equals through-service count at `t`:
`n^-_{b,t+1}(y) = n_{bt}(y)`. -/
lemma preServiceCount_succ (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (y : K → B → ℕ) : inst.preServiceCount b (t + 1) y = inst.throughServiceCount b t y := by
  rw [preServiceCount_def, throughServiceCount_def]
  congr 1

/-- Through-service count splits into pre-service count plus same-epoch service:
`n_{bt}(y) = n^-_{bt}(y) + D_{bt}(y)` (`eq:cumulative-proof-paper`). -/
lemma throughServiceCount_eq_preServiceCount_add_sameEpochService
    (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ) (y : K → B → ℕ) :
    inst.throughServiceCount b t y =
      inst.preServiceCount b t y + inst.sameEpochService b t y := by
  rw [throughServiceCount_def, preServiceCount_def, sameEpochService_def]
  have hsplit : inst.feasiblePairs.filter (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 ≤ t) =
      inst.feasiblePairs.filter (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 < t) ∪
      inst.feasiblePairs.filter (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 = t) := by
    ext kb
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hkb, hb, hle⟩
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · exact Or.inr ⟨hkb, hb, heq⟩
      · exact Or.inl ⟨hkb, hb, hlt⟩
    · rintro (⟨hkb, hb, hlt⟩ | ⟨hkb, hb, heq⟩)
      · exact ⟨hkb, hb, Nat.le_of_lt hlt⟩
      · exact ⟨hkb, hb, Nat.le_of_eq heq⟩
  have hdisj : Disjoint
      (inst.feasiblePairs.filter (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 < t))
      (inst.feasiblePairs.filter (fun kb ↦ kb.2 = b ∧ inst.arrival kb.1 = t)) := by
    rw [Finset.disjoint_filter]
    intro kb _ h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_bij (fun kb _ ↦ kb.1) ?_ ?_ ?_ ?_
  · intro kb hkb
    simp only [mem_filter, mem_feasiblePairs] at hkb ⊢
    exact ⟨hkb.1.1, hkb.2.2, hkb.2.1 ▸ hkb.1.2⟩
  · intro kb1 hkb1 kb2 hkb2 heq
    simp only [mem_filter] at hkb1 hkb2
    exact Prod.ext heq (hkb1.2.1.trans hkb2.2.1.symm)
  · intro k hk
    simp only [mem_filter] at hk
    refine ⟨(k, b), ?_, rfl⟩
    simp only [mem_filter, mem_feasiblePairs]
    exact ⟨⟨hk.1, hk.2.2⟩, trivial, hk.2.1⟩
  · intro _ _
    rfl

/-- Same-epoch service equals the difference of through-service and pre-service counts
(`eq:cumulative-proof-paper`). -/
lemma sameEpochService_eq_sub (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (y : K → B → ℕ) :
    (inst.sameEpochService b t y : ℤ) =
      (inst.throughServiceCount b t y : ℤ) - (inst.preServiceCount b t y : ℤ) := by
  have h := inst.throughServiceCount_eq_preServiceCount_add_sameEpochService b t y
  omega

/-- Cumulative charging completions at epoch `0` vanish: `H_{b,0}(sigma) = 0`. -/
lemma cumCompletions_zero (inst : StationInstance B C K Pool Class) (b : B)
    (sigma : K → B → C → ℕ → ℕ) : inst.cumCompletions b 0 sigma = 0 := by
  rw [cumCompletions_def]
  simp

/-- Cumulative charging completions advance by `Gamma_{b,t+1}(sigma)` at step `t + 1`. -/
lemma cumCompletions_succ (inst : StationInstance B C K Pool Class) (b : B) (t : ℕ)
    (sigma : K → B → C → ℕ → ℕ) :
    inst.cumCompletions b (t + 1) sigma =
      inst.cumCompletions b t sigma + inst.chargingComp b (t + 1) sigma := by
  rw [cumCompletions_def, cumCompletions_def]
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- Closed-form telescoping availability identity (`eq:cumulative-proof-paper`):
`A_{bt} = A_b^0 + H_{bt}(sigma) - n^-_{bt}(y)` for every `t in T^E`. -/
theorem avail_eq_closed_form (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hInit : ∀ b ∈ inst.batteries, A b 0 = (inst.initReady b : ℝ))
    (hDyn : ∀ b ∈ inst.batteries, ∀ t ∈ inst.opSlots,
      A b (t + 1) = A b t - (inst.sameEpochService b t y : ℝ) +
        (inst.chargingComp b (t + 1) sigma : ℝ))
    {b : B} (hb : b ∈ inst.batteries) {t : ℕ} (ht : t ∈ inst.stateEpochs) :
    A b t = (inst.initReady b : ℝ) + (inst.cumCompletions b t sigma : ℝ) -
      (inst.preServiceCount b t y : ℝ) := by
  rw [mem_stateEpochs] at ht
  induction t with
  | zero =>
    rw [hInit b hb, inst.cumCompletions_zero, inst.preServiceCount_zero]
    simp
  | succ t ih =>
    have ht_le : t ≤ inst.Tmax := Nat.le_of_succ_le ht
    have ht_lt : t < inst.Tmax := Nat.lt_of_succ_le ht
    have ht_slot : t ∈ inst.opSlots := (inst.mem_opSlots).mpr ht_lt
    rw [hDyn b hb t ht_slot, ih ht_le, inst.cumCompletions_succ, inst.preServiceCount_succ,
      inst.throughServiceCount_eq_preServiceCount_add_sameEpochService]
    push_cast
    ring

/-- Active charging occupancy plus cumulative completions equals cumulative starts
(`gHat_{bt}(sigma) + H_{bt}(sigma) = varsigma_{bt}(sigma)`). -/
lemma gHat_add_cumCompletions_eq_cumStarts (inst : StationInstance B C K Pool Class)
    (sigma : K → B → C → ℕ → ℕ) {b : B} (hb : b ∈ inst.batteries)
    {t : ℕ} (ht : t ∈ inst.stateEpochs) :
    inst.gHat sigma b t + inst.cumCompletions b t sigma = inst.cumStarts b t sigma := by
  rw [mem_stateEpochs] at ht
  rw [gHat_def, chargingOcc_def, cumCompletions_def, cumStarts_def]
  simp only [xHat_def, chargingComp_def]
  have hcomm :
      (∑ u ∈ Finset.Icc 1 t,
        ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b),
          ∑ c ∈ inst.compatChargers b,
            ∑ s ∈ (inst.feasibleStarts kb.1 b c).filter
              (fun s ↦ s + inst.duration kb.1 b c = u), sigma kb.1 b c s) =
      ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b),
        ∑ c ∈ inst.compatChargers b,
          ∑ u ∈ Finset.Icc 1 t,
            ∑ s ∈ (inst.feasibleStarts kb.1 b c).filter
              (fun s ↦ s + inst.duration kb.1 b c = u), sigma kb.1 b c s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kb _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hcomm]
  by_cases hlt : t < inst.Tmax
  · simp only [hlt, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun kb hkb ↦ ?_
    simp only [mem_filter, mem_returnJobs, mem_feasiblePairs] at hkb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp only [mem_compatChargers] at hc
    have hdur : 0 < inst.duration kb.1 b c :=
      inst.hDuration kb.1 hkb.1.1.1 b hb c hc.1
    have hinner :
        (∑ u ∈ Finset.Icc 1 t,
          ∑ s ∈ (inst.feasibleStarts kb.1 b c).filter
            (fun s ↦ s + inst.duration kb.1 b c = u), sigma kb.1 b c s) =
        ∑ s ∈ (inst.feasibleStarts kb.1 b c).filter
          (fun s ↦ s + inst.duration kb.1 b c ≤ t), sigma kb.1 b c s := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext s
        simp only [mem_biUnion, mem_Icc, mem_filter]
        constructor
        · rintro ⟨u, ⟨_, hut⟩, hs, rfl⟩
          exact ⟨hs, hut⟩
        · rintro ⟨hs, hst⟩
          exact ⟨s + inst.duration kb.1 b c, ⟨by omega, hst⟩, hs, rfl⟩
      · intro u1 _ u2 _ hne
        simp only [Function.onFun, Finset.disjoint_filter]
        intro s _ h1 h2
        exact hne (h1.symm.trans h2)
    rw [hinner, ← Finset.sum_union]
    · congr 1
      ext s
      simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨hs, hst, _⟩ | ⟨hs, hle⟩)
        · exact ⟨hs, hst⟩
        · exact ⟨hs, by omega⟩
      · rintro ⟨hs, hst⟩
        by_cases hcmp : t < s + inst.duration kb.1 b c
        · exact Or.inl ⟨hs, hst, hcmp⟩
        · exact Or.inr ⟨hs, Nat.le_of_not_gt hcmp⟩
    · rw [Finset.disjoint_filter]
      intro s _ h1 h2
      omega
  · have heq : t = inst.Tmax := Nat.le_antisymm ht (Nat.le_of_not_gt hlt)
    subst heq
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun kb hkb ↦ ?_
    simp only [mem_filter, mem_returnJobs, mem_feasiblePairs] at hkb
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp only [mem_compatChargers] at hc
    have hdur : 0 < inst.duration kb.1 b c :=
      inst.hDuration kb.1 hkb.1.1.1 b hb c hc.1
    rw [← Finset.sum_biUnion]
    · congr 1
      ext s
      simp only [mem_biUnion, mem_Icc, mem_filter, mem_feasibleStarts]
      constructor
      · rintro ⟨u, ⟨_, hut⟩, ⟨hs1, hs2, hs3⟩, rfl⟩
        exact ⟨⟨hs1, hs2, hs3⟩, by omega⟩
      · rintro ⟨⟨hs1, hs2, hs3⟩, _⟩
        exact ⟨s + inst.duration kb.1 b c, ⟨by omega, hs3⟩, ⟨hs1, hs2, hs3⟩, rfl⟩
    · intro u1 _ u2 _ hne
      simp only [Function.onFun, Finset.disjoint_filter]
      intro s _ h1 h2
      exact hne (h1.symm.trans h2)

/-- Reconstructed active charging count equals cumulative starts minus cumulative completions
(`eq:cumulative-proof-paper`). -/
lemma gHat_eq_sub (inst : StationInstance B C K Pool Class)
    (sigma : K → B → C → ℕ → ℕ) {b : B} (hb : b ∈ inst.batteries)
    {t : ℕ} (ht : t ∈ inst.stateEpochs) :
    (inst.gHat sigma b t : ℤ) =
      (inst.cumStarts b t sigma : ℤ) - (inst.cumCompletions b t sigma : ℤ) := by
  have h := inst.gHat_add_cumCompletions_eq_cumStarts sigma hb ht
  omega

/-- Algebraic station-side state partition identity (`eq:partition-derived-paper`):
`A_{bt} - D_{bt}(y) + wHat_{bt}(y, sigma) + gHat_{bt}(sigma) = I^+_{bt}(y)`. -/
theorem partition_algebraic_identity (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hInit : ∀ b ∈ inst.batteries, A b 0 = (inst.initReady b : ℝ))
    (hDyn : ∀ b ∈ inst.batteries, ∀ t ∈ inst.opSlots,
      A b (t + 1) = A b t - (inst.sameEpochService b t y : ℝ) +
        (inst.chargingComp b (t + 1) sigma : ℝ))
    {b : B} (hb : b ∈ inst.batteries) {t : ℕ} (ht : t ∈ inst.stateEpochs)
    (hle : inst.cumStarts b t sigma ≤ inst.cumReturns b t y) :
    A b t - (inst.sameEpochService b t y : ℝ) + (inst.wHat y sigma b t : ℝ) +
      (inst.gHat sigma b t : ℝ) = (inst.netPresence b t y : ℝ) := by
  have hA := inst.avail_eq_closed_form hInit hDyn hb ht
  have hD := inst.throughServiceCount_eq_preServiceCount_add_sameEpochService b t y
  have hG := inst.gHat_add_cumCompletions_eq_cumStarts sigma hb ht
  have hW : inst.wHat y sigma b t + inst.cumStarts b t sigma = inst.cumReturns b t y := by
    rw [wHat_def]
    exact Nat.sub_add_cancel hle
  have hD_real : (inst.throughServiceCount b t y : ℝ) =
      (inst.preServiceCount b t y : ℝ) + (inst.sameEpochService b t y : ℝ) := by exact_mod_cast hD
  have hG_real : (inst.gHat sigma b t : ℝ) + (inst.cumCompletions b t sigma : ℝ) =
      (inst.cumStarts b t sigma : ℝ) := by exact_mod_cast hG
  have hW_real : (inst.wHat y sigma b t : ℝ) + (inst.cumStarts b t sigma : ℝ) =
      (inst.cumReturns b t y : ℝ) := by exact_mod_cast hW
  rw [netPresence_def]
  push_cast
  linarith

/-- Reconstructed charger occupancy `xHat_{kbct}(sigma)` is binary (`<= 1`) whenever `y` is binary
and the start row holds. -/
lemma xHat_le_one (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {sigma : K → B → C → ℕ → ℕ}
    (hStart : ∀ kb ∈ inst.returnJobs,
      ∑ c ∈ inst.compatChargers kb.2, ∑ s ∈ inst.feasibleStarts kb.1 kb.2 c,
        sigma kb.1 kb.2 c s = y kb.1 kb.2)
    (hyBin : ∀ kb ∈ inst.feasiblePairs, y kb.1 kb.2 ≤ 1)
    {kb : K × B} (hkb : kb ∈ inst.returnJobs) {c : C} (hc : c ∈ inst.compatChargers kb.2)
    (t : ℕ) :
    inst.xHat sigma kb.1 kb.2 c t ≤ 1 := by
  rw [xHat_def]
  calc
    (∑ s ∈ (inst.feasibleStarts kb.1 kb.2 c).filter
        (fun s ↦ s ≤ t ∧ t < s + inst.duration kb.1 kb.2 c), sigma kb.1 kb.2 c s)
      ≤ ∑ s ∈ inst.feasibleStarts kb.1 kb.2 c, sigma kb.1 kb.2 c s :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ c' ∈ inst.compatChargers kb.2,
          ∑ s ∈ inst.feasibleStarts kb.1 kb.2 c', sigma kb.1 kb.2 c' s :=
        Finset.single_le_sum (f := fun c' ↦ ∑ s ∈ inst.feasibleStarts kb.1 kb.2 c',
          sigma kb.1 kb.2 c' s) (fun _ _ ↦ Nat.zero_le _) hc
    _ = y kb.1 kb.2 := hStart kb hkb
    _ ≤ 1 := hyBin kb ((inst.mem_returnJobs.mp hkb).1)

/-- Cumulative starts never exceed cumulative returns (`varsigma_{bt}(sigma) <= rho_{bt}(y)`). -/
lemma cumStarts_le_cumReturns (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {sigma : K → B → C → ℕ → ℕ}
    (hStart : ∀ kb ∈ inst.returnJobs,
      ∑ c ∈ inst.compatChargers kb.2, ∑ s ∈ inst.feasibleStarts kb.1 kb.2 c,
        sigma kb.1 kb.2 c s = y kb.1 kb.2)
    (b : B) (t : ℕ) :
    inst.cumStarts b t sigma ≤ inst.cumReturns b t y := by
  rw [cumStarts_def, cumReturns_def]
  calc
    (∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b),
      ∑ c ∈ inst.compatChargers b,
        ∑ s ∈ (inst.feasibleStarts kb.1 b c).filter (fun s ↦ s ≤ t), sigma kb.1 b c s)
      ≤ ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b ∧ inst.returnEpoch kb.1 ≤ t),
          ∑ c ∈ inst.compatChargers b,
            ∑ s ∈ (inst.feasibleStarts kb.1 b c).filter (fun s ↦ s ≤ t), sigma kb.1 b c s := by
        have heq :
            (inst.returnJobs.filter (fun kb ↦ kb.2 = b)) =
            (inst.returnJobs.filter (fun kb ↦ kb.2 = b ∧ inst.returnEpoch kb.1 ≤ t)) ∪
            (inst.returnJobs.filter (fun kb ↦ kb.2 = b ∧ t < inst.returnEpoch kb.1)) := by
          ext kb
          simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hle : inst.returnEpoch kb.1 ≤ t
            · exact Or.inl ⟨h1, h2, hle⟩
            · exact Or.inr ⟨h1, h2, Nat.lt_of_not_ge hle⟩
          · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
        have hdisj : Disjoint
            (inst.returnJobs.filter (fun kb ↦ kb.2 = b ∧ inst.returnEpoch kb.1 ≤ t))
            (inst.returnJobs.filter (fun kb ↦ kb.2 = b ∧ t < inst.returnEpoch kb.1)) := by
          rw [Finset.disjoint_filter]
          intro kb _ h1 h2
          omega
        rw [heq, Finset.sum_union hdisj]
        have hzero :
            (∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b ∧ t < inst.returnEpoch kb.1),
              ∑ c ∈ inst.compatChargers b,
                ∑ s ∈ (inst.feasibleStarts kb.1 b c).filter (fun s ↦ s ≤ t),
                  sigma kb.1 b c s) = 0 := by
          refine Finset.sum_eq_zero fun kb hkb ↦ ?_
          simp only [mem_filter] at hkb
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hempty : (inst.feasibleStarts kb.1 b c).filter (fun s ↦ s ≤ t) = ∅ := by
            ext s
            simp only [mem_filter, mem_feasibleStarts, notMem_empty, iff_false]
            omega
          rw [hempty, sum_empty]
        rw [hzero, add_zero]
    _ ≤ ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ kb.2 = b ∧ inst.returnEpoch kb.1 ≤ t),
          y kb.1 b := by
        refine Finset.sum_le_sum fun kb hkb ↦ ?_
        simp only [mem_filter] at hkb
        have hkb_job := hkb.1
        have hkb_eq := hkb.2.1
        calc
          (∑ c ∈ inst.compatChargers b,
            ∑ s ∈ (inst.feasibleStarts kb.1 b c).filter (fun s ↦ s ≤ t), sigma kb.1 b c s)
            ≤ ∑ c ∈ inst.compatChargers b,
                ∑ s ∈ inst.feasibleStarts kb.1 b c, sigma kb.1 b c s :=
              Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = y kb.1 b := by
              have hs := hStart kb hkb_job
              rw [hkb_eq] at hs
              exact hs
    _ ≤ ∑ kb ∈ inst.feasiblePairs.filter (fun kb ↦ kb.2 = b ∧ inst.returnEpoch kb.1 ≤ t),
          y kb.1 b := by
        refine Finset.sum_le_sum_of_subset ?_
        intro kb hkb
        simp only [mem_filter, mem_returnJobs] at hkb ⊢
        exact ⟨hkb.1.1, hkb.2⟩

/-- Cumulative returns never exceed through-service count (`rho_{bt}(y) <= n_{bt}(y)`),
since `l_k > 0` implies `a_k < r_k`. -/
lemma cumReturns_le_throughService (inst : StationInstance B C K Pool Class)
    (y : K → B → ℕ) (b : B) (t : ℕ) :
    inst.cumReturns b t y ≤ inst.throughServiceCount b t y := by
  rw [cumReturns_def, throughServiceCount_def]
  refine Finset.sum_le_sum_of_subset ?_
  intro kb hkb
  simp only [mem_filter, mem_feasiblePairs] at hkb ⊢
  have hlt : inst.arrival kb.1 < inst.returnEpoch kb.1 :=
    inst.arrival_lt_returnEpoch hkb.1.1
  exact ⟨hkb.1, hkb.2.1, by omega⟩

/-- Cumulative completions never exceed cumulative starts (`H_{bt}(sigma) <= varsigma_{bt}(sigma)`),
since `tau_{kbc} > 0` implies `s < s + tau_{kbc}`. -/
lemma cumCompletions_le_cumStarts (inst : StationInstance B C K Pool Class)
    (sigma : K → B → C → ℕ → ℕ) {b : B} (hb : b ∈ inst.batteries)
    {t : ℕ} (ht : t ∈ inst.stateEpochs) :
    inst.cumCompletions b t sigma ≤ inst.cumStarts b t sigma := by
  have h := inst.gHat_add_cumCompletions_eq_cumStarts sigma hb ht
  omega

/-- Through-service count is bounded by initial availability plus cumulative completions:
`n_{bt}(y) <= A_b^0 + H_{bt}(sigma)`. -/
lemma throughService_le_initReady_add_cumCompletions
    (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hServe : ∀ b ∈ inst.batteries, ∀ t ∈ inst.opSlots, (inst.sameEpochService b t y : ℝ) ≤ A b t)
    (hInit : ∀ b ∈ inst.batteries, A b 0 = (inst.initReady b : ℝ))
    (hDyn : ∀ b ∈ inst.batteries, ∀ t ∈ inst.opSlots,
      A b (t + 1) = A b t - (inst.sameEpochService b t y : ℝ) +
        (inst.chargingComp b (t + 1) sigma : ℝ))
    (hBounds : ∀ b ∈ inst.batteries, ∀ t ∈ inst.stateEpochs, 0 ≤ A b t ∧ A b t ≤ 1)
    {b : B} (hb : b ∈ inst.batteries) {t : ℕ} (ht : t ∈ inst.stateEpochs) :
    inst.throughServiceCount b t y ≤ inst.initReady b + inst.cumCompletions b t sigma := by
  have hA := inst.avail_eq_closed_form hInit hDyn hb ht
  rw [mem_stateEpochs] at ht
  by_cases hlt : t < inst.Tmax
  · have ht_slot : t ∈ inst.opSlots := (inst.mem_opSlots).mpr hlt
    have h1 := hServe b hb t ht_slot
    have h2 := inst.throughServiceCount_eq_preServiceCount_add_sameEpochService b t y
    have hreal : (inst.throughServiceCount b t y : ℝ) ≤
        ((inst.initReady b + inst.cumCompletions b t sigma : ℕ) : ℝ) := by
      have h2r : (inst.throughServiceCount b t y : ℝ) =
          (inst.preServiceCount b t y : ℝ) + (inst.sameEpochService b t y : ℝ) := by
        exact_mod_cast h2
      push_cast
      linarith
    exact Nat.cast_le.mp hreal
  · have heq : t = inst.Tmax := Nat.le_antisymm ht (Nat.le_of_not_gt hlt)
    subst heq
    have h0 : 0 ≤ A b inst.Tmax :=
      (hBounds b hb inst.Tmax ((inst.mem_stateEpochs).mpr le_rfl)).1
    have hD0 : inst.sameEpochService b inst.Tmax y = 0 := inst.sameEpochService_Tmax b y
    have h2 := inst.throughServiceCount_eq_preServiceCount_add_sameEpochService b inst.Tmax y
    rw [hD0, add_zero] at h2
    have hreal : (inst.throughServiceCount b inst.Tmax y : ℝ) ≤
        ((inst.initReady b + inst.cumCompletions b inst.Tmax sigma : ℕ) : ℝ) := by
      have h2r : (inst.throughServiceCount b inst.Tmax y : ℝ) =
          (inst.preServiceCount b inst.Tmax y : ℝ) := by exact_mod_cast h2
      push_cast
      linarith
    exact Nat.cast_le.mp hreal

/-- Reconstructed waiting indicator `wHat_{bt}(y, sigma)` is binary (`<= 1`) for any R-feasible
point (`sec:reduced`). -/
lemma wHat_le_one (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hR : inst.IsFeasibleR y A sigma)
    {b : B} (hb : b ∈ inst.batteries) {t : ℕ} (ht : t ∈ inst.stateEpochs) :
    inst.wHat y sigma b t ≤ 1 := by
  have h1 := inst.cumReturns_le_throughService y b t
  have h2 := inst.throughService_le_initReady_add_cumCompletions
    hR.serve hR.init hR.availDyn hR.availBounds hb ht
  have h3 := inst.cumCompletions_le_cumStarts sigma hb ht
  have h4 := inst.hInitReady b hb
  rw [wHat_def]
  omega

/-- Implied integrality of availability `A_{bt} in {0, 1}` for any R-feasible point
(`Proposition 1`). -/
theorem avail_binary_of_isFeasibleR (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hR : inst.IsFeasibleR y A sigma)
    {b : B} (hb : b ∈ inst.batteries) {t : ℕ} (ht : t ∈ inst.stateEpochs) :
    A b t = 0 ∨ A b t = 1 := by
  have hA := inst.avail_eq_closed_form hR.init hR.availDyn hb ht
  have hB := hR.availBounds b hb t ht
  let z : ℤ := (inst.initReady b : ℤ) + (inst.cumCompletions b t sigma : ℤ) -
    (inst.preServiceCount b t y : ℤ)
  have hz_eq : A b t = (z : ℝ) := by
    dsimp [z]
    push_cast
    exact hA
  have hz_lo : (0 : ℤ) ≤ z := by
    have h1 : ((0 : ℤ) : ℝ) ≤ (z : ℝ) := by simpa [hz_eq] using hB.1
    exact Int.cast_le.mp h1
  have hz_hi : z ≤ (1 : ℤ) := by
    have h1 : (z : ℝ) ≤ ((1 : ℤ) : ℝ) := by simpa [hz_eq] using hB.2
    exact Int.cast_le.mp h1
  have hz_cases : z = 0 ∨ z = 1 := by omega
  rcases hz_cases with h0 | h1
  · left; rw [hz_eq, h0]; norm_num
  · right; rw [hz_eq, h1]; norm_num

/-- Post-service net presence satisfies `0 <= I^+_{bt}(y) <= 1` and `gHat_{bt}(sigma) <= 1`
for any R-feasible point (`sec:reduced`). -/
lemma netPresence_and_gHat_bounds (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hR : inst.IsFeasibleR y A sigma)
    {b : B} (hb : b ∈ inst.batteries) {t : ℕ} (ht : t ∈ inst.stateEpochs) :
    0 ≤ inst.netPresence b t y ∧ inst.netPresence b t y ≤ 1 ∧ inst.gHat sigma b t ≤ 1 := by
  have h1 := inst.cumReturns_le_throughService y b t
  have h2 := inst.throughService_le_initReady_add_cumCompletions
    hR.serve hR.init hR.availDyn hR.availBounds hb ht
  have h3 := inst.cumCompletions_le_cumStarts sigma hb ht
  have h4 := inst.hInitReady b hb
  have hG := inst.gHat_add_cumCompletions_eq_cumStarts sigma hb ht
  have hS := inst.cumStarts_le_cumReturns hR.start b t
  rw [netPresence_def]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Objective equality `objF(xHat(sigma)) = objR(sigma)` (`sec:reduced`). -/
theorem objF_xHat_eq_objR (inst : StationInstance B C K Pool Class)
    (sigma : K → B → C → ℕ → ℕ) :
    inst.objF (inst.xHat sigma) = inst.objR sigma := by
  rw [objF_def, objR_def]
  simp only [xHat_def]
  have hstep1 :
      (∑ t ∈ inst.opSlots, ∑ c ∈ inst.chargers,
        inst.price t * inst.energy c *
          ((∑ kb ∈ inst.returnJobs.filter (fun kb ↦ c ∈ inst.compatChargers kb.2),
            ∑ s ∈ (inst.feasibleStarts kb.1 kb.2 c).filter
              (fun s ↦ s ≤ t ∧ t < s + inst.duration kb.1 kb.2 c), sigma kb.1 kb.2 c s : ℕ) : ℝ)) =
      ∑ t ∈ inst.opSlots, ∑ c ∈ inst.chargers,
        ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ c ∈ inst.compatChargers kb.2),
          ∑ s ∈ (inst.feasibleStarts kb.1 kb.2 c).filter
            (fun s ↦ s ≤ t ∧ t < s + inst.duration kb.1 kb.2 c),
            inst.price t * inst.energy c * (sigma kb.1 kb.2 c s : ℝ) := by
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun kb _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hstep1]
  have hswap_tc :
      (∑ t ∈ inst.opSlots, ∑ c ∈ inst.chargers,
        ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ c ∈ inst.compatChargers kb.2),
          ∑ s ∈ (inst.feasibleStarts kb.1 kb.2 c).filter
            (fun s ↦ s ≤ t ∧ t < s + inst.duration kb.1 kb.2 c),
            inst.price t * inst.energy c * (sigma kb.1 kb.2 c s : ℝ)) =
      ∑ kb ∈ inst.returnJobs, ∑ c ∈ inst.compatChargers kb.2,
        ∑ t ∈ inst.opSlots,
          ∑ s ∈ (inst.feasibleStarts kb.1 kb.2 c).filter
            (fun s ↦ s ≤ t ∧ t < s + inst.duration kb.1 kb.2 c),
            inst.price t * inst.energy c * (sigma kb.1 kb.2 c s : ℝ) := by
    rw [Finset.sum_comm]
    have hinner1 :
        ∀ c ∈ inst.chargers,
          (∑ t ∈ inst.opSlots,
            ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ c ∈ inst.compatChargers kb.2),
              ∑ s ∈ (inst.feasibleStarts kb.1 kb.2 c).filter
                (fun s ↦ s ≤ t ∧ t < s + inst.duration kb.1 kb.2 c),
                inst.price t * inst.energy c * (sigma kb.1 kb.2 c s : ℝ)) =
          ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ c ∈ inst.compatChargers kb.2),
            ∑ t ∈ inst.opSlots,
              ∑ s ∈ (inst.feasibleStarts kb.1 kb.2 c).filter
                (fun s ↦ s ≤ t ∧ t < s + inst.duration kb.1 kb.2 c),
                inst.price t * inst.energy c * (sigma kb.1 kb.2 c s : ℝ) :=
      fun c _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl hinner1]
    have hfilt1 :
        (∑ c ∈ inst.chargers,
          ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ c ∈ inst.compatChargers kb.2),
            ∑ t ∈ inst.opSlots,
              ∑ s ∈ (inst.feasibleStarts kb.1 kb.2 c).filter
                (fun s ↦ s ≤ t ∧ t < s + inst.duration kb.1 kb.2 c),
                inst.price t * inst.energy c * (sigma kb.1 kb.2 c s : ℝ)) =
        ∑ c ∈ inst.chargers,
          ∑ kb ∈ inst.returnJobs,
            if c ∈ inst.compatChargers kb.2 then
              ∑ t ∈ inst.opSlots,
                ∑ s ∈ (inst.feasibleStarts kb.1 kb.2 c).filter
                  (fun s ↦ s ≤ t ∧ t < s + inst.duration kb.1 kb.2 c),
                  inst.price t * inst.energy c * (sigma kb.1 kb.2 c s : ℝ)
            else 0 :=
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_filter _ _
    rw [hfilt1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun kb _ ↦ ?_
    have hsub : inst.chargers.filter (fun c ↦ c ∈ inst.compatChargers kb.2) =
        inst.compatChargers kb.2 := by
      ext c
      simp only [mem_filter]
      exact ⟨fun h ↦ h.2, fun hc ↦ ⟨(inst.mem_compatChargers.mp hc).1, hc⟩⟩
    rw [← Finset.sum_filter, hsub]
  rw [hswap_tc]
  refine Finset.sum_congr rfl fun kb _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hfilt :
      (∑ t ∈ inst.opSlots,
        ∑ s ∈ (inst.feasibleStarts kb.1 kb.2 c).filter
          (fun s ↦ s ≤ t ∧ t < s + inst.duration kb.1 kb.2 c),
          inst.price t * inst.energy c * (sigma kb.1 kb.2 c s : ℝ)) =
      ∑ t ∈ inst.opSlots,
        ∑ s ∈ inst.feasibleStarts kb.1 kb.2 c,
          if s ≤ t ∧ t < s + inst.duration kb.1 kb.2 c then
            inst.price t * inst.energy c * (sigma kb.1 kb.2 c s : ℝ)
          else 0 :=
    Finset.sum_congr rfl fun t _ ↦ Finset.sum_filter _ _
  rw [hfilt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [mem_feasibleStarts] at hs
  have hIco :
      inst.opSlots.filter (fun t ↦ s ≤ t ∧ t < s + inst.duration kb.1 kb.2 c) =
      Finset.Ico s (s + inst.duration kb.1 kb.2 c) := by
    ext t
    simp only [mem_filter, mem_opSlots, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, hIco, ← Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Lifting a feasible solution `(y, A, sigma)` of Model R to `(y, A, wHat, sigma, xHat)` in
Model F (`Proposition 1`). -/
theorem feasibleR_to_feasibleF (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {sigma : K → B → C → ℕ → ℕ}
    (hR : inst.IsFeasibleR y A sigma) :
    inst.IsFeasibleF y A (inst.wHat y sigma) sigma (inst.xHat sigma) where
  assign := hR.assign
  serve := hR.serve
  init := hR.init
  availDyn := hR.availDyn
  start := hR.start
  waitEq := by
    intro b hb t ht
    have hle := inst.cumStarts_le_cumReturns hR.start b t
    rw [wHat_def]
    omega
  durationEq := fun _ _ _ _ _ _ ↦ rfl
  chargerCap := hR.chargerCap
  partition := by
    intro b hb t ht
    have hle := inst.cumStarts_le_cumReturns hR.start b t
    rw [← inst.gHat_def sigma b t]
    exact inst.partition_algebraic_identity hR.init hR.availDyn hb ht hle
  yBinary := hR.yBinary
  availBinary := fun b hb t ht ↦ inst.avail_binary_of_isFeasibleR hR hb ht
  waitBinary := fun b hb t ht ↦ inst.wHat_le_one hR hb ht
  sigmaBinary := hR.sigmaBinary
  xBinary := fun kb hkb c hc t _ ↦ inst.xHat_le_one hR.start hR.yBinary hkb hc t

/-- Projecting a feasible solution `(y, A, W, sigma, x)` of Model F onto `(y, A, sigma)` in
Model R (`Proposition 1`). -/
theorem feasibleF_to_feasibleR (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {W : B → ℕ → ℕ}
    {sigma : K → B → C → ℕ → ℕ} {x : K → B → C → ℕ → ℕ}
    (hF : inst.IsFeasibleF y A W sigma x) :
    inst.IsFeasibleR y A sigma where
  assign := hF.assign
  serve := hF.serve
  init := hF.init
  availDyn := hF.availDyn
  start := hF.start
  chargerCap := by
    intro c hc t ht
    have hcap := hF.chargerCap c hc t ht
    have heq :
        (∑ kb ∈ inst.returnJobs.filter (fun kb ↦ c ∈ inst.compatChargers kb.2),
          inst.xHat sigma kb.1 kb.2 c t) =
        ∑ kb ∈ inst.returnJobs.filter (fun kb ↦ c ∈ inst.compatChargers kb.2),
          x kb.1 kb.2 c t := by
      refine Finset.sum_congr rfl fun kb hkb ↦ ?_
      simp only [mem_filter] at hkb
      exact (hF.durationEq kb hkb.1 c hkb.2 t ht).symm
    omega
  yBinary := hF.yBinary
  sigmaBinary := hF.sigmaBinary
  availBounds := by
    intro b hb t ht
    rcases hF.availBinary b hb t ht with h0 | h1
    · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [h1]; exact ⟨zero_le_one, le_rfl⟩

/-- `Proposition 1` (feasible projection onto `(y, sigma)`): Models F and R admit the exact same
feasible `(y, sigma)` pairs (`arXiv:2607.23922v2`, `prop:equivalence`). -/
theorem same_feasible_projection (inst : StationInstance B C K Pool Class)
    (y : K → B → ℕ) (sigma : K → B → C → ℕ → ℕ) :
    (∃ A W x, inst.IsFeasibleF y A W sigma x) ↔ (∃ A, inst.IsFeasibleR y A sigma) := by
  constructor
  · rintro ⟨A, W, x, hF⟩
    exact ⟨A, inst.feasibleF_to_feasibleR hF⟩
  · rintro ⟨A, hR⟩
    exact ⟨A, inst.wHat y sigma, inst.xHat sigma, inst.feasibleR_to_feasibleF hR⟩

/-- `Proposition 1` (objective value preservation): any feasible solution of Model F has the
same objective value as its projection in Model R (`prop:equivalence`). -/
lemma objF_eq_objR_of_isFeasibleF (inst : StationInstance B C K Pool Class)
    {y : K → B → ℕ} {A : B → ℕ → ℝ} {W : B → ℕ → ℕ}
    {sigma : K → B → C → ℕ → ℕ} {x : K → B → C → ℕ → ℕ}
    (hF : inst.IsFeasibleF y A W sigma x) :
    inst.objF x = inst.objR sigma := by
  rw [← inst.objF_xHat_eq_objR sigma, objF_def, objF_def]
  refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun kb hkb ↦ ?_
  simp only [mem_filter] at hkb
  exact hF.durationEq kb hkb.1 c hkb.2 t ht

/-- `Proposition 1` (achievable objective set equality): the sets of achievable objective
values of Models F and R are identical (`prop:equivalence`). -/
theorem obj_image_eq (inst : StationInstance B C K Pool Class) :
    {v : ℝ | ∃ y A W sigma x, inst.IsFeasibleF y A W sigma x ∧ inst.objF x = v} =
    {v : ℝ | ∃ y A sigma, inst.IsFeasibleR y A sigma ∧ inst.objR sigma = v} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, A, W, sigma, x, hF, rfl⟩
    exact ⟨y, A, sigma, inst.feasibleF_to_feasibleR hF,
      (inst.objF_eq_objR_of_isFeasibleF hF).symm⟩
  · rintro ⟨y, A, sigma, hR, rfl⟩
    exact ⟨y, A, inst.wHat y sigma, sigma, inst.xHat sigma,
      inst.feasibleR_to_feasibleF hR, inst.objF_xHat_eq_objR sigma⟩

/-- `Proposition 1` (optimal value equality): Models F and R have the exact same infimal
objective value (`prop:equivalence`). -/
theorem sInf_obj_eq (inst : StationInstance B C K Pool Class) :
    sInf {v : ℝ | ∃ y A W sigma x, inst.IsFeasibleF y A W sigma x ∧ inst.objF x = v} =
    sInf {v : ℝ | ∃ y A sigma, inst.IsFeasibleR y A sigma ∧ inst.objR sigma = v} := by
  rw [inst.obj_image_eq]

/-- Upper-bound planning-cost monotonicity (`Section 3.1`): when reserved durations `inst.duration`
upper-bound realized durations `actualDur <= inst.duration`, the planned Model R energy cost
`inst.objR sigma` upper-bounds the realized energy cost. -/
theorem objR_mono_duration (inst : StationInstance B C K Pool Class)
    (actualDur : K → B → C → ℕ)
    (hDur : ∀ k b c, actualDur k b c ≤ inst.duration k b c)
    (sigma : K → B → C → ℕ → ℕ) :
    (∑ kb ∈ inst.returnJobs, ∑ c ∈ inst.compatChargers kb.2,
      ∑ s ∈ inst.feasibleStarts kb.1 kb.2 c,
        inst.energy c * (∑ t ∈ Finset.Ico s (s + actualDur kb.1 kb.2 c), inst.price t) *
          (sigma kb.1 kb.2 c s : ℝ)) ≤
    inst.objR sigma := by
  rw [objR_def]
  refine Finset.sum_le_sum fun kb _ ↦ Finset.sum_le_sum fun c hc ↦ Finset.sum_le_sum fun s hs ↦ ?_
  simp only [mem_feasibleStarts] at hs
  simp only [mem_compatChargers] at hc
  have hEnPos : 0 ≤ inst.energy c := le_of_lt (inst.hEnergy c hc.1)
  have hIcoSub : Finset.Ico s (s + actualDur kb.1 kb.2 c) ⊆
      Finset.Ico s (s + inst.duration kb.1 kb.2 c) := by
    have hd := hDur kb.1 kb.2 c
    exact Finset.Ico_subset_Ico_right (by omega)
  have hPriceLe :
      (∑ t ∈ Finset.Ico s (s + actualDur kb.1 kb.2 c), inst.price t) ≤
      ∑ t ∈ Finset.Ico s (s + inst.duration kb.1 kb.2 c), inst.price t := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hIcoSub fun t ht _ ↦ ?_
    simp only [Finset.mem_Ico] at ht
    exact inst.hPrice t (lt_of_lt_of_le ht.2 hs.2.2)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hPriceLe hEnPos)
    (Nat.cast_nonneg _)

end StationInstance

end Reduction

end Papers.arxiv_2607_23922
