module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21523.Defs
public import Papers.arxiv_2609_21523.SchedulingLPT
public import Papers.arxiv_2609_21523.SchedulingPTASPoly
public import PaperLib.Computability.Complexity.BinaryNat

import Papers.arxiv_2609_21523.ExactFrontier
import Papers.arxiv_2609_21523.SchedulingDiv
import Papers.arxiv_2609_21523.SchedulingDP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hochbaum--Shmoys PTAS Correctness and Proposition 2.6 (`prop:ptas`)

Proves the $(1 + 3/s)$-approximation bound `ptasScheduleList_length_and_bound` for
`ptasScheduleList` and derives the polynomial-time approximation scheme (`prop_ptas`) for
direct-sum task families in Proposition 2.6 (`prop:ptas`, eq. `eq:ptas`) of Katende
(arXiv:2609.21523v2) using only standard Lean axioms.

## Main declarations

- **Correctness & approximation guarantee**: `ptasScheduleList_length_and_bound`, `prop_ptas`.

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Proposition 2.6 (`prop:ptas`,
  L239–257), eq. `eq:ptas` (L246–250).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Computability Module

/-! ### Section 1: List-Scheduling Makespan Upper Bound and Feasibility -/

section PTASHelpers

private lemma makespan_le_sum_div_add_max (K : ℕ) (hK : 1 ≤ K) (gs : List ℕ) :
    makespan (fun i : Fin gs.length ↦ gs[i.1]) K ≤ gs.sum / K + gs.foldr max 0 := by
  let g : Fin gs.length → ℕ := fun i ↦ gs[i.1]
  have hstep : ∀ k ≤ gs.length, ∃ a : Fin gs.length → Fin K, ∀ j : Fin K,
      ∑ i ∈ Finset.univ.filter (fun v : Fin gs.length ↦ v.1 < k ∧ a v = j), g i ≤
        gs.sum / K + gs.foldr max 0 := by
    intro k hk; induction k with
    | zero => exact ⟨fun _ ↦ ⟨0, hK⟩, fun j ↦ by simp⟩
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih (by omega)
      let load : Fin K → ℕ := fun j ↦
        ∑ i ∈ Finset.univ.filter (fun v : Fin gs.length ↦ v.1 < k ∧ a v = j), g i
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ load ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      have hsum_load : ∑ j : Fin K, load j ≤ gs.sum := by
        have hfib : ∑ j : Fin K, load j =
            ∑ i ∈ Finset.univ.filter (fun v : Fin gs.length ↦ v.1 < k), g i := by
          dsimp only [load]
          rw [← Finset.sum_fiberwise (Finset.univ.filter (fun v : Fin gs.length ↦ v.1 < k)) a g]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hfib, list_sum_eq_fin_sum]
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hK_mul : K * load j₀ ≤ gs.sum := by
        calc K * load j₀ = ∑ _ : Fin K, load j₀ := by simp
          _ ≤ ∑ j : Fin K, load j := Finset.sum_le_sum fun j _ ↦ hj₀ j (Finset.mem_univ j)
          _ ≤ gs.sum := hsum_load
      have hj₀_le : load j₀ ≤ gs.sum / K :=
        (Nat.le_div_iff_mul_le hK).mpr (by rw [mul_comm]; exact hK_mul)
      refine ⟨fun i ↦ if i.1 = k then j₀ else a i, fun j ↦ ?_⟩
      by_cases hjj : j = j₀
      · subst hjj
        have hfilt : Finset.univ.filter
            (fun v : Fin gs.length ↦ v.1 < k + 1 ∧ (if v.1 = k then j else a v) = j) =
            insert ⟨k, hk⟩ (Finset.univ.filter (fun v : Fin gs.length ↦ v.1 < k ∧ a v = j)) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          constructor
          · rintro ⟨hv, ha'⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv' | hv'
            · right; exact ⟨hv', by simpa [show v.1 ≠ k by omega] using ha'⟩
            · left; exact hv'
          · rintro (hv' | ⟨hv', ha'⟩)
            · rw [hv']; exact ⟨Nat.lt_succ_self _, by simp⟩
            · exact ⟨Nat.lt_succ_of_lt hv', by simp [show v.1 ≠ k by omega, ha']⟩
        rw [hfilt, Finset.sum_insert (by simp)]
        have hgk : g ⟨k, hk⟩ ≤ gs.foldr max 0 := foldr_max_ge gs k hk
        change g ⟨k, hk⟩ + load j ≤ _
        omega
      · have hfilt : Finset.univ.filter
            (fun v : Fin gs.length ↦ v.1 < k + 1 ∧ (if v.1 = k then j₀ else a v) = j) =
            Finset.univ.filter (fun v : Fin gs.length ↦ v.1 < k ∧ a v = j) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hv, ha'⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv' | hv'
            · exact ⟨hv', by simpa [show v.1 ≠ k by omega] using ha'⟩
            · simp [hv'] at ha'; exact absurd ha'.symm hjj
          · rintro ⟨hv', ha'⟩
            exact ⟨Nat.lt_succ_of_lt hv', by simp [show v.1 ≠ k by omega, ha']⟩
        rw [hfilt]; exact ha j
  obtain ⟨a, ha⟩ := hstep gs.length le_rfl
  refine (makespan_le_assignMakespan g hK a).trans ?_
  rw [assignMakespan_def]
  refine Finset.sup_le fun j _ ↦ ?_
  have hfeq : Finset.univ.filter (fun v : Fin gs.length ↦ a v = j) =
      Finset.univ.filter (fun v : Fin gs.length ↦ v.1 < gs.length ∧ a v = j) := by
    ext v; simp
  rw [hfeq]; exact ha j

private lemma ptasBucket_spec {s D : ℕ} (_hs : 1 ≤ s) (hD : 1 ≤ D) {gs : List ℕ} {i : ℕ}
    (hi : i < gs.length) (hmax : gs[i] ≤ D) (hlarge : ptasIsLarge s D gs i = true) :
    ptasBucket s D gs i < ptasT s ∧ (s + ptasBucket s D gs i) * D ≤ s * s * gs[i] ∧
      s * s * gs[i] < (s + ptasBucket s D gs i + 1) * D := by
  have hget : gs.getD i 0 = gs[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [ptasIsLarge_def, decide_eq_true_eq, hget] at hlarge
  have hsD : s * D ≤ s * s * gs[i] := by
    calc s * D ≤ s * (s * gs[i]) := Nat.mul_le_mul_left s hlarge.le
      _ = s * s * gs[i] := by ring
  have hge_s : s ≤ (s * s * gs[i]) / D := (Nat.le_div_iff_mul_le hD).mpr hsD
  have hle_ss : (s * s * gs[i]) / D ≤ s * s :=
    Nat.div_le_of_le_mul (by calc s * s * gs[i] ≤ s * s * D := Nat.mul_le_mul_left _ hmax
      _ = D * (s * s) := mul_comm _ _)
  have hss : s ≤ s * s := Nat.le_mul_self s
  have hb_eq : ptasBucket s D gs i = (s * s * gs[i]) / D - s := by rw [ptasBucket_def, hget]
  rw [hb_eq]
  refine ⟨by rw [ptasT_def]; omega, ?_, ?_⟩
  · rw [show s + ((s * s * gs[i]) / D - s) = (s * s * gs[i]) / D by omega]
    exact Nat.div_mul_le_self _ _
  · rw [show s + ((s * s * gs[i]) / D - s) + 1 = (s * s * gs[i]) / D + 1 by omega, mul_comm _ D]
    exact Nat.lt_mul_div_succ _ hD

private lemma ptasFeasible_of_le {s K : ℕ} (hs : 1 ≤ s) (hK : 1 ≤ K) {gs : List ℕ}
    {L₀ r : ℕ} (hD1 : 1 ≤ ptasCandD s L₀ r) (hmaxD : gs.foldr max 0 ≤ ptasCandD s L₀ r)
    (hOPT : makespan (fun i : Fin gs.length ↦ gs[i.1]) K ≤ ptasCandD s L₀ r) :
    ptasFeasibleWith s gs.length (dpTables s gs.length K) K gs L₀ r = true := by
  set D := ptasCandD s L₀ r
  have hidx_lt : ptasTargetIdx s D gs < (gs.length + 1) ^ ptasT s := by
    rw [ptasTargetIdx_def]
    refine packVec_lt (by omega) _ _ fun t _ ↦ ?_
    rw [ptasTargetVec_def]
    exact (List.length_filter_le _ _).trans_lt (by simp)
  rw [ptasFeasibleWith_def, dpTables_getD s gs.length K K _ le_rfl hidx_lt, ptasTargetIdx_def]
  refine (dpLayer_iff s gs.length K (ptasTargetVec s D gs) fun t _ ↦ by
    rw [ptasTargetVec_def]; exact (List.length_filter_le _ _).trans_eq List.length_range).mpr ?_
  obtain ⟨a_opt, ha_opt⟩ := exists_assign_makespan (fun i : Fin gs.length ↦ gs[i.1]) hK
  let v : Fin K → Fin (ptasT s) → ℕ := fun j t ↦
    (Finset.univ.filter fun i : Fin gs.length ↦
      a_opt i = j ∧ ptasIsLarge s D gs i.1 = true ∧ ptasBucket s D gs i.1 = t.1).card
  have hv_sum : ∀ j : Fin K, ∑ t : Fin (ptasT s), (s + t.1) * v j t ≤ s * s := fun j ↦ by
    have hmulD : (∑ t : Fin (ptasT s), (s + t.1) * v j t) * D ≤ s * s * D := by
      rw [Finset.sum_mul]
      let Sj := Finset.univ.filter fun i : Fin gs.length ↦
        a_opt i = j ∧ ptasIsLarge s D gs i.1 = true
      let bOf : Fin gs.length → Fin (ptasT s) := fun i ↦
        if hL : ptasIsLarge s D gs i.1 = true then
          ⟨ptasBucket s D gs i.1,
            (ptasBucket_spec hs hD1 i.2 ((foldr_max_ge gs i.1 i.2).trans hmaxD) hL).1⟩
        else ⟨0, by rw [ptasT_def]; exact Nat.succ_pos _⟩
      calc ∑ t : Fin (ptasT s), (s + t.1) * v j t * D
          = ∑ t : Fin (ptasT s), ∑ _i ∈ Finset.univ.filter (fun i : Fin gs.length ↦
              a_opt i = j ∧ ptasIsLarge s D gs i.1 = true ∧ ptasBucket s D gs i.1 = t.1),
              (s + t.1) * D := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp only [v, Finset.sum_const, smul_eq_mul]; ring
        _ ≤ ∑ t : Fin (ptasT s), ∑ i ∈ Sj.filter (fun i ↦ bOf i = t),
              s * s * gs[i.1] := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            have hfe : Sj.filter (fun i ↦ bOf i = t) =
                Finset.univ.filter (fun i : Fin gs.length ↦
                  a_opt i = j ∧ ptasIsLarge s D gs i.1 = true ∧ ptasBucket s D gs i.1 = t.1) := by
              ext i; simp only [Sj, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨ha, hL⟩, hbt⟩
                refine ⟨ha, hL, ?_⟩
                simp only [bOf, hL, ↓reduceDIte, Fin.ext_iff] at hbt
                exact hbt
              · rintro ⟨ha, hL, hbt⟩
                refine ⟨⟨ha, hL⟩, ?_⟩
                simp only [bOf, hL, ↓reduceDIte, Fin.ext_iff]
                exact hbt
            rw [hfe]
            refine Finset.sum_le_sum fun i hi ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hb := ptasBucket_spec hs hD1 i.2 ((foldr_max_ge gs i.1 i.2).trans hmaxD) hi.2.1
            rw [← hi.2.2]; exact hb.2.1
        _ = ∑ i ∈ Sj, s * s * gs[i.1] :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
        _ ≤ s * s * ∑ i ∈ Finset.univ.filter (fun i : Fin gs.length ↦ a_opt i = j), gs[i.1] := by
            rw [← Finset.mul_sum]
            exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset fun i hi ↦ by
              simp only [Sj, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1)
        _ ≤ s * s * D := by
            refine Nat.mul_le_mul_left _ ?_
            have hle := Finset.le_sup (f := fun j' : Fin K ↦
              ∑ i ∈ Finset.univ.filter (fun i : Fin gs.length ↦ a_opt i = j'), gs[i.1])
              (Finset.mem_univ j)
            rw [← assignMakespan_def] at hle
            omega
    exact Nat.le_of_mul_le_mul_right hmulD hD1
  choose cfg hc_lt hcfg using fun j : Fin K ↦ mem_validConfigs_of_vec hs (v j) (hv_sum j)
  refine ⟨(List.range K).map fun j ↦ if hj : j < K then cfg ⟨j, hj⟩ else 0, by simp, ?_, ?_⟩
  · intro c hc; simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨j, hj, rfl⟩ := hc; simp only [hj, ↓reduceDIte]; exact hc_lt ⟨j, hj⟩
  · intro t ht
    have hsum_j : ∑ j ∈ Finset.range K,
        cfgEntry s (((List.range K).map fun j ↦ if hj : j < K then cfg ⟨j, hj⟩ else 0).getD j 0) t =
        ∑ j : Fin K, v j ⟨t, ht⟩ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
        List.getElem_map, List.getElem_range]
      simp only [j.2, ↓reduceDIte]
      exact hcfg j ⟨t, ht⟩
    rw [hsum_j, ptasTargetVec_def]
    have hcard_eq : ((List.range gs.length).filter fun i ↦
        ptasIsLarge s D gs i && decide (ptasBucket s D gs i = t)).length =
        (Finset.univ.filter fun i : Fin gs.length ↦
          ptasIsLarge s D gs i.1 = true ∧ ptasBucket s D gs i.1 = t).card := by
      have hlen_sum : ∀ (n : ℕ) (P : ℕ → Bool), ((List.range n).filter P).length =
          ((List.range n).map fun i ↦ if P i then 1 else 0).sum := fun n P ↦ by
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [List.range_succ, List.filter_append, List.length_append, List.map_append,
            List.sum_append, ihn]
          simp only [List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          cases P n <;> simp
      rw [hlen_sum, ← sum_fin_eq_list_range_map, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : ptasIsLarge s D gs i.1 = true <;> by_cases h2 : ptasBucket s D gs i.1 = t <;>
        simp [h1, h2]
    rw [hcard_eq]
    have hfib : (Finset.univ.filter fun i : Fin gs.length ↦
        ptasIsLarge s D gs i.1 = true ∧ ptasBucket s D gs i.1 = t).card =
        ∑ j : Fin K, v j ⟨t, ht⟩ := by
      rw [Finset.card_eq_sum_card_fiberwise (f := a_opt) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [v]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    exact hfib.symm

end PTASHelpers

/-! ### Section 2: Schedule Length, Feasibility, and $(1 + 3/s)$-Makespan Bound -/

section PTASCorrectness

private lemma ptasChooseR_spec {s K : ℕ} (hs : 1 ≤ s) (hK : 1 ≤ K) {gs : List ℕ} :
    let L₀ := ptasL₀ K gs
    let tbl := dpTables s gs.length K
    let r := ptasChooseR s gs.length tbl K gs L₀
    let D := ptasCandD s L₀ r
    let OPT := makespan (fun i : Fin gs.length ↦ gs[i.1]) K
    1 ≤ L₀ → L₀ ≤ OPT → OPT ≤ 2 * L₀ →
      r ≤ s ∧ ptasFeasibleWith s gs.length tbl K gs L₀ r = true ∧ s * D ≤ (s + 1) * OPT := by
  intro L₀ tbl r D OPT hL₀_ge1 hL₀_le_OPT hOPT_le_2L₀
  have hCandD_ge : ∀ r', L₀ ≤ ptasCandD s L₀ r' := fun r' ↦ by
    rw [ptasCandD_def]; refine (Nat.le_div_iff_mul_le hs).mpr ?_
    calc L₀ * s = s * L₀ := mul_comm _ _
      _ ≤ (s + r') * L₀ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hCandD_s : ptasCandD s L₀ s = 2 * L₀ := by
    rw [ptasCandD_def, show (s + s) * L₀ = (2 * L₀) * s by ring, Nat.mul_div_cancel _ hs]
  have hr_anti : ∀ a b, a ≤ b →
      (!((List.range (b + 1)).any fun r' ↦
        ptasFeasibleWith s gs.length tbl K gs L₀ r')) = true →
      (!((List.range (a + 1)).any fun r' ↦
        ptasFeasibleWith s gs.length tbl K gs L₀ r')) = true := by
    intro a b hab hb
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range] at hb ⊢
    intro r' hr'; exact hb r' (by omega)
  obtain ⟨hr_lt, hr_next⟩ := length_filter_antitone _ hr_anti s
  rw [← ptasChooseR_def s gs.length tbl K gs L₀] at hr_lt hr_next
  have hr_le : r ≤ s := by
    dsimp only [r]; rw [ptasChooseR_def]
    exact (List.length_filter_le _ _).trans_eq List.length_range
  have hmax_le : gs.foldr max 0 ≤ L₀ := by
    dsimp only [L₀]; rw [ptasL₀_def]; exact le_max_left _ _
  have hfeas_r : ptasFeasibleWith s gs.length tbl K gs L₀ r = true := by
    by_cases hrs : r < s
    · have hbad := hr_next hrs
      simp only [Bool.not_eq_false', List.any_eq_true, List.mem_range] at hbad
      obtain ⟨r', hr', hfr'⟩ := hbad
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hr'_lt | rfl
      · have hfalse := hr_lt r' hr'_lt
        simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range] at hfalse
        exact absurd hfr' (hfalse r' (Nat.lt_succ_self r'))
      · exact hfr'
    · have : r = s := by omega
      rw [this]
      exact ptasFeasible_of_le hs hK (hL₀_ge1.trans (hCandD_ge s))
        (hmax_le.trans (hCandD_ge s)) (hOPT_le_2L₀.trans_eq hCandD_s.symm)
  have hsD_le : s * D ≤ (s + 1) * OPT := by
    by_cases hr0 : r = 0
    · have hD0 : D = L₀ := by
        dsimp only [D]
        rw [ptasCandD_def, hr0, add_zero, mul_comm s L₀, Nat.mul_div_cancel _ hs]
      rw [hD0]; exact (Nat.mul_le_mul_left s hL₀_le_OPT).trans (Nat.mul_le_mul_right _ (by omega))
    · have hr1 : 1 ≤ r := by omega
      have hprev_false : ptasFeasibleWith s gs.length tbl K gs L₀ (r - 1) = false := by
        have htrue := hr_lt (r - 1) (by omega)
        simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range] at htrue
        exact Bool.eq_false_iff.mpr (htrue (r - 1) (Nat.lt_succ_self _))
      have hOPT_gt : ptasCandD s L₀ (r - 1) < OPT := by
        by_contra hle_opt
        have hOPT_le := Nat.le_of_not_lt hle_opt
        have htrue := ptasFeasible_of_le hs hK (hL₀_ge1.trans (hCandD_ge (r - 1)))
          (hmax_le.trans (hCandD_ge (r - 1))) hOPT_le
        rw [htrue] at hprev_false; contradiction
      have hmul_lt : (s + (r - 1)) * L₀ < s * OPT := by
        have hdiv_lt : (s + (r - 1)) * L₀ < s * (ptasCandD s L₀ (r - 1) + 1) := by
          rw [ptasCandD_def]; exact Nat.lt_mul_div_succ _ hs
        exact hdiv_lt.trans_le (Nat.mul_le_mul_left s (Nat.succ_le_of_lt hOPT_gt))
      calc s * D = s * (((s + r) * L₀) / s) := by dsimp only [D]; rw [ptasCandD_def]
        _ ≤ (s + r) * L₀ := by rw [mul_comm s]; exact Nat.div_mul_le_self _ _
        _ = (s + (r - 1)) * L₀ + L₀ := by
            rw [show s + r = s + (r - 1) + 1 by omega, add_mul, one_mul]
        _ ≤ s * OPT + OPT := Nat.add_le_add hmul_lt.le hL₀_le_OPT
        _ = (s + 1) * OPT := by ring
  exact ⟨hr_le, hfeas_r, hsD_le⟩

private lemma ptasMachOfLarge_spec {s K D : ℕ} {gs cfgs : List ℕ}
    (hcfgs_sum : ∀ t < ptasT s,
      ∑ j ∈ Finset.range K, cfgEntry s (cfgs.getD j 0) t = ptasTargetVec s D gs t) :
    ∀ t < ptasT s, ∀ occ < ptasTargetVec s D gs t,
      let j := ptasMachOfLarge s K cfgs t occ
      j < K ∧
      ((List.range j).map fun j' ↦ cfgEntry s (cfgs.getD j' 0) t).sum ≤ occ ∧
      occ < ((List.range (j + 1)).map fun j' ↦ cfgEntry s (cfgs.getD j' 0) t).sum := by
  intro t ht occ hocc
  let f : ℕ → ℕ := fun k ↦ ((List.range k).map fun j' ↦ cfgEntry s (cfgs.getD j' 0) t).sum
  have hf_mono : Monotone f := fun a b hab ↦ by
    induction hab with
    | refl => exact le_rfl
    | step _ ih =>
      refine ih.trans ?_
      simp only [f, List.range_succ, List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
  have hfK : f K = ptasTargetVec s D gs t := by
    dsimp only [f]; rw [← sum_range_eq_map_sum]
    exact hcfgs_sum t ht
  have hanti : ∀ a b, a ≤ b → decide (f (b + 1) ≤ occ) = true →
      decide (f (a + 1) ≤ occ) = true := fun a b hab hb ↦
    decide_eq_true ((hf_mono (Nat.succ_le_succ hab)).trans (decide_eq_true_eq.mp hb))
  obtain ⟨h1, h2⟩ := length_filter_antitone _ hanti K
  set j := ptasMachOfLarge s K cfgs t occ
  have hj_def : j = ((List.range K).filter fun j ↦ decide (f (j + 1) ≤ occ)).length :=
    ptasMachOfLarge_def s K cfgs t occ
  rw [← hj_def] at h1 h2
  have hj_le : j ≤ K := by
    dsimp only [j]; rw [ptasMachOfLarge_def]
    exact (List.length_filter_le _ _).trans_eq List.length_range
  have hj_lt : j < K := by
    by_contra hj_eq
    have heq : j = K := by omega
    have hK_le : f K ≤ occ := by
      have hK_pos : 1 ≤ K := by
        by_contra h0
        have hK0 : K = 0 := by omega
        subst hK0; dsimp only [f] at hfK; simp at hfK; omega
      have := h1 (K - 1) (by omega)
      rw [show K - 1 + 1 = K by omega] at this
      exact decide_eq_true_eq.mp this
    omega
  refine ⟨hj_lt, ?_, ?_⟩
  · rcases eq_or_ne j 0 with hj0 | hj0
    · rw [hj0]; simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.zero_le]
    · have := h1 (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at this
      exact decide_eq_true_eq.mp this
  · exact Nat.lt_of_not_ge (fun hle ↦ Bool.false_ne_true ((h2 hj_lt).symm.trans
      (decide_eq_true hle)))

private lemma ptasInitLoads_bound {s K D : ℕ} (hs : 1 ≤ s) (hD_ge1 : 1 ≤ D) (hK : 1 ≤ K)
    {gs : List ℕ} (hmax_D : gs.foldr max 0 ≤ D)
    {cfgs : List ℕ} (hcfgs_len : cfgs.length = K)
    (hcfgs_lt : ∀ c ∈ cfgs, c < (validConfigs s).length)
    (hcfgs_sum : ∀ t < ptasT s,
      ∑ j ∈ Finset.range K, cfgEntry s (cfgs.getD j 0) t = ptasTargetVec s D gs t) :
    let largeAss := ptasLargeAssign s K D gs cfgs
    (∀ i < gs.length, largeAss.getD i 0 < K) ∧
    (∀ j < K, s * (ptasInitLoads s K D gs largeAss).getD j 0 ≤ (s + 1) * D) := by
  intro largeAss
  have hmach_spec := ptasMachOfLarge_spec hcfgs_sum
  have hlarge_lt : ∀ i < gs.length, largeAss.getD i 0 < K := fun i hi ↦ by
    rw [show largeAss = ptasLargeAssign s K D gs cfgs from rfl, ptasLargeAssign_def,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
      List.getElem_map, List.getElem_range]
    split_ifs with hL
    · have hbi := ptasBucket_spec hs hD_ge1 hi ((foldr_max_ge gs i hi).trans hmax_D) hL
      have hocc : ptasLargeOcc s D gs i < ptasTargetVec s D gs (ptasBucket s D gs i) := by
        rw [ptasLargeOcc_def, ptasTargetVec_def]
        exact filter_range_lt_of_mem i gs.length hi (by simp [hL])
      exact (hmach_spec _ hbi.1 _ hocc).1
    · exact hK
  refine ⟨hlarge_lt, fun j hj ↦ ?_⟩
  set c := cfgs.getD j 0
  have hc_lt : c < (validConfigs s).length := by
    have hj_cfgs : j < cfgs.length := by rw [hcfgs_len]; exact hj
    have hc_eq : c = cfgs[j] := by
      rw [show c = cfgs.getD j 0 from rfl, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj_cfgs, Option.getD_some]
    rw [hc_eq]; exact hcfgs_lt cfgs[j] (List.getElem_mem hj_cfgs)
  have hinit_j : (ptasInitLoads s K D gs largeAss).getD j 0 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin gs.length ↦
        ptasIsLarge s D gs i.1 = true ∧ largeAss.getD i.1 0 = j), gs[i.1] := by
    rw [ptasInitLoads_def, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hj]), Option.getD_some,
      List.getElem_map, List.getElem_range, ← sum_fin_eq_list_range_map, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp) fun i _ ↦ ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, Option.getD_some]
  have hcard_jt : ∀ t < ptasT s,
      (Finset.univ.filter fun i : Fin gs.length ↦
        ptasIsLarge s D gs i.1 = true ∧ largeAss.getD i.1 0 = j ∧
          ptasBucket s D gs i.1 = t).card ≤ cfgEntry s c t := fun t ht ↦ by
    let f : ℕ → ℕ := fun k ↦ ((List.range k).map fun j' ↦ cfgEntry s (cfgs.getD j' 0) t).sum
    have hdiff : f (j + 1) - f j = cfgEntry s c t := by
      simp [f, c, List.range_succ, List.map_append, List.sum_append]
    rw [← hdiff, ← Nat.card_Ico (f j) (f (j + 1))]
    refine Finset.card_le_card_of_injOn (fun i ↦ ptasLargeOcc s D gs i.1) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hbi : ptasBucket s D gs i.1 = t := hi.2.2
      have hocc : ptasLargeOcc s D gs i.1 < ptasTargetVec s D gs t := by
        rw [ptasLargeOcc_def, ptasTargetVec_def, ← hbi]
        exact filter_range_lt_of_mem i.1 gs.length i.2 (by simp [hi.1])
      have hmach_eq : ptasMachOfLarge s K cfgs t (ptasLargeOcc s D gs i.1) = j := by
        have hla : largeAss.getD i.1 0 =
            ptasMachOfLarge s K cfgs t (ptasLargeOcc s D gs i.1) := by
          rw [show largeAss = ptasLargeAssign s K D gs cfgs from rfl, ptasLargeAssign_def,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.2]), Option.getD_some,
            List.getElem_map, List.getElem_range]
          simp [hi.1, hbi]
        rw [← hla, hi.2.1]
      have hms := hmach_spec t ht (ptasLargeOcc s D gs i.1) hocc
      dsimp only at hms
      rw [hmach_eq] at hms
      exact Finset.mem_Ico.mpr ⟨hms.2.1, hms.2.2⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      by_contra hne
      have hval_ne : i₁.1 ≠ i₂.1 := fun h ↦ hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hval_ne with h12 | h21
      · have hlt : ptasLargeOcc s D gs i₁.1 < ptasLargeOcc s D gs i₂.1 := by
          rw [ptasLargeOcc_def, ptasLargeOcc_def, hi₁.2.2, hi₂.2.2]
          exact filter_range_lt_of_mem i₁.1 i₂.1 h12 (by simp [hi₁.1, hi₁.2.2])
        exact absurd heq hlt.ne
      · have hlt : ptasLargeOcc s D gs i₂.1 < ptasLargeOcc s D gs i₁.1 := by
          rw [ptasLargeOcc_def, ptasLargeOcc_def, hi₁.2.2, hi₂.2.2]
          exact filter_range_lt_of_mem i₂.1 i₁.1 h21 (by simp [hi₂.1, hi₂.2.2])
        exact absurd heq.symm hlt.ne
  have hss_mul : s * s * (ptasInitLoads s K D gs largeAss).getD j 0 ≤ s * (s + 1) * D := by
    rw [hinit_j, Finset.mul_sum]
    let Sj := Finset.univ.filter fun i : Fin gs.length ↦
      ptasIsLarge s D gs i.1 = true ∧ largeAss.getD i.1 0 = j
    let bOf : Fin gs.length → Fin (ptasT s) := fun i ↦
      if hL : ptasIsLarge s D gs i.1 = true then
        ⟨ptasBucket s D gs i.1,
          (ptasBucket_spec hs hD_ge1 i.2 ((foldr_max_ge gs i.1 i.2).trans hmax_D) hL).1⟩
      else ⟨0, by rw [ptasT_def]; exact Nat.succ_pos _⟩
    calc ∑ i ∈ Sj, s * s * gs[i.1]
        = ∑ t : Fin (ptasT s), ∑ i ∈ Sj.filter (fun i ↦ bOf i = t), s * s * gs[i.1] :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      _ ≤ ∑ t : Fin (ptasT s), ∑ _i ∈ Sj.filter (fun i ↦ bOf i = t), ((s + t.1) * D + D) := by
          refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i hi ↦ ?_
          simp only [Sj, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hb := ptasBucket_spec hs hD_ge1 i.2
            ((foldr_max_ge gs i.1 i.2).trans hmax_D) hi.1.1
          simp only [bOf, hi.1.1, ↓reduceDIte, Fin.ext_iff] at hi
          rw [hi.2] at hb
          exact hb.2.2.le.trans_eq (by ring)
      _ ≤ ∑ t : Fin (ptasT s), cfgEntry s c t.1 * ((s + t.1) * D + D) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [Finset.sum_const, smul_eq_mul]
          refine Nat.mul_le_mul_right _ ?_
          have hfe : Sj.filter (fun i ↦ bOf i = t) =
              Finset.univ.filter (fun i : Fin gs.length ↦
                ptasIsLarge s D gs i.1 = true ∧ largeAss.getD i.1 0 = j ∧
                  ptasBucket s D gs i.1 = t.1) := by
            ext i; simp only [Sj, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨hL, ha⟩, hbt⟩
              refine ⟨hL, ha, ?_⟩
              simp only [bOf, hL, ↓reduceDIte, Fin.ext_iff] at hbt; exact hbt
            · rintro ⟨hL, ha, hbt⟩
              refine ⟨⟨hL, ha⟩, ?_⟩
              simp only [bOf, hL, ↓reduceDIte, Fin.ext_iff]; exact hbt
          rw [hfe]; exact hcard_jt t.1 t.2
      _ = (∑ t : Fin (ptasT s), (s + t.1) * cfgEntry s c t.1) * D +
            (∑ t : Fin (ptasT s), cfgEntry s c t.1) * D := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ ≤ (s * s) * D + s * D := by
          have hvs := cfgEntry_valid_sum hs hc_lt
          have hcnt_mul : s * ∑ t : Fin (ptasT s), cfgEntry s c t.1 ≤ s * s := by
            rw [Finset.mul_sum]
            exact (Finset.sum_le_sum fun t _ ↦
              Nat.mul_le_mul_right _ (Nat.le_add_right s t.1)).trans hvs
          have hcnt := Nat.le_of_mul_le_mul_left hcnt_mul hs
          exact Nat.add_le_add (Nat.mul_le_mul_right D hvs) (Nat.mul_le_mul_right D hcnt)
      _ = s * (s + 1) * D := by ring
  exact Nat.le_of_mul_le_mul_left (by simpa [mul_assoc] using hss_mul) hs

private lemma ptasGreedyLoop_invariants {s K D OPT : ℕ} (hK : 1 ≤ K) {gs largeAss : List ℕ}
    (hlen : largeAss.length = gs.length)
    (hlarge_lt : ∀ i < gs.length, largeAss.getD i 0 < K)
    (hinit_bound : ∀ j < K, s * (ptasInitLoads s K D gs largeAss).getD j 0 ≤ (s + 1) * D)
    (hOPT : makespan (fun i : Fin gs.length ↦ gs[i.1]) K ≤ OPT) :
    ∀ k ≤ gs.length,
      (∀ i < gs.length, (ptasGreedyLoop s K D gs largeAss k).2.getD i 0 < K) ∧
      (∀ j < K, (ptasGreedyLoop s K D gs largeAss k).1.getD j 0 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin gs.length ↦
          (i.1 < k ∨ ptasIsLarge s D gs i.1 = true) ∧
            (ptasGreedyLoop s K D gs largeAss k).2.getD i.1 0 = j), gs[i.1]) ∧
      (∀ j < K, s * (ptasGreedyLoop s K D gs largeAss k).1.getD j 0 ≤
        max ((s + 1) * D) (s * OPT + D)) := by
  let g : Fin gs.length → ℕ := fun i ↦ gs[i.1]
  intro k hk; induction k with
  | zero =>
    rw [ptasGreedyLoop_zero]
    refine ⟨hlarge_lt, fun j hj ↦ ?_,
      fun j hj ↦ (hinit_bound j hj).trans (le_max_left _ _)⟩
    rw [ptasInitLoads_def, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hj]), Option.getD_some,
      List.getElem_map, List.getElem_range, ← sum_fin_eq_list_range_map, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp) fun i _ ↦ ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, Option.getD_some]
  | succ k ih =>
    obtain ⟨ih_lt, ih_load, ih_bnd⟩ := ih (by omega)
    obtain ⟨hl1, hl2⟩ := ptasGreedyLoop_lengths s K D gs largeAss hlen k
    by_cases hL : ptasIsLarge s D gs k = true
    · rw [ptasGreedyLoop_succ, ite_eq_left hL]
      refine ⟨ih_lt, fun j hj ↦ ?_, ih_bnd⟩
      rw [ih_load j hj]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi, ha⟩; exact ⟨Or.elim hi (fun h ↦ Or.inl (by omega)) Or.inr, ha⟩
      · rintro ⟨hi, ha⟩
        rcases hi with hi | hi
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · exact ⟨Or.inl hi', ha⟩
          · exact ⟨Or.inr hL, ha⟩
        · exact ⟨Or.inr hi, ha⟩
    · set st := ptasGreedyLoop s K D gs largeAss k
      set j₀ := minLoadListAux st.1 K
      have hj₀K : j₀ < K := minLoadListAux_lt st.1 K hK
      have hstep_eq : ptasGreedyLoop s K D gs largeAss (k + 1) =
          (st.1.set j₀ (st.1.getD j₀ 0 + gs.getD k 0), st.2.set k j₀) := by
        rw [ptasGreedyLoop_succ]; dsimp only [st, j₀]; rw [ite_eq_right hL]
      rw [hstep_eq]
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · rw [getD_set_eq _ _ _ _ (by rw [hl2]; exact hk)]
        split_ifs with hki
        · exact hj₀K
        · exact ih_lt i hi
      · rw [getD_set_eq _ _ _ _ (by rw [hl1]; exact hj₀K)]
        have hgk : gs.getD k 0 = gs[k] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        have hfilt : Finset.univ.filter (fun i : Fin gs.length ↦
            (i.1 < k + 1 ∨ ptasIsLarge s D gs i.1 = true) ∧
              (st.2.set k j₀).getD i.1 0 = j) =
            if j₀ = j then
              insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin gs.length ↦
                (i.1 < k ∨ ptasIsLarge s D gs i.1 = true) ∧ st.2.getD i.1 0 = j)
            else Finset.univ.filter fun i : Fin gs.length ↦
              (i.1 < k ∨ ptasIsLarge s D gs i.1 = true) ∧ st.2.getD i.1 0 = j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            getD_set_eq _ _ _ _ (by rw [hl2]; exact hk)]
          by_cases hjj : j₀ = j <;> by_cases hki : k = i.1
          · simp [hjj, ← hki, Fin.ext_iff]
          · rw [ite_eq_right hki, ite_eq_left hjj]
            simp [Ne.symm hki, Fin.ext_iff, show i.1 < k + 1 ↔ i.1 < k by omega]
          · simp [hjj, ← hki, hL]
          · rw [ite_eq_right hki, ite_eq_right hjj]
            simp [show i.1 < k + 1 ↔ i.1 < k by omega]
        rw [hfilt]
        split_ifs with hjj
        · subst hjj
          have hnot : ⟨k, hk⟩ ∉ Finset.univ.filter (fun i : Fin gs.length ↦
              (i.1 < k ∨ ptasIsLarge s D gs i.1 = true) ∧ st.2.getD i.1 0 = j₀) := by
            simp [hL]
          rw [Finset.sum_insert hnot, ← ih_load j₀ hj₀K, hgk, add_comm]
        · exact ih_load j hj
      · rw [getD_set_eq _ _ _ _ (by rw [hl1]; exact hj₀K)]
        split_ifs with hjj
        · have hsum_all : ∑ j' : Fin K, st.1.getD j'.1 0 ≤ gs.sum := by
            have hsum_eq : ∑ j' : Fin K, st.1.getD j'.1 0 =
                ∑ j' : Fin K, ∑ i ∈ Finset.univ.filter (fun i : Fin gs.length ↦
                  (i.1 < k ∨ ptasIsLarge s D gs i.1 = true) ∧ st.2.getD i.1 0 = j'.1),
                    gs[i.1] :=
              Finset.sum_congr rfl fun j' _ ↦ ih_load j'.1 j'.2
            rw [hsum_eq]
            let proj : Fin gs.length → Fin K := fun i ↦
              if h : st.2.getD i.1 0 < K then ⟨st.2.getD i.1 0, h⟩ else ⟨0, hK⟩
            calc ∑ j' : Fin K, ∑ i ∈ Finset.univ.filter (fun i : Fin gs.length ↦
                  (i.1 < k ∨ ptasIsLarge s D gs i.1 = true) ∧ st.2.getD i.1 0 = j'.1),
                  gs[i.1]
                = ∑ j' : Fin K, ∑ i ∈ (Finset.univ.filter (fun i : Fin gs.length ↦
                    i.1 < k ∨ ptasIsLarge s D gs i.1 = true)).filter
                    (fun i ↦ proj i = j'), g i := by
                  refine Finset.sum_congr rfl fun j' _ ↦ ?_
                  congr 1; ext i
                  simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and,
                    ih_lt i.1 i.2, ↓reduceDIte, Fin.ext_iff]
              _ = ∑ i ∈ Finset.univ.filter
                    (fun i : Fin gs.length ↦ i.1 < k ∨ ptasIsLarge s D gs i.1 = true), g i :=
                  Finset.sum_fiberwise _ proj g
              _ ≤ ∑ i : Fin gs.length, g i :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
              _ = gs.sum := (list_sum_eq_fin_sum gs).symm
          have hK_mul : K * st.1.getD j₀ 0 ≤ K * OPT := by
            calc K * st.1.getD j₀ 0 = ∑ _ : Fin K, st.1.getD j₀ 0 := by simp
              _ ≤ ∑ j' : Fin K, st.1.getD j'.1 0 :=
                  Finset.sum_le_sum fun j' _ ↦ minLoadListAux_min st.1 K hK j'.1 j'.2
              _ ≤ gs.sum := hsum_all
              _ ≤ K * makespan g K := by rw [list_sum_eq_fin_sum]; exact sum_le_mul_makespan g hK
              _ ≤ K * OPT := Nat.mul_le_mul_left K hOPT
          have hj₀_OPT : st.1.getD j₀ 0 ≤ OPT := Nat.le_of_mul_le_mul_left hK_mul hK
          have hgk_small : s * gs.getD k 0 ≤ D := by
            rw [ptasIsLarge_def, decide_eq_true_eq] at hL; omega
          calc s * (st.1.getD j₀ 0 + gs.getD k 0)
              = s * st.1.getD j₀ 0 + s * gs.getD k 0 := mul_add _ _ _
            _ ≤ s * OPT + D := Nat.add_le_add (Nat.mul_le_mul_left s hj₀_OPT) hgk_small
            _ ≤ max ((s + 1) * D) (s * OPT + D) := le_max_right _ _
        · exact ih_bnd j hj

/-- **PTAS Schedule Length and $(1 + 3/s)$-Makespan Bound**:
For every fixed `s ≥ 3`, machine budget `K ≥ 1`, and job-size list `gs`, `ptasScheduleList s K gs`
has length `gs.length`, assigns every job to a machine `< K`, and achieves makespan at most
`(1 + 3 / s) * OPT`. -/
theorem ptasScheduleList_length_and_bound {s K : ℕ} (hs : 3 ≤ s) (hK : 1 ≤ K) (gs : List ℕ) :
    let sch := ptasScheduleList s K gs
    let a : Fin gs.length → Fin K := fun i ↦
      if h : sch.getD i.1 0 < K then ⟨sch.getD i.1 0, h⟩ else ⟨0, hK⟩
    sch.length = gs.length ∧ (∀ i : Fin gs.length, sch.getD i.1 0 < K) ∧
      (assignMakespan (fun i : Fin gs.length ↦ gs[i.1]) K a : ℝ) ≤
        (1 + 3 / (s : ℝ)) * (makespan (fun i : Fin gs.length ↦ gs[i.1]) K : ℝ) := by
  intro sch a
  let g : Fin gs.length → ℕ := fun i ↦ gs[i.1]
  have hs1 : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
  have hfac_ge : (1 : ℝ) ≤ 1 + 3 / (s : ℝ) := le_add_of_nonneg_right (by positivity)
  by_cases h0 : gs.length = 0
  · have hsch : sch = List.replicate gs.length 0 := by
      rw [show sch = ptasScheduleList s K gs from rfl, ptasScheduleList_def,
        ite_eq_left (Or.inr h0)]
    refine ⟨by simp [hsch], fun i ↦ by have := i.2; omega, ?_⟩
    have hass0 : assignMakespan g K a = 0 := by
      rw [assignMakespan_def]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ ↦ ?_)
      have hfilt : Finset.univ.filter (fun v : Fin gs.length ↦ a v = j) = ∅ := by
        ext v; have := v.2; omega
      rw [hfilt, Finset.sum_empty]
    rw [hass0, Nat.cast_zero]
    exact mul_nonneg (by positivity) (Nat.cast_nonneg _)
  · by_cases hle : gs.length ≤ K
    · have hK0 : ¬(K = 0 ∨ gs.length = 0) := by omega
      have hsch : sch = List.range gs.length := by
        rw [show sch = ptasScheduleList s K gs from rfl, ptasScheduleList_def,
          ite_eq_right hK0, ite_eq_left hle]
      have hlt : ∀ i : Fin gs.length, sch.getD i.1 0 < K := fun i ↦ by
        rw [hsch, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.2]),
          Option.getD_some, List.getElem_range]
        exact i.2.trans_le hle
      refine ⟨by simp [hsch], hlt, ?_⟩
      have hass : assignMakespan g K a ≤ makespan g K := by
        rw [assignMakespan_def]
        refine Finset.sup_le fun j _ ↦ ?_
        by_cases hj : j.1 < gs.length
        · have ha_inj : ∀ v : Fin gs.length, a v = j → v = ⟨j.1, hj⟩ := fun v hv ↦ by
            have hv_eq : a v = ⟨v.1, v.2.trans_le hle⟩ := by
              dsimp only [a]
              rw [hsch, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [v.2]),
                Option.getD_some, List.getElem_range, dite_eq_left (v.2.trans_le hle)]
            rw [hv_eq] at hv; exact Fin.ext (congrArg (Fin.val (n := K)) hv)
          have hsub : Finset.univ.filter (fun v : Fin gs.length ↦ a v = j) ⊆ {⟨j.1, hj⟩} :=
            fun v hv ↦ Finset.mem_singleton.mpr (ha_inj v (Finset.mem_filter.mp hv).2)
          exact (Finset.sum_le_sum_of_subset hsub).trans (by simp [le_makespan g hK])
        · have hfilt : Finset.univ.filter (fun v : Fin gs.length ↦ a v = j) = ∅ := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro hv
            have hv_eq : (a v).1 = v.1 := by
              dsimp only [a]
              rw [hsch, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [v.2]),
                Option.getD_some, List.getElem_range, dite_eq_left (v.2.trans_le hle)]
            omega
          rw [hfilt, Finset.sum_empty]; exact Nat.zero_le _
      exact (Nat.cast_le (α := ℝ).mpr hass).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) hfac_ge)
    · by_cases hsum0 : gs.sum = 0
      · have hK0 : ¬(K = 0 ∨ gs.length = 0) := by omega
        have hsch : sch = List.replicate gs.length 0 := by
          rw [show sch = ptasScheduleList s K gs from rfl, ptasScheduleList_def,
            ite_eq_right hK0, ite_eq_right hle, ite_eq_left hsum0]
        have hlt : ∀ i : Fin gs.length, sch.getD i.1 0 < K := fun i ↦ by
          rw [hsch, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.2]),
            Option.getD_some, List.getElem_replicate]; exact hK
        refine ⟨by simp [hsch], hlt, ?_⟩
        have hg0 : ∀ i : Fin gs.length, g i = 0 := fun i ↦ by
          have h1 : gs[i.1] ≤ ∑ j : Fin gs.length, gs[j.1] :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          rw [← list_sum_eq_fin_sum] at h1
          have := Nat.le_zero.mp (h1.trans hsum0.le)
          exact this
        have hass0 : assignMakespan g K a = 0 := by
          rw [assignMakespan_def]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ ↦ ?_)
          simp [g, hg0]
        rw [hass0, Nat.cast_zero]
        exact mul_nonneg (by positivity) (Nat.cast_nonneg _)
      · have hKm : K < gs.length := by omega
        have hsum_pos : 1 ≤ gs.sum := by omega
        have hK_eff : ptasCountLtBin gs.length K = K := by
          rw [ptasCountLtBin_eq_min, min_eq_left hKm.le]
        have hK0 : ¬(K = 0 ∨ gs.length = 0) := by omega
        have hsch : sch = (ptasGreedyLoop s K (ptasCandD s (ptasL₀ K gs)
            (ptasChooseR s gs.length (dpTables s gs.length K) K gs (ptasL₀ K gs))) gs
            (ptasLargeAssign s K (ptasCandD s (ptasL₀ K gs)
              (ptasChooseR s gs.length (dpTables s gs.length K) K gs (ptasL₀ K gs))) gs
              (dpConfigs s gs.length (ptasTargetIdx s (ptasCandD s (ptasL₀ K gs)
                (ptasChooseR s gs.length (dpTables s gs.length K) K gs (ptasL₀ K gs))) gs) K))
            gs.length).2 := by
          rw [show sch = ptasScheduleList s K gs from rfl, ptasScheduleList_def,
            ite_eq_right hK0, ite_eq_right hle, ite_eq_right hsum0]
          dsimp only; rw [hK_eff]
        set L₀ := ptasL₀ K gs
        set tbl := dpTables s gs.length K
        set r := ptasChooseR s gs.length tbl K gs L₀
        set D := ptasCandD s L₀ r
        set cfgs := dpConfigs s gs.length (ptasTargetIdx s D gs) K
        set largeAss := ptasLargeAssign s K D gs cfgs
        set OPT := makespan g K
        have hL₀_ge1 : 1 ≤ L₀ := by
          have : 1 ≤ (gs.sum + K - 1) / K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
          rw [show L₀ = ptasL₀ K gs from rfl, ptasL₀_def]; exact this.trans (le_max_right _ _)
        have hL₀_le_OPT : L₀ ≤ OPT := by
          rw [show L₀ = ptasL₀ K gs from rfl, ptasL₀_def]
          refine max_le (foldr_max_le gs fun i hi ↦ le_makespan g hK ⟨i, hi⟩) ?_
          have hsum_le : gs.sum ≤ K * OPT := by
            rw [list_sum_eq_fin_sum]; exact sum_le_mul_makespan g hK
          have hdiv : (gs.sum + K - 1) / K ≤ (K * OPT + (K - 1)) / K :=
            Nat.div_le_div_right (by omega)
          rw [add_comm (K * OPT), mul_comm K OPT, Nat.add_mul_div_right _ _ hK,
            Nat.div_eq_of_lt (by omega : K - 1 < K), zero_add] at hdiv
          exact hdiv
        have hOPT_le_2L₀ : OPT ≤ 2 * L₀ := by
          have h1 : OPT ≤ gs.sum / K + gs.foldr max 0 := makespan_le_sum_div_add_max K hK gs
          have hdiv : gs.sum / K ≤ (gs.sum + K - 1) / K := Nat.div_le_div_right (by omega)
          have hmax_le : gs.foldr max 0 ≤ L₀ := by
            rw [show L₀ = ptasL₀ K gs from rfl, ptasL₀_def]; exact le_max_left _ _
          have hceil_le : (gs.sum + K - 1) / K ≤ L₀ := by
            rw [show L₀ = ptasL₀ K gs from rfl, ptasL₀_def]; exact le_max_right _ _
          omega
        obtain ⟨hr_le, hfeas_r, hsD_le⟩ :=
          ptasChooseR_spec hs1 hK hL₀_ge1 hL₀_le_OPT hOPT_le_2L₀
        have hCandD_ge : ∀ r', L₀ ≤ ptasCandD s L₀ r' := fun r' ↦ by
          rw [ptasCandD_def]; refine (Nat.le_div_iff_mul_le hs1).mpr ?_
          calc L₀ * s = s * L₀ := mul_comm _ _
            _ ≤ (s + r') * L₀ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        have hD_ge1 : 1 ≤ D := hL₀_ge1.trans (hCandD_ge r)
        have hmax_D : gs.foldr max 0 ≤ D :=
          (by rw [show L₀ = ptasL₀ K gs from rfl, ptasL₀_def]; exact le_max_left _ _ :
            gs.foldr max 0 ≤ L₀).trans (hCandD_ge r)
        have hidx_lt : ptasTargetIdx s D gs < (gs.length + 1) ^ ptasT s := by
          rw [ptasTargetIdx_def]
          refine packVec_lt (by omega) _ _ fun t _ ↦ ?_
          rw [ptasTargetVec_def]; exact (List.length_filter_le _ _).trans_lt (by simp)
        have hdp_true : (dpLayer s gs.length K).getD (ptasTargetIdx s D gs) false = true := by
          have := hfeas_r
          rwa [ptasFeasibleWith_def, dpTables_getD s gs.length K K _ le_rfl hidx_lt] at this
        have hcfgs_spec := dpConfigs_spec s gs.length K (ptasTargetVec s D gs) (fun t _ ↦ by
          rw [ptasTargetVec_def]; exact (List.length_filter_le _ _).trans_eq List.length_range)
          (by rw [← ptasTargetIdx_def]; exact hdp_true)
        rw [← ptasTargetIdx_def] at hcfgs_spec
        obtain ⟨hcfgs_len, hcfgs_lt, hcfgs_sum⟩ := hcfgs_spec
        obtain ⟨hlarge_lt, hinit_bound⟩ :=
          ptasInitLoads_bound hs1 hD_ge1 hK hmax_D hcfgs_len hcfgs_lt hcfgs_sum
        have hlarge_len : largeAss.length = gs.length := by
          rw [show largeAss = ptasLargeAssign s K D gs cfgs from rfl, ptasLargeAssign_def]; simp
        obtain ⟨hfin_lt, hfin_load, hfin_bnd⟩ :=
          ptasGreedyLoop_invariants hK hlarge_len hlarge_lt hinit_bound le_rfl gs.length le_rfl
        have hsch_len : sch.length = gs.length := by
          rw [hsch]; exact (ptasGreedyLoop_lengths s K D gs largeAss hlarge_len gs.length).2
        have hsch_lt : ∀ i : Fin gs.length, sch.getD i.1 0 < K := fun i ↦ by
          rw [hsch]; exact hfin_lt i.1 i.2
        refine ⟨hsch_len, hsch_lt, ?_⟩
        have hnat_bnd : s * assignMakespan g K a ≤ (s + 3) * OPT := by
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin K))
            ⟨⟨0, hK⟩, Finset.mem_univ _⟩
            (fun j ↦ ∑ i ∈ Finset.univ.filter (fun v : Fin gs.length ↦ a v = j), g i)
          have hload_eq : ∑ i ∈ Finset.univ.filter (fun v : Fin gs.length ↦ a v = j), g i =
              (ptasGreedyLoop s K D gs largeAss gs.length).1.getD j.1 0 := by
            rw [hfin_load j.1 j.2]
            congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.2, true_or,
              a, ← hsch, hsch_lt i, ↓reduceDIte, Fin.ext_iff]
          have hss_bnd : s * (s * assignMakespan g K a) ≤ s * ((s + 3) * OPT) := by
            rw [assignMakespan_def, hj, hload_eq]
            have hb1 := hfin_bnd j.1 j.2
            have h1 : s * ((s + 1) * D) ≤ s * ((s + 3) * OPT) := by
              calc s * ((s + 1) * D) = (s + 1) * (s * D) := by ring
                _ ≤ (s + 1) * ((s + 1) * OPT) := Nat.mul_le_mul_left _ hsD_le
                _ = (s * s + 2 * s + 1) * OPT := by ring
                _ ≤ (s * s + 3 * s) * OPT := Nat.mul_le_mul_right _ (by omega)
                _ = s * ((s + 3) * OPT) := by ring
            have h2 : s * (s * OPT + D) ≤ s * ((s + 3) * OPT) := by
              calc s * (s * OPT + D) = s * s * OPT + s * D := by ring
                _ ≤ s * s * OPT + (s + 1) * OPT := Nat.add_le_add_left hsD_le _
                _ = (s * s + s + 1) * OPT := by ring
                _ ≤ (s * s + 3 * s) * OPT := Nat.mul_le_mul_right _ (by omega)
                _ = s * ((s + 3) * OPT) := by ring
            refine (Nat.mul_le_mul_left s hb1).trans ?_
            rcases le_total ((s + 1) * D) (s * OPT + D) with hm | hm
            · rwa [max_eq_right hm]
            · rwa [max_eq_left hm]
          exact Nat.le_of_mul_le_mul_left hss_bnd hs1
        have hreal : (s : ℝ) * (assignMakespan g K a : ℝ) ≤ ((s + 3 : ℕ) : ℝ) * (OPT : ℝ) := by
          exact_mod_cast hnat_bnd
        calc (assignMakespan g K a : ℝ)
            = ((s : ℝ) * (assignMakespan g K a : ℝ)) / (s : ℝ) := by field_simp
          _ ≤ (((s : ℝ) + 3) * (OPT : ℝ)) / (s : ℝ) := by
              refine (div_le_div_iff_of_pos_right hs_pos).mpr ?_
              simpa [Nat.cast_add] using hreal
          _ = (1 + 3 / (s : ℝ)) * (OPT : ℝ) := by field_simp

end PTASCorrectness

/-! ### Section 3: Proposition 2.6 (`prop:ptas`, PTAS Guarantee `eq:ptas`) -/

section PropositionPTAS

private lemma assignMakespan_perm {ι κ : Type*} [Fintype ι]
    [Fintype κ] (π : κ ≃ ι) (g : ι → ℕ) (K : ℕ) (a : ι → Fin K) :
    assignMakespan (g ∘ π) K (a ∘ π) = assignMakespan g K a := by
  simp only [assignMakespan_def]
  congr 1; ext j
  refine Finset.sum_bij (fun k _ ↦ π k) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ π.injective h)
    (fun i hi ↦ ⟨π.symm i, ?_, by simp⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢; exact hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hi ⊢; exact hi

private lemma makespan_perm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (π : κ ≃ ι) (g : ι → ℕ) {K : ℕ} (hK : 1 ≤ K) :
    makespan (g ∘ π) K = makespan g K := by
  rw [makespan_eq_sInf_assignMakespan _ hK, makespan_eq_sInf_assignMakespan _ hK]
  congr 1; ext m; constructor
  · rintro ⟨a, rfl⟩; refine ⟨a ∘ π.symm, ?_⟩
    simpa [Function.comp_def] using (assignMakespan_perm π g K (a ∘ π.symm)).symm
  · rintro ⟨a, rfl⟩; exact ⟨a ∘ π, assignMakespan_perm π g K a⟩

/-- **Proposition 2.6 (`prop:ptas`, Hochbaum--Shmoys PTAS eq. `eq:ptas`)**:
For every fixed `η > 0`, there is a deterministic polynomial-time scheduling algorithm
`alg : ℕ × List ℕ → List ℕ` (on binary `(K, gs)`) that, for every finite nonempty task family `T`
with globally direct quotient innovations (`iSupIndep (quotientInnovation T)`) and every advice
budget `K ≥ 1`, produces a partition `P_η` with `P_η.parts.card ≤ K` and
`partitionFrontier T P_η - c ≤ (1 + η) * (exactFrontier T K - c)`. -/
theorem prop_ptas {η : ℝ} (hη : 0 < η) :
    ∃ alg : ℕ × List ℕ → List ℕ,
      ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNatList)
        encodeBinaryNatList alg ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} {r : ι → ℕ}
        (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u))),
        iSupIndep (quotientInnovation T) → ∀ {K : ℕ} (hK : 1 ≤ K),
          let c := Module.finrank ℝ (commonCore T)
          let g := fun u ↦ Module.finrank ℝ (quotientInnovation T u)
          let e := Fintype.equivFin ι
          let gs := (List.finRange (Fintype.card ι)).map fun i ↦ g (e.symm i)
          let sch := alg (K, gs)
          let a : ι → Fin K := fun u ↦
            if h : sch.getD (e u).1 0 < K then ⟨sch.getD (e u).1 0, h⟩ else ⟨0, hK⟩
          let P_η := partitionOfAdvice a
          sch.length = Fintype.card ι ∧ (∀ i : Fin (Fintype.card ι), sch.getD i.1 0 < K) ∧
            P_η.parts.card ≤ K ∧
              ((partitionFrontier T P_η : ℝ) - c) ≤
                (1 + η) * ((exactFrontier T K : ℝ) - c) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / η)
  let s := max N 3
  have hs : 3 ≤ s := le_max_right _ _
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 1 ≤ s)
  have hs_eta : 3 / (s : ℝ) ≤ η := by
    have hN_le : (N : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_max_left N 3
    have h3s : 3 / η < (s : ℝ) := hN.trans_le hN_le
    have h3 : 3 < η * (s : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hη).mp h3s
    exact ((div_le_iff₀ hs_pos).mpr h3.le)
  refine ⟨fun p ↦ ptasScheduleList s p.1 p.2, computableInPolyTime_ptasScheduleList s hs, ?_⟩
  intro ι _ _ _ n r T hind K hK c g e gs sch a P_η
  have hlen_gs : gs.length = Fintype.card ι := by simp [gs]
  obtain ⟨hsch_len, hsch_lt, hbound⟩ := ptasScheduleList_length_and_bound hs hK gs
  let e_gs : Fin gs.length ≃ Fin (Fintype.card ι) := finCongr hlen_gs
  let π : Fin gs.length ≃ ι := e_gs.trans e.symm
  have hg_eq : (fun i : Fin gs.length ↦ gs[i.1]) = g ∘ π := by
    ext i
    simp only [gs, List.getElem_map, List.getElem_finRange, Function.comp_apply, π, e_gs,
      Equiv.trans_apply, finCongr_apply, Fin.cast_mk]
    rfl
  have ha_eq : (fun i : Fin gs.length ↦
      if h : sch.getD i.1 0 < K then ⟨sch.getD i.1 0, h⟩ else ⟨0, hK⟩) = a ∘ π := by
    ext i
    simp only [a, π, e_gs, Equiv.trans_apply, Equiv.apply_symm_apply, Function.comp_apply,
      finCongr_apply, Fin.val_cast]
  have hass_eq : assignMakespan (fun i : Fin gs.length ↦ gs[i.1]) K
      (fun i : Fin gs.length ↦ if h : sch.getD i.1 0 < K then ⟨sch.getD i.1 0, h⟩ else ⟨0, hK⟩) =
      assignMakespan g K a := by
    rw [hg_eq, ha_eq]; exact assignMakespan_perm π g K a
  have hmk_eq : makespan (fun i : Fin gs.length ↦ gs[i.1]) K = makespan g K := by
    rw [hg_eq]; exact makespan_perm π g hK
  refine ⟨hsch_len.trans hlen_gs, fun i ↦ hsch_lt (e_gs.symm i), card_partitionOfAdvice_le a, ?_⟩
  have hpart := partitionFrontier_partitionOfAdvice_eq T hind a
  have hce := exactFrontier_eq_commonCore_add_makespan_of_iSupIndep T hind hK
  have h_ptas_sub : (partitionFrontier T P_η : ℝ) - (c : ℝ) = (assignMakespan g K a : ℝ) := by
    rw [hpart, Nat.cast_add]; ring
  have h_opt_sub : (exactFrontier T K : ℝ) - (c : ℝ) = (makespan g K : ℝ) := by
    rw [hce, Nat.cast_add]; ring
  rw [h_ptas_sub, h_opt_sub, ← hass_eq, ← hmk_eq]
  refine hbound.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end PropositionPTAS

end Papers.arxiv_2609_21523
