module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, "A tight
   1/3-approximation algorithm and fully polynomial-time approximation schemes for the Colored
   Knapsack Problem", arXiv:2609.17713 (v1), https://arxiv.org/abs/2609.17713v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2609_17713.LPPrimalWalk
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

/-- Splits equal-reduced-profit ties `t` at rank `k`, producing `(minL, remL, mid, unused, swapFrom,
swapTo)` in $O(|t|)$ steps. -/
@[expose] def reconSplitSideTimed {α : Type*} (key : α → ℤ) (t : List α) (k : ℕ) :
    Timed (List α × List α × List α × List α × List α × List α) :=
  let r : ℕ := min k (t.length - k)
  (splitByRankTimed key t k).bind fun (minL, remL) ↦
  (splitByRankTimed key minL r).bind fun (swapFrom, stay) ↦
  (splitByRankTimed key remL (remL.length - r)).bind fun (pool, swapTo) ↦
  (listAppendTimed stay swapTo).bind fun mid ↦
  (listAppendTimed swapFrom pool).bind fun unused ↦
    Timed.pure (minL, remL, mid, unused, swapFrom, swapTo)

private lemma reconSplitSideTimed_len_le {α : Type*} (key : α → ℤ) (t : List α) (k : ℕ) :
    let s := (reconSplitSideTimed key t k).val
    s.1.length ≤ t.length ∧ s.2.1.length ≤ t.length ∧
      s.2.2.1.length ≤ t.length ∧ s.2.2.2.1.length ≤ t.length ∧
      s.2.2.2.2.1.length ≤ t.length ∧ s.2.2.2.2.2.length ≤ t.length := by
  dsimp only [reconSplitSideTimed]
  simp only [Timed.bind_val, Timed.pure_val]
  set r : ℕ := min k (t.length - k)
  set sp1 := (splitByRankTimed key t k).val
  set sp2 := (splitByRankTimed key sp1.1 r).val
  set sp3 := (splitByRankTimed key sp1.2 (sp1.2.length - r)).val
  have h1 := splitByRankTimed_len_sum key t k
  have h2 := splitByRankTimed_len_sum key sp1.1 r
  have h3 := splitByRankTimed_len_sum key sp1.2 (sp1.2.length - r)
  change sp1.1.length + sp1.2.length = t.length at h1
  change sp2.1.length + sp2.2.length = sp1.1.length at h2
  change sp3.1.length + sp3.2.length = sp1.2.length at h3
  rw [listAppendTimed_val, listAppendTimed_val, List.length_append, List.length_append]
  omega

private lemma reconSplitSideTimed_steps_le {α : Type*} (key : α → ℤ) (t : List α) (k : ℕ) :
    (reconSplitSideTimed key t k).steps ≤ 2012 * t.length + 17 := by
  dsimp only [reconSplitSideTimed]
  simp only [Timed.bind_steps, Timed.pure_steps]
  set r : ℕ := min k (t.length - k)
  set sp1 := (splitByRankTimed key t k).val
  set sp2 := (splitByRankTimed key sp1.1 r).val
  set sp3 := (splitByRankTimed key sp1.2 (sp1.2.length - r)).val
  have hs1 := splitByRankTimed_steps_le key t k
  have hs2 := splitByRankTimed_steps_le key sp1.1 r
  have hs3 := splitByRankTimed_steps_le key sp1.2 (sp1.2.length - r)
  have ha1 := listAppendTimed_steps_le sp2.2 sp3.2
  have ha2 := listAppendTimed_steps_le sp2.1 sp3.1
  have h1 := splitByRankTimed_len_sum key t k
  have h2 := splitByRankTimed_len_sum key sp1.1 r
  have h3 := splitByRankTimed_len_sum key sp1.2 (sp1.2.length - r)
  change sp1.1.length + sp1.2.length = t.length at h1
  change sp2.1.length + sp2.2.length = sp1.1.length at h2
  change sp3.1.length + sp3.2.length = sp1.2.length at h3
  omega

private lemma reconSplitSideTimed_spec {α : Type*} (key : α → ℤ)
    (t : List α) (k : ℕ) (ht_nd : t.Nodup) (hk : k ≤ t.length) :
    let s := (reconSplitSideTimed key t k).val
    let minL := s.1
    let remL := s.2.1
    let mid := s.2.2.1
    let unused := s.2.2.2.1
    let swapFrom := s.2.2.2.2.1
    let swapTo := s.2.2.2.2.2
    let r := min k (t.length - k)
    (minL ++ remL).Perm t ∧
    minL.length = k ∧
    (∀ a ∈ minL, ∀ b ∈ remL, key a ≤ key b) ∧
    (unused ++ mid).Perm t ∧
    mid.length = k ∧
    unused.length = t.length - k ∧
    (∀ a ∈ unused, ∀ b ∈ mid, key a ≤ key b) ∧
    swapFrom.length = r ∧
    swapTo.length = r ∧
    (∀ a ∈ swapFrom, a ∈ minL) ∧
    (∀ b ∈ swapTo, b ∈ remL) ∧
    (swapFrom ++ swapTo).Nodup ∧
    (∀ j (h1 : j < swapFrom.length) (h2 : j < swapTo.length),
      key (swapFrom[j]) ≤ key (swapTo[j])) ∧
    (minL.map key).sum + (swapTo.map key).sum - (swapFrom.map key).sum = (mid.map key).sum := by
  classical
  dsimp only [reconSplitSideTimed]
  simp only [Timed.bind_val, Timed.pure_val]
  set r : ℕ := min k (t.length - k)
  set sp1 := (splitByRankTimed key t k).val
  set minL := sp1.1
  set remL := sp1.2
  have hsp1 := splitByRankTimed_spec key t k hk
  have hrem_len : remL.length = t.length - k := by
    have hlen : minL.length + remL.length = t.length := by
      simpa [List.length_append] using hsp1.1.length_eq
    have hml : minL.length = k := hsp1.2.1
    omega
  have hr1 : r ≤ minL.length := by rw [hsp1.2.1]; exact min_le_left _ _
  have hr2 : remL.length - r ≤ remL.length := Nat.sub_le _ _
  set sp2 := (splitByRankTimed key minL r).val
  set swapFrom := sp2.1
  set stay := sp2.2
  have hsp2 := splitByRankTimed_spec key minL r hr1
  set sp3 := (splitByRankTimed key remL (remL.length - r)).val
  set pool := sp3.1
  set swapTo := sp3.2
  have hsp3 := splitByRankTimed_spec key remL (remL.length - r) hr2
  have hr_to : swapTo.length = r := by
    have hlen : pool.length + swapTo.length = remL.length := by
      simpa [List.length_append] using hsp3.1.length_eq
    have hpl : pool.length = remL.length - r := hsp3.2.1
    have : r ≤ remL.length := by rw [hrem_len]; exact min_le_right _ _
    omega
  set mid := (listAppendTimed stay swapTo).val
  set unused := (listAppendTimed swapFrom pool).val
  have hmid_eq : mid = stay ++ swapTo := listAppendTimed_val ..
  have hun_eq : unused = swapFrom ++ pool := listAppendTimed_val ..
  have hmid_perm : (unused ++ mid).Perm t := by
    rw [hun_eq, hmid_eq]
    have hp1 : (swapFrom ++ pool ++ (stay ++ swapTo)).Perm
        ((swapFrom ++ stay) ++ (pool ++ swapTo)) :=
      List.perm_iff_count.mpr fun x ↦ by simp only [List.count_append]; ring
    exact hp1.trans ((hsp2.1.append hsp3.1).trans hsp1.1)
  have hmid_len : mid.length = k := by
    have h1 : swapFrom.length + stay.length = minL.length := by
      simpa [List.length_append] using hsp2.1.length_eq
    have h2 : swapFrom.length = r := hsp2.2.1
    have h3 : minL.length = k := hsp1.2.1
    rw [hmid_eq, List.length_append, hr_to]; omega
  have hun_len : unused.length = t.length - k := by
    have hlen : unused.length + mid.length = t.length := by
      simpa [List.length_append] using hmid_perm.length_eq
    omega
  have hmid_ord : ∀ a ∈ unused, ∀ b ∈ mid, key a ≤ key b := by
    intro a ha b hb
    rw [hun_eq, List.mem_append] at ha
    rw [hmid_eq, List.mem_append] at hb
    rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
    · exact hsp2.2.2 a ha1 b hb1
    · exact hsp1.2.2 a (hsp2.1.mem_iff.mp (List.mem_append_left _ ha1))
        b (hsp3.1.mem_iff.mp (List.mem_append_right _ hb2))
    · exfalso
      have hne_pool : pool ≠ [] := List.ne_nil_of_mem ha2
      have hplen : 0 < pool.length := List.length_pos_of_ne_nil hne_pool
      have hr : r = k := by
        have hpl : pool.length = remL.length - r := hsp3.2.1; omega
      have hstay_mt : stay.length = 0 := by
        have h1 : swapFrom.length + stay.length = minL.length := by
          simpa [List.length_append] using hsp2.1.length_eq
        have hsf : swapFrom.length = r := hsp2.2.1
        have hml : minL.length = k := hsp1.2.1
        omega
      have : b ∈ ([] : List α) := List.eq_nil_of_length_eq_zero hstay_mt ▸ hb1
      simp at this
    · exact hsp3.2.2 a ha2 b hb2
  have hminrem_nd : (minL ++ remL).Nodup := hsp1.1.nodup_iff.mpr ht_nd
  have hmin_nd : minL.Nodup := (List.nodup_append.mp hminrem_nd).1
  have hrem_nd : remL.Nodup := (List.nodup_append.mp hminrem_nd).2.1
  have hsf_nd : swapFrom.Nodup := (List.nodup_append.mp (hsp2.1.nodup_iff.mpr hmin_nd)).1
  have hst_nd : swapTo.Nodup := (List.nodup_append.mp (hsp3.1.nodup_iff.mpr hrem_nd)).2.1
  have hsf_mem : ∀ a ∈ swapFrom, a ∈ minL := fun a ha ↦
    hsp2.1.mem_iff.mp (List.mem_append_left _ ha)
  have hst_mem : ∀ b ∈ swapTo, b ∈ remL := fun b hb ↦
    hsp3.1.mem_iff.mp (List.mem_append_right _ hb)
  have hnd_swap : (swapFrom ++ swapTo).Nodup :=
    List.nodup_append.mpr ⟨hsf_nd, hst_nd, fun a ha b hb h ↦
      (List.nodup_append.mp hminrem_nd).2.2 a (hsf_mem a ha) b (hst_mem b hb) h⟩
  have hord_swap : ∀ j (h1 : j < swapFrom.length) (h2 : j < swapTo.length),
      key (swapFrom[j]) ≤ key (swapTo[j]) := fun j h1 h2 ↦
    hsp1.2.2 _ (hsf_mem _ (List.getElem_mem h1)) _ (hst_mem _ (List.getElem_mem h2))
  have hsum_swap : (minL.map key).sum + (swapTo.map key).sum - (swapFrom.map key).sum =
      (mid.map key).sum := by
    have hp1 : ((swapFrom ++ stay).map key).sum = (minL.map key).sum := by
      simpa [List.map_append, List.sum_append] using (hsp2.1.map key).sum_eq
    have hp2 : (mid.map key).sum = (stay.map key).sum + (swapTo.map key).sum := by
      rw [hmid_eq, List.map_append, List.sum_append]
    rw [List.map_append, List.sum_append] at hp1
    omega
  exact ⟨hsp1.1, hsp1.2.1, hsp1.2.2, hmid_perm, hmid_len, hun_len, hmid_ord,
    hsp2.2.1, hr_to, hsf_mem, hst_mem, hnd_swap, hord_swap, hsum_swap⟩

/-- Computes base vector `xP` and weight sums `(wMin, wMid)` for `reconstructPrimal2DTimed`. -/
@[expose] def reconBaseTimed {n m : ℕ} (I : ColoredKnapsack n m)
    (pList minPos minNeg midPos midNeg : List (Fin n)) (wP : ℤ) :
    Timed (SizedArray ℚ n × ℤ × ℤ) :=
  (I.sumWeightListTimed minPos).bind fun wMinP ↦
  (I.sumWeightListTimed minNeg).bind fun wMinN ↦
  (I.sumWeightListTimed midPos).bind fun wMidP ↦
  (I.sumWeightListTimed midNeg).bind fun wMidN ↦
  (SizedArray.mkTimed n (0 : ℚ)).bind fun x0 ↦
  (setOnesTimed pList x0).bind fun xP ↦
    Timed.pure (xP, wP + wMinP + wMinN, wP + wMidP + wMidN)

private lemma reconBaseTimed_steps_le {n m : ℕ} (I : ColoredKnapsack n m)
    (pList minPos minNeg midPos midNeg : List (Fin n)) (wP : ℤ) :
    (I.reconBaseTimed pList minPos minNeg midPos midNeg wP).steps ≤
      2 * minPos.length + 2 * minNeg.length + 2 * midPos.length + 2 * midNeg.length +
        n + 2 * pList.length + 6 := by
  dsimp only [reconBaseTimed]
  simp only [Timed.bind_steps, Timed.pure_steps]
  have h1 := I.sumWeightListTimed_steps_le minPos
  have h2 := I.sumWeightListTimed_steps_le minNeg
  have h3 := I.sumWeightListTimed_steps_le midPos
  have h4 := I.sumWeightListTimed_steps_le midNeg
  have h5 := SizedArray.mkTimed_steps n (0 : ℚ)
  have h6 := setOnesTimed_steps_le pList (SizedArray.mkTimed n (0 : ℚ)).val
  linarith

private lemma reconBaseTimed_val {n m : ℕ} (I : ColoredKnapsack n m)
    (pList minPos minNeg midPos midNeg : List (Fin n)) (wP : ℤ) :
    (I.reconBaseTimed pList minPos minNeg midPos midNeg wP).val =
      ((setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val,
       wP + (minPos.map I.weight).sum + (minNeg.map I.weight).sum,
       wP + (midPos.map I.weight).sum + (midNeg.map I.weight).sum) := by
  dsimp only [reconBaseTimed]
  simp only [Timed.bind_val, Timed.pure_val, I.sumWeightListTimed_val]

/-- Deterministic $O(n)$ primal recovery from an optimal 2D dual point `(uStar, vStar)` for
$\mathrm{LP}_2^=(c^\ast)$. -/
@[expose] def reconstructPrimal2DTimed {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    (uStar vStar : ℚ) : Timed (SizedArray ℚ n) :=
  (stepRange 0 n 1 (I.reconScanStep cStar uStar vStar) ([], [], [], 0, 0)).bind fun sc ↦
    let pList := sc.1
    let tPos := sc.2.1
    let tNeg := sc.2.2.1
    let wP := sc.2.2.2.1
    let sP := sc.2.2.2.2
    let reqS : ℤ := 1 - sP
    let kPosMin : ℕ := reqS.toNat
    let kNegMin : ℕ := (-reqS).toNat
    let rPos : ℕ := min kPosMin (tPos.length - kPosMin)
    (reconSplitSideTimed I.weight tPos kPosMin).bind fun sidePos ↦
    (reconSplitSideTimed I.weight tNeg kNegMin).bind fun sideNeg ↦
    (I.reconBaseTimed pList sidePos.1 sideNeg.1 sidePos.2.2.1 sideNeg.2.2.1 wP).bind
      fun (xP, wMin, wMid) ↦
      if I.capacity ≤ wMin then
        (setOnesTimed sidePos.1 xP).bind fun x1 ↦ setOnesTimed sideNeg.1 x1
      else if I.capacity ≤ wMid then
        (setOnesTimed sidePos.1 xP).bind fun x1 ↦
        (setOnesTimed sideNeg.1 x1).bind fun xMin ↦
          if 0 < rPos then
            walkSwapTimed I.weight I.capacity sidePos.2.2.2.2.1 sidePos.2.2.2.2.2 wMin xMin
          else
            walkSwapTimed I.weight I.capacity sideNeg.2.2.2.2.1 sideNeg.2.2.2.2.2 wMin xMin
      else
        (setOnesTimed sidePos.2.2.1 xP).bind fun x1 ↦
        (setOnesTimed sideNeg.2.2.1 x1).bind fun xMid ↦
          let unusedPos := sidePos.2.2.2.1
          let unusedNeg := sideNeg.2.2.2.1
          let pairM := min unusedPos.length unusedNeg.length
          (splitByRankTimed I.weight unusedPos (unusedPos.length - pairM)).bind fun (_, addPos) ↦
          (splitByRankTimed I.weight unusedNeg (unusedNeg.length - pairM)).bind fun (_, addNeg) ↦
            walkPairTimed I.weight I.capacity addPos addNeg wMid xMid

theorem reconstructPrimal2DTimed_steps_le {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    (uStar vStar : ℚ) :
    (I.reconstructPrimal2DTimed cStar uStar vStar).steps ≤ 10000 * n + 100 := by
  unfold reconstructPrimal2DTimed
  simp only [Timed.bind_steps]
  set sc := (stepRange 0 n 1 (I.reconScanStep cStar uStar vStar) ([], [], [], 0, 0)).val
  have hsc_s := I.reconScan_steps_le cStar uStar vStar
  have hsc := I.reconScan_spec cStar uStar vStar
  dsimp only at hsc
  have hplen : sc.1.length ≤ n := by
    calc sc.1.length = sc.1.toFinset.card := (List.toFinset_card_of_nodup hsc.1).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  have htpos_len : sc.2.1.length ≤ n := by
    have hlen := hsc.2.2.2.2.1.length_eq
    change sc.2.1.length = _ at hlen
    have hflt := List.length_filter_le (fun i : Fin n ↦
      decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar)) (List.finRange n)
    simp only [List.length_finRange] at hflt
    omega
  have htneg_len : sc.2.2.1.length ≤ n := by
    have hlen := hsc.2.2.2.2.2.1.length_eq
    change sc.2.2.1.length = _ at hlen
    have hflt := List.length_filter_le (fun i : Fin n ↦
      decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar)) (List.finRange n)
    simp only [List.length_finRange] at hflt
    omega
  set kPosMin := (1 - sc.2.2.2.2).toNat
  set kNegMin := (-(1 - sc.2.2.2.2)).toNat
  set sidePos := (reconSplitSideTimed I.weight sc.2.1 kPosMin).val
  set sideNeg := (reconSplitSideTimed I.weight sc.2.2.1 kNegMin).val
  have hsPos := reconSplitSideTimed_steps_le I.weight sc.2.1 kPosMin
  have hsNeg := reconSplitSideTimed_steps_le I.weight sc.2.2.1 kNegMin
  have hlPos := reconSplitSideTimed_len_le I.weight sc.2.1 kPosMin
  have hlNeg := reconSplitSideTimed_len_le I.weight sc.2.2.1 kNegMin
  set base := (I.reconBaseTimed sc.1 sidePos.1 sideNeg.1 sidePos.2.2.1 sideNeg.2.2.1 sc.2.2.2.1).val
  have hsBase := I.reconBaseTimed_steps_le sc.1 sidePos.1 sideNeg.1 sidePos.2.2.1
    sideNeg.2.2.1 sc.2.2.2.1
  have hpre :
      (stepRange 0 n 1 (I.reconScanStep cStar uStar vStar) ([], [], [], 0, 0)).steps +
        ((reconSplitSideTimed I.weight sc.2.1 kPosMin).steps +
          ((reconSplitSideTimed I.weight sc.2.2.1 kNegMin).steps +
            (I.reconBaseTimed sc.1 sidePos.1 sideNeg.1 sidePos.2.2.1
              sideNeg.2.2.1 sc.2.2.2.1).steps)) ≤ 4037 * n + 40 := by
    linarith [hsc_s, hsPos, hsNeg, hsBase, hplen, htpos_len, htneg_len,
      hlPos.1, hlPos.2.2.1, hlNeg.1, hlNeg.2.2.1]
  split_ifs
  · simp only [Timed.bind_steps]
    have h1 := setOnesTimed_steps_le sidePos.1 base.1
    have h2 := setOnesTimed_steps_le sideNeg.1 (setOnesTimed sidePos.1 base.1).val
    linarith [hpre, h1, h2, hlPos.1, hlNeg.1, htpos_len, htneg_len]
  · simp only [Timed.bind_steps]
    have h1 := setOnesTimed_steps_le sidePos.1 base.1
    have h2 := setOnesTimed_steps_le sideNeg.1 (setOnesTimed sidePos.1 base.1).val
    have h3 := walkSwapTimed_steps_le I.weight I.capacity sidePos.2.2.2.2.1 sidePos.2.2.2.2.2
      base.2.1 (setOnesTimed sideNeg.1 (setOnesTimed sidePos.1 base.1).val).val
    linarith [hpre, h1, h2, h3, hlPos.1, hlPos.2.2.2.2.1, hlNeg.1, htpos_len, htneg_len]
  · simp only [Timed.bind_steps]
    have h1 := setOnesTimed_steps_le sidePos.1 base.1
    have h2 := setOnesTimed_steps_le sideNeg.1 (setOnesTimed sidePos.1 base.1).val
    have h3 := walkSwapTimed_steps_le I.weight I.capacity sideNeg.2.2.2.2.1 sideNeg.2.2.2.2.2
      base.2.1 (setOnesTimed sideNeg.1 (setOnesTimed sidePos.1 base.1).val).val
    linarith [hpre, h1, h2, h3, hlPos.1, hlNeg.1, hlNeg.2.2.2.2.1, htpos_len, htneg_len]
  · simp only [Timed.bind_steps]
    have h1 := setOnesTimed_steps_le sidePos.2.2.1 base.1
    have h2 := setOnesTimed_steps_le sideNeg.2.2.1 (setOnesTimed sidePos.2.2.1 base.1).val
    set pairM := min sidePos.2.2.2.1.length sideNeg.2.2.2.1.length
    have h3 := splitByRankTimed_steps_le I.weight sidePos.2.2.2.1
      (sidePos.2.2.2.1.length - pairM)
    have h4 := splitByRankTimed_steps_le I.weight sideNeg.2.2.2.1
      (sideNeg.2.2.2.1.length - pairM)
    have h5 := walkPairTimed_steps_le I.weight I.capacity
      (splitByRankTimed I.weight sidePos.2.2.2.1 (sidePos.2.2.2.1.length - pairM)).val.2
      (splitByRankTimed I.weight sideNeg.2.2.2.1 (sideNeg.2.2.2.1.length - pairM)).val.2
      base.2.2 (setOnesTimed sideNeg.2.2.1 (setOnesTimed sidePos.2.2.1 base.1).val).val
    have h6 := (splitByRankTimed_len_le I.weight sidePos.2.2.2.1
      (sidePos.2.2.2.1.length - pairM)).2
    linarith [hpre, h1, h2, h3, h4, h5, h6, hlPos.2.2.1, hlPos.2.2.2.1,
      hlNeg.2.2.1, hlNeg.2.2.2.1, htpos_len, htneg_len]

private lemma list_sum_weight_eq_finset {n m : ℕ} (I : ColoredKnapsack n m) :
    ∀ l : List (Fin n), l.Nodup →
      (∑ i ∈ l.toFinset, I.weight i) = (l.map I.weight).sum
  | [], _ => by simp
  | x :: xs, hnd => by
      have h := List.nodup_cons.mp hnd
      have hx : x ∉ xs.toFinset := by simpa using h.1
      rw [List.toFinset_cons, Finset.sum_insert hx, List.map_cons, List.sum_cons,
        list_sum_weight_eq_finset I xs h.2]

private lemma list_sum_slack_eq_finset {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m) :
    ∀ l : List (Fin n), l.Nodup →
      (∑ i ∈ l.toFinset, (if I.color i = cStar then (1 : ℤ) else -1)) =
        (l.map (fun i ↦ if I.color i = cStar then (1 : ℤ) else -1)).sum
  | [], _ => by simp
  | x :: xs, hnd => by
      have h := List.nodup_cons.mp hnd
      have hx : x ∉ xs.toFinset := by simpa using h.1
      rw [List.toFinset_cons, Finset.sum_insert hx, List.map_cons, List.sum_cons,
        list_sum_slack_eq_finset I cStar xs h.2]

private lemma setOnes_triple_spec {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    (uStar vStar : ℚ) (pList lPos lNeg : List (Fin n))
    (_hp_nd : pList.Nodup) (hlp_nd : lPos.Nodup) (hln_nd : lNeg.Nodup)
    (hp_mem : ∀ i : Fin n, i ∈ pList ↔ 0 < I.dualReducedProfit cStar uStar vStar i)
    (hlp_mem : ∀ i ∈ lPos, I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar)
    (hln_mem : ∀ i ∈ lNeg, I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar) :
    let xvec := (setOnesTimed lNeg (setOnesTimed lPos
      (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val
    let xℝ : Fin n → ℝ := fun i ↦ (xvec.get i.val i.isLt : ℝ)
    (∀ i : Fin n, xvec.get i.val i.isLt =
      if i ∈ pList ∨ i ∈ lPos ∨ i ∈ lNeg then (1 : ℚ) else 0) ∧
    (∀ i : Fin n, 0 ≤ xvec.get i.val i.isLt ∧ xvec.get i.val i.isLt ≤ 1) ∧
    (∀ i : Fin n, xvec.get i.val i.isLt = 0 ∨ xvec.get i.val i.isLt = 1) ∧
    I.lpWeight xℝ =
      ((∑ i ∈ pList.toFinset, I.weight i + (lPos.map I.weight).sum +
        (lNeg.map I.weight).sum : ℤ) : ℝ) ∧
    I.lpColorSlack xℝ cStar =
      (((∑ i ∈ pList.toFinset, (if I.color i = cStar then (1 : ℤ) else -1)) +
        (lPos.length : ℤ) - (lNeg.length : ℤ) : ℤ) : ℝ) := by
  dsimp only
  have hget : ∀ i : Fin n,
      ((setOnesTimed lNeg (setOnesTimed lPos
        (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val.get i.val i.isLt) =
      if i ∈ pList ∨ i ∈ lPos ∨ i ∈ lNeg then (1 : ℚ) else 0 := fun i ↦ by
    rw [setOnesTimed_spec, setOnesTimed_spec, setOnesTimed_spec, SizedArray.get_mkTimed]
    by_cases h1 : i ∈ lNeg <;> by_cases h2 : i ∈ lPos <;> by_cases h3 : i ∈ pList <;>
      simp [h1, h2, h3]
  have hdisj_plp : Disjoint pList.toFinset lPos.toFinset := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have hd1 := (hp_mem i).mp (List.mem_toFinset.mp h1)
    have hd2 := (hlp_mem i (List.mem_toFinset.mp h2)).1
    linarith
  have hdisj_pln : Disjoint pList.toFinset lNeg.toFinset := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have hd1 := (hp_mem i).mp (List.mem_toFinset.mp h1)
    have hd2 := (hln_mem i (List.mem_toFinset.mp h2)).1
    linarith
  have hdisj_lpn : Disjoint lPos.toFinset lNeg.toFinset := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (hln_mem i (List.mem_toFinset.mp h2)).2 (hlp_mem i (List.mem_toFinset.mp h1)).2
  set xvec := (setOnesTimed lNeg (setOnesTimed lPos
    (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val
  have hbnd : ∀ i : Fin n, 0 ≤ xvec.get i.val i.isLt ∧ xvec.get i.val i.isLt ≤ 1 := fun i ↦ by
    rw [hget i]; split_ifs <;> norm_num
  have hint : ∀ i : Fin n, xvec.get i.val i.isLt = 0 ∨ xvec.get i.val i.isLt = 1 := fun i ↦ by
    rw [hget i]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hset : (pList.toFinset ∪ lPos.toFinset ∪ lNeg.toFinset) =
      Finset.univ.filter fun i : Fin n ↦ i ∈ pList ∨ i ∈ lPos ∨ i ∈ lNeg := by
    ext i; simp
  have hw_eq : I.lpWeight (fun i ↦ (xvec.get i.val i.isLt : ℝ)) =
      ((∑ i ∈ pList.toFinset, I.weight i + (lPos.map I.weight).sum +
        (lNeg.map I.weight).sum : ℤ) : ℝ) := by
    rw [lpWeight_def]
    simp_rw [hget, apply_ite (fun q : ℚ ↦ (q : ℝ)), Rat.cast_one, Rat.cast_zero,
      mul_ite, mul_one, mul_zero, ← Finset.sum_filter, ← hset]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_pln, hdisj_lpn⟩),
      Finset.sum_union hdisj_plp, ← list_sum_weight_eq_finset I lPos hlp_nd,
      ← list_sum_weight_eq_finset I lNeg hln_nd]
    push_cast; rfl
  have hc_eq : I.lpColorSlack (fun i ↦ (xvec.get i.val i.isLt : ℝ)) cStar =
      (((∑ i ∈ pList.toFinset, (if I.color i = cStar then (1 : ℤ) else -1)) +
        (lPos.length : ℤ) - (lNeg.length : ℤ) : ℤ) : ℝ) := by
    rw [lpColorSlack_eq_sum_ite]
    simp_rw [hget, apply_ite (fun q : ℚ ↦ (q : ℝ)), Rat.cast_one, Rat.cast_zero,
      mul_ite, mul_one, mul_zero, ← Finset.sum_filter, ← hset]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_pln, hdisj_lpn⟩),
      Finset.sum_union hdisj_plp]
    have hslp : (∑ i ∈ lPos.toFinset, (if I.color i = cStar then (1 : ℝ) else -1)) =
        (lPos.length : ℝ) := by
      calc ∑ i ∈ lPos.toFinset, (if I.color i = cStar then (1 : ℝ) else -1)
          = ∑ _i ∈ lPos.toFinset, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
              simp [(hlp_mem i (List.mem_toFinset.mp hi)).2]
        _ = (lPos.toFinset.card : ℝ) := by simp
        _ = (lPos.length : ℝ) := by rw [List.toFinset_card_of_nodup hlp_nd]
    have hsln : (∑ i ∈ lNeg.toFinset, (if I.color i = cStar then (1 : ℝ) else -1)) =
        -(lNeg.length : ℝ) := by
      calc ∑ i ∈ lNeg.toFinset, (if I.color i = cStar then (1 : ℝ) else -1)
          = ∑ _i ∈ lNeg.toFinset, (-1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
              simp [(hln_mem i (List.mem_toFinset.mp hi)).2]
        _ = -(lNeg.toFinset.card : ℝ) := by simp
        _ = -(lNeg.length : ℝ) := by rw [List.toFinset_card_of_nodup hln_nd]
    rw [hslp, hsln]
    push_cast
    have : ∀ x : ℤ, ((x : ℚ) : ℝ) = (x : ℝ) := fun _ ↦ by norm_cast
    simp [Finset.sum_ite]; ring
  exact ⟨hget, hbnd, hint, hw_eq, hc_eq⟩

private theorem reconPair_branch {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    {uStar vStar : ℚ} (hu : 0 ≤ uStar) (hv : 0 ≤ vStar)
    (hmin : ∀ u v : ℚ, 0 ≤ u → I.dualObj2D cStar uStar vStar ≤ I.dualObj2D cStar u v)
    (pList tPos tNeg midPos unusedPos midNeg unusedNeg : List (Fin n))
    {wP sP : ℤ} {kPosMin kNegMin : ℕ}
    (hp_nd : pList.Nodup) (htp_nd : tPos.Nodup) (htn_nd : tNeg.Nodup)
    (hp_mem : ∀ i : Fin n, i ∈ pList ↔ 0 < I.dualReducedProfit cStar uStar vStar i)
    (htp_perm : tPos.Perm ((List.finRange n).filter fun i ↦
      decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar)))
    (htn_perm : tNeg.Perm ((List.finRange n).filter fun i ↦
      decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar)))
    (hmidPos_nd : midPos.Nodup) (hunPos_nd : unusedPos.Nodup)
    (hmidNeg_nd : midNeg.Nodup) (hunNeg_nd : unusedNeg.Nodup)
    (hmidPos_perm : (unusedPos ++ midPos).Perm tPos)
    (hmidNeg_perm : (unusedNeg ++ midNeg).Perm tNeg)
    (hmidPos_mem : ∀ i ∈ midPos,
      I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar)
    (hmidNeg_mem : ∀ i ∈ midNeg,
      I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar)
    (hunPos_mem : ∀ i ∈ unusedPos,
      I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar)
    (hunNeg_mem : ∀ i ∈ unusedNeg,
      I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar)
    (hmidPos_ord : ∀ a ∈ unusedPos, ∀ b ∈ midPos, I.weight a ≤ I.weight b)
    (hmidNeg_ord : ∀ a ∈ unusedNeg, ∀ b ∈ midNeg, I.weight a ≤ I.weight b)
    (hwP_eq : wP = ∑ i ∈ pList.toFinset, I.weight i)
    (hsP_eq : sP = ∑ i ∈ pList.toFinset, (if I.color i = cStar then (1 : ℤ) else -1))
    (hmidPos_len : midPos.length = kPosMin) (hmidNeg_len : midNeg.length = kNegMin)
    (hk_bal : sP + (kPosMin : ℤ) - (kNegMin : ℤ) = 1)
    (hwMid_lt : wP + (midPos.map I.weight).sum + (midNeg.map I.weight).sum < I.capacity) :
    let xMid := (setOnesTimed midNeg (setOnesTimed midPos
      (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val
    let wMid := wP + (midPos.map I.weight).sum + (midNeg.map I.weight).sum
    let pairM := min unusedPos.length unusedNeg.length
    let addPos := (splitByRankTimed I.weight unusedPos (unusedPos.length - pairM)).val.2
    let addNeg := (splitByRankTimed I.weight unusedNeg (unusedNeg.length - pairM)).val.2
    let res := (walkPairTimed I.weight I.capacity addPos addNeg wMid xMid).val
    let resℝ : Fin n → ℝ := fun i ↦ (res.get i.val i.isLt : ℝ)
    I.IsOptimalLPSolution resℝ ∧ I.IsBasicLPFeasible resℝ := by
  dsimp only
  have hp_toFinset : pList.toFinset =
      Finset.univ.filter fun i : Fin n ↦ 0 < I.dualReducedProfit cStar uStar vStar i := by
    ext i; simp [hp_mem]
  have hmid3 := setOnes_triple_spec I cStar uStar vStar pList midPos midNeg hp_nd hmidPos_nd
    hmidNeg_nd hp_mem hmidPos_mem hmidNeg_mem
  dsimp only at hmid3
  set xMid := (setOnesTimed midNeg (setOnesTimed midPos
    (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val
  set wMid : ℤ := wP + (midPos.map I.weight).sum + (midNeg.map I.weight).sum
  have hxMid_w : (wMid : ℝ) = I.lpWeight (fun i ↦ (xMid.get i.val i.isLt : ℝ)) := by
    rw [hmid3.2.2.2.1, ← hwP_eq]
  have hxMid_c : I.lpColorSlack (fun i ↦ (xMid.get i.val i.isLt : ℝ)) cStar = 1 := by
    rw [hmid3.2.2.2.2, ← hsP_eq, hmidPos_len, hmidNeg_len]; exact_mod_cast hk_bal
  set pairM := min unusedPos.length unusedNeg.length
  have hkp_le : unusedPos.length - pairM ≤ unusedPos.length := Nat.sub_le _ _
  have hkn_le : unusedNeg.length - pairM ≤ unusedNeg.length := Nat.sub_le _ _
  set sp7 := (splitByRankTimed I.weight unusedPos (unusedPos.length - pairM)).val
  set remPosLeft := sp7.1
  set addPos := sp7.2
  have hsp7 := splitByRankTimed_spec I.weight unusedPos (unusedPos.length - pairM) hkp_le
  set sp8 := (splitByRankTimed I.weight unusedNeg (unusedNeg.length - pairM)).val
  set remNegLeft := sp8.1
  set addNeg := sp8.2
  have hsp8 := splitByRankTimed_spec I.weight unusedNeg (unusedNeg.length - pairM) hkn_le
  have haddPos_len : addPos.length = pairM := by
    have hlen : remPosLeft.length + addPos.length = unusedPos.length := by
      simpa [List.length_append] using hsp7.1.length_eq
    have hrl : remPosLeft.length = unusedPos.length - pairM := hsp7.2.1
    have : pairM ≤ unusedPos.length := min_le_left _ _
    omega
  have haddNeg_len : addNeg.length = pairM := by
    have hlen : remNegLeft.length + addNeg.length = unusedNeg.length := by
      simpa [List.length_append] using hsp8.1.length_eq
    have hrl : remNegLeft.length = unusedNeg.length - pairM := hsp8.2.1
    have : pairM ≤ unusedNeg.length := min_le_right _ _
    omega
  have hlen_cd : addPos.length = addNeg.length := by rw [haddPos_len, haddNeg_len]
  have haddPos_nd : addPos.Nodup :=
    (List.nodup_append.mp (hsp7.1.nodup_iff.mpr hunPos_nd)).2.1
  have haddNeg_nd : addNeg.Nodup :=
    (List.nodup_append.mp (hsp8.1.nodup_iff.mpr hunNeg_nd)).2.1
  have haddPos_mem : ∀ c ∈ addPos, c ∈ unusedPos := fun c hc ↦
    hsp7.1.mem_iff.mp (List.mem_append_right _ hc)
  have haddNeg_mem : ∀ d ∈ addNeg, d ∈ unusedNeg := fun d hd ↦
    hsp8.1.mem_iff.mp (List.mem_append_right _ hd)
  have hnd_cd : (addPos ++ addNeg).Nodup :=
    List.nodup_append.mpr ⟨haddPos_nd, haddNeg_nd, fun c hc d hd h ↦ by
      have hc1 := (hunPos_mem c (haddPos_mem c hc)).2
      have hd1 := (hunNeg_mem d (haddNeg_mem d hd)).2
      exact hd1 (h ▸ hc1)⟩
  have hcs_p : ∀ c ∈ addPos, xMid.get c.val c.isLt = 0 ∧
      I.dualReducedProfit cStar uStar vStar c = 0 ∧ I.color c = cStar := fun c hc ↦ by
    have hcu := haddPos_mem c hc
    have hcm := hunPos_mem c hcu
    have h1 : c ∉ pList := fun h ↦ absurd ((hp_mem c).mp h) (by linarith [hcm.1])
    have h2 : c ∉ midPos := fun h ↦
      (List.nodup_append.mp (hmidPos_perm.nodup_iff.mpr htp_nd)).2.2 c hcu c h rfl
    have h3' : c ∉ midNeg := fun h ↦ (hmidNeg_mem c h).2 hcm.2
    exact ⟨by rw [hmid3.1 c]; simp [h1, h2, h3'], hcm⟩
  have hds_p : ∀ d ∈ addNeg, xMid.get d.val d.isLt = 0 ∧
      I.dualReducedProfit cStar uStar vStar d = 0 ∧ I.color d ≠ cStar := fun d hd ↦ by
    have hdu := haddNeg_mem d hd
    have hdm := hunNeg_mem d hdu
    have h1 : d ∉ pList := fun h ↦ absurd ((hp_mem d).mp h) (by linarith [hdm.1])
    have h2 : d ∉ midPos := fun h ↦ hdm.2 (hmidPos_mem d h).2
    have h3' : d ∉ midNeg := fun h ↦
      (List.nodup_append.mp (hmidNeg_perm.nodup_iff.mpr htn_nd)).2.2 d hdu d h rfl
    exact ⟨by rw [hmid3.1 d]; simp [h1, h2, h3'], hdm⟩
  have hwp := walkPairTimed_spec I cStar uStar vStar addPos addNeg wMid xMid
    hlen_cd hnd_cd hcs_p hds_p hmid3.2.1 hmid3.2.2.1 hxMid_w hxMid_c hwMid_lt
  dsimp only at hwp
  have hu_tight : 0 < uStar →
      I.lpWeight (fun i ↦ ((walkPairTimed I.weight I.capacity addPos addNeg wMid xMid).val.get
        i.val i.isLt : ℝ)) = (I.capacity : ℝ) := fun hu_pos ↦ by
    have hcap_le_max : I.capacity ≤ wMid + (addPos.map I.weight).sum +
        (addNeg.map I.weight).sum := by
      set maxPos := addPos ++ midPos
      set maxNeg := addNeg ++ midNeg
      have hmp_perm : (remPosLeft ++ maxPos).Perm ((List.finRange n).filter fun i ↦
          decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar)) := by
        have h1 : (remPosLeft ++ (addPos ++ midPos)).Perm ((remPosLeft ++ addPos) ++ midPos) :=
          List.Perm.of_eq (List.append_assoc remPosLeft addPos midPos).symm
        exact h1.trans (((hsp7.1.append_right midPos).trans hmidPos_perm).trans htp_perm)
      have hmn_perm : (remNegLeft ++ maxNeg).Perm ((List.finRange n).filter fun i ↦
          decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar)) := by
        have h1 : (remNegLeft ++ (addNeg ++ midNeg)).Perm ((remNegLeft ++ addNeg) ++ midNeg) :=
          List.Perm.of_eq (List.append_assoc remNegLeft addNeg midNeg).symm
        exact h1.trans (((hsp8.1.append_right midNeg).trans hmidNeg_perm).trans htn_perm)
      have hmp_ord : ∀ a ∈ remPosLeft, ∀ b ∈ maxPos, I.weight a ≤ I.weight b := by
        intro a ha b hb
        rw [List.mem_append] at hb
        rcases hb with hb1 | hb2
        · exact hsp7.2.2 a ha b hb1
        · exact hmidPos_ord a (hsp7.1.mem_iff.mp (List.mem_append_left _ ha)) b hb2
      have hmn_ord : ∀ a ∈ remNegLeft, ∀ b ∈ maxNeg, I.weight a ≤ I.weight b := by
        intro a ha b hb
        rw [List.mem_append] at hb
        rcases hb with hb1 | hb2
        · exact hsp8.2.2 a ha b hb1
        · exact hmidNeg_ord a (hsp8.1.mem_iff.mp (List.mem_append_left _ ha)) b hb2
      have hbal : (∑ i ∈ Finset.univ.filter
            (fun i : Fin n ↦ 0 < I.dualReducedProfit cStar uStar vStar i),
            (if I.color i = cStar then (1 : ℤ) else -1)) +
          (maxPos.length : ℤ) - (maxNeg.length : ℤ) = 1 := by
        rw [← hp_toFinset, ← hsP_eq]
        simp only [maxPos, maxNeg, List.length_append, haddPos_len, haddNeg_len,
          hmidPos_len, hmidNeg_len]
        omega
      have hfull : remPosLeft = [] ∨ remNegLeft = [] := by
        rcases le_total unusedPos.length unusedNeg.length with hle | hle
        · left
          have hpm : pairM = unusedPos.length := min_eq_left hle
          have hrl : remPosLeft.length = unusedPos.length - pairM := hsp7.2.1
          exact List.eq_nil_of_length_eq_zero (by omega)
        · right
          have hpm : pairM = unusedNeg.length := min_eq_right hle
          have hrl : remNegLeft.length = unusedNeg.length - pairM := hsp8.2.1
          exact List.eq_nil_of_length_eq_zero (by omega)
      have hcap_m := I.dual_maxSol_cap_le_of_uStar_pos cStar hu_pos hmin
        maxPos maxNeg remPosLeft remNegLeft hmp_perm hmn_perm hmp_ord hmn_ord hbal hfull
      rw [← hp_toFinset, ← hwP_eq] at hcap_m
      simp only [maxPos, maxNeg, List.map_append, List.sum_append] at hcap_m
      omega
    exact hwp.2.2.1 hcap_le_max
  have hopt : I.IsOptimalLPSolution _ :=
    I.dual2D_complementary_slackness cStar hu hv hwp.1 hwp.2.1 hwp.2.2.2.2.1 hu_tight
      (fun i hdi ↦ by
        have hni : i ∉ addPos ++ addNeg := fun hm ↦ by
          have := hwp.2.2.2.2.2.2.1 i hm; linarith
        rw [hwp.2.2.2.2.2.1 i hni]
        have him : i ∈ pList := (hp_mem i).mpr hdi
        exact_mod_cast (by rw [hmid3.1 i]; simp [him] : xMid.get i.val i.isLt = 1))
      (fun i hdi ↦ by
        have hni : i ∉ addPos ++ addNeg := fun hm ↦ by
          have := hwp.2.2.2.2.2.2.1 i hm; linarith
        rw [hwp.2.2.2.2.2.1 i hni]
        have h1 : i ∉ pList := fun h ↦ absurd ((hp_mem i).mp h) (by linarith)
        have h2 : i ∉ midPos := fun h ↦ absurd (hmidPos_mem i h).1 (by linarith)
        have h3' : i ∉ midNeg := fun h ↦ absurd (hmidNeg_mem i h).1 (by linarith)
        exact_mod_cast (by rw [hmid3.1 i]; simp [h1, h2, h3'] : xMid.get i.val i.isLt = 0))
  refine ⟨hopt, ?_⟩
  rcases hwp.2.2.2.2.2.2.2 with hmt | ⟨a, b, hab, hF, hdet⟩
  · exact I.isBasicLPFeasible_of_card_frac_le_one hopt.1
      (by rw [hmt, Finset.card_empty]; exact zero_le_one)
      (fun hc1 ↦ by rw [hmt, Finset.card_empty] at hc1; omega)
  · have hcap_ab : I.lpWeight (fun i ↦
        ((walkPairTimed I.weight I.capacity addPos addNeg wMid xMid).val.get
          i.val i.isLt : ℝ)) = (I.capacity : ℝ) := by
      by_contra hne
      have hlt : wMid + (addPos.map I.weight).sum + (addNeg.map I.weight).sum < I.capacity :=
        lt_of_not_ge fun hge ↦ hne (hwp.2.2.1 hge)
      have := hwp.2.2.2.1 hlt
      rw [hF] at this
      exact (Finset.insert_ne_empty a {b} : ({a, b} : Finset (Fin n)) ≠ ∅) this
    refine I.isBasicLPFeasible_of_two_frac hopt.1 hab hF hcap_ab hwp.2.2.2.2.1 ?_
    intro heq; apply hdet
    have hb' : (I.dualSlackSign cStar b : ℝ) = if I.color b = cStar then (1 : ℝ) else -1 := by
      change ((if I.color b = cStar then (1 : ℚ) else -1 : ℚ) : ℝ) = _
      by_cases hc : I.color b = cStar <;> simp [hc]
    have ha' : (I.dualSlackSign cStar a : ℝ) = if I.color a = cStar then (1 : ℝ) else -1 := by
      change ((if I.color a = cStar then (1 : ℚ) else -1 : ℚ) : ℝ) = _
      by_cases hc : I.color a = cStar <;> simp [hc]
    rw [ha', hb']; exact heq

private theorem reconEqCap_branch {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    {uStar vStar : ℚ} (hu : 0 ≤ uStar) (hv : 0 ≤ vStar)
    (pList minPos minNeg : List (Fin n)) {wP sP : ℤ}
    (hp_nd : pList.Nodup) (hminPos_nd : minPos.Nodup) (hminNeg_nd : minNeg.Nodup)
    (hp_mem : ∀ i : Fin n, i ∈ pList ↔ 0 < I.dualReducedProfit cStar uStar vStar i)
    (hminPos_mem : ∀ i ∈ minPos,
      I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar)
    (hminNeg_mem : ∀ i ∈ minNeg,
      I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar)
    (hwP_eq : wP = ∑ i ∈ pList.toFinset, I.weight i)
    (hsP_eq : sP = ∑ i ∈ pList.toFinset, (if I.color i = cStar then (1 : ℤ) else -1))
    (hk_bal : sP + (minPos.length : ℤ) - (minNeg.length : ℤ) = 1)
    (hw_eq_cap : wP + (minPos.map I.weight).sum + (minNeg.map I.weight).sum = I.capacity) :
    let x := (setOnesTimed minNeg (setOnesTimed minPos
      (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val
    let xℝ : Fin n → ℝ := fun i ↦ (x.get i.val i.isLt : ℝ)
    I.IsOptimalLPSolution xℝ ∧ I.IsBasicLPFeasible xℝ := by
  dsimp only
  have h3 := setOnes_triple_spec I cStar uStar vStar pList minPos minNeg hp_nd hminPos_nd
    hminNeg_nd hp_mem hminPos_mem hminNeg_mem
  dsimp only at h3
  have hw_r : I.lpWeight (fun i ↦ (((setOnesTimed minNeg (setOnesTimed minPos
      (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val.get
      i.val i.isLt : ℚ) : ℝ)) = (I.capacity : ℝ) := by
    rw [h3.2.2.2.1, ← hwP_eq]; exact_mod_cast hw_eq_cap
  have hc_r : I.lpColorSlack (fun i ↦ (((setOnesTimed minNeg (setOnesTimed minPos
      (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val.get
      i.val i.isLt : ℚ) : ℝ)) cStar = 1 := by
    rw [h3.2.2.2.2, ← hsP_eq]; exact_mod_cast hk_bal
  have hopt : I.IsOptimalLPSolution _ :=
    I.dual2D_complementary_slackness cStar hu hv
      (fun i ↦ ⟨by exact_mod_cast (h3.2.1 i).1, by exact_mod_cast (h3.2.1 i).2⟩)
      (le_of_eq hw_r) hc_r (fun _ ↦ hw_r)
      (fun i hdi ↦ by
        have him : i ∈ pList := (hp_mem i).mpr hdi
        simp [h3.1 i, him])
      (fun i hdi ↦ by
        have h1 : i ∉ pList := fun h ↦ absurd ((hp_mem i).mp h) (by linarith)
        have h2 : i ∉ minPos := fun h ↦ absurd (hminPos_mem i h).1 (by linarith)
        have h3' : i ∉ minNeg := fun h ↦ absurd (hminNeg_mem i h).1 (by linarith)
        simp [h3.1 i, h1, h2, h3'])
  have hmt_f : (Finset.univ.filter fun i : Fin n ↦
      0 < ((setOnesTimed minNeg (setOnesTimed minPos
        (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val.get
        i.val i.isLt : ℝ) ∧
      ((setOnesTimed minNeg (setOnesTimed minPos
        (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val.get
        i.val i.isLt : ℝ) < 1) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and, not_lt]
    intro hpos
    rcases h3.2.2.1 i with h0 | h1
    · have h0' : (((setOnesTimed minNeg (setOnesTimed minPos
          (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val.get
          i.val i.isLt : ℚ) : ℝ) = 0 := by exact_mod_cast h0
      linarith
    · exact le_of_eq (by
        exact_mod_cast h1.symm : (1 : ℝ) = (((setOnesTimed minNeg (setOnesTimed minPos
          (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val.get
          i.val i.isLt : ℚ) : ℝ))
  exact ⟨hopt, I.isBasicLPFeasible_of_card_frac_le_one hopt.1
    (by rw [hmt_f, Finset.card_empty]; exact zero_le_one)
    (fun hc1 ↦ by rw [hmt_f, Finset.card_empty] at hc1; omega)⟩

private theorem reconSwap_branch {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    {uStar vStar : ℚ} (hu : 0 ≤ uStar) (hv : 0 ≤ vStar)
    (pList lPos lNeg swapFrom swapTo : List (Fin n)) {wP sP : ℤ}
    (hp_nd : pList.Nodup) (hlp_nd : lPos.Nodup) (hln_nd : lNeg.Nodup)
    (hp_mem : ∀ i : Fin n, i ∈ pList ↔ 0 < I.dualReducedProfit cStar uStar vStar i)
    (hlp_mem : ∀ i ∈ lPos, I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar)
    (hln_mem : ∀ i ∈ lNeg, I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar)
    (hwP_eq : wP = ∑ i ∈ pList.toFinset, I.weight i)
    (hsP_eq : sP = ∑ i ∈ pList.toFinset, (if I.color i = cStar then (1 : ℤ) else -1))
    (hk_bal : sP + (lPos.length : ℤ) - (lNeg.length : ℤ) = 1)
    (hlen_ab : swapFrom.length = swapTo.length)
    (hnd_ab : (swapFrom ++ swapTo).Nodup)
    (has_p : ∀ a ∈ swapFrom,
      ((setOnesTimed lNeg (setOnesTimed lPos
        (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val.get
        a.val a.isLt) = 1 ∧ I.dualReducedProfit cStar uStar vStar a = 0)
    (hbs_p : ∀ b ∈ swapTo,
      ((setOnesTimed lNeg (setOnesTimed lPos
        (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val.get
        b.val b.isLt) = 0 ∧ I.dualReducedProfit cStar uStar vStar b = 0)
    (hcol_ab : ((∀ a ∈ swapFrom, I.color a = cStar) ∧ (∀ b ∈ swapTo, I.color b = cStar)) ∨
      ((∀ a ∈ swapFrom, I.color a ≠ cStar) ∧ (∀ b ∈ swapTo, I.color b ≠ cStar)))
    (hord_ab : ∀ j (h1 : j < swapFrom.length) (h2 : j < swapTo.length),
      I.weight (swapFrom[j]) ≤ I.weight (swapTo[j]))
    (hwMin_lt : wP + (lPos.map I.weight).sum + (lNeg.map I.weight).sum < I.capacity)
    (hcap_ab : I.capacity ≤ wP + (lPos.map I.weight).sum + (lNeg.map I.weight).sum +
      ((swapTo.map I.weight).sum - (swapFrom.map I.weight).sum)) :
    let xMin := (setOnesTimed lNeg (setOnesTimed lPos
      (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val
    let wMin := wP + (lPos.map I.weight).sum + (lNeg.map I.weight).sum
    let res := (walkSwapTimed I.weight I.capacity swapFrom swapTo wMin xMin).val
    let resℝ : Fin n → ℝ := fun i ↦ (res.get i.val i.isLt : ℝ)
    I.IsOptimalLPSolution resℝ ∧ I.IsBasicLPFeasible resℝ := by
  dsimp only
  have h3 := setOnes_triple_spec I cStar uStar vStar pList lPos lNeg hp_nd hlp_nd
    hln_nd hp_mem hlp_mem hln_mem
  dsimp only at h3
  set xMin := (setOnesTimed lNeg (setOnesTimed lPos
    (setOnesTimed pList (SizedArray.mkTimed n (0 : ℚ)).val).val).val).val
  set wMin : ℤ := wP + (lPos.map I.weight).sum + (lNeg.map I.weight).sum
  have hxMin_w : (wMin : ℝ) = I.lpWeight (fun i ↦ (xMin.get i.val i.isLt : ℝ)) := by
    rw [h3.2.2.2.1, ← hwP_eq]
  have hxMin_c : I.lpColorSlack (fun i ↦ (xMin.get i.val i.isLt : ℝ)) cStar = 1 := by
    rw [h3.2.2.2.2, ← hsP_eq]; exact_mod_cast hk_bal
  have hws := walkSwapTimed_spec I cStar uStar vStar swapFrom swapTo wMin xMin
    hlen_ab hnd_ab has_p hbs_p hcol_ab hord_ab h3.2.1 h3.2.2.1 hxMin_w hxMin_c
    hwMin_lt hcap_ab
  dsimp only at hws
  have hopt : I.IsOptimalLPSolution _ :=
    I.dual2D_complementary_slackness cStar hu hv hws.1 (le_of_eq hws.2.1) hws.2.2.1
      (fun _ ↦ hws.2.1)
      (fun i hdi ↦ by
        have hni : i ∉ swapFrom ++ swapTo := fun hm ↦ by
          have := hws.2.2.2.2.1 i hm; linarith
        rw [hws.2.2.2.1 i hni]
        have him : i ∈ pList := (hp_mem i).mpr hdi
        exact_mod_cast (by rw [h3.1 i]; simp [him] : xMin.get i.val i.isLt = 1))
      (fun i hdi ↦ by
        have hni : i ∉ swapFrom ++ swapTo := fun hm ↦ by
          have := hws.2.2.2.2.1 i hm; linarith
        rw [hws.2.2.2.1 i hni]
        have h1 : i ∉ pList := fun h ↦ absurd ((hp_mem i).mp h) (by linarith)
        have h2 : i ∉ lPos := fun h ↦ absurd (hlp_mem i h).1 (by linarith)
        have h3' : i ∉ lNeg := fun h ↦ absurd (hln_mem i h).1 (by linarith)
        exact_mod_cast (by rw [h3.1 i]; simp [h1, h2, h3'] : xMin.get i.val i.isLt = 0))
  refine ⟨hopt, ?_⟩
  rcases hws.2.2.2.2.2 with hmt | ⟨a, b, hab, hF, hdet⟩
  · exact I.isBasicLPFeasible_of_card_frac_le_one hopt.1
      (by rw [hmt, Finset.card_empty]; exact zero_le_one)
      (fun hc1 ↦ by rw [hmt, Finset.card_empty] at hc1; omega)
  · refine I.isBasicLPFeasible_of_two_frac hopt.1 hab hF hws.2.1 hws.2.2.1 ?_
    intro heq; apply hdet
    have hb' : (I.dualSlackSign cStar b : ℝ) = if I.color b = cStar then (1 : ℝ) else -1 := by
      change ((if I.color b = cStar then (1 : ℚ) else -1 : ℚ) : ℝ) = _
      by_cases hc : I.color b = cStar <;> simp [hc]
    have ha' : (I.dualSlackSign cStar a : ℝ) = if I.color a = cStar then (1 : ℝ) else -1 := by
      change ((if I.color a = cStar then (1 : ℚ) else -1 : ℚ) : ℝ) = _
      by_cases hc : I.color a = cStar <;> simp [hc]
    rw [ha', hb']; exact heq

/-- Correctness of `reconstructPrimal2DTimed`: when `(uStar, vStar)` minimizes `I.dualObj2D cStar`
over `0 ≤ u` with `0 ≤ vStar`, `reconstructPrimal2DTimed` outputs an optimal basic feasible
solution to $\mathrm{LP_{Col}}$. -/
theorem reconstructPrimal2DTimed_spec {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    {uStar vStar : ℚ} (hu : 0 ≤ uStar) (hv : 0 ≤ vStar)
    (hmin : ∀ u v : ℚ, 0 ≤ u → I.dualObj2D cStar uStar vStar ≤ I.dualObj2D cStar u v) :
    let x := (I.reconstructPrimal2DTimed cStar uStar vStar).val
    let xℝ : Fin n → ℝ := fun i ↦ (x.get i.val i.isLt : ℝ)
    I.IsOptimalLPSolution xℝ ∧ I.IsBasicLPFeasible xℝ := by
  dsimp only
  unfold reconstructPrimal2DTimed
  simp only [Timed.bind_val]
  have hsc := I.reconScan_spec cStar uStar vStar
  dsimp only at hsc
  set sc := (stepRange 0 n 1 (I.reconScanStep cStar uStar vStar) ([], [], [], 0, 0)).val
  set pList := sc.1
  set tPos := sc.2.1
  set tNeg := sc.2.2.1
  set wP := sc.2.2.2.1
  set sP := sc.2.2.2.2
  have hp_nd : pList.Nodup := hsc.1
  have htp_nd : tPos.Nodup := hsc.2.1
  have htn_nd : tNeg.Nodup := hsc.2.2.1
  have hp_mem : ∀ i : Fin n, i ∈ pList ↔ 0 < I.dualReducedProfit cStar uStar vStar i := hsc.2.2.2.1
  have htp_perm := hsc.2.2.2.2.1
  have htn_perm := hsc.2.2.2.2.2.1
  have hp_toFinset : pList.toFinset =
      Finset.univ.filter fun i : Fin n ↦ 0 < I.dualReducedProfit cStar uStar vStar i := by
    ext i; simp [hp_mem]
  have hwP_eq : wP = ∑ i ∈ pList.toFinset, I.weight i := by rw [hp_toFinset, hsc.2.2.2.2.2.2.1]
  have hsP_eq : sP = ∑ i ∈ pList.toFinset, (if I.color i = cStar then (1 : ℤ) else -1) := by
    rw [hp_toFinset, hsc.2.2.2.2.2.2.2]
  have htp_mem : ∀ i ∈ tPos, I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar :=
    fun i hi ↦ by simpa using (List.mem_filter.mp (htp_perm.mem_iff.mp hi)).2
  have htn_mem : ∀ i ∈ tNeg, I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar :=
    fun i hi ↦ by simpa using (List.mem_filter.mp (htn_perm.mem_iff.mp hi)).2
  have hreq := I.dual_reqS_bounds cStar hu hmin
  dsimp only at hreq
  have htp_card : tPos.length = (Finset.univ.filter fun i : Fin n ↦
      I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar).card := by
    rw [← List.toFinset_card_of_nodup htp_nd]; congr 1; ext i
    simp [htp_perm.mem_iff]
  have htn_card : tNeg.length = (Finset.univ.filter fun i : Fin n ↦
      I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar).card := by
    rw [← List.toFinset_card_of_nodup htn_nd]; congr 1; ext i
    simp [htn_perm.mem_iff]
  set reqS : ℤ := 1 - sP
  set kPosMin : ℕ := reqS.toNat
  set kNegMin : ℕ := (-reqS).toNat
  have hkPos_le : kPosMin ≤ tPos.length := by rw [htp_card]; omega
  have hkNeg_le : kNegMin ≤ tNeg.length := by rw [htn_card]; omega
  have hk_bal : sP + (kPosMin : ℤ) - (kNegMin : ℤ) = 1 := by omega
  have hk_disj : kPosMin = 0 ∨ kNegMin = 0 := by omega
  set sidePos := (reconSplitSideTimed I.weight tPos kPosMin).val
  set minPos := sidePos.1
  set remPos := sidePos.2.1
  set midPos := sidePos.2.2.1
  set unusedPos := sidePos.2.2.2.1
  set swapFromPos := sidePos.2.2.2.2.1
  set swapToPos := sidePos.2.2.2.2.2
  have hsPos := reconSplitSideTimed_spec I.weight tPos kPosMin htp_nd hkPos_le
  dsimp only at hsPos
  rw [show (reconSplitSideTimed I.weight tPos kPosMin).val =
    (minPos, remPos, midPos, unusedPos, swapFromPos, swapToPos) from rfl] at hsPos
  dsimp only at hsPos
  set sideNeg := (reconSplitSideTimed I.weight tNeg kNegMin).val
  set minNeg := sideNeg.1
  set remNeg := sideNeg.2.1
  set midNeg := sideNeg.2.2.1
  set unusedNeg := sideNeg.2.2.2.1
  set swapFromNeg := sideNeg.2.2.2.2.1
  set swapToNeg := sideNeg.2.2.2.2.2
  have hsNeg := reconSplitSideTimed_spec I.weight tNeg kNegMin htn_nd hkNeg_le
  dsimp only at hsNeg
  rw [show (reconSplitSideTimed I.weight tNeg kNegMin).val =
    (minNeg, remNeg, midNeg, unusedNeg, swapFromNeg, swapToNeg) from rfl] at hsNeg
  dsimp only at hsNeg
  have hminPos_mem : ∀ i ∈ minPos,
      I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar :=
    fun i hi ↦ htp_mem i (hsPos.1.mem_iff.mp (List.mem_append_left _ hi))
  have hminNeg_mem : ∀ i ∈ minNeg,
      I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar :=
    fun i hi ↦ htn_mem i (hsNeg.1.mem_iff.mp (List.mem_append_left _ hi))
  have hminrem_pos_nd : (minPos ++ remPos).Nodup := hsPos.1.nodup_iff.mpr htp_nd
  have hminrem_neg_nd : (minNeg ++ remNeg).Nodup := hsNeg.1.nodup_iff.mpr htn_nd
  have hminPos_nd : minPos.Nodup := (List.nodup_append.mp hminrem_pos_nd).1
  have hminNeg_nd : minNeg.Nodup := (List.nodup_append.mp hminrem_neg_nd).1
  have hwMin_le_cap : wP + (minPos.map I.weight).sum + (minNeg.map I.weight).sum ≤ I.capacity := by
    rw [hwP_eq, hp_toFinset]
    apply I.dual_minSol_weight_le cStar hu hmin minPos minNeg remPos remNeg
      (hsPos.1.trans htp_perm) (hsNeg.1.trans htn_perm) hsPos.2.2.1 hsNeg.2.2.1
    · rw [← hp_toFinset, ← hsP_eq, hsPos.2.1, hsNeg.2.1]; exact hk_bal
    · rcases hk_disj with h0 | h0
      · exact Or.inl (List.eq_nil_of_length_eq_zero (hsPos.2.1.trans h0))
      · exact Or.inr (List.eq_nil_of_length_eq_zero (hsNeg.2.1.trans h0))
  set rPos : ℕ := min kPosMin (tPos.length - kPosMin)
  set rNeg : ℕ := min kNegMin (tNeg.length - kNegMin)
  have hmidPos_nd : midPos.Nodup :=
    (List.nodup_append.mp (hsPos.2.2.2.1.nodup_iff.mpr htp_nd)).2.1
  have hunPos_nd : unusedPos.Nodup :=
    (List.nodup_append.mp (hsPos.2.2.2.1.nodup_iff.mpr htp_nd)).1
  have hmidNeg_nd : midNeg.Nodup :=
    (List.nodup_append.mp (hsNeg.2.2.2.1.nodup_iff.mpr htn_nd)).2.1
  have hunNeg_nd : unusedNeg.Nodup :=
    (List.nodup_append.mp (hsNeg.2.2.2.1.nodup_iff.mpr htn_nd)).1
  rw [I.reconBaseTimed_val]
  dsimp only
  set wMin : ℤ := wP + (minPos.map I.weight).sum + (minNeg.map I.weight).sum
  set wMid : ℤ := wP + (midPos.map I.weight).sum + (midNeg.map I.weight).sum
  by_cases hbwMin : I.capacity ≤ wMin
  · simp only [hbwMin, ↓reduceIte, Timed.bind_val]
    have hw_eq_cap : wMin = I.capacity := le_antisymm hwMin_le_cap hbwMin
    have hk_bal' : sP + (minPos.length : ℤ) - (minNeg.length : ℤ) = 1 := by
      rw [hsPos.2.1, hsNeg.2.1]; exact hk_bal
    exact I.reconEqCap_branch cStar hu hv pList minPos minNeg hp_nd hminPos_nd hminNeg_nd
      hp_mem hminPos_mem hminNeg_mem hwP_eq hsP_eq hk_bal' hw_eq_cap
  · have hwMin_lt : wMin < I.capacity := lt_of_not_ge hbwMin
    by_cases hbwMid : I.capacity ≤ wMid
    · simp only [hbwMin, ↓reduceIte, hbwMid, Timed.bind_val]
      have hk_bal' : sP + (minPos.length : ℤ) - (minNeg.length : ℤ) = 1 := by
        rw [hsPos.2.1, hsNeg.2.1]; exact hk_bal
      have h3 := setOnes_triple_spec I cStar uStar vStar pList minPos minNeg hp_nd hminPos_nd
        hminNeg_nd hp_mem hminPos_mem hminNeg_mem
      dsimp only at h3
      have hswap_sum_pos : (minPos.map I.weight).sum + (swapToPos.map I.weight).sum -
          (swapFromPos.map I.weight).sum = (midPos.map I.weight).sum :=
        hsPos.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hswap_sum_neg : (minNeg.map I.weight).sum + (swapToNeg.map I.weight).sum -
          (swapFromNeg.map I.weight).sum = (midNeg.map I.weight).sum :=
        hsNeg.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hsfPos_mem := hsPos.2.2.2.2.2.2.2.2.2.1
      have hstPos_mem := hsPos.2.2.2.2.2.2.2.2.2.2.1
      have hsfNeg_mem := hsNeg.2.2.2.2.2.2.2.2.2.1
      have hstNeg_mem := hsNeg.2.2.2.2.2.2.2.2.2.2.1
      by_cases hrpos_pos : 0 < rPos
      · simp only [hrpos_pos, ↓reduceIte]
        have hrneg_eq0 : rNeg = 0 := by
          rcases hk_disj with h0 | h0 <;> simp [rPos, rNeg, h0] at hrpos_pos ⊢
        have hmidNeg_eq_minNeg : (midNeg.map I.weight).sum = (minNeg.map I.weight).sum := by
          have h1 := List.eq_nil_of_length_eq_zero
            (hsNeg.2.2.2.2.2.2.2.1.trans hrneg_eq0)
          have h2 := List.eq_nil_of_length_eq_zero
            (hsNeg.2.2.2.2.2.2.2.2.1.trans hrneg_eq0)
          rw [h1, h2] at hswap_sum_neg; simp at hswap_sum_neg; omega
        exact I.reconSwap_branch cStar hu hv pList minPos minNeg swapFromPos swapToPos hp_nd
          hminPos_nd hminNeg_nd hp_mem hminPos_mem hminNeg_mem hwP_eq hsP_eq hk_bal'
          (hsPos.2.2.2.2.2.2.2.1.trans hsPos.2.2.2.2.2.2.2.2.1.symm)
          hsPos.2.2.2.2.2.2.2.2.2.2.2.1
          (fun a ha ↦ ⟨by rw [h3.1 a]; simp [hsfPos_mem a ha],
            (hminPos_mem a (hsfPos_mem a ha)).1⟩)
          (fun b' hb' ↦ by
            have hbr := hstPos_mem b' hb'
            have hbm := htp_mem b' (hsPos.1.mem_iff.mp (List.mem_append_right _ hbr))
            have h1 : b' ∉ pList := fun h ↦ absurd ((hp_mem b').mp h) (by linarith [hbm.1])
            have h2 : b' ∉ minPos := fun h ↦
              (List.nodup_append.mp hminrem_pos_nd).2.2 b' h b' hbr rfl
            have h3' : b' ∉ minNeg := fun h ↦ (hminNeg_mem b' h).2 hbm.2
            exact ⟨by rw [h3.1 b']; simp [h1, h2, h3'], hbm.1⟩)
          (Or.inl ⟨fun a ha ↦ (hminPos_mem a (hsfPos_mem a ha)).2,
            fun b' hb' ↦ (htp_mem b' (hsPos.1.mem_iff.mp (List.mem_append_right _
              (hstPos_mem b' hb')))).2⟩)
          hsPos.2.2.2.2.2.2.2.2.2.2.2.2.1
          hwMin_lt (by linarith [hbwMid, hmidNeg_eq_minNeg, hswap_sum_pos])
      · simp only [hrpos_pos, ↓reduceIte]
        have hrpos_eq0 : rPos = 0 := Nat.eq_zero_of_not_pos hrpos_pos
        have hmidPos_eq_minPos : (midPos.map I.weight).sum = (minPos.map I.weight).sum := by
          have h1 := List.eq_nil_of_length_eq_zero
            (hsPos.2.2.2.2.2.2.2.1.trans hrpos_eq0)
          have h2 := List.eq_nil_of_length_eq_zero
            (hsPos.2.2.2.2.2.2.2.2.1.trans hrpos_eq0)
          rw [h1, h2] at hswap_sum_pos; simp at hswap_sum_pos; omega
        exact I.reconSwap_branch cStar hu hv pList minPos minNeg swapFromNeg swapToNeg hp_nd
          hminPos_nd hminNeg_nd hp_mem hminPos_mem hminNeg_mem hwP_eq hsP_eq hk_bal'
          (hsNeg.2.2.2.2.2.2.2.1.trans hsNeg.2.2.2.2.2.2.2.2.1.symm)
          hsNeg.2.2.2.2.2.2.2.2.2.2.2.1
          (fun a ha ↦ ⟨by rw [h3.1 a]; simp [hsfNeg_mem a ha],
            (hminNeg_mem a (hsfNeg_mem a ha)).1⟩)
          (fun b' hb' ↦ by
            have hbr := hstNeg_mem b' hb'
            have hbm := htn_mem b' (hsNeg.1.mem_iff.mp (List.mem_append_right _ hbr))
            have h1 : b' ∉ pList := fun h ↦ absurd ((hp_mem b').mp h) (by linarith [hbm.1])
            have h2 : b' ∉ minPos := fun h ↦ hbm.2 (hminPos_mem b' h).2
            have h3' : b' ∉ minNeg := fun h ↦
              (List.nodup_append.mp hminrem_neg_nd).2.2 b' h b' hbr rfl
            exact ⟨by rw [h3.1 b']; simp [h1, h2, h3'], hbm.1⟩)
          (Or.inr ⟨fun a ha ↦ (hminNeg_mem a (hsfNeg_mem a ha)).2,
            fun b' hb' ↦ (htn_mem b' (hsNeg.1.mem_iff.mp (List.mem_append_right _
              (hstNeg_mem b' hb')))).2⟩)
          hsNeg.2.2.2.2.2.2.2.2.2.2.2.2.1
          hwMin_lt (by linarith [hbwMid, hmidPos_eq_minPos, hswap_sum_neg])
    · have hwMid_lt : wMid < I.capacity := lt_of_not_ge hbwMid
      simp only [hbwMin, ↓reduceIte, hbwMid, Timed.bind_val]
      have hmidPos_mem : ∀ i ∈ midPos,
          I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar := fun i hi ↦
        htp_mem i (hsPos.2.2.2.1.mem_iff.mp (List.mem_append_right _ hi))
      have hmidNeg_mem : ∀ i ∈ midNeg,
          I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar := fun i hi ↦
        htn_mem i (hsNeg.2.2.2.1.mem_iff.mp (List.mem_append_right _ hi))
      have hunPos_mem : ∀ i ∈ unusedPos,
          I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar := fun i hi ↦
        htp_mem i (hsPos.2.2.2.1.mem_iff.mp (List.mem_append_left _ hi))
      have hunNeg_mem : ∀ i ∈ unusedNeg,
          I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar := fun i hi ↦
        htn_mem i (hsNeg.2.2.2.1.mem_iff.mp (List.mem_append_left _ hi))
      exact I.reconPair_branch cStar hu hv hmin pList tPos tNeg midPos unusedPos midNeg unusedNeg
        hp_nd htp_nd htn_nd hp_mem htp_perm htn_perm hmidPos_nd hunPos_nd hmidNeg_nd hunNeg_nd
        hsPos.2.2.2.1 hsNeg.2.2.2.1 hmidPos_mem hmidNeg_mem hunPos_mem hunNeg_mem
        hsPos.2.2.2.2.2.2.1 hsNeg.2.2.2.2.2.2.1 hwP_eq hsP_eq hsPos.2.2.2.2.1
        hsNeg.2.2.2.2.1 hk_bal hwMid_lt

/-- Complete deterministic $O(n)$ computable LP solver for $\mathrm{LP_{Col}}$ (Theorem 3.1,
`manuscript.tex:427-428, 451-566`), independent of the number of colors `m`. It solves the 1D
knapsack LP in $O(n)$ via `solveKPLPTimed`, checks all color constraints in $O(n)$ via
`weightedBoyerMooreTimed`, and when a unique critical color `cStar` violates its constraint,
solves the 2D Lagrangian dual $\mathrm{LP}_2^=(c^\ast)$ in $O(n)$ via `solveDual2DTimed` and
reconstructs an optimal basic primal solution in $O(n)$ via `reconstructPrimal2DTimed`. -/
@[expose] def lpSolveTimed {n m : ℕ} (I : ColoredKnapsack n m) : Timed (SizedArray ℚ n) :=
  I.solveKPLPTimed.bind fun (xKP, _) ↦
    (I.weightedBoyerMooreTimed xKP).bind fun bm ↦
      match bm with
      | none => Timed.pure xKP |>.tick 1
      | some cStar =>
          (I.solveDual2DTimed cStar).bind fun (uStar, vStar) ↦
            I.reconstructPrimal2DTimed cStar uStar vStar

/-- Linear upper bound on the number of elementary steps of `I.lpSolveTimed`, independent of `m`. -/
theorem lpSolveTimed_steps_le {n m : ℕ} (I : ColoredKnapsack n m) :
    I.lpSolveTimed.steps ≤ 1700012030 * n + 1700000123 := by
  unfold lpSolveTimed
  have hkp_spec := I.solveKPLPTimed_spec
  dsimp only at hkp_spec
  set kp := I.solveKPLPTimed.val
  set xKP := kp.1
  have hkps := I.solveKPLPTimed_steps_le
  have hbms := I.weightedBoyerMooreTimed_steps_le xKP
  have hbm_spec := I.weightedBoyerMooreTimed_spec xKP (fun i ↦ by
    have h0 := (hkp_spec.2.1 i).1
    exact_mod_cast h0)
  dsimp only at hbm_spec
  simp only [Timed.bind_steps]
  dsimp only [kp, xKP] at hbms hbm_spec ⊢
  cases hbm : (I.weightedBoyerMooreTimed I.solveKPLPTimed.val.1).val with
  | none =>
      dsimp only
      simp only [Timed.tick_steps, Timed.pure_steps]
      omega
  | some cStar =>
      dsimp only
      have hc_gt := hbm_spec.1 cStar hbm
      have hbdd := I.dual_bounded_of_colorSlack_gt_one
        (fun i ↦ ⟨by exact_mod_cast (hkp_spec.2.1 i).1, by exact_mod_cast (hkp_spec.2.1 i).2⟩)
        hkp_spec.2.2.1 hc_gt
      have h2d := I.solveDual2DTimed_steps_le cStar hbdd
      set uv := (I.solveDual2DTimed cStar).val
      have hrec := I.reconstructPrimal2DTimed_steps_le cStar uv.1 uv.2
      dsimp only [uv] at hrec
      simp only [Timed.bind_steps]
      omega

/-- Asymptotic $O(n)$ complexity of `I.lpSolveTimed` via `Cslib.CostIsBigO`, independent of `m`. -/
theorem lpSolveTimed_costIsBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun n : ℕ ↦ (n : ℝ))
      (fun p : Σ n m : ℕ, ColoredKnapsack n m ↦ p.1)
      (fun p : Σ n m : ℕ, ColoredKnapsack n m ↦ p.2.2.lpSolveTimed.steps) :=
  Cslib.CostIsBigO.of_le_add_mul 1700000123 1700012030 fun p ↦
    p.2.2.lpSolveTimed_steps_le.trans_eq (Nat.add_comm _ _)

private lemma lpSolveTimed_val_none {n m : ℕ} (I : ColoredKnapsack n m)
    (hbm : (I.weightedBoyerMooreTimed I.solveKPLPTimed.val.1).val = none) :
    I.lpSolveTimed.val = I.solveKPLPTimed.val.1 := by
  unfold lpSolveTimed
  rw [Timed.bind_val]
  dsimp only
  rw [Timed.bind_val, hbm]
  rfl

private lemma lpSolveTimed_val_some {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    (hbm : (I.weightedBoyerMooreTimed I.solveKPLPTimed.val.1).val = some cStar) :
    I.lpSolveTimed.val = (I.reconstructPrimal2DTimed cStar
      (I.solveDual2DTimed cStar).val.1 (I.solveDual2DTimed cStar).val.2).val := by
  unfold lpSolveTimed
  rw [Timed.bind_val]
  dsimp only
  rw [Timed.bind_val, hbm]
  rfl

/-- Exact optimality and basic feasibility of `I.lpSolveTimed` for $\mathrm{LP_{Col}}$. -/
theorem lpSolveTimed_spec {n m : ℕ} (I : ColoredKnapsack n m) :
    let x := I.lpSolveTimed.val
    let xℝ : Fin n → ℝ := fun i ↦ (x.get i.val i.isLt : ℝ)
    I.IsOptimalLPSolution xℝ ∧ I.IsBasicLPFeasible xℝ := by
  dsimp only
  have hkp := I.solveKPLPTimed_spec
  dsimp only at hkp
  have hbm_spec := I.weightedBoyerMooreTimed_spec I.solveKPLPTimed.val.1 (fun i ↦ by
    have h0 := (hkp.2.1 i).1
    exact_mod_cast h0)
  dsimp only at hbm_spec
  rcases hbm_eq : (I.weightedBoyerMooreTimed I.solveKPLPTimed.val.1).val with _ | cStar
  · rw [I.lpSolveTimed_val_none hbm_eq]
    have hc_le : ∀ c : Fin m,
        I.lpColorSlack (fun i ↦ (I.solveKPLPTimed.val.1.get i.val i.isLt : ℝ)) c ≤ 1 :=
      fun c ↦ by
        by_contra hgt
        have hlt := lt_of_not_ge hgt
        have := hbm_spec.2 c hlt
        rw [hbm_eq] at this
        contradiction
    have hfeas : I.IsLPFeasible (fun i ↦ (I.solveKPLPTimed.val.1.get i.val i.isLt : ℝ)) :=
      ⟨hkp.2.1, hkp.2.2.1, hc_le⟩
    have hopt : I.IsOptimalLPSolution
        (fun i ↦ (I.solveKPLPTimed.val.1.get i.val i.isLt : ℝ)) :=
      ⟨hfeas, fun y hy ↦ hkp.2.2.2.2.2.2.2 y hy.1 hy.2.1⟩
    have hbasic : I.IsBasicLPFeasible
        (fun i ↦ (I.solveKPLPTimed.val.1.get i.val i.isLt : ℝ)) :=
      I.isBasicLPFeasible_of_card_frac_le_one hfeas hkp.2.2.2.2.2.2.1
        I.solveKPLPTimed_frac_one_tight
    exact ⟨hopt, hbasic⟩
  · rw [I.lpSolveTimed_val_some cStar hbm_eq]
    have hc_gt := hbm_spec.1 cStar hbm_eq
    have hbdd := I.dual_bounded_of_colorSlack_gt_one
      (fun i ↦ ⟨by exact_mod_cast (hkp.2.1 i).1, by exact_mod_cast (hkp.2.1 i).2⟩)
      hkp.2.2.1 hc_gt
    have h2d := I.solveDual2DTimed_spec cStar hbdd
    dsimp only at h2d
    have hv_nonneg : 0 ≤ (I.solveDual2DTimed cStar).val.2 := I.vStar_nonneg_of_opt hkp.1
      (fun i ↦ ⟨by exact_mod_cast (hkp.2.1 i).1, by exact_mod_cast (hkp.2.1 i).2⟩)
      hkp.2.2.1 hkp.2.2.2.1 hkp.2.2.2.2.1 hkp.2.2.2.2.2.1 hc_gt h2d.1 h2d.2
    exact I.reconstructPrimal2DTimed_spec cStar h2d.1 hv_nonneg h2d.2

end ColoredKnapsack

end Papers.arxiv_2609_17713
