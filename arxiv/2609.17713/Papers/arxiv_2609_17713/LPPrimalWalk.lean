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


public import Papers.arxiv_2609_17713.Dual2DSubgrad

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

theorem dualSlackSign_mul_sum_eq {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    (x : Fin n → ℝ) :
    (∑ i : Fin n, (I.dualSlackSign cStar i : ℝ) * x i) = I.lpColorSlack x cStar := by
  rw [lpColorSlack_eq_sum_ite]
  apply Finset.sum_congr rfl
  intro i _
  rw [I.dualSlackSign_def]; split_ifs <;> simp

theorem lpColorSlack_le_one_of_cStar_eq_one {n m : ℕ} (I : ColoredKnapsack n m)
    {x : Fin n → ℝ} {cStar : Fin m} (hx : ∀ i : Fin n, 0 ≤ x i)
    (hc : I.lpColorSlack x cStar = 1) :
    ∀ c : Fin m, I.lpColorSlack x c ≤ 1 := by
  intro c
  by_cases hcc : c = cStar
  · rw [hcc, hc]
  · rw [lpColorSlack_def]
    have hdisj : I.colorClass c ⊆ Finset.univ \ I.colorClass cStar := by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, I.mem_colorClass_iff] at hi ⊢
      exact fun h ↦ hcc (hi.symm.trans h)
    have hsup : I.colorClass cStar ⊆ Finset.univ \ I.colorClass c := by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, I.mem_colorClass_iff] at hi ⊢
      exact fun h ↦ hcc (h.symm.trans hi)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hdisj (fun i _ _ ↦ hx i)
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsup (fun i _ _ ↦ hx i)
    rw [lpColorSlack_def] at hc
    linarith

/-- Complementary slackness optimality of any LP-feasible `x` aligned with `(uStar, vStar)` and
satisfying `0 ≤ uStar`, `0 ≤ vStar`, `uStar * (lpWeight x - b) = 0`, `lpColorSlack x cStar = 1`. -/
theorem dual2D_complementary_slackness {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    {x : Fin n → ℝ} {uStar vStar : ℚ}
    (hu : 0 ≤ uStar) (hv : 0 ≤ vStar)
    (hx_bnd : ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1)
    (hx_w : I.lpWeight x ≤ (I.capacity : ℝ))
    (hx_c : I.lpColorSlack x cStar = 1)
    (hx_comp : 0 < uStar → I.lpWeight x = (I.capacity : ℝ))
    (hx_hi : ∀ i : Fin n, 0 < I.dualReducedProfit cStar uStar vStar i → x i = 1)
    (hx_lo : ∀ i : Fin n, I.dualReducedProfit cStar uStar vStar i < 0 → x i = 0) :
    I.IsOptimalLPSolution x := by
  have hfeas : I.IsLPFeasible x :=
    ⟨hx_bnd, hx_w, I.lpColorSlack_le_one_of_cStar_eq_one (fun i ↦ (hx_bnd i).1) hx_c⟩
  refine ⟨hfeas, fun y hy ↦ ?_⟩
  let d : Fin n → ℝ := fun i ↦ (I.dualReducedProfit cStar uStar vStar i : ℝ)
  have hd_eq : ∀ i : Fin n,
      d i = (I.profit i : ℝ) - (uStar : ℝ) * (I.weight i : ℝ) -
        (vStar : ℝ) * (I.dualSlackSign cStar i : ℝ) := fun i ↦ by
    simp only [d, dualReducedProfit_def, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast]
    ring
  have hterm : ∀ i : Fin n, d i * (y i - x i) ≤ 0 := fun i ↦ by
    rcases lt_trichotomy (I.dualReducedProfit cStar uStar vStar i) 0 with hneg | hzero | hpos
    · have hdi : d i < 0 := by dsimp only [d]; exact_mod_cast hneg
      rw [hx_lo i hneg, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hdi) (hy.1 i).1
    · have hdi : d i = 0 := by dsimp only [d]; exact_mod_cast hzero
      rw [hdi, zero_mul]
    · have hdi : 0 < d i := by dsimp only [d]; exact_mod_cast hpos
      rw [hx_hi i hpos]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hdi) (by linarith [(hy.1 i).2])
  have hsum_le : ∑ i : Fin n, d i * (y i - x i) ≤ 0 := Finset.sum_nonpos fun i _ ↦ hterm i
  have hu_le : (uStar : ℝ) * (I.lpWeight y - I.lpWeight x) ≤ 0 := by
    rcases eq_or_lt_of_le hu with rfl | hpos
    · simp
    · rw [hx_comp hpos]
      exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hu) (by linarith [hy.2.1])
  have hv_le : (vStar : ℝ) * (I.lpColorSlack y cStar - I.lpColorSlack x cStar) ≤ 0 := by
    rw [hx_c]
    exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hv) (by linarith [hy.2.2 cStar])
  have hdiff : I.lpObj y - I.lpObj x =
      (∑ i : Fin n, d i * (y i - x i)) +
        (uStar : ℝ) * (I.lpWeight y - I.lpWeight x) +
        (vStar : ℝ) * (I.lpColorSlack y cStar - I.lpColorSlack x cStar) := by
    rw [← I.dualSlackSign_mul_sum_eq cStar y, ← I.dualSlackSign_mul_sum_eq cStar x]
    simp only [lpObj_def, lpWeight_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hd_eq i]
    ring
  linarith

/-- Step-counted scan over `0 .. n-1` collecting `(pList, tPos, tNeg, wP, sP)` in `2n` steps. -/
@[expose] def reconScanStep {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    (uStar vStar : ℚ) (j : ℕ)
    (st : List (Fin n) × List (Fin n) × List (Fin n) × ℤ × ℤ) :
    Timed (List (Fin n) × List (Fin n) × List (Fin n) × ℤ × ℤ) :=
  if hj : j < n then
    let i : Fin n := ⟨j, hj⟩
    let sgn : ℤ := if I.color i = cStar then 1 else -1
    let d : ℚ := (I.profit i : ℚ) - (I.weight i : ℚ) * uStar - (sgn : ℚ) * vStar
    if 0 < d then
      Timed.pure (i :: st.1, st.2.1, st.2.2.1, st.2.2.2.1 + I.weight i, st.2.2.2.2 + sgn) |>.tick 1
    else if d = 0 then
      if I.color i = cStar then
        Timed.pure (st.1, i :: st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2) |>.tick 1
      else
        Timed.pure (st.1, st.2.1, i :: st.2.2.1, st.2.2.2.1, st.2.2.2.2) |>.tick 1
    else
      Timed.pure st |>.tick 1
  else
    Timed.pure st |>.tick 1

theorem reconScan_spec {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    (uStar vStar : ℚ) :
    let res := (stepRange 0 n 1 (I.reconScanStep cStar uStar vStar) ([], [], [], 0, 0)).val
    res.1.Nodup ∧ res.2.1.Nodup ∧ res.2.2.1.Nodup ∧
    (∀ i : Fin n, i ∈ res.1 ↔ 0 < I.dualReducedProfit cStar uStar vStar i) ∧
    res.2.1.Perm ((List.finRange n).filter fun i ↦
      decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar)) ∧
    res.2.2.1.Perm ((List.finRange n).filter fun i ↦
      decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar)) ∧
    res.2.2.2.1 = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
      0 < I.dualReducedProfit cStar uStar vStar i), I.weight i ∧
    res.2.2.2.2 = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
      0 < I.dualReducedProfit cStar uStar vStar i),
      (if I.color i = cStar then (1 : ℤ) else -1) := by
  let P : ℕ → List (Fin n) × List (Fin n) × List (Fin n) × ℤ × ℤ → Prop := fun k st ↦
    st.1.Nodup ∧ st.2.1.Nodup ∧ st.2.2.1.Nodup ∧
    (∀ i : Fin n, i ∈ st.1 ↔ i.val < k ∧ 0 < I.dualReducedProfit cStar uStar vStar i) ∧
    st.2.1.Perm (((List.finRange n).take k).filter fun i ↦
      decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i = cStar)) ∧
    st.2.2.1.Perm (((List.finRange n).take k).filter fun i ↦
      decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧ I.color i ≠ cStar)) ∧
    st.2.2.2.1 = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
      i.val < k ∧ 0 < I.dualReducedProfit cStar uStar vStar i), I.weight i ∧
    st.2.2.2.2 = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
      i.val < k ∧ 0 < I.dualReducedProfit cStar uStar vStar i),
      (if I.color i = cStar then (1 : ℤ) else -1)
  have hP0 : P 0 ([], [], [], 0, 0) := by
    refine ⟨List.nodup_nil, List.nodup_nil, List.nodup_nil, ?_, by simp, by simp, ?_, ?_⟩ <;>
      simp
  have hstep := stepRange_const_spec P 1 1 (I.reconScanStep cStar uStar vStar) n 0
    ([], [], [], 0, 0) hP0 (fun j st _ hj hPj ↦ by
      rw [zero_add] at hj
      have hd_eq : ((I.profit ⟨j, hj⟩ : ℚ) - (I.weight ⟨j, hj⟩ : ℚ) * uStar -
          ((if I.color ⟨j, hj⟩ = cStar then (1 : ℤ) else -1 : ℤ) : ℚ) * vStar) =
          I.dualReducedProfit cStar uStar vStar ⟨j, hj⟩ := by
        simp only [dualReducedProfit_def, dualSlackSign_def]
        split_ifs <;> ring
      have htake : (List.finRange n).take (j + 1) = (List.finRange n).take j ++ [⟨j, hj⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hj])]
        simp
      have hflt_s : (Finset.univ.filter fun i : Fin n ↦
          i.val < j + 1 ∧ 0 < I.dualReducedProfit cStar uStar vStar i) =
          if 0 < I.dualReducedProfit cStar uStar vStar ⟨j, hj⟩ then
            insert ⟨j, hj⟩ (Finset.univ.filter fun i : Fin n ↦
              i.val < j ∧ 0 < I.dualReducedProfit cStar uStar vStar i)
          else Finset.univ.filter fun i : Fin n ↦
            i.val < j ∧ 0 < I.dualReducedProfit cStar uStar vStar i := by
        ext i
        by_cases hdp : 0 < I.dualReducedProfit cStar uStar vStar ⟨j, hj⟩
        · simp only [hdp, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert]
          constructor
          · rintro ⟨hlt, hd⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact Or.inr ⟨hlt', hd⟩
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | ⟨hlt, hd⟩)
            · exact ⟨Nat.lt_succ_self _, hdp⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hd⟩
        · simp only [hdp, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hd⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact ⟨hlt', hd⟩
            · have him : i = ⟨j, hj⟩ := Fin.ext heq
              exact absurd (him ▸ hd) hdp
          · exact fun ⟨hlt, hd⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hd⟩
      have hnotmem_p : ⟨j, hj⟩ ∉ st.1 := fun h ↦ by
        have := (hPj.2.2.2.1 ⟨j, hj⟩).mp h; exact absurd this.1 (lt_irrefl _)
      have hnotmem_tp : ⟨j, hj⟩ ∉ st.2.1 := fun h ↦ by
        have hm := (List.mem_filter.mp (hPj.2.2.2.2.1.mem_iff.mp h)).1
        rcases List.mem_take_iff_getElem.mp hm with ⟨k, hk, hget⟩
        simp at hget; omega
      have hnotmem_tn : ⟨j, hj⟩ ∉ st.2.2.1 := fun h ↦ by
        have hm := (List.mem_filter.mp (hPj.2.2.2.2.2.1.mem_iff.mp h)).1
        rcases List.mem_take_iff_getElem.mp hm with ⟨k, hk, hget⟩
        simp at hget; omega
      have hnotmem_fs : (⟨j, hj⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦
          i.val < j ∧ 0 < I.dualReducedProfit cStar uStar vStar i) := by
        simp
      dsimp only [reconScanStep]
      simp only [hj, ↓reduceDIte, hd_eq]
      by_cases hdp : 0 < I.dualReducedProfit cStar uStar vStar ⟨j, hj⟩
      · simp only [hdp, ↓reduceIte]
        dsimp only [Timed.tick_val, Timed.pure_val]
        refine ⟨⟨List.nodup_cons.mpr ⟨hnotmem_p, hPj.1⟩, hPj.2.1, hPj.2.2.1, ?_, ?_, ?_, ?_, ?_⟩,
          by simp⟩
        · intro i
          simp only [List.mem_cons, hPj.2.2.2.1 i]
          constructor
          · rintro (rfl | ⟨hlt, hd⟩)
            · exact ⟨Nat.lt_succ_self _, hdp⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hd⟩
          · rintro ⟨hlt, hd⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact Or.inr ⟨hlt', hd⟩
            · exact Or.inl (Fin.ext heq)
        · rw [htake, List.filter_append]
          have hfl : List.filter (fun i ↦ decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧
              I.color i = cStar)) [⟨j, hj⟩] = [] := by simp [ne_of_gt hdp]
          rw [hfl, List.append_nil]; exact hPj.2.2.2.2.1
        · rw [htake, List.filter_append]
          have hfl : List.filter (fun i ↦ decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧
              I.color i ≠ cStar)) [⟨j, hj⟩] = [] := by simp [ne_of_gt hdp]
          rw [hfl, List.append_nil]; exact hPj.2.2.2.2.2.1
        · rw [hflt_s]; simp only [hdp, ↓reduceIte, Finset.sum_insert hnotmem_fs,
            hPj.2.2.2.2.2.2.1]; ring
        · rw [hflt_s]; simp only [hdp, ↓reduceIte, Finset.sum_insert hnotmem_fs,
            hPj.2.2.2.2.2.2.2]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdp]
        by_cases hdz : I.dualReducedProfit cStar uStar vStar ⟨j, hj⟩ = 0
        · simp only [hdz, ↓reduceIte]
          by_cases hcol : I.color ⟨j, hj⟩ = cStar
          · simp only [hcol, ↓reduceIte]
            dsimp only [Timed.tick_val, Timed.pure_val]
            refine ⟨⟨hPj.1, List.nodup_cons.mpr ⟨hnotmem_tp, hPj.2.1⟩, hPj.2.2.1,
              ?_, ?_, ?_, ?_, ?_⟩, by simp⟩
            · intro i
              simp only [hPj.2.2.2.1 i]
              constructor
              · exact fun ⟨hlt, hd⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hd⟩
              · rintro ⟨hlt, hd⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
                · exact ⟨hlt', hd⟩
                · exfalso
                  have : i = ⟨j, hj⟩ := Fin.ext heq
                  rw [this, hdz] at hd; exact lt_irrefl 0 hd
            · rw [htake, List.filter_append]
              have hfl : List.filter (fun i ↦ decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧
                  I.color i = cStar)) [⟨j, hj⟩] = [⟨j, hj⟩] := by simp [hdz, hcol]
              rw [hfl]
              exact List.Perm.trans (@List.perm_append_comm (Fin n) [⟨j, hj⟩] st.2.1)
                (List.Perm.append_right [⟨j, hj⟩] hPj.2.2.2.2.1)
            · rw [htake, List.filter_append]
              have hfl : List.filter (fun i ↦ decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧
                  I.color i ≠ cStar)) [⟨j, hj⟩] = [] := by simp [hcol]
              rw [hfl, List.append_nil]; exact hPj.2.2.2.2.2.1
            · rw [hflt_s, ite_eq_right_iff.mpr fun h ↦ absurd h hdp]
              exact hPj.2.2.2.2.2.2.1
            · rw [hflt_s, ite_eq_right_iff.mpr fun h ↦ absurd h hdp]
              exact hPj.2.2.2.2.2.2.2
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcol]
            dsimp only [Timed.tick_val, Timed.pure_val]
            refine ⟨⟨hPj.1, hPj.2.1, List.nodup_cons.mpr ⟨hnotmem_tn, hPj.2.2.1⟩,
              ?_, ?_, ?_, ?_, ?_⟩, by simp⟩
            · intro i
              simp only [hPj.2.2.2.1 i]
              constructor
              · exact fun ⟨hlt, hd⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hd⟩
              · rintro ⟨hlt, hd⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
                · exact ⟨hlt', hd⟩
                · exfalso
                  have : i = ⟨j, hj⟩ := Fin.ext heq
                  rw [this, hdz] at hd; exact lt_irrefl 0 hd
            · rw [htake, List.filter_append]
              have hfl : List.filter (fun i ↦ decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧
                  I.color i = cStar)) [⟨j, hj⟩] = [] := by simp [hcol]
              rw [hfl, List.append_nil]; exact hPj.2.2.2.2.1
            · rw [htake, List.filter_append]
              have hfl : List.filter (fun i ↦ decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧
                  I.color i ≠ cStar)) [⟨j, hj⟩] = [⟨j, hj⟩] := by simp [hdz, hcol]
              rw [hfl]
              exact List.Perm.trans (@List.perm_append_comm (Fin n) [⟨j, hj⟩] st.2.2.1)
                (List.Perm.append_right [⟨j, hj⟩] hPj.2.2.2.2.2.1)
            · rw [hflt_s, ite_eq_right_iff.mpr fun h ↦ absurd h hdp]
              exact hPj.2.2.2.2.2.2.1
            · rw [hflt_s, ite_eq_right_iff.mpr fun h ↦ absurd h hdp]
              exact hPj.2.2.2.2.2.2.2
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdz]
          dsimp only [Timed.tick_val, Timed.pure_val]
          refine ⟨⟨hPj.1, hPj.2.1, hPj.2.2.1, ?_, ?_, ?_, ?_, ?_⟩, by simp⟩
          · intro i
            simp only [hPj.2.2.2.1 i]
            constructor
            · exact fun ⟨hlt, hd⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hd⟩
            · rintro ⟨hlt, hd⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
              · exact ⟨hlt', hd⟩
              · exfalso
                have : i = ⟨j, hj⟩ := Fin.ext heq
                exact hdp (this ▸ hd)
          · rw [htake, List.filter_append]
            have hfl : List.filter (fun i ↦ decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧
                I.color i = cStar)) [⟨j, hj⟩] = [] := by simp [hdz]
            rw [hfl, List.append_nil]; exact hPj.2.2.2.2.1
          · rw [htake, List.filter_append]
            have hfl : List.filter (fun i ↦ decide (I.dualReducedProfit cStar uStar vStar i = 0 ∧
                I.color i ≠ cStar)) [⟨j, hj⟩] = [] := by simp [hdz]
            rw [hfl, List.append_nil]; exact hPj.2.2.2.2.2.1
          · rw [hflt_s, ite_eq_right_iff.mpr fun h ↦ absurd h hdp]
            exact hPj.2.2.2.2.2.2.1
          · rw [hflt_s, ite_eq_right_iff.mpr fun h ↦ absurd h hdp]
            exact hPj.2.2.2.2.2.2.2)
  have hf := hstep.1
  rw [zero_add] at hf
  dsimp only [P] at hf
  have htake_all : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
  rw [htake_all] at hf
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, hf.2.2.2.2.1, hf.2.2.2.2.2.1, ?_, ?_⟩
  · intro i; simp [hf.2.2.2.1 i]
  · rw [hf.2.2.2.2.2.2.1]; congr 1; ext i; simp
  · rw [hf.2.2.2.2.2.2.2]; congr 1; ext i; simp

theorem reconScan_steps_le {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    (uStar vStar : ℚ) :
    (stepRange 0 n 1 (I.reconScanStep cStar uStar vStar) ([], [], [], 0, 0)).steps ≤ 2 * n := by
  have hstep := stepRange_const_spec (fun _ _ ↦ True) 1 1 (I.reconScanStep cStar uStar vStar) n 0
    ([], [], [], 0, 0) trivial (fun j st _ hj _ ↦ by
      rw [zero_add] at hj
      refine ⟨trivial, ?_⟩
      dsimp only [reconScanStep]
      simp only [hj, ↓reduceDIte]
      split_ifs <;> simp)
  simpa [Nat.mul_comm] using hstep.2

/-- Set all entries indexed by `l` to `1` in `x`, charging `2 * l.length + 1` steps. -/
@[expose] def setOnesTimed {n : ℕ} (l : List (Fin n)) (x : SizedArray ℚ n) :
    Timed (SizedArray ℚ n) :=
  (stepFoldl l 1 (fun i acc ↦ acc.writeSA i.val i.isLt (1 : ℚ)) x).tick 1

theorem setOnesTimed_steps_le {n : ℕ} (l : List (Fin n)) (x : SizedArray ℚ n) :
    (setOnesTimed l x).steps ≤ 2 * l.length + 1 := by
  have h := stepFoldl_prefix_spec (fun _ _ ↦ True) 1
    (fun (i : Fin n) (acc : SizedArray ℚ n) ↦ acc.writeSA i.val i.isLt (1 : ℚ))
    1 l x trivial (fun _ _ _ _ _ ↦ ⟨trivial, by simp [SizedArray.writeSA_steps]⟩)
  simp only [setOnesTimed, Timed.tick_steps]
  omega

theorem setOnesTimed_spec {n : ℕ} (l : List (Fin n)) (x : SizedArray ℚ n) :
    ∀ i : Fin n, (setOnesTimed l x).val.get i.val i.isLt =
      if i ∈ l then 1 else x.get i.val i.isLt := by
  have h := stepFoldl_prefix_spec
    (fun pref (acc : SizedArray ℚ n) ↦
      ∀ i : Fin n, acc.get i.val i.isLt = if i ∈ pref then 1 else x.get i.val i.isLt)
    1 (fun (i : Fin n) (acc : SizedArray ℚ n) ↦ acc.writeSA i.val i.isLt (1 : ℚ))
    1 l x (fun i ↦ by simp) (fun pref a acc _ hpref ↦ by
      refine ⟨fun j ↦ ?_, by simp [SizedArray.writeSA_steps]⟩
      simp only [SizedArray.writeSA_val, List.mem_append, List.mem_singleton]
      by_cases hja : j = a
      · subst hja; simp [SizedArray.get_set_self]
      · have hne : j.val ≠ a.val := fun h ↦ hja (Fin.ext h)
        rw [SizedArray.get_set_ne _ _ _ hne, hpref j]
        simp [hja])
  simpa [setOnesTimed] using h.1

/-- Step-counted sum of item weights over a `List (Fin n)`, charging `2 * l.length + 1` steps. -/
@[expose] def sumWeightListTimed {n m : ℕ} (I : ColoredKnapsack n m) (l : List (Fin n)) :
    Timed ℤ :=
  (stepFoldl l 1 (fun i acc ↦ Timed.pure (acc + I.weight i) |>.tick 1) (0 : ℤ)).tick 1

theorem sumWeightListTimed_steps_le {n m : ℕ} (I : ColoredKnapsack n m) (l : List (Fin n)) :
    (I.sumWeightListTimed l).steps ≤ 2 * l.length + 1 := by
  have h := stepFoldl_prefix_spec (fun _ _ ↦ True) 1
    (fun (i : Fin n) (acc : ℤ) ↦ Timed.pure (acc + I.weight i) |>.tick 1)
    1 l (0 : ℤ) trivial (fun _ _ _ _ _ ↦ ⟨trivial, by simp⟩)
  simp only [sumWeightListTimed, Timed.tick_steps]
  omega

theorem sumWeightListTimed_val {n m : ℕ} (I : ColoredKnapsack n m) (l : List (Fin n)) :
    (I.sumWeightListTimed l).val = (l.map I.weight).sum := by
  have h := stepFoldl_prefix_spec
    (fun pref (acc : ℤ) ↦ acc = (pref.map I.weight).sum)
    1 (fun (i : Fin n) (acc : ℤ) ↦ Timed.pure (acc + I.weight i) |>.tick 1)
    1 l (0 : ℤ) rfl (fun pref a acc _ hpref ↦ ⟨by simp [hpref], by simp⟩)
  simpa [sumWeightListTimed] using h.1

private lemma finset_sum_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) (va vb : ℝ) :
    (∑ i : Fin n, (if i = a then va else if i = b then vb else 0)) = va + vb := by
  have h1 : ∀ i : Fin n, (if i = a then va else if i = b then vb else 0) =
      (if i = a then va else 0) + (if i = b then vb else 0) := fun i ↦ by
    by_cases hia : i = a
    · subst hia; simp [hab]
    · by_cases hib : i = b
      · subst hib; simp [hia]
      · simp [hia, hib]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Same-sign pair-swap walk `a ∈ minSol` (weight `≤`), `b' ∈ rem` (weight `≥`) bridging `minW < b`
to `b ≤ midW`. -/
@[expose] def walkSwapTimed {n : ℕ} (w : Fin n → ℤ) (b : ℤ) :
    List (Fin n) → List (Fin n) → ℤ → SizedArray ℚ n → Timed (SizedArray ℚ n)
  | [], _, _, x => Timed.pure x |>.tick 1
  | _, [], _, x => Timed.pure x |>.tick 1
  | a :: as, b' :: bs, curW, x =>
      let diff : ℤ := w b' - w a
      if b ≤ curW + diff then
        let θ : ℚ := ((b - curW : ℤ) : ℚ) / (diff : ℚ)
        let x1 := x.set a.val a.isLt (1 - θ)
        Timed.pure (x1.set b'.val b'.isLt θ) |>.tick 4
      else
        let x1 := x.set a.val a.isLt 0
        let x2 := x1.set b'.val b'.isLt 1
        (walkSwapTimed w b as bs (curW + diff) x2).tick 3

theorem walkSwapTimed_steps_le {n : ℕ} (w : Fin n → ℤ) (b : ℤ) :
    ∀ (as bs : List (Fin n)) (curW : ℤ) (x : SizedArray ℚ n),
      (walkSwapTimed w b as bs curW x).steps ≤ 3 * as.length + 4
  | [], _, _, x => by simp [walkSwapTimed]
  | _ :: _, [], _, x => by simp [walkSwapTimed]
  | a :: as, b' :: bs, curW, x => by
      dsimp only [walkSwapTimed]
      split_ifs
      · simp
      · have ih := walkSwapTimed_steps_le w b as bs (curW + (w b' - w a))
          ((x.set a.val a.isLt 0).set b'.val b'.isLt 1)
        simp only [Timed.tick_steps, List.length_cons] at ih ⊢
        omega

/-- Opposite-sign pair-addition walk `c ∈ addPos`, `d ∈ addNeg` bridging `midW < b` to `b ≤ maxW`
(or returning `xMax` when `maxW < b`). -/
@[expose] def walkPairTimed {n : ℕ} (w : Fin n → ℤ) (b : ℤ) :
    List (Fin n) → List (Fin n) → ℤ → SizedArray ℚ n → Timed (SizedArray ℚ n)
  | [], _, _, x => Timed.pure x |>.tick 1
  | _, [], _, x => Timed.pure x |>.tick 1
  | c :: cs, d :: ds, curW, x =>
      let inc : ℤ := w c + w d
      if b ≤ curW + inc then
        let θ : ℚ := ((b - curW : ℤ) : ℚ) / (inc : ℚ)
        let x1 := x.set c.val c.isLt θ
        Timed.pure (x1.set d.val d.isLt θ) |>.tick 4
      else
        let x1 := x.set c.val c.isLt 1
        let x2 := x1.set d.val d.isLt 1
        (walkPairTimed w b cs ds (curW + inc) x2).tick 3

theorem walkPairTimed_steps_le {n : ℕ} (w : Fin n → ℤ) (b : ℤ) :
    ∀ (cs ds : List (Fin n)) (curW : ℤ) (x : SizedArray ℚ n),
      (walkPairTimed w b cs ds curW x).steps ≤ 3 * cs.length + 4
  | [], _, _, x => by simp [walkPairTimed]
  | _ :: _, [], _, x => by simp [walkPairTimed]
  | c :: cs, d :: ds, curW, x => by
      dsimp only [walkPairTimed]
      split_ifs
      · simp
      · have ih := walkPairTimed_steps_le w b cs ds (curW + (w c + w d))
          ((x.set c.val c.isLt 1).set d.val d.isLt 1)
        simp only [Timed.tick_steps, List.length_cons] at ih ⊢
        omega

theorem walkSwapTimed_spec {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    (uStar vStar : ℚ) :
    ∀ (as bs : List (Fin n)) (curW : ℤ) (x : SizedArray ℚ n),
      as.length = bs.length →
      (as ++ bs).Nodup →
      (∀ a ∈ as, x.get a.val a.isLt = 1 ∧
        I.dualReducedProfit cStar uStar vStar a = 0) →
      (∀ b' ∈ bs, x.get b'.val b'.isLt = 0 ∧
        I.dualReducedProfit cStar uStar vStar b' = 0) →
      ((∀ a ∈ as, I.color a = cStar) ∧ (∀ b' ∈ bs, I.color b' = cStar) ∨
        (∀ a ∈ as, I.color a ≠ cStar) ∧ (∀ b' ∈ bs, I.color b' ≠ cStar)) →
      (∀ j (h1 : j < as.length) (h2 : j < bs.length),
        I.weight (as[j]) ≤ I.weight (bs[j])) →
      (∀ i : Fin n, 0 ≤ x.get i.val i.isLt ∧ x.get i.val i.isLt ≤ 1) →
      (∀ i : Fin n, x.get i.val i.isLt = 0 ∨ x.get i.val i.isLt = 1) →
      (curW : ℝ) = I.lpWeight (fun i ↦ (x.get i.val i.isLt : ℝ)) →
      I.lpColorSlack (fun i ↦ (x.get i.val i.isLt : ℝ)) cStar = 1 →
      curW < I.capacity →
      (I.capacity : ℤ) ≤ curW + ((bs.map I.weight).sum - (as.map I.weight).sum) →
      let res := (walkSwapTimed I.weight I.capacity as bs curW x).val
      let resℝ : Fin n → ℝ := fun i ↦ (res.get i.val i.isLt : ℝ)
      (∀ i : Fin n, 0 ≤ resℝ i ∧ resℝ i ≤ 1) ∧
      I.lpWeight resℝ = (I.capacity : ℝ) ∧
      I.lpColorSlack resℝ cStar = 1 ∧
      (∀ i : Fin n, i ∉ as ++ bs → resℝ i = (x.get i.val i.isLt : ℝ)) ∧
      (∀ i ∈ as ++ bs, I.dualReducedProfit cStar uStar vStar i = 0) ∧
      ((Finset.univ.filter fun i : Fin n ↦ 0 < resℝ i ∧ resℝ i < 1) = ∅ ∨
        ∃ a b : Fin n, a ≠ b ∧
          (Finset.univ.filter fun i : Fin n ↦ 0 < resℝ i ∧ resℝ i < 1) = {a, b} ∧
          (I.weight a : ℝ) * (I.dualSlackSign cStar b : ℝ) ≠
            (I.weight b : ℝ) * (I.dualSlackSign cStar a : ℝ))
  | [], [], curW, x, _, _, _, _, _, _, _, _, _, _, hlt, hle => by
      simp at hlt hle; omega
  | [], _ :: _, _, _, hlen, _, _, _, _, _, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _, _, _, _, _, _, _, _, _ => by simp at hlen
  | a :: as, b' :: bs, curW, x, hlen, hnd, has, hbs, hcol, hord, hbnd, hint, hcw, hcs,
      hlt, hle => by
      have hne : a ≠ b' := fun h ↦ by
        subst h
        have := (List.nodup_cons.mp hnd).1
        exact this (List.mem_append_right _ List.mem_cons_self)
      have ha_mem : a ∈ a :: as := List.mem_cons_self
      have hb_mem : b' ∈ b' :: bs := List.mem_cons_self
      have ha1 := (has a ha_mem).1
      have hb0 := (hbs b' hb_mem).1
      have ha_d := (has a ha_mem).2
      have hb_d := (hbs b' hb_mem).2
      have hw_ab : I.weight a ≤ I.weight b' := hord 0 (by simp) (by simp)
      dsimp only [walkSwapTimed]
      by_cases hbr : (I.capacity : ℤ) ≤ curW + (I.weight b' - I.weight a)
      · simp only [hbr, ↓reduceIte, Timed.tick_val, Timed.pure_val]
        have hdiff_pos : (0 : ℤ) < I.weight b' - I.weight a := by omega
        set θ : ℚ := ((I.capacity - curW : ℤ) : ℚ) / ((I.weight b' - I.weight a : ℤ) : ℚ)
        have hθ_pos : 0 < θ := div_pos (by exact_mod_cast (by omega : 0 < (I.capacity : ℤ) - curW))
          (by exact_mod_cast hdiff_pos)
        have hθ_le : θ ≤ 1 := (div_le_one (by exact_mod_cast hdiff_pos)).mpr
          (by exact_mod_cast (by omega : (I.capacity : ℤ) - curW ≤ I.weight b' - I.weight a))
        let res := ((x.set a.val a.isLt (1 - θ)).set b'.val b'.isLt θ)
        let resℝ : Fin n → ℝ := fun i ↦ (res.get i.val i.isLt : ℝ)
        have hres_get : ∀ i : Fin n, res.get i.val i.isLt =
            if i = b' then θ else if i = a then 1 - θ else x.get i.val i.isLt := fun i ↦ by
          by_cases hib : i = b'
          · subst hib; simp [res, SizedArray.get_set_self]
          · have hneb : i.val ≠ b'.val := fun h ↦ hib (Fin.ext h)
            simp only [res, SizedArray.get_set_ne _ _ _ hneb, hib, ↓reduceIte]
            by_cases hia : i = a
            · subst hia; simp [SizedArray.get_set_self]
            · have hnea : i.val ≠ a.val := fun h ↦ hia (Fin.ext h)
              simp [SizedArray.get_set_ne _ _ _ hnea, hia]
        have hres_bnd : ∀ i : Fin n, 0 ≤ resℝ i ∧ resℝ i ≤ 1 := fun i ↦ by
          dsimp only [resℝ]
          rw [hres_get i]
          split_ifs
          · exact ⟨by exact_mod_cast le_of_lt hθ_pos, by exact_mod_cast hθ_le⟩
          · exact ⟨by exact_mod_cast (by linarith : 0 ≤ 1 - θ),
              by exact_mod_cast (by linarith : 1 - θ ≤ 1)⟩
          · exact ⟨by exact_mod_cast (hbnd i).1, by exact_mod_cast (hbnd i).2⟩
        have hdiff_vec : ∀ i : Fin n,
            resℝ i - (x.get i.val i.isLt : ℝ) =
              if i = b' then (θ : ℝ) else if i = a then -(θ : ℝ) else 0 := fun i ↦ by
          dsimp only [resℝ]; rw [hres_get i]
          by_cases hib : i = b'
          · subst hib; simp [hb0]
          · by_cases hia : i = a
            · subst hia; simp [hib, ha1]
            · simp [hib, hia]
        have hw_eq : I.lpWeight resℝ = (I.capacity : ℝ) := by
          have hdw : I.lpWeight resℝ - I.lpWeight (fun i ↦ (x.get i.val i.isLt : ℝ)) =
              (θ : ℝ) * ((I.weight b' : ℝ) - (I.weight a : ℝ)) := by
            simp only [lpWeight_def, ← Finset.sum_sub_distrib, ← mul_sub, hdiff_vec]
            simp_rw [mul_ite, mul_zero]
            have hite : ∀ i : Fin n, (if i = b' then (I.weight i : ℝ) * (θ : ℝ)
                else if i = a then (I.weight i : ℝ) * -(θ : ℝ) else 0) =
                if i = b' then (I.weight b' : ℝ) * (θ : ℝ)
                else if i = a then (I.weight a : ℝ) * -(θ : ℝ) else 0 := fun i ↦ by
              split_ifs with hb ha <;> [subst hb; subst ha; rfl] <;> rfl
            simp_rw [hite, finset_sum_pair hne.symm]
            ring
          have hθw : (θ : ℝ) * ((I.weight b' : ℝ) - (I.weight a : ℝ)) =
              (I.capacity : ℝ) - (curW : ℝ) := by
            have hq : θ * ((I.weight b' : ℚ) - (I.weight a : ℚ)) =
                (I.capacity : ℚ) - (curW : ℚ) := by
              dsimp only [θ]
              have hdq : ((I.weight b' - I.weight a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hdiff_pos.ne'
              field_simp [hdq]; push_cast; ring
            exact_mod_cast hq
          linarith
        have hcol_ab : I.dualSlackSign cStar a = I.dualSlackSign cStar b' := by
          rcases hcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [dualSlackSign_def, h1 a ha_mem, h2 b' hb_mem]
          · simp [dualSlackSign_def, h1 a ha_mem, h2 b' hb_mem]
        have hc_eq : I.lpColorSlack resℝ cStar = 1 := by
          have hdc : I.lpColorSlack resℝ cStar -
              I.lpColorSlack (fun i ↦ (x.get i.val i.isLt : ℝ)) cStar = 0 := by
            rw [← I.dualSlackSign_mul_sum_eq cStar resℝ,
              ← I.dualSlackSign_mul_sum_eq cStar (fun i ↦ (x.get i.val i.isLt : ℝ)),
              ← Finset.sum_sub_distrib]
            simp only [← mul_sub, hdiff_vec, mul_ite, mul_zero]
            have hite : ∀ i : Fin n,
                (if i = b' then (I.dualSlackSign cStar i : ℝ) * (θ : ℝ)
                 else if i = a then (I.dualSlackSign cStar i : ℝ) * -(θ : ℝ) else 0) =
                if i = b' then (I.dualSlackSign cStar b' : ℝ) * (θ : ℝ)
                else if i = a then (I.dualSlackSign cStar a : ℝ) * -(θ : ℝ) else 0 := fun i ↦ by
              split_ifs with hb ha <;> [subst hb; subst ha; rfl] <;> rfl
            simp_rw [hite, finset_sum_pair hne.symm, hcol_ab]
            ring
          linarith
        have hnotmem : ∀ i : Fin n, i ∉ (a :: as) ++ (b' :: bs) →
            resℝ i = (x.get i.val i.isLt : ℝ) := fun i hi ↦ by
          have hia : i ≠ a := fun h ↦ hi (h ▸ List.mem_append_left _ List.mem_cons_self)
          have hib : i ≠ b' := fun h ↦ hi (h ▸ List.mem_append_right _ List.mem_cons_self)
          dsimp only [resℝ]; rw [hres_get i]; simp [hia, hib]
        have hall_d : ∀ i ∈ (a :: as) ++ (b' :: bs),
            I.dualReducedProfit cStar uStar vStar i = 0 := fun i hi ↦ by
          rw [List.mem_append] at hi
          rcases hi with h1 | h2
          · exact (has i h1).2
          · exact (hbs i h2).2
        refine ⟨hres_bnd, hw_eq, hc_eq, hnotmem, hall_d, ?_⟩
        rcases eq_or_lt_of_le hθ_le with h1 | hlt1
        · left
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and, not_lt]
          rw [hres_get i, h1]
          split_ifs
          · norm_num
          · norm_num
          · intro hpos
            rcases hint i with hx0 | hx1
            · linarith [show (x.get i.val i.isLt : ℝ) = 0 by exact_mod_cast hx0]
            · exact le_of_eq (by exact_mod_cast hx1.symm)
        · right
          refine ⟨a, b', hne, ?_, ?_⟩
          · ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            rw [hres_get i]
            constructor
            · rintro ⟨hp, hl⟩
              by_cases hib : i = b'
              · exact Or.inr hib
              · by_cases hia : i = a
                · exact Or.inl hia
                · simp only [hib, ↓reduceIte, hia] at hp hl
                  rcases hint i with hx0 | hx1
                  · linarith [show (x.get i.val i.isLt : ℝ) = 0 by exact_mod_cast hx0]
                  · linarith [show (x.get i.val i.isLt : ℝ) = 1 by exact_mod_cast hx1]
            · rintro (rfl | rfl)
              · simp only [hne, ↓reduceIte]
                exact ⟨by exact_mod_cast (by linarith : 0 < 1 - θ),
                  by exact_mod_cast (by linarith : 1 - θ < 1)⟩
              · simp only [↓reduceIte]
                exact ⟨by exact_mod_cast hθ_pos, by exact_mod_cast hlt1⟩
          · rw [hcol_ab]
            intro heq
            have hsub : ((I.weight b' : ℝ) - (I.weight a : ℝ)) *
                (I.dualSlackSign cStar b' : ℝ) = 0 := by linarith
            rcases mul_eq_zero.mp hsub with hw0 | hs0
            · have : (I.weight b' - I.weight a : ℤ) = 0 := by exact_mod_cast hw0
              omega
            · have hds : I.dualSlackSign cStar b' = 0 := by exact_mod_cast hs0
              rw [I.dualSlackSign_def] at hds
              split_ifs at hds <;> norm_num at hds
      · simp only [hbr, ↓reduceIte, Timed.tick_val]
        let x2 := (x.set a.val a.isLt 0).set b'.val b'.isLt 1
        have hx2_get : ∀ i : Fin n, x2.get i.val i.isLt =
            if i = b' then 1 else if i = a then 0 else x.get i.val i.isLt := fun i ↦ by
          by_cases hib : i = b'
          · subst hib; simp [x2, SizedArray.get_set_self]
          · have hneb : i.val ≠ b'.val := fun h ↦ hib (Fin.ext h)
            simp only [x2, SizedArray.get_set_ne _ _ _ hneb, hib, ↓reduceIte]
            by_cases hia : i = a
            · subst hia; simp [SizedArray.get_set_self]
            · have hnea : i.val ≠ a.val := fun h ↦ hia (Fin.ext h)
              simp [SizedArray.get_set_ne _ _ _ hnea, hia]
        have hnd' : (as ++ bs).Nodup := by
          have := hnd
          rw [List.cons_append, List.nodup_cons] at this
          have hnd2 := (List.nodup_append.mp this.2)
          exact List.nodup_append.mpr ⟨hnd2.1, (List.nodup_cons.mp hnd2.2.1).2,
            fun i hi1 j hi2 ↦ hnd2.2.2 i hi1 j (List.mem_cons_of_mem _ hi2)⟩
        have ha_nmem : a ∉ as ++ bs := fun h ↦ (List.nodup_cons.mp hnd).1 (by
          rcases List.mem_append.mp h with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
        have hb_nmem : b' ∉ as ++ bs := fun h ↦ by
          have h1 := List.nodup_append.mp (List.nodup_cons.mp hnd).2
          rcases List.mem_append.mp h with ha1 | hb1
          · exact h1.2.2 b' ha1 b' List.mem_cons_self rfl
          · exact (List.nodup_cons.mp h1.2.1).1 hb1
        have hdiff_vec : ∀ i : Fin n,
            (x2.get i.val i.isLt : ℝ) - (x.get i.val i.isLt : ℝ) =
              if i = b' then 1 else if i = a then -1 else 0 := fun i ↦ by
          rw [hx2_get i]
          by_cases hib : i = b'
          · subst hib; simp [hb0]
          · by_cases hia : i = a
            · subst hia; simp [hib, ha1]
            · simp [hib, hia]
        have hw2 : ((curW + (I.weight b' - I.weight a) : ℤ) : ℝ) =
            I.lpWeight (fun i ↦ (x2.get i.val i.isLt : ℝ)) := by
          have hdw : I.lpWeight (fun i ↦ (x2.get i.val i.isLt : ℝ)) -
              I.lpWeight (fun i ↦ (x.get i.val i.isLt : ℝ)) =
              (I.weight b' : ℝ) - (I.weight a : ℝ) := by
            simp only [lpWeight_def, ← Finset.sum_sub_distrib, ← mul_sub, hdiff_vec,
              mul_ite, mul_one, mul_neg, mul_zero]
            have hite : ∀ i : Fin n,
                (if i = b' then (I.weight i : ℝ) else if i = a then -(I.weight i : ℝ) else 0) =
                if i = b' then (I.weight b' : ℝ) else if i = a then -(I.weight a : ℝ) else 0 :=
              fun i ↦ by split_ifs with hb ha <;> [subst hb; subst ha; rfl] <;> rfl
            simp_rw [hite, finset_sum_pair hne.symm]
            ring
          push_cast; linarith
        have hcol_ab : I.dualSlackSign cStar a = I.dualSlackSign cStar b' := by
          rcases hcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [dualSlackSign_def, h1 a ha_mem, h2 b' hb_mem]
          · simp [dualSlackSign_def, h1 a ha_mem, h2 b' hb_mem]
        have hc2 : I.lpColorSlack (fun i ↦ (x2.get i.val i.isLt : ℝ)) cStar = 1 := by
          have hdc : I.lpColorSlack (fun i ↦ (x2.get i.val i.isLt : ℝ)) cStar -
              I.lpColorSlack (fun i ↦ (x.get i.val i.isLt : ℝ)) cStar = 0 := by
            rw [← I.dualSlackSign_mul_sum_eq cStar, ← I.dualSlackSign_mul_sum_eq cStar,
              ← Finset.sum_sub_distrib]
            simp only [← mul_sub, hdiff_vec, mul_ite, mul_one, mul_neg, mul_zero]
            have hite : ∀ i : Fin n,
                (if i = b' then (I.dualSlackSign cStar i : ℝ)
                 else if i = a then -(I.dualSlackSign cStar i : ℝ) else 0) =
                if i = b' then (I.dualSlackSign cStar b' : ℝ)
                else if i = a then -(I.dualSlackSign cStar a : ℝ) else 0 := fun i ↦ by
              split_ifs with hb ha <;> [subst hb; subst ha; rfl] <;> rfl
            simp_rw [hite, finset_sum_pair hne.symm, hcol_ab]
            ring
          linarith
        have hih := walkSwapTimed_spec I cStar uStar vStar as bs
          (curW + (I.weight b' - I.weight a)) x2
          (by simp only [List.length_cons] at hlen; omega) hnd'
          (fun a' ha' ↦ by
            have hne_a' : a' ≠ a := fun h ↦ ha_nmem (h ▸ List.mem_append_left _ ha')
            have hne_b' : a' ≠ b' := fun h ↦ hb_nmem (h ▸ List.mem_append_left _ ha')
            rw [hx2_get a', ite_eq_right_iff.mpr fun h ↦ absurd h hne_b',
              ite_eq_right_iff.mpr fun h ↦ absurd h hne_a']
            exact has a' (List.mem_cons_of_mem _ ha'))
          (fun b'' hb'' ↦ by
            have hne_a' : b'' ≠ a := fun h ↦ ha_nmem (h ▸ List.mem_append_right _ hb'')
            have hne_b' : b'' ≠ b' := fun h ↦ hb_nmem (h ▸ List.mem_append_right _ hb'')
            rw [hx2_get b'', ite_eq_right_iff.mpr fun h ↦ absurd h hne_b',
              ite_eq_right_iff.mpr fun h ↦ absurd h hne_a']
            exact hbs b'' (List.mem_cons_of_mem _ hb''))
          (by rcases hcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨fun x hx ↦ h1 x (List.mem_cons_of_mem _ hx),
                  fun x hx ↦ h2 x (List.mem_cons_of_mem _ hx)⟩
              · exact Or.inr ⟨fun x hx ↦ h1 x (List.mem_cons_of_mem _ hx),
                  fun x hx ↦ h2 x (List.mem_cons_of_mem _ hx)⟩)
          (fun j hj1 hj2 ↦ hord (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2))
          (fun i ↦ by rw [hx2_get i]; split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩;
            exact ⟨le_rfl, zero_le_one⟩; exact hbnd i])
          (fun i ↦ by rw [hx2_get i]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl;
            exact hint i])
          hw2 hc2 (by omega) (by simp only [List.map_cons, List.sum_cons] at hle; omega)
        dsimp only at hih
        refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_, ?_, hih.2.2.2.2.2⟩
        · intro i hi
          have hi' : i ∉ as ++ bs := fun h ↦ hi (by
            rcases List.mem_append.mp h with h1 | h2
            · exact List.mem_append_left _ (List.mem_cons_of_mem _ h1)
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
          have hia : i ≠ a := fun h ↦ hi (h ▸ List.mem_append_left _ List.mem_cons_self)
          have hib : i ≠ b' := fun h ↦ hi (h ▸ List.mem_append_right _ List.mem_cons_self)
          rw [hih.2.2.2.1 i hi', hx2_get i, ite_eq_right_iff.mpr fun h ↦ absurd h hib,
            ite_eq_right_iff.mpr fun h ↦ absurd h hia]
        · intro i hi
          rcases List.mem_append.mp hi with h1 | h2
          · exact (has i h1).2
          · exact (hbs i h2).2

theorem walkPairTimed_spec {n m : ℕ} (I : ColoredKnapsack n m) (cStar : Fin m)
    (uStar vStar : ℚ) :
    ∀ (cs ds : List (Fin n)) (curW : ℤ) (x : SizedArray ℚ n),
      cs.length = ds.length →
      (cs ++ ds).Nodup →
      (∀ c ∈ cs, x.get c.val c.isLt = 0 ∧
        I.dualReducedProfit cStar uStar vStar c = 0 ∧ I.color c = cStar) →
      (∀ d ∈ ds, x.get d.val d.isLt = 0 ∧
        I.dualReducedProfit cStar uStar vStar d = 0 ∧ I.color d ≠ cStar) →
      (∀ i : Fin n, 0 ≤ x.get i.val i.isLt ∧ x.get i.val i.isLt ≤ 1) →
      (∀ i : Fin n, x.get i.val i.isLt = 0 ∨ x.get i.val i.isLt = 1) →
      (curW : ℝ) = I.lpWeight (fun i ↦ (x.get i.val i.isLt : ℝ)) →
      I.lpColorSlack (fun i ↦ (x.get i.val i.isLt : ℝ)) cStar = 1 →
      curW < I.capacity →
      let res := (walkPairTimed I.weight I.capacity cs ds curW x).val
      let resℝ : Fin n → ℝ := fun i ↦ (res.get i.val i.isLt : ℝ)
      (∀ i : Fin n, 0 ≤ resℝ i ∧ resℝ i ≤ 1) ∧
      I.lpWeight resℝ ≤ (I.capacity : ℝ) ∧
      ((I.capacity : ℤ) ≤ curW + (cs.map I.weight).sum + (ds.map I.weight).sum →
        I.lpWeight resℝ = (I.capacity : ℝ)) ∧
      (curW + (cs.map I.weight).sum + (ds.map I.weight).sum < (I.capacity : ℤ) →
        (Finset.univ.filter fun i : Fin n ↦ 0 < resℝ i ∧ resℝ i < 1) = ∅) ∧
      I.lpColorSlack resℝ cStar = 1 ∧
      (∀ i : Fin n, i ∉ cs ++ ds → resℝ i = (x.get i.val i.isLt : ℝ)) ∧
      (∀ i ∈ cs ++ ds, I.dualReducedProfit cStar uStar vStar i = 0) ∧
      ((Finset.univ.filter fun i : Fin n ↦ 0 < resℝ i ∧ resℝ i < 1) = ∅ ∨
        ∃ a b : Fin n, a ≠ b ∧
          (Finset.univ.filter fun i : Fin n ↦ 0 < resℝ i ∧ resℝ i < 1) = {a, b} ∧
          (I.weight a : ℝ) * (I.dualSlackSign cStar b : ℝ) ≠
            (I.weight b : ℝ) * (I.dualSlackSign cStar a : ℝ))
  | [], [], curW, x, _, _, _, _, hbnd, hint, hcw, hcs, hlt => by
      dsimp only [walkPairTimed, Timed.tick_val, Timed.pure_val]
      have hmt : (Finset.univ.filter fun i : Fin n ↦
          0 < (x.get i.val i.isLt : ℝ) ∧ (x.get i.val i.isLt : ℝ) < 1) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and, not_lt]
        intro hpos
        rcases hint i with h0 | h1
        · linarith [show (x.get i.val i.isLt : ℝ) = 0 by exact_mod_cast h0]
        · exact le_of_eq (by exact_mod_cast h1.symm)
      refine ⟨fun i ↦ ⟨by exact_mod_cast (hbnd i).1, by exact_mod_cast (hbnd i).2⟩,
        by rw [← hcw]; exact_mod_cast le_of_lt hlt, fun h ↦ by simp at h; omega,
        fun _ ↦ hmt, hcs, fun _ _ ↦ rfl, fun _ h ↦ by simp at h, Or.inl hmt⟩
  | [], _ :: _, _, _, hlen, _, _, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _, _, _, _, _, _ => by simp at hlen
  | c :: cs, d :: ds, curW, x, hlen, hnd, hcs_p, hds_p, hbnd, hint, hcw, hcs, hlt => by
      have hne : c ≠ d := fun h ↦ by
        subst h
        exact (List.nodup_cons.mp hnd).1 (List.mem_append_right _ List.mem_cons_self)
      have hc0 := (hcs_p c List.mem_cons_self).1
      have hc_d := (hcs_p c List.mem_cons_self).2.1
      have hc_col := (hcs_p c List.mem_cons_self).2.2
      have hd0 := (hds_p d List.mem_cons_self).1
      have hd_d := (hds_p d List.mem_cons_self).2.1
      have hd_col := (hds_p d List.mem_cons_self).2.2
      have hinc_pos : 0 < I.weight c + I.weight d := add_pos (I.weight_pos c) (I.weight_pos d)
      dsimp only [walkPairTimed]
      by_cases hbr : (I.capacity : ℤ) ≤ curW + (I.weight c + I.weight d)
      · simp only [hbr, ↓reduceIte, Timed.tick_val, Timed.pure_val]
        set θ : ℚ := ((I.capacity - curW : ℤ) : ℚ) / ((I.weight c + I.weight d : ℤ) : ℚ)
        have hθ_pos : 0 < θ := div_pos (by exact_mod_cast (by omega : 0 < (I.capacity : ℤ) - curW))
          (by exact_mod_cast hinc_pos)
        have hθ_le : θ ≤ 1 := (div_le_one (by exact_mod_cast hinc_pos)).mpr
          (by exact_mod_cast (by omega : (I.capacity : ℤ) - curW ≤ I.weight c + I.weight d))
        let res := ((x.set c.val c.isLt θ).set d.val d.isLt θ)
        let resℝ : Fin n → ℝ := fun i ↦ (res.get i.val i.isLt : ℝ)
        have hres_get : ∀ i : Fin n, res.get i.val i.isLt =
            if i = d then θ else if i = c then θ else x.get i.val i.isLt := fun i ↦ by
          by_cases hid : i = d
          · subst hid; simp [res, SizedArray.get_set_self]
          · have hned : i.val ≠ d.val := fun h ↦ hid (Fin.ext h)
            simp only [res, SizedArray.get_set_ne _ _ _ hned, hid, ↓reduceIte]
            by_cases hic : i = c
            · subst hic; simp [SizedArray.get_set_self]
            · have hnec : i.val ≠ c.val := fun h ↦ hic (Fin.ext h)
              simp [SizedArray.get_set_ne _ _ _ hnec, hic]
        have hres_bnd : ∀ i : Fin n, 0 ≤ resℝ i ∧ resℝ i ≤ 1 := fun i ↦ by
          dsimp only [resℝ]; rw [hres_get i]
          split_ifs
          · exact ⟨by exact_mod_cast le_of_lt hθ_pos, by exact_mod_cast hθ_le⟩
          · exact ⟨by exact_mod_cast le_of_lt hθ_pos, by exact_mod_cast hθ_le⟩
          · exact ⟨by exact_mod_cast (hbnd i).1, by exact_mod_cast (hbnd i).2⟩
        have hdiff_vec : ∀ i : Fin n,
            resℝ i - (x.get i.val i.isLt : ℝ) =
              if i = d then (θ : ℝ) else if i = c then (θ : ℝ) else 0 := fun i ↦ by
          dsimp only [resℝ]; rw [hres_get i]
          by_cases hid : i = d
          · subst hid; simp [hd0]
          · by_cases hic : i = c
            · subst hic; simp [hid, hc0]
            · simp [hid, hic]
        have hw_eq : I.lpWeight resℝ = (I.capacity : ℝ) := by
          have hdw : I.lpWeight resℝ - I.lpWeight (fun i ↦ (x.get i.val i.isLt : ℝ)) =
              (θ : ℝ) * ((I.weight c : ℝ) + (I.weight d : ℝ)) := by
            simp only [lpWeight_def, ← Finset.sum_sub_distrib, ← mul_sub, hdiff_vec,
              mul_ite, mul_zero]
            have hite : ∀ i : Fin n, (if i = d then (I.weight i : ℝ) * (θ : ℝ)
                else if i = c then (I.weight i : ℝ) * (θ : ℝ) else 0) =
                if i = d then (I.weight d : ℝ) * (θ : ℝ)
                else if i = c then (I.weight c : ℝ) * (θ : ℝ) else 0 := fun i ↦ by
              split_ifs with hd hc <;> [subst hd; subst hc; rfl] <;> rfl
            simp_rw [hite, finset_sum_pair hne.symm]
            ring
          have hθw : (θ : ℝ) * ((I.weight c : ℝ) + (I.weight d : ℝ)) =
              (I.capacity : ℝ) - (curW : ℝ) := by
            have hq : θ * ((I.weight c : ℚ) + (I.weight d : ℚ)) =
                (I.capacity : ℚ) - (curW : ℚ) := by
              dsimp only [θ]
              have hdq : ((I.weight c + I.weight d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hinc_pos.ne'
              field_simp [hdq]; push_cast; ring
            exact_mod_cast hq
          linarith
        have hc_eq : I.lpColorSlack resℝ cStar = 1 := by
          have hdc : I.lpColorSlack resℝ cStar -
              I.lpColorSlack (fun i ↦ (x.get i.val i.isLt : ℝ)) cStar = 0 := by
            rw [← I.dualSlackSign_mul_sum_eq cStar resℝ,
              ← I.dualSlackSign_mul_sum_eq cStar (fun i ↦ (x.get i.val i.isLt : ℝ)),
              ← Finset.sum_sub_distrib]
            simp only [← mul_sub, hdiff_vec, mul_ite, mul_zero]
            have hite : ∀ i : Fin n,
                (if i = d then (I.dualSlackSign cStar i : ℝ) * (θ : ℝ)
                 else if i = c then (I.dualSlackSign cStar i : ℝ) * (θ : ℝ) else 0) =
                if i = d then (I.dualSlackSign cStar d : ℝ) * (θ : ℝ)
                else if i = c then (I.dualSlackSign cStar c : ℝ) * (θ : ℝ) else 0 := fun i ↦ by
              split_ifs with hd hc <;> [subst hd; subst hc; rfl] <;> rfl
            simp_rw [hite, finset_sum_pair hne.symm, dualSlackSign_def, hc_col, hd_col]
            simp
          linarith
        have hnotmem : ∀ i : Fin n, i ∉ (c :: cs) ++ (d :: ds) →
            resℝ i = (x.get i.val i.isLt : ℝ) := fun i hi ↦ by
          have hic : i ≠ c := fun h ↦ hi (h ▸ List.mem_append_left _ List.mem_cons_self)
          have hid : i ≠ d := fun h ↦ hi (h ▸ List.mem_append_right _ List.mem_cons_self)
          dsimp only [resℝ]; rw [hres_get i]; simp [hic, hid]
        have hall_d : ∀ i ∈ (c :: cs) ++ (d :: ds),
            I.dualReducedProfit cStar uStar vStar i = 0 := fun i hi ↦ by
          rw [List.mem_append] at hi
          rcases hi with h1 | h2
          · exact (hcs_p i h1).2.1
          · exact (hds_p i h2).2.1
        have hlt_false : ¬ (curW + ((c :: cs).map I.weight).sum + ((d :: ds).map I.weight).sum <
            (I.capacity : ℤ)) := by
          have hs1 : 0 ≤ (cs.map I.weight).sum := List.sum_nonneg fun z hz ↦ by
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz; exact le_of_lt (I.weight_pos k)
          have hs2 : 0 ≤ (ds.map I.weight).sum := List.sum_nonneg fun z hz ↦ by
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz; exact le_of_lt (I.weight_pos k)
          simp only [List.map_cons, List.sum_cons]
          omega
        refine ⟨hres_bnd, le_of_eq hw_eq, fun _ ↦ hw_eq, fun h ↦ absurd h hlt_false, hc_eq,
          hnotmem, hall_d, ?_⟩
        rcases eq_or_lt_of_le hθ_le with h1 | hlt1
        · left
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and, not_lt]
          rw [hres_get i, h1]
          split_ifs
          · norm_num
          · norm_num
          · intro hpos
            rcases hint i with hx0 | hx1
            · linarith [show (x.get i.val i.isLt : ℝ) = 0 by exact_mod_cast hx0]
            · exact le_of_eq (by exact_mod_cast hx1.symm)
        · right
          refine ⟨c, d, hne, ?_, ?_⟩
          · ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            rw [hres_get i]
            constructor
            · rintro ⟨hp, hl⟩
              by_cases hid : i = d
              · exact Or.inr hid
              · by_cases hic : i = c
                · exact Or.inl hic
                · simp only [hid, ↓reduceIte, hic] at hp hl
                  rcases hint i with hx0 | hx1
                  · linarith [show (x.get i.val i.isLt : ℝ) = 0 by exact_mod_cast hx0]
                  · linarith [show (x.get i.val i.isLt : ℝ) = 1 by exact_mod_cast hx1]
            · rintro (rfl | rfl)
              · simp only [hne, ↓reduceIte]
                exact ⟨by exact_mod_cast hθ_pos, by exact_mod_cast hlt1⟩
              · simp only [↓reduceIte]
                exact ⟨by exact_mod_cast hθ_pos, by exact_mod_cast hlt1⟩
          · simp only [dualSlackSign_def, hc_col, hd_col, ↓reduceIte, Rat.cast_neg, Rat.cast_one]
            have : (I.weight c : ℝ) * -1 ≠ (I.weight d : ℝ) * 1 := by
              have hwc : (0 : ℝ) < I.weight c := by exact_mod_cast I.weight_pos c
              have hwd : (0 : ℝ) < I.weight d := by exact_mod_cast I.weight_pos d
              linarith
            exact this
      · simp only [hbr, ↓reduceIte, Timed.tick_val]
        let x2 := (x.set c.val c.isLt 1).set d.val d.isLt 1
        have hx2_get : ∀ i : Fin n, x2.get i.val i.isLt =
            if i = d then 1 else if i = c then 1 else x.get i.val i.isLt := fun i ↦ by
          by_cases hid : i = d
          · subst hid; simp [x2, SizedArray.get_set_self]
          · have hned : i.val ≠ d.val := fun h ↦ hid (Fin.ext h)
            simp only [x2, SizedArray.get_set_ne _ _ _ hned, hid, ↓reduceIte]
            by_cases hic : i = c
            · subst hic; simp [SizedArray.get_set_self]
            · have hnec : i.val ≠ c.val := fun h ↦ hic (Fin.ext h)
              simp [SizedArray.get_set_ne _ _ _ hnec, hic]
        have hnd' : (cs ++ ds).Nodup := by
          have := hnd
          rw [List.cons_append, List.nodup_cons] at this
          have hnd2 := (List.nodup_append.mp this.2)
          exact List.nodup_append.mpr ⟨hnd2.1, (List.nodup_cons.mp hnd2.2.1).2,
            fun i hi1 j hi2 ↦ hnd2.2.2 i hi1 j (List.mem_cons_of_mem _ hi2)⟩
        have hc_nmem : c ∉ cs ++ ds := fun h ↦ (List.nodup_cons.mp hnd).1 (by
          rcases List.mem_append.mp h with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
        have hd_nmem : d ∉ cs ++ ds := fun h ↦ by
          have h1 := List.nodup_append.mp (List.nodup_cons.mp hnd).2
          rcases List.mem_append.mp h with hc1 | hd1
          · exact h1.2.2 d hc1 d List.mem_cons_self rfl
          · exact (List.nodup_cons.mp h1.2.1).1 hd1
        have hdiff_vec : ∀ i : Fin n,
            (x2.get i.val i.isLt : ℝ) - (x.get i.val i.isLt : ℝ) =
              if i = d then 1 else if i = c then 1 else 0 := fun i ↦ by
          rw [hx2_get i]
          by_cases hid : i = d
          · subst hid; simp [hd0]
          · by_cases hic : i = c
            · subst hic; simp [hid, hc0]
            · simp [hid, hic]
        have hw2 : ((curW + (I.weight c + I.weight d) : ℤ) : ℝ) =
            I.lpWeight (fun i ↦ (x2.get i.val i.isLt : ℝ)) := by
          have hdw : I.lpWeight (fun i ↦ (x2.get i.val i.isLt : ℝ)) -
              I.lpWeight (fun i ↦ (x.get i.val i.isLt : ℝ)) =
              (I.weight c : ℝ) + (I.weight d : ℝ) := by
            simp only [lpWeight_def, ← Finset.sum_sub_distrib, ← mul_sub, hdiff_vec,
              mul_ite, mul_one, mul_zero]
            have hite : ∀ i : Fin n,
                (if i = d then (I.weight i : ℝ) else if i = c then (I.weight i : ℝ) else 0) =
                if i = d then (I.weight d : ℝ) else if i = c then (I.weight c : ℝ) else 0 :=
              fun i ↦ by split_ifs with hd hc <;> [subst hd; subst hc; rfl] <;> rfl
            simp_rw [hite, finset_sum_pair hne.symm]
            ring
          push_cast; linarith
        have hc2 : I.lpColorSlack (fun i ↦ (x2.get i.val i.isLt : ℝ)) cStar = 1 := by
          have hdc : I.lpColorSlack (fun i ↦ (x2.get i.val i.isLt : ℝ)) cStar -
              I.lpColorSlack (fun i ↦ (x.get i.val i.isLt : ℝ)) cStar = 0 := by
            rw [← I.dualSlackSign_mul_sum_eq cStar, ← I.dualSlackSign_mul_sum_eq cStar,
              ← Finset.sum_sub_distrib]
            simp only [← mul_sub, hdiff_vec, mul_ite, mul_one, mul_zero]
            have hite : ∀ i : Fin n,
                (if i = d then (I.dualSlackSign cStar i : ℝ)
                 else if i = c then (I.dualSlackSign cStar i : ℝ) else 0) =
                if i = d then (I.dualSlackSign cStar d : ℝ)
                else if i = c then (I.dualSlackSign cStar c : ℝ) else 0 := fun i ↦ by
              split_ifs with hd hc <;> [subst hd; subst hc; rfl] <;> rfl
            simp_rw [hite, finset_sum_pair hne.symm, dualSlackSign_def, hc_col, hd_col]
            simp
          linarith
        have hih := walkPairTimed_spec I cStar uStar vStar cs ds
          (curW + (I.weight c + I.weight d)) x2
          (by simp only [List.length_cons] at hlen; omega) hnd'
          (fun c' hc' ↦ by
            have hne_c' : c' ≠ c := fun h ↦ hc_nmem (h ▸ List.mem_append_left _ hc')
            have hne_d' : c' ≠ d := fun h ↦ hd_nmem (h ▸ List.mem_append_left _ hc')
            rw [hx2_get c', ite_eq_right_iff.mpr fun h ↦ absurd h hne_d',
              ite_eq_right_iff.mpr fun h ↦ absurd h hne_c']
            exact hcs_p c' (List.mem_cons_of_mem _ hc'))
          (fun d' hd' ↦ by
            have hne_c' : d' ≠ c := fun h ↦ hc_nmem (h ▸ List.mem_append_right _ hd')
            have hne_d' : d' ≠ d := fun h ↦ hd_nmem (h ▸ List.mem_append_right _ hd')
            rw [hx2_get d', ite_eq_right_iff.mpr fun h ↦ absurd h hne_d',
              ite_eq_right_iff.mpr fun h ↦ absurd h hne_c']
            exact hds_p d' (List.mem_cons_of_mem _ hd'))
          (fun i ↦ by rw [hx2_get i]; split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩;
            exact ⟨zero_le_one, le_rfl⟩; exact hbnd i])
          (fun i ↦ by rw [hx2_get i]; split_ifs <;> [exact Or.inr rfl; exact Or.inr rfl;
            exact hint i])
          hw2 hc2 (by omega)
        dsimp only at hih
        refine ⟨hih.1, hih.2.1, fun hle_w ↦ hih.2.2.1 (by
            simp only [List.map_cons, List.sum_cons] at hle_w; omega),
          fun hlt_w ↦ hih.2.2.2.1 (by
            simp only [List.map_cons, List.sum_cons] at hlt_w; omega),
          hih.2.2.2.2.1, ?_, ?_, hih.2.2.2.2.2.2.2⟩
        · intro i hi
          have hi' : i ∉ cs ++ ds := fun h ↦ hi (by
            rcases List.mem_append.mp h with h1 | h2
            · exact List.mem_append_left _ (List.mem_cons_of_mem _ h1)
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
          have hic : i ≠ c := fun h ↦ hi (h ▸ List.mem_append_left _ List.mem_cons_self)
          have hid : i ≠ d := fun h ↦ hi (h ▸ List.mem_append_right _ List.mem_cons_self)
          rw [hih.2.2.2.2.2.1 i hi', hx2_get i, ite_eq_right_iff.mpr fun h ↦ absurd h hid,
            ite_eq_right_iff.mpr fun h ↦ absurd h hic]
        · intro i hi
          rcases List.mem_append.mp hi with h1 | h2
          · exact (hcs_p i h1).2.1
          · exact (hds_p i h2).2.1

end ColoredKnapsack

end Papers.arxiv_2609_17713
