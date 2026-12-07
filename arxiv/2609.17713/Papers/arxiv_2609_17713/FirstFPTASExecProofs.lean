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

public import Papers.arxiv_2609_17713.Defs
public import Papers.arxiv_2609_17713.Structure
public import Papers.arxiv_2609_17713.FirstDP
public import Papers.arxiv_2609_17713.StepModel
public import Papers.arxiv_2609_17713.FirstFPTASExec

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Stage-Transition, Completeness, and Terminal-Scan Proofs for `firstFPTASExec`

This module establishes the loop invariants for the memoized bottom-up push-DP implementation
`ColoredKnapsack.firstFPTASCore`: stage soundness preservation (`firstFPTASPushStage_spec`),
prefix completeness (`firstFPTASExecDP_spec`), stage-loop execution step bounds
(`firstFPTASExecDP_steps_le`), and terminal-scan correctness (`firstFPTASTermScan_spec`).
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-! ### Loop Invariant Helper and Stage Push-Cell Invariants -/

private theorem stepRange_invariant {α : Type*} (P : ℕ → α → Prop) (stepCost : ℕ)
    (body : ℕ → α → Timed α) :
    ∀ (len i : ℕ) (s : α),
      P i s →
      (∀ j s', i ≤ j → j < i + len → P j s' → P (j + 1) (body j s').val) →
      P (i + len) (stepRange i len stepCost body s).val
  | 0, i, s, hP, _ => by simpa using hP
  | len + 1, i, s, hP, hstep => by
      have hi := hstep i s (le_refl i) (by omega) hP
      have ih := stepRange_invariant P stepCost body len (i + 1) (body i s).val hi
        fun j s' hj1 hj2 hPj ↦ hstep j s' (by omega) (by omega) hPj
      simpa [stepRange_succ, Nat.add_assoc, Nat.add_comm 1 len] using ih

private theorem stageCellSound_relax_noPack {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n)
    (st : FirstStage n width) (aMaxN : ℕ)
    (tbl : SizedArray (WithTop ℤ × Option (Bool × ℕ × ℕ))
      ((n + 1) * (n + 1) * (aMaxN + 1) * width))
    (hsnd : I.StageCellSound pHat zMin zMax ord i hi st ⟨aMaxN, tbl⟩)
    {t d a r : ℕ} (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ st.aMax) (hr : r < width)
    {w : ℤ}
    (hst : (st.table.get (firstIdx n st.aMax width t d a r)
      (firstIdx_lt ht hd ha hr)).1 = (w : WithTop ℤ))
    (ha0 : I.resetColorOrd ord i hi a ≤ aMaxN) (hwcap : w ≤ I.capacity) :
    I.StageCellSound pHat zMin zMax ord i hi st
      ⟨aMaxN, (tbl.relaxSA (firstIdx n aMaxN width t d (I.resetColorOrd ord i hi a) r)
        (firstIdx_lt ht hd ha0 hr) w (false, d, a)).val⟩ := by
  intro t' d' a' r' ht' hd' ha' hr'
  dsimp only
  intro hfin'
  let idx := firstIdx n aMaxN width t d (I.resetColorOrd ord i hi a) r
  let idx' := firstIdx n aMaxN width t' d' a' r'
  rcases SizedArray.get_relaxSA_eq_or tbl idx idx'
      (firstIdx_lt ht hd ha0 hr) (firstIdx_lt ht' hd' ha' hr') w (false, d, a) with
      heq | ⟨hidx_eq, hnew⟩
  · have hget : ((tbl.relaxSA idx (firstIdx_lt ht hd ha0 hr) w (false, d, a)).val.get idx'
        (firstIdx_lt ht' hd' ha' hr')) = tbl.get idx' (firstIdx_lt ht' hd' ha' hr') := heq
    have hfin0 : (tbl.get (firstIdx n aMaxN width t' d' a' r')
        (firstIdx_lt ht' hd' ha' hr')).1 < ⊤ := by
      change (tbl.get idx' (firstIdx_lt ht' hd' ha' hr')).1 < ⊤
      rw [← hget]
      exact hfin'
    rcases hsnd t' d' a' r' ht' hd' ha' hr' hfin0 with ⟨w', hw', hcap', hrest⟩
    refine ⟨w', ?_, hcap', ?_⟩
    · change ((tbl.relaxSA idx (firstIdx_lt ht hd ha0 hr) w (false, d, a)).val.get idx'
        (firstIdx_lt ht' hd' ha' hr')).1 = (w' : WithTop ℤ)
      rw [hget]; exact hw'
    · exact hrest.imp fun take ⟨dPrev, aPrev, h2, hdisj⟩ ↦
        ⟨dPrev, aPrev, by
          change ((tbl.relaxSA idx (firstIdx_lt ht hd ha0 hr) w (false, d, a)).val.get idx'
            (firstIdx_lt ht' hd' ha' hr')).2 = some (take, dPrev, aPrev)
          rw [hget]; exact h2, hdisj⟩
  · obtain ⟨ht_eq, hd_eq, ha_eq, hr_eq⟩ :=
      firstIdx_inj hd' hd ha' ha0 hr' hr hidx_eq
    have hnew' : (tbl.relaxSA idx (firstIdx_lt ht hd ha0 hr) w (false, d, a)).val.get idx'
        (firstIdx_lt ht' hd' ha' hr') = ((w : WithTop ℤ), some (false, d, a)) := hnew
    rw [hnew']
    refine ⟨w, rfl, hwcap, false, d, a, rfl,
      Or.inl ⟨rfl, ha, ha_eq.symm, hd_eq.symm, ?_⟩⟩
    simpa [ht_eq, hd_eq, hr_eq] using hst

private theorem stageCellSound_relax_pack {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (hwidth : width = Int.toNat (zMax - zMin + 1))
    (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n)
    (st : FirstStage n width) (aMaxN : ℕ)
    (tbl : SizedArray (WithTop ℤ × Option (Bool × ℕ × ℕ))
      ((n + 1) * (n + 1) * (aMaxN + 1) * width))
    (hsnd : I.StageCellSound pHat zMin zMax ord i hi st ⟨aMaxN, tbl⟩)
    {t d a r : ℕ} (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ st.aMax) (hr : r < width)
    {w0 : ℤ}
    (hst : (st.table.get (firstIdx n st.aMax width t d a r)
      (firstIdx_lt ht hd ha hr)).1 = (w0 : WithTop ℤ))
    (hpk : t + 1 ≤ n ∧ d + firstDPSigma (I.resetColorOrd ord i hi a) d ≤ n ∧
      I.resetColorOrd ord i hi a + 1 ≤ aMaxN ∧
      zMin ≤ (zMin + (r : ℤ)) + pHat (ord.get i hi) ∧
      (zMin + (r : ℤ)) + pHat (ord.get i hi) ≤ zMax ∧
      w0 + I.weight (ord.get i hi) ≤ I.capacity ∧
      Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin) < width) :
    I.StageCellSound pHat zMin zMax ord i hi st
      ⟨aMaxN, (tbl.relaxSA
        (firstIdx n aMaxN width (t + 1)
          (d + firstDPSigma (I.resetColorOrd ord i hi a) d)
          (I.resetColorOrd ord i hi a + 1)
          (Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin)))
        (firstIdx_lt hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2)
        (w0 + I.weight (ord.get i hi)) (true, d, a)).val⟩ := by
  intro t' d' a' r' ht' hd' ha' hr'
  dsimp only
  intro hfin'
  let a0 := I.resetColorOrd ord i hi a
  let d't := d + firstDPSigma a0 d
  let z' := (zMin + (r : ℤ)) + pHat (ord.get i hi)
  let r't := Int.toNat (z' - zMin)
  let w' := w0 + I.weight (ord.get i hi)
  let idx := firstIdx n aMaxN width (t + 1) d't (a0 + 1) r't
  let idx' := firstIdx n aMaxN width t' d' a' r'
  rcases SizedArray.get_relaxSA_eq_or tbl idx idx'
      (firstIdx_lt hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2)
      (firstIdx_lt ht' hd' ha' hr') w' (true, d, a) with heq | ⟨hidx_eq, hnew⟩
  · have hget : ((tbl.relaxSA idx (firstIdx_lt hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2)
        w' (true, d, a)).val.get idx' (firstIdx_lt ht' hd' ha' hr')) =
        tbl.get idx' (firstIdx_lt ht' hd' ha' hr') := heq
    have hfin0 : (tbl.get (firstIdx n aMaxN width t' d' a' r')
        (firstIdx_lt ht' hd' ha' hr')).1 < ⊤ := by
      change (tbl.get idx' (firstIdx_lt ht' hd' ha' hr')).1 < ⊤
      rw [← hget]
      exact hfin'
    rcases hsnd t' d' a' r' ht' hd' ha' hr' hfin0 with ⟨w1, hw1, hcap1, hrest⟩
    refine ⟨w1, ?_, hcap1, ?_⟩
    · change ((tbl.relaxSA idx (firstIdx_lt hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2)
        w' (true, d, a)).val.get idx' (firstIdx_lt ht' hd' ha' hr')).1 = (w1 : WithTop ℤ)
      rw [hget]; exact hw1
    · exact hrest.imp fun take ⟨dPrev, aPrev, h2, hdisj⟩ ↦
        ⟨dPrev, aPrev, by
          change ((tbl.relaxSA idx (firstIdx_lt hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2)
            w' (true, d, a)).val.get idx' (firstIdx_lt ht' hd' ha' hr')).2 =
            some (take, dPrev, aPrev)
          rw [hget]; exact h2, hdisj⟩
  · obtain ⟨ht_eq, hd_eq, ha_eq, hr_eq⟩ :=
      firstIdx_inj hd' hpk.2.1 ha' hpk.2.2.1 hr' hpk.2.2.2.2.2.2 hidx_eq
    have hnew' : (tbl.relaxSA idx (firstIdx_lt hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2)
        w' (true, d, a)).val.get idx' (firstIdx_lt ht' hd' ha' hr') =
      ((w' : WithTop ℤ), some (true, d, a)) := hnew
    rw [hnew']
    refine ⟨w', rfl, hpk.2.2.2.2.2.1, true, d, a, rfl,
      Or.inr ⟨rfl, by omega, by omega, hd, ha, ha_eq.symm, hd_eq.symm, ?_, w0, ?_, rfl⟩⟩
    · have hback : (zMin + (r' : ℤ)) - pHat (ord.get i hi) = zMin + (r : ℤ) := by
        have hz_lo : zMin ≤ z' := hpk.2.2.2.1
        rw [hr_eq]
        dsimp only [r't, z'] at hz_lo ⊢
        omega
      rw [hback]
      have hz_hi : zMin + (r : ℤ) ≤ zMax := by
        rw [hwidth] at hr
        omega
      refine ⟨by omega, hz_hi, by simpa using hr⟩
    · have hback : (zMin + (r' : ℤ)) - pHat (ord.get i hi) = zMin + (r : ℤ) := by
        have hz_lo : zMin ≤ z' := hpk.2.2.2.1
        rw [hr_eq]
        dsimp only [r't, z'] at hz_lo ⊢
        omega
      have hr_back : Int.toNat (((zMin + (r' : ℤ)) - pHat (ord.get i hi)) - zMin) = r := by
        rw [hback]
        omega
      have ht_back : t' - 1 = t := by omega
      simpa [ht_back, hr_back] using hst

private def FirstPushPackCond (width : ℕ) (I : ColoredKnapsack n m) (pHat : Fin n → ℤ)
    (zMin zMax : ℤ) (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n)
    (aMaxN t d a r : ℕ) (w : ℤ) : Prop :=
  t + 1 ≤ n ∧ d + firstDPSigma (I.resetColorOrd ord i hi a) d ≤ n ∧
  I.resetColorOrd ord i hi a + 1 ≤ aMaxN ∧
  zMin ≤ (zMin + (r : ℤ)) + pHat (ord.get i hi) ∧
  (zMin + (r : ℤ)) + pHat (ord.get i hi) ≤ zMax ∧
  w + I.weight (ord.get i hi) ≤ I.capacity ∧
  Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin) < width

private def firstPushPackTbl {width : ℕ} (I : ColoredKnapsack n m) (pHat : Fin n → ℤ)
    (zMin : ℤ) (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n)
    (t d a r aMaxN : ℕ) (w : ℤ)
    (tbl1 : SizedArray (WithTop ℤ × Option (Bool × ℕ × ℕ))
      ((n + 1) * (n + 1) * (aMaxN + 1) * width))
    (h1 : t + 1 ≤ n) (h2 : d + firstDPSigma (I.resetColorOrd ord i hi a) d ≤ n)
    (h3 : I.resetColorOrd ord i hi a + 1 ≤ aMaxN)
    (h4 : Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin) < width) :
    SizedArray (WithTop ℤ × Option (Bool × ℕ × ℕ))
      ((n + 1) * (n + 1) * (aMaxN + 1) * width) :=
  (tbl1.relaxSA (firstIdx n aMaxN width (t + 1)
      (d + firstDPSigma (I.resetColorOrd ord i hi a) d)
      (I.resetColorOrd ord i hi a + 1)
      (Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin)))
    (firstIdx_lt h1 h2 h3 h4) (w + I.weight (ord.get i hi)) (true, d, a)).val

private theorem firstFPTASPushCell_preserves_sound {width : ℕ} (pHat : Fin n → ℤ)
    (zMin zMax : ℤ) (hwidth : width = Int.toNat (zMax - zMin + 1))
    (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n)
    (st : FirstStage n width) (t d a r : ℕ) (nxt : FirstStage n width)
    (hsnd : I.StageCellSound pHat zMin zMax ord i hi st nxt) :
    I.StageCellSound pHat zMin zMax ord i hi st
      (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r nxt).val := by
  rcases nxt with ⟨aMaxN, tbl0⟩
  rw [I.firstFPTASPushCell_def]
  by_cases hb : t ≤ n ∧ d ≤ n ∧ a ≤ st.aMax ∧ r < width
  · rw [dite_eq_left_of_eq_true (eq_true hb)]
    by_cases hfin : (st.table.get (firstIdx n st.aMax width t d a r)
        (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)).1 < ⊤
    · rw [dite_eq_left_of_eq_true (eq_true hfin), Timed.tick_val, Timed.bind_val]
      dsimp only
      let w := (st.table.get (firstIdx n st.aMax width t d a r)
        (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)).1.untop (ne_of_lt hfin)
      have hst : (st.table.get (firstIdx n st.aMax width t d a r)
          (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)).1 = (w : WithTop ℤ) :=
        (WithTop.coe_untop _ (ne_of_lt hfin)).symm
      by_cases hnp : I.resetColorOrd ord i hi a ≤ aMaxN ∧ w ≤ I.capacity
      · have h1 : I.StageCellSound pHat zMin zMax ord i hi st
            ⟨aMaxN, (tbl0.relaxSA (firstIdx n aMaxN width t d (I.resetColorOrd ord i hi a) r)
              (firstIdx_lt hb.1 hb.2.1 hnp.1 hb.2.2.2) w (false, d, a)).val⟩ :=
          I.stageCellSound_relax_noPack pHat zMin zMax ord i hi st aMaxN tbl0 hsnd
            hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hst hnp.1 hnp.2
        rw [dite_eq_left_of_eq_true (eq_true hnp)]
        by_cases hpk : FirstPushPackCond width I pHat zMin zMax ord i hi aMaxN t d a r w
        · dsimp only [FirstPushPackCond] at hpk
          rw [dite_eq_left_of_eq_true (eq_true hpk)]
          exact I.stageCellSound_relax_pack pHat zMin zMax hwidth ord i hi st aMaxN _ h1
            hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hst hpk
        · dsimp only [FirstPushPackCond] at hpk
          rw [dite_eq_right_of_eq_false (eq_false hpk)]
          exact h1
      · rw [dite_eq_right_of_eq_false (eq_false hnp)]
        by_cases hpk : FirstPushPackCond width I pHat zMin zMax ord i hi aMaxN t d a r w
        · dsimp only [FirstPushPackCond] at hpk
          rw [dite_eq_left_of_eq_true (eq_true hpk)]
          exact I.stageCellSound_relax_pack pHat zMin zMax hwidth ord i hi st aMaxN tbl0 hsnd
            hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hst hpk
        · dsimp only [FirstPushPackCond] at hpk
          rw [dite_eq_right_of_eq_false (eq_false hpk)]
          exact hsnd
    · rw [dite_eq_right_of_eq_false (eq_false hfin), Timed.tick_val, Timed.pure_val]
      exact hsnd
  · rw [dite_eq_right_of_eq_false (eq_false hb), Timed.pure_val]
    exact hsnd

private theorem firstFPTASPushCell_mono {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n)
    (st : FirstStage n width) (t d a r : ℕ) (aMaxN : ℕ)
    (tbl0 : SizedArray (WithTop ℤ × Option (Bool × ℕ × ℕ))
      ((n + 1) * (n + 1) * (aMaxN + 1) * width))
    (t' d' a' r' : ℕ) (ht' : t' ≤ n) (hd' : d' ≤ n) (ha' : a' ≤ aMaxN) (hr' : r' < width) :
    let res := (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r ⟨aMaxN, tbl0⟩).val
    have ha'' : a' ≤ res.aMax := by
      rw [I.firstFPTASPushCell_aMax pHat zMin zMax ord i hi st t d a r ⟨aMaxN, tbl0⟩]
      exact ha'
    (res.table.get (firstIdx n res.aMax width t' d' a' r') (firstIdx_lt ht' hd' ha'' hr')).1 ≤
      (tbl0.get (firstIdx n aMaxN width t' d' a' r') (firstIdx_lt ht' hd' ha' hr')).1 := by
  suffices ∀ (res : FirstStage n width)
      (tblOut : SizedArray (WithTop ℤ × Option (Bool × ℕ × ℕ))
        ((n + 1) * (n + 1) * (aMaxN + 1) * width)),
      res = ⟨aMaxN, tblOut⟩ →
      (tblOut.get (firstIdx n aMaxN width t' d' a' r') (firstIdx_lt ht' hd' ha' hr')).1 ≤
        (tbl0.get (firstIdx n aMaxN width t' d' a' r') (firstIdx_lt ht' hd' ha' hr')).1 →
      ∀ (ha'' : a' ≤ res.aMax),
        (res.table.get (firstIdx n res.aMax width t' d' a' r')
          (firstIdx_lt ht' hd' ha'' hr')).1 ≤
          (tbl0.get (firstIdx n aMaxN width t' d' a' r') (firstIdx_lt ht' hd' ha' hr')).1 by
    by_cases hb : t ≤ n ∧ d ≤ n ∧ a ≤ st.aMax ∧ r < width
    · by_cases hfin : (st.table.get (firstIdx n st.aMax width t d a r)
          (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)).1 < ⊤
      · let w := (st.table.get (firstIdx n st.aMax width t d a r)
          (firstIdx_lt hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)).1.untop (ne_of_lt hfin)
        let tbl1 := (if hnp : I.resetColorOrd ord i hi a ≤ aMaxN ∧ w ≤ I.capacity then
          tbl0.relaxSA (firstIdx n aMaxN width t d (I.resetColorOrd ord i hi a) r)
            (firstIdx_lt hb.1 hb.2.1 hnp.1 hb.2.2.2) w (false, d, a)
        else Timed.pure tbl0).val
        have h1 : (tbl1.get (firstIdx n aMaxN width t' d' a' r')
            (firstIdx_lt ht' hd' ha' hr')).1 ≤
            (tbl0.get (firstIdx n aMaxN width t' d' a' r') (firstIdx_lt ht' hd' ha' hr')).1 := by
          dsimp only [tbl1]
          split_ifs with hnp
          · exact SizedArray.get_relaxSA_mono tbl0 _ _
              (firstIdx_lt hb.1 hb.2.1 hnp.1 hb.2.2.2) (firstIdx_lt ht' hd' ha' hr') w
              (false, d, a)
          · exact le_refl _
        by_cases hpk : FirstPushPackCond width I pHat zMin zMax ord i hi aMaxN t d a r w
        · dsimp only [FirstPushPackCond] at hpk
          let tbl2 := firstPushPackTbl I pHat zMin ord i hi t d a r aMaxN w tbl1
            hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2
          have h2 : (tbl2.get (firstIdx n aMaxN width t' d' a' r')
              (firstIdx_lt ht' hd' ha' hr')).1 ≤
              (tbl0.get (firstIdx n aMaxN width t' d' a' r') (firstIdx_lt ht' hd' ha' hr')).1 :=
            le_trans (SizedArray.get_relaxSA_mono tbl1 _ _
              (firstIdx_lt hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2)
              (firstIdx_lt ht' hd' ha' hr') _ _) h1
          have hres : (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r
              ⟨aMaxN, tbl0⟩).val = ⟨aMaxN, tbl2⟩ := by
            rw [I.firstFPTASPushCell_def, dite_eq_left_of_eq_true (eq_true hb),
              dite_eq_left_of_eq_true (eq_true hfin), Timed.tick_val, Timed.bind_val]
            dsimp only
            rw [dite_eq_left_of_eq_true (eq_true hpk)]
            rfl
          exact this _ tbl2 hres h2 (by rw [I.firstFPTASPushCell_aMax]; exact ha')
        · dsimp only [FirstPushPackCond] at hpk
          have hres : (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r
              ⟨aMaxN, tbl0⟩).val = ⟨aMaxN, tbl1⟩ := by
            rw [I.firstFPTASPushCell_def, dite_eq_left_of_eq_true (eq_true hb),
              dite_eq_left_of_eq_true (eq_true hfin), Timed.tick_val, Timed.bind_val]
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false hpk)]
            rfl
          exact this _ tbl1 hres h1 (by rw [I.firstFPTASPushCell_aMax]; exact ha')
      · have hres : (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r
            ⟨aMaxN, tbl0⟩).val = ⟨aMaxN, tbl0⟩ := by
          rw [I.firstFPTASPushCell_def, dite_eq_left_of_eq_true (eq_true hb),
            dite_eq_right_of_eq_false (eq_false hfin), Timed.tick_val, Timed.pure_val]
        exact this _ tbl0 hres (le_refl _) (by rw [I.firstFPTASPushCell_aMax]; exact ha')
    · have hres : (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r
          ⟨aMaxN, tbl0⟩).val = ⟨aMaxN, tbl0⟩ := by
        rw [I.firstFPTASPushCell_def, dite_eq_right_of_eq_false (eq_false hb), Timed.pure_val]
      exact this _ tbl0 hres (le_refl _) (by rw [I.firstFPTASPushCell_aMax]; exact ha')
  rintro res tblOut rfl hle ha''
  exact hle

private theorem firstFPTASPushCell_noPack_le {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n)
    (st : FirstStage n width) (t d a r : ℕ)
    (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ st.aMax) (hr : r < width)
    (aMaxN : ℕ) (tbl0 : SizedArray (WithTop ℤ × Option (Bool × ℕ × ℕ))
      ((n + 1) * (n + 1) * (aMaxN + 1) * width))
    (w : ℤ)
    (hst : (st.table.get (firstIdx n st.aMax width t d a r)
      (firstIdx_lt ht hd ha hr)).1 = (w : WithTop ℤ))
    (ha0 : I.resetColorOrd ord i hi a ≤ aMaxN) (hwcap : w ≤ I.capacity) :
    let res := (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r ⟨aMaxN, tbl0⟩).val
    have ha'' : I.resetColorOrd ord i hi a ≤ res.aMax := by
      rw [I.firstFPTASPushCell_aMax pHat zMin zMax ord i hi st t d a r ⟨aMaxN, tbl0⟩]
      exact ha0
    (res.table.get (firstIdx n res.aMax width t d (I.resetColorOrd ord i hi a) r)
      (firstIdx_lt ht hd ha'' hr)).1 ≤ (w : WithTop ℤ) := by
  suffices ∀ (res : FirstStage n width)
      (tblOut : SizedArray (WithTop ℤ × Option (Bool × ℕ × ℕ))
        ((n + 1) * (n + 1) * (aMaxN + 1) * width)),
      res = ⟨aMaxN, tblOut⟩ →
      (tblOut.get (firstIdx n aMaxN width t d (I.resetColorOrd ord i hi a) r)
        (firstIdx_lt ht hd ha0 hr)).1 ≤ (w : WithTop ℤ) →
      ∀ (ha'' : I.resetColorOrd ord i hi a ≤ res.aMax),
        (res.table.get (firstIdx n res.aMax width t d (I.resetColorOrd ord i hi a) r)
          (firstIdx_lt ht hd ha'' hr)).1 ≤ (w : WithTop ℤ) by
    have hb : t ≤ n ∧ d ≤ n ∧ a ≤ st.aMax ∧ r < width := ⟨ht, hd, ha, hr⟩
    have hfin : (st.table.get (firstIdx n st.aMax width t d a r)
        (firstIdx_lt ht hd ha hr)).1 < ⊤ := by
      rw [hst]; exact WithTop.coe_lt_top w
    have hw_eq : (st.table.get (firstIdx n st.aMax width t d a r)
        (firstIdx_lt ht hd ha hr)).1.untop (ne_of_lt hfin) = w := by
      rw [WithTop.untop_eq_iff]; exact hst
    let tbl1 := (tbl0.relaxSA (firstIdx n aMaxN width t d (I.resetColorOrd ord i hi a) r)
      (firstIdx_lt ht hd ha0 hr) w (false, d, a)).val
    have h1 : (tbl1.get (firstIdx n aMaxN width t d (I.resetColorOrd ord i hi a) r)
        (firstIdx_lt ht hd ha0 hr)).1 ≤ (w : WithTop ℤ) :=
      SizedArray.get_relaxSA_self_le tbl0
        (firstIdx n aMaxN width t d (I.resetColorOrd ord i hi a) r)
        (firstIdx_lt ht hd ha0 hr) w (false, d, a)
    have hnp : I.resetColorOrd ord i hi a ≤ aMaxN ∧
        (st.table.get (firstIdx n st.aMax width t d a r)
          (firstIdx_lt ht hd ha hr)).1.untop (ne_of_lt hfin) ≤ I.capacity := by
      rw [hw_eq]; exact ⟨ha0, hwcap⟩
    by_cases hpk : FirstPushPackCond width I pHat zMin zMax ord i hi aMaxN t d a r w
    · dsimp only [FirstPushPackCond] at hpk
      let tbl2 := firstPushPackTbl I pHat zMin ord i hi t d a r aMaxN w tbl1
        hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2
      have h2 : (tbl2.get (firstIdx n aMaxN width t d (I.resetColorOrd ord i hi a) r)
          (firstIdx_lt ht hd ha0 hr)).1 ≤ (w : WithTop ℤ) :=
        le_trans (SizedArray.get_relaxSA_mono tbl1 _ _
          (firstIdx_lt hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2)
          (firstIdx_lt ht hd ha0 hr) _ _) h1
      have hres : (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r
          ⟨aMaxN, tbl0⟩).val = ⟨aMaxN, tbl2⟩ := by
        rw [I.firstFPTASPushCell_def, dite_eq_left_of_eq_true (eq_true hb),
          dite_eq_left_of_eq_true (eq_true hfin), Timed.tick_val, Timed.bind_val]
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hnp)]
        have hpk' : t + 1 ≤ n ∧ d + firstDPSigma (I.resetColorOrd ord i hi a) d ≤ n ∧
            I.resetColorOrd ord i hi a + 1 ≤ aMaxN ∧
            zMin ≤ (zMin + (r : ℤ)) + pHat (ord.get i hi) ∧
            (zMin + (r : ℤ)) + pHat (ord.get i hi) ≤ zMax ∧
            (st.table.get (firstIdx n st.aMax width t d a r)
              (firstIdx_lt ht hd ha hr)).1.untop (ne_of_lt hfin) +
              I.weight (ord.get i hi) ≤ I.capacity ∧
            Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin) < width := by
          simpa [hw_eq] using hpk
        rw [dite_eq_left_of_eq_true (eq_true hpk')]
        simp only [Timed.map_val, hw_eq]
        rfl
      exact this _ tbl2 hres h2
        (by rw [I.firstFPTASPushCell_aMax]; exact ha0)
    · dsimp only [FirstPushPackCond] at hpk
      have hres : (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r
          ⟨aMaxN, tbl0⟩).val = ⟨aMaxN, tbl1⟩ := by
        rw [I.firstFPTASPushCell_def, dite_eq_left_of_eq_true (eq_true hb),
          dite_eq_left_of_eq_true (eq_true hfin), Timed.tick_val, Timed.bind_val]
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hnp)]
        have hpk' : ¬(t + 1 ≤ n ∧ d + firstDPSigma (I.resetColorOrd ord i hi a) d ≤ n ∧
            I.resetColorOrd ord i hi a + 1 ≤ aMaxN ∧
            zMin ≤ (zMin + (r : ℤ)) + pHat (ord.get i hi) ∧
            (zMin + (r : ℤ)) + pHat (ord.get i hi) ≤ zMax ∧
            (st.table.get (firstIdx n st.aMax width t d a r)
              (firstIdx_lt ht hd ha hr)).1.untop (ne_of_lt hfin) +
              I.weight (ord.get i hi) ≤ I.capacity ∧
            Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin) < width) := by
          simpa [hw_eq] using hpk
        rw [dite_eq_right_of_eq_false (eq_false hpk')]
        simp only [Timed.pure_val, hw_eq]
        rfl
      exact this _ tbl1 hres h1
        (by rw [I.firstFPTASPushCell_aMax]; exact ha0)
  rintro res tblOut rfl hle ha''
  exact hle

private theorem firstFPTASPushCell_pack_le {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n)
    (st : FirstStage n width) (t d a r : ℕ)
    (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ st.aMax) (hr : r < width)
    (aMaxN : ℕ) (tbl0 : SizedArray (WithTop ℤ × Option (Bool × ℕ × ℕ))
      ((n + 1) * (n + 1) * (aMaxN + 1) * width))
    (w0 : ℤ)
    (hst : (st.table.get (firstIdx n st.aMax width t d a r)
      (firstIdx_lt ht hd ha hr)).1 = (w0 : WithTop ℤ))
    (hpk : t + 1 ≤ n ∧ d + firstDPSigma (I.resetColorOrd ord i hi a) d ≤ n ∧
      I.resetColorOrd ord i hi a + 1 ≤ aMaxN ∧
      zMin ≤ (zMin + (r : ℤ)) + pHat (ord.get i hi) ∧
      (zMin + (r : ℤ)) + pHat (ord.get i hi) ≤ zMax ∧
      w0 + I.weight (ord.get i hi) ≤ I.capacity ∧
      Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin) < width) :
    let res := (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r ⟨aMaxN, tbl0⟩).val
    have ha'' : I.resetColorOrd ord i hi a + 1 ≤ res.aMax := by
      rw [I.firstFPTASPushCell_aMax pHat zMin zMax ord i hi st t d a r ⟨aMaxN, tbl0⟩]
      exact hpk.2.2.1
    (res.table.get (firstIdx n res.aMax width (t + 1)
        (d + firstDPSigma (I.resetColorOrd ord i hi a) d)
        (I.resetColorOrd ord i hi a + 1)
        (Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin)))
      (firstIdx_lt hpk.1 hpk.2.1 ha'' hpk.2.2.2.2.2.2)).1 ≤
      ((w0 + I.weight (ord.get i hi) : ℤ) : WithTop ℤ) := by
  suffices ∀ (res : FirstStage n width)
      (tblOut : SizedArray (WithTop ℤ × Option (Bool × ℕ × ℕ))
        ((n + 1) * (n + 1) * (aMaxN + 1) * width)),
      res = ⟨aMaxN, tblOut⟩ →
      (tblOut.get (firstIdx n aMaxN width (t + 1)
          (d + firstDPSigma (I.resetColorOrd ord i hi a) d)
          (I.resetColorOrd ord i hi a + 1)
          (Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin)))
        (firstIdx_lt hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2)).1 ≤
        ((w0 + I.weight (ord.get i hi) : ℤ) : WithTop ℤ) →
      ∀ (ha'' : I.resetColorOrd ord i hi a + 1 ≤ res.aMax),
        (res.table.get (firstIdx n res.aMax width (t + 1)
            (d + firstDPSigma (I.resetColorOrd ord i hi a) d)
            (I.resetColorOrd ord i hi a + 1)
            (Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin)))
          (firstIdx_lt hpk.1 hpk.2.1 ha'' hpk.2.2.2.2.2.2)).1 ≤
          ((w0 + I.weight (ord.get i hi) : ℤ) : WithTop ℤ) by
    have hb : t ≤ n ∧ d ≤ n ∧ a ≤ st.aMax ∧ r < width := ⟨ht, hd, ha, hr⟩
    have hfin : (st.table.get (firstIdx n st.aMax width t d a r)
        (firstIdx_lt ht hd ha hr)).1 < ⊤ := by
      rw [hst]; exact WithTop.coe_lt_top w0
    have hw_eq : (st.table.get (firstIdx n st.aMax width t d a r)
        (firstIdx_lt ht hd ha hr)).1.untop (ne_of_lt hfin) = w0 := by
      rw [WithTop.untop_eq_iff]; exact hst
    let tbl1 := (if hnp : I.resetColorOrd ord i hi a ≤ aMaxN ∧ w0 ≤ I.capacity then
      tbl0.relaxSA (firstIdx n aMaxN width t d (I.resetColorOrd ord i hi a) r)
        (firstIdx_lt ht hd hnp.1 hr) w0 (false, d, a)
    else Timed.pure tbl0).val
    let tbl2 := firstPushPackTbl I pHat zMin ord i hi t d a r aMaxN w0 tbl1
      hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2
    have hres : (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r
        ⟨aMaxN, tbl0⟩).val = ⟨aMaxN, tbl2⟩ := by
      rw [I.firstFPTASPushCell_def]
      rw [dite_eq_left_of_eq_true (eq_true hb), dite_eq_left_of_eq_true (eq_true hfin),
        Timed.tick_val, Timed.bind_val]
      dsimp only
      have hpk' : t + 1 ≤ n ∧ d + firstDPSigma (I.resetColorOrd ord i hi a) d ≤ n ∧
          I.resetColorOrd ord i hi a + 1 ≤ aMaxN ∧
          zMin ≤ (zMin + (r : ℤ)) + pHat (ord.get i hi) ∧
          (zMin + (r : ℤ)) + pHat (ord.get i hi) ≤ zMax ∧
          (st.table.get (firstIdx n st.aMax width t d a r)
            (firstIdx_lt ht hd ha hr)).1.untop (ne_of_lt hfin) +
            I.weight (ord.get i hi) ≤ I.capacity ∧
          Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin) < width := by
        simpa [hw_eq] using hpk
      rw [dite_eq_left_of_eq_true (eq_true hpk')]
      simp only [Timed.map_val, hw_eq]
      rfl
    have hle : (tbl2.get (firstIdx n aMaxN width (t + 1)
          (d + firstDPSigma (I.resetColorOrd ord i hi a) d)
          (I.resetColorOrd ord i hi a + 1)
          (Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin)))
        (firstIdx_lt hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2)).1 ≤
        ((w0 + I.weight (ord.get i hi) : ℤ) : WithTop ℤ) :=
      SizedArray.get_relaxSA_self_le tbl1
        (firstIdx n aMaxN width (t + 1)
          (d + firstDPSigma (I.resetColorOrd ord i hi a) d)
          (I.resetColorOrd ord i hi a + 1)
          (Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin)))
        (firstIdx_lt hpk.1 hpk.2.1 hpk.2.2.1 hpk.2.2.2.2.2.2)
        (w0 + I.weight (ord.get i hi)) (true, d, a)
    exact this _ tbl2 hres hle (by rw [I.firstFPTASPushCell_aMax]; exact hpk.2.2.1)
  rintro res tblOut rfl hle ha''
  exact hle

private def PushedFrom {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n)
    (st : FirstStage n width) (aMaxNext : ℕ) (Done : ℕ → ℕ → ℕ → ℕ → Prop)
    (nxt : FirstStage n width) : Prop :=
  nxt.aMax = aMaxNext ∧
  I.StageCellSound pHat zMin zMax ord i hi st nxt ∧
  ∀ (t d a r : ℕ) (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ st.aMax) (hr : r < width),
    Done t d a r →
    ∀ w0 : ℤ,
      (st.table.get (firstIdx n st.aMax width t d a r)
        (firstIdx_lt ht hd ha hr)).1 = (w0 : WithTop ℤ) →
      (∀ (ha0 : I.resetColorOrd ord i hi a ≤ nxt.aMax), w0 ≤ I.capacity →
        (nxt.table.get (firstIdx n nxt.aMax width t d (I.resetColorOrd ord i hi a) r)
          (firstIdx_lt ht hd ha0 hr)).1 ≤ (w0 : WithTop ℤ)) ∧
      (∀ (ht' : t + 1 ≤ n)
          (hd' : d + firstDPSigma (I.resetColorOrd ord i hi a) d ≤ n)
          (ha' : I.resetColorOrd ord i hi a + 1 ≤ nxt.aMax)
          (_hzlo : zMin ≤ (zMin + (r : ℤ)) + pHat (ord.get i hi))
          (_hzhi : (zMin + (r : ℤ)) + pHat (ord.get i hi) ≤ zMax)
          (_hwcap : w0 + I.weight (ord.get i hi) ≤ I.capacity)
          (hr' : Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin) < width),
        (nxt.table.get (firstIdx n nxt.aMax width (t + 1)
            (d + firstDPSigma (I.resetColorOrd ord i hi a) d)
            (I.resetColorOrd ord i hi a + 1)
            (Int.toNat ((zMin + (r : ℤ)) + pHat (ord.get i hi) - zMin)))
          (firstIdx_lt ht' hd' ha' hr')).1 ≤
          ((w0 + I.weight (ord.get i hi) : ℤ) : WithTop ℤ))

private theorem pushedFrom_stepCell {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (hwidth : width = Int.toNat (zMax - zMin + 1))
    (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n)
    (st : FirstStage n width) (aMaxNext : ℕ) (Done : ℕ → ℕ → ℕ → ℕ → Prop)
    (t d a r : ℕ) (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ st.aMax) (hr : r < width)
    (nxt : FirstStage n width) (hp : I.PushedFrom pHat zMin zMax ord i hi st aMaxNext Done nxt) :
    I.PushedFrom pHat zMin zMax ord i hi st aMaxNext
      (fun t' d' a' r' ↦ Done t' d' a' r' ∨ (t' = t ∧ d' = d ∧ a' = a ∧ r' = r))
      (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r nxt).val := by
  rcases hp with ⟨haMax, hsnd, hdone⟩
  rcases nxt with ⟨aMax0, tbl0⟩
  dsimp only at haMax
  subst haMax
  refine ⟨I.firstFPTASPushCell_aMax pHat zMin zMax ord i hi st t d a r ⟨aMax0, tbl0⟩,
    I.firstFPTASPushCell_preserves_sound pHat zMin zMax hwidth ord i hi st t d a r
      ⟨aMax0, tbl0⟩ hsnd,
    ?_⟩
  intro t' d' a' r' ht' hd' ha' hr' hD w0 hst
  have hmono_le : ∀ {tt dd aa rr} (htt : tt ≤ n) (hdd : dd ≤ n) (haa : aa ≤ aMax0)
      (hrr : rr < width) (haa' : aa ≤ (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r
        ⟨aMax0, tbl0⟩).val.aMax),
      ((I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r ⟨aMax0, tbl0⟩).val.table.get
        (firstIdx n (I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r
          ⟨aMax0, tbl0⟩).val.aMax width tt dd aa rr)
        (firstIdx_lt htt hdd haa' hrr)).1 ≤
      (tbl0.get (firstIdx n aMax0 width tt dd aa rr) (firstIdx_lt htt hdd haa hrr)).1 := by
    intro tt dd aa rr htt hdd haa hrr haa'
    exact I.firstFPTASPushCell_mono pHat zMin zMax ord i hi st t d a r aMax0 tbl0
      tt dd aa rr htt hdd haa hrr
  rcases hD with hD_old | ⟨rfl, rfl, rfl, rfl⟩
  · have hold := hdone t' d' a' r' ht' hd' ha' hr' hD_old w0 hst
    refine ⟨?_, ?_⟩
    · intro ha0 hwcap
      have ha0' : I.resetColorOrd ord i hi a' ≤ aMax0 := by
        simpa [I.firstFPTASPushCell_aMax] using ha0
      exact le_trans (hmono_le ht' hd' ha0' hr' ha0) (hold.1 ha0' hwcap)
    · intro ht'' hd'' ha'' hzlo hzhi hwcap hr''
      have ha0' : I.resetColorOrd ord i hi a' + 1 ≤ aMax0 := by
        simpa [I.firstFPTASPushCell_aMax] using ha''
      exact le_trans (hmono_le ht'' hd'' ha0' hr'' ha'')
        (hold.2 ht'' hd'' ha0' hzlo hzhi hwcap hr'')
  · refine ⟨?_, ?_⟩
    · intro ha0 hwcap
      have ha0' : I.resetColorOrd ord i hi a' ≤ aMax0 := by
        simpa [I.firstFPTASPushCell_aMax] using ha0
      simpa using I.firstFPTASPushCell_noPack_le pHat zMin zMax ord i hi st t' d' a' r'
        ht' hd' ha' hr' aMax0 tbl0 w0 hst ha0' hwcap
    · intro ht'' hd'' ha'' hzlo hzhi hwcap hr''
      have ha0' : I.resetColorOrd ord i hi a' + 1 ≤ aMax0 := by
        simpa [I.firstFPTASPushCell_aMax] using ha''
      exact I.firstFPTASPushCell_pack_le pHat zMin zMax ord i hi st t' d' a' r'
        ht' hd' ha' hr' aMax0 tbl0 w0 hst
        ⟨ht'', hd'', ha0', hzlo, hzhi, hwcap, hr''⟩

private theorem pushedFrom_mono_done {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (ord : SizedArray (Fin n) n) (i : ℕ) (hi : i < n)
    (st : FirstStage n width) (aMaxNext : ℕ) {D₁ D₂ : ℕ → ℕ → ℕ → ℕ → Prop}
    (himp : ∀ t d a r, D₂ t d a r → D₁ t d a r) {nxt : FirstStage n width}
    (hp : I.PushedFrom pHat zMin zMax ord i hi st aMaxNext D₁ nxt) :
    I.PushedFrom pHat zMin zMax ord i hi st aMaxNext D₂ nxt :=
  ⟨hp.1, hp.2.1, fun t d a r ht hd ha hr hD ↦ hp.2.2 t d a r ht hd ha hr (himp t d a r hD)⟩

private theorem firstFPTASPushStage_spec {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (hwidth : width = Int.toNat (zMax - zMin + 1))
    (ord : SizedArray (Fin n) n) (blockSize : SizedArray ℕ n)
    {i : ℕ} (hi : i < n) {st : FirstStage n width} {rest : List (FirstStage n width)}
    (hprev : HistSound I pHat zMin zMax ord blockSize width i (st :: rest)) :
    let res := I.firstFPTASPushStage pHat zMin zMax ord blockSize width i (st :: rest)
    let aMaxNext := blockSize.get i hi
    HistSound I pHat zMin zMax ord blockSize width (i + 1) res.val ∧
    (∃ nxt, res.val = nxt :: st :: rest ∧
      I.PushedFrom pHat zMin zMax ord i hi st aMaxNext
        (fun t d a r ↦ t ≤ n ∧ d ≤ n ∧ a ≤ st.aMax ∧ r < width) nxt) ∧
    res.steps ≤
      (n + 1) * (n + 1) * (width + 1) * (aMaxNext + 1) +
        (n + 1) * (n + 1) * (7 * width + 3) * (st.aMax + 1) + 2 := by
  let aMaxNext := blockSize.get i hi
  let szNext := (n + 1) * (n + 1) * (aMaxNext + 1) * width
  let initTbl := (SizedArray.mkTimed szNext
    ((⊤ : WithTop ℤ), (none : Option (Bool × ℕ × ℕ)))).val
  let nxt0 : FirstStage n width := ⟨aMaxNext, initTbl⟩
  have hn0 : I.PushedFrom pHat zMin zMax ord i hi st aMaxNext (fun _ _ _ _ ↦ False) nxt0 := by
    refine ⟨rfl, ?_, fun _ _ _ _ _ _ _ _ hF ↦ False.elim hF⟩
    intro t d a r ht hd ha hr
    dsimp only
    intro hfin
    change (initTbl.get (firstIdx n aMaxNext width t d a r) _).1 < ⊤ at hfin
    dsimp only [initTbl, szNext] at hfin
    rw [SizedArray.get_mkTimed] at hfin
    simp at hfin
  let PT : ℕ → FirstStage n width → Prop := fun kT nxt ↦
    I.PushedFrom pHat zMin zMax ord i hi st aMaxNext
      (fun t' d' a' r' ↦ t' < kT ∧ d' ≤ n ∧ a' ≤ st.aMax ∧ r' < width) nxt
  have hPT0 : PT 0 nxt0 := pushedFrom_mono_done I pHat zMin zMax ord i hi st aMaxNext
    (fun _ _ _ _ h ↦ by omega) hn0
  have hloop := stepRange_const_spec PT 1
    ((n + 1) * (st.aMax + 1) * (7 * width + 2))
    (fun t nxtT ↦
      stepRange 0 (n + 1) 1 (fun d nxtD ↦
        stepRange 0 (st.aMax + 1) 1 (fun a nxtA ↦
          stepRange 0 width 1 (fun r nxtR ↦
            I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r nxtR)
            nxtA)
          nxtD)
        nxtT)
    (n + 1) 0 nxt0 hPT0
    fun t nxtT _ ht hPT => by
      have ht_le : t ≤ n := by omega
      let PD : ℕ → FirstStage n width → Prop := fun kD nxt ↦
        I.PushedFrom pHat zMin zMax ord i hi st aMaxNext
          (fun t' d' a' r' ↦
            (t' < t ∨ (t' = t ∧ d' < kD)) ∧ d' ≤ n ∧ a' ≤ st.aMax ∧ r' < width) nxt
      have hPD0 : PD 0 nxtT := pushedFrom_mono_done I pHat zMin zMax ord i hi st aMaxNext
        (fun t' d' a' r' h ↦ by
          rcases h with ⟨h1 | ⟨_, h2⟩, h3⟩
          · exact ⟨h1, h3⟩
          · omega) hPT
      have hD := stepRange_const_spec PD 1
        ((st.aMax + 1) * (7 * width + 1))
        (fun d nxtD ↦
          stepRange 0 (st.aMax + 1) 1 (fun a nxtA ↦
            stepRange 0 width 1 (fun r nxtR ↦
              I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r nxtR)
              nxtA)
            nxtD)
        (n + 1) 0 nxtT hPD0
        fun d nxtD _ hd hPD => by
          have hd_le : d ≤ n := by omega
          let PA : ℕ → FirstStage n width → Prop := fun kA nxt ↦
            I.PushedFrom pHat zMin zMax ord i hi st aMaxNext
              (fun t' d' a' r' ↦
                (t' < t ∨ (t' = t ∧ d' < d) ∨ (t' = t ∧ d' = d ∧ a' < kA)) ∧
                  d' ≤ n ∧ a' ≤ st.aMax ∧ r' < width) nxt
          have hPA0 : PA 0 nxtD := pushedFrom_mono_done I pHat zMin zMax ord i hi st aMaxNext
            (fun t' d' a' r' h ↦ by
              rcases h with ⟨h1 | h2 | ⟨_, _, h3⟩, h4⟩
              · exact ⟨Or.inl h1, h4⟩
              · exact ⟨Or.inr h2, h4⟩
              · omega) hPD
          have hA := stepRange_const_spec PA 1 (width * 7)
            (fun a nxtA ↦
              stepRange 0 width 1 (fun r nxtR ↦
                I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r nxtR)
                nxtA)
            (st.aMax + 1) 0 nxtD hPA0
            fun a nxtA _ ha hPA => by
              have ha_le : a ≤ st.aMax := by omega
              let PR : ℕ → FirstStage n width → Prop := fun kR nxt ↦
                I.PushedFrom pHat zMin zMax ord i hi st aMaxNext
                  (fun t' d' a' r' ↦
                    (t' < t ∨ (t' = t ∧ d' < d) ∨ (t' = t ∧ d' = d ∧ a' < a) ∨
                      (t' = t ∧ d' = d ∧ a' = a ∧ r' < kR)) ∧
                      d' ≤ n ∧ a' ≤ st.aMax ∧ r' < width) nxt
              have hPR0 : PR 0 nxtA :=
                pushedFrom_mono_done I pHat zMin zMax ord i hi st aMaxNext
                  (fun t' d' a' r' h ↦ by
                    rcases h with ⟨h1 | h2 | h3 | ⟨_, _, _, h4⟩, h5⟩
                    · exact ⟨Or.inl h1, h5⟩
                    · exact ⟨Or.inr (Or.inl h2), h5⟩
                    · exact ⟨Or.inr (Or.inr h3), h5⟩
                    · omega) hPA
              have hR := stepRange_const_spec PR 1 6
                (fun r nxtR ↦ I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r nxtR)
                width 0 nxtA hPR0
                fun r nxtR _ hr hPR => by
                  have hr_lt : r < width := by omega
                  refine ⟨?_,
                    I.firstFPTASPushCell_steps_le pHat zMin zMax ord i hi st t d a r nxtR⟩
                  have hstep := I.pushedFrom_stepCell pHat zMin zMax hwidth ord i hi st aMaxNext _
                    t d a r ht_le hd_le ha_le hr_lt nxtR hPR
                  exact pushedFrom_mono_done I pHat zMin zMax ord i hi st aMaxNext
                    (fun t' d' a' r' h ↦ by
                      rcases h with ⟨h1 | h2 | h3 | ⟨rfl, rfl, rfl, h4⟩, h5⟩
                      · exact Or.inl ⟨Or.inl h1, h5⟩
                      · exact Or.inl ⟨Or.inr (Or.inl h2), h5⟩
                      · exact Or.inl ⟨Or.inr (Or.inr (Or.inl h3)), h5⟩
                      · rcases Nat.lt_succ_iff.mp h4 |> lt_or_eq_of_le with hlt | rfl
                        · exact Or.inl ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hlt⟩)), h5⟩
                        · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩) hstep
              refine ⟨?_, ?_⟩
              · exact pushedFrom_mono_done I pHat zMin zMax ord i hi st aMaxNext
                  (fun t' d' a' r' h ↦ by
                    rcases h with ⟨h1 | h2 | ⟨rfl, rfl, h3⟩, h4⟩
                    · exact ⟨Or.inl h1, h4⟩
                    · exact ⟨Or.inr (Or.inl h2), h4⟩
                    · rcases Nat.lt_succ_iff.mp h3 |> lt_or_eq_of_le with hlt | rfl
                      · exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hlt⟩)), h4⟩
                      · exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by omega⟩)), h4⟩)
                  hR.1
              · simpa using hR.2
          refine ⟨?_, ?_⟩
          · exact pushedFrom_mono_done I pHat zMin zMax ord i hi st aMaxNext
              (fun t' d' a' r' h ↦ by
                rcases h with ⟨h1 | ⟨rfl, h2⟩, h3⟩
                · exact ⟨Or.inl h1, h3⟩
                · rcases Nat.lt_succ_iff.mp h2 |> lt_or_eq_of_le with hlt | rfl
                  · exact ⟨Or.inr (Or.inl ⟨rfl, hlt⟩), h3⟩
                  · exact ⟨Or.inr (Or.inr ⟨rfl, rfl, by omega⟩), h3⟩)
              hA.1
          · have h1 : 1 ≤ width ∨ width = 0 := by omega
            nlinarith [hA.2]
      refine ⟨?_, ?_⟩
      · exact pushedFrom_mono_done I pHat zMin zMax ord i hi st aMaxNext
          (fun t' d' a' r' h ↦ by
            rcases Nat.lt_succ_iff.mp h.1 |> lt_or_eq_of_le with hlt | rfl
            · exact ⟨Or.inl hlt, h.2⟩
            · exact ⟨Or.inr ⟨rfl, by omega⟩, h.2⟩)
          hD.1
      · have h1 : 1 ≤ st.aMax + 1 := Nat.succ_pos _
        nlinarith [hD.2]
  have hfin_pf : I.PushedFrom pHat zMin zMax ord i hi st aMaxNext
      (fun t d a r ↦ t ≤ n ∧ d ≤ n ∧ a ≤ st.aMax ∧ r < width) _ :=
    pushedFrom_mono_done I pHat zMin zMax ord i hi st aMaxNext
      (fun t d a r h ↦ ⟨by omega, h.2⟩) hloop.1
  let loopVal := (stepRange 0 (n + 1) 1 (fun t nxtT ↦
    stepRange 0 (n + 1) 1 (fun d nxtD ↦
      stepRange 0 (st.aMax + 1) 1 (fun a nxtA ↦
        stepRange 0 width 1 (fun r nxtR ↦
          I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r nxtR)
          nxtA)
        nxtD)
      nxtT) nxt0).val
  have hres_eq :
      (I.firstFPTASPushStage pHat zMin zMax ord blockSize width i (st :: rest)).val =
        loopVal :: st :: rest := by
    rw [I.firstFPTASPushStage_def, dite_eq_left_of_eq_true (eq_true hi)]
    rfl
  refine ⟨?_, ⟨loopVal, hres_eq, hfin_pf⟩, ?_⟩
  · rw [hres_eq]
    exact HistSound.succ hi hprev rfl loopVal hfin_pf.1 hfin_pf.2.1
  · rw [I.firstFPTASPushStage_def, dite_eq_left_of_eq_true (eq_true hi)]
    dsimp only
    simp only [Timed.bind_steps, Timed.map_steps, SizedArray.readSA_steps,
      SizedArray.readSA_val, SizedArray.mkTimed_steps]
    have hloop_bd : (stepRange 0 (n + 1) 1 (fun t nxtT ↦
        stepRange 0 (n + 1) 1 (fun d nxtD ↦
          stepRange 0 (st.aMax + 1) 1 (fun a nxtA ↦
            stepRange 0 width 1 (fun r nxtR ↦
              I.firstFPTASPushCell pHat zMin zMax ord i hi st t d a r nxtR)
              nxtA)
            nxtD)
          nxtT) nxt0).steps ≤
        (n + 1) * (n + 1) * (st.aMax + 1) * (7 * width + 3) := by
      have h1 : 1 ≤ (n + 1) * (st.aMax + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      nlinarith [hloop.2]
    have hsz_bd : szNext ≤ (n + 1) * (n + 1) * (width + 1) * (aMaxNext + 1) := by
      dsimp only [szNext]
      nlinarith
    dsimp only [aMaxNext, nxt0, initTbl, szNext] at hloop_bd hsz_bd ⊢
    nlinarith [hloop_bd, hsz_bd]

theorem firstFPTASPushStage_steps_le {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (hwidth : width = Int.toNat (zMax - zMin + 1))
    (ord : SizedArray (Fin n) n) (blockSize : SizedArray ℕ n)
    {i : ℕ} (hi : i < n) {st : FirstStage n width} {rest : List (FirstStage n width)}
    (hprev : HistSound I pHat zMin zMax ord blockSize width i (st :: rest)) :
    (I.firstFPTASPushStage pHat zMin zMax ord blockSize width i (st :: rest)).steps ≤
      (n + 1) * (n + 1) * (width + 1) * (blockSize.get i hi + 1) +
        (n + 1) * (n + 1) * (7 * width + 3) * (st.aMax + 1) + 2 :=
  (I.firstFPTASPushStage_spec pHat zMin zMax hwidth ord blockSize hi hprev).2.2

/-! ### Prefix Completeness and Stage-Loop Step Bounds -/

/-- Stage-loop step bound and history soundness for arbitrary `zMin` and `zMax`. -/
theorem firstFPTASExecDP_steps_le {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (hwidth : width = Int.toNat (zMax - zMin + 1))
    (ord : SizedArray (Fin n) n) (blockSize : SizedArray ℕ n)
    (hblk_le : ∀ (j : ℕ) (hj : j < n), blockSize.get j hj ≤ n) :
    let st0 := (firstFPTASStage0 n width I.capacity zMin zMax).val
    let histRes :=
      stepRange 0 n 1 (I.firstFPTASPushStage pHat zMin zMax ord blockSize width) [st0]
    HistSound I pHat zMin zMax ord blockSize width n histRes.val ∧
    (∃ stN, histRes.val.head? = some stN ∧ stN.aMax ≤ n) ∧
    histRes.steps ≤
      (n + 1) * (n + 1) * (width + 1) * (∑ j ∈ Finset.range n,
        if hj : j < n then blockSize.get j hj + 1 else 0) +
      (n + 1) * (n + 1) * (7 * width + 3) * (1 + ∑ j ∈ Finset.range n,
        if hj : j < n then blockSize.get j hj + 1 else 0) + 3 * n := by
  let P : ℕ → List (FirstStage n width) → Prop := fun k hist ↦
    HistSound I pHat zMin zMax ord blockSize width k hist ∧
    (0 < k → ∀ (hk : k - 1 < n),
      ∃ st, hist.head? = some st ∧ st.aMax = blockSize.get (k - 1) hk)
  let st0 := (firstFPTASStage0 n width I.capacity zMin zMax).val
  have hP0 : P 0 [st0] := ⟨I.firstFPTASStage0_sound pHat zMin zMax ord blockSize width,
    fun hk _ ↦ by omega⟩
  let B : ℕ → ℕ := fun k ↦
    if hk : k < n then
      (n + 1) * (n + 1) * (width + 1) * (blockSize.get k hk + 1) +
        (n + 1) * (n + 1) * (7 * width + 3) *
          (if hk0 : 0 < k then blockSize.get (k - 1) (by omega) + 1 else 1) + 2
    else 0
  have hspec := stepRange_spec P 1
    (I.firstFPTASPushStage pHat zMin zMax ord blockSize width) B n 0 [st0] hP0
    fun k hist _ hk ⟨hsnd, hheadk⟩ ↦ by
      have hkn : k < n := by omega
      rcases hist with _ | ⟨st', rest⟩
      · obtain ⟨_, hhd, _⟩ := histSound_head_lt I hblk_le hsnd
        simp at hhd
      · have hstage := I.firstFPTASPushStage_spec pHat zMin zMax hwidth ord blockSize hkn hsnd
        rcases hstage with ⟨hsnd', ⟨nxt, hres_eq, hpf⟩, hsteps⟩
        have hsteps_B :
            (I.firstFPTASPushStage pHat zMin zMax ord blockSize width k (st' :: rest)).steps ≤
              B k := by
          dsimp only [B]
          rw [dite_eq_left_of_eq_true (eq_true hkn)]
          by_cases hk0 : 0 < k
          · obtain ⟨st'', hst''_eq, hst''_a⟩ := hheadk hk0 (by omega)
            simp only [List.head?_cons, Option.some.injEq] at hst''_eq
            subst hst''_eq
            rw [hst''_a] at hsteps
            rw [dite_eq_left_of_eq_true (eq_true hk0)]
            exact hsteps
          · have hst0_a : st'.aMax = 0 := by
              cases hsnd with
              | zero _ ha0 _ => exact ha0
              | succ _ _ _ _ _ _ => omega
            rw [hst0_a] at hsteps
            rw [dite_eq_right_of_eq_false (eq_false hk0)]
            exact hsteps
        exact ⟨⟨hsnd', fun _ _ ↦ ⟨nxt, by rw [hres_eq]; rfl, hpf.1⟩⟩, hsteps_B⟩
  rcases hspec with ⟨⟨hsndN, _⟩, hstepsN⟩
  have hsndN' : HistSound I pHat zMin zMax ord blockSize width n
      (stepRange 0 n 1 (I.firstFPTASPushStage pHat zMin zMax ord blockSize width) [st0]).val := by
    simpa [Nat.zero_add] using hsndN
  refine ⟨hsndN', histSound_head_lt I hblk_le hsndN', ?_⟩
  have hsumB :
      ∑ k ∈ Finset.range n, (B (0 + k) + 1) ≤
        (n + 1) * (n + 1) * (width + 1) * (∑ j ∈ Finset.range n,
          if hj : j < n then blockSize.get j hj + 1 else 0) +
        (n + 1) * (n + 1) * (7 * width + 3) * (1 + ∑ j ∈ Finset.range n,
          if hj : j < n then blockSize.get j hj + 1 else 0) + 3 * n := by
    have hsplit : ∀ k ∈ Finset.range n,
        B (0 + k) + 1 ≤
          (n + 1) * (n + 1) * (width + 1) *
            (if hk : k < n then blockSize.get k hk + 1 else 0) +
          (n + 1) * (n + 1) * (7 * width + 3) *
            (if hk0 : 0 < k then
              (if hk1 : k - 1 < n then blockSize.get (k - 1) hk1 + 1 else 0)
            else 1) + 3 := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      dsimp only [B]
      rw [Nat.zero_add, dite_eq_left_of_eq_true (eq_true hk_lt),
        dite_eq_left_of_eq_true (eq_true hk_lt)]
      by_cases hk0 : 0 < k
      · have hk1 : k - 1 < n := by omega
        rw [dite_eq_left_of_eq_true (eq_true hk0), dite_eq_left_of_eq_true (eq_true hk0),
          dite_eq_left_of_eq_true (eq_true hk1)]
      · rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_right_of_eq_false (eq_false hk0)]
    calc
      ∑ k ∈ Finset.range n, (B (0 + k) + 1)
          ≤ ∑ k ∈ Finset.range n,
              ((n + 1) * (n + 1) * (width + 1) *
                (if hk : k < n then blockSize.get k hk + 1 else 0) +
              (n + 1) * (n + 1) * (7 * width + 3) *
                (if hk0 : 0 < k then
                  (if hk1 : k - 1 < n then blockSize.get (k - 1) hk1 + 1 else 0)
                else 1) + 3) := Finset.sum_le_sum hsplit
      _ = (n + 1) * (n + 1) * (width + 1) * (∑ k ∈ Finset.range n,
            if hk : k < n then blockSize.get k hk + 1 else 0) +
          (n + 1) * (n + 1) * (7 * width + 3) * (∑ k ∈ Finset.range n,
            if hk0 : 0 < k then
              (if hk1 : k - 1 < n then blockSize.get (k - 1) hk1 + 1 else 0)
            else 1) + 3 * n := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_range, smul_eq_mul, Nat.mul_comm n 3]
      _ ≤ _ := by
          gcongr
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · simp
          · have hsplit_0 :
                ∑ k ∈ Finset.range n,
                  (if hk0 : 0 < k then
                    (if hk1 : k - 1 < n then blockSize.get (k - 1) hk1 + 1 else 0)
                  else 1) ≤
                1 + ∑ k ∈ Finset.range (n - 1),
                  (if hk : k < n then blockSize.get k hk + 1 else 0) := by
              have hrng : Finset.range n = insert 0 ((Finset.range (n - 1)).image (· + 1)) := by
                ext x
                simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
                constructor
                · intro hx
                  rcases Nat.eq_zero_or_pos x with rfl | hx_pos
                  · exact Or.inl rfl
                  · exact Or.inr ⟨x - 1, by omega, by omega⟩
                · rintro (rfl | ⟨a, ha, rfl⟩) <;> omega
              rw [hrng, Finset.sum_insert (by simp)]
              have hinj : ∀ a ∈ Finset.range (n - 1), ∀ b ∈ Finset.range (n - 1),
                  a + 1 = b + 1 → a = b := fun a _ b _ h ↦ by omega
              rw [Finset.sum_image hinj]
              simp only [Nat.lt_irrefl, ↓reduceDIte]
              apply Nat.add_le_add_left
              apply Finset.sum_le_sum
              intro u hu
              have hu_lt : u < n - 1 := Finset.mem_range.mp hu
              have hu_n : u < n := by omega
              simp [hu_n]
            refine le_trans hsplit_0 (Nat.add_le_add_left ?_ 1)
            exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le n 1))
  exact le_trans hstepsN hsumB

/-- Prefix completeness along any feasible subset whose prefixes stay inside `[zMin, zMax]`. -/
theorem firstFPTASExecDP_spec {width : ℕ} (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    (σ : Fin n ≃ Fin n) (ord : SizedArray (Fin n) n) (blockSize : SizedArray ℕ n)
    (hord : ∀ k : Fin n, ord.get k.val k.isLt = σ k)
    (hmono : Monotone (I.permute σ).color)
    (hblk : ∀ (j : ℕ) (hj : j < n),
      blockSize.get j hj = (I.colorClass (I.color (ord.get j hj))).card)
    (S' : Finset (Fin n)) (hwcap : (I.permute σ).totalWeight S' ≤ I.capacity)
    (hwin : ∀ k ≤ n,
      let Sk := S'.filter fun j ↦ j.val < k
      zMin ≤ ((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk ∧
      ((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk ≤ zMax)
    (hwidth : width = Int.toNat (zMax - zMin + 1)) :
    let st0 := (firstFPTASStage0 n width I.capacity zMin zMax).val
    let histRes :=
      stepRange 0 n 1 (I.firstFPTASPushStage pHat zMin zMax ord blockSize width) [st0]
    HistSound I pHat zMin zMax ord blockSize width n histRes.val ∧
    (∃ stN, histRes.val.head? = some stN ∧ stN.aMax ≤ n ∧
      let d := (I.permute σ).maxColorCount S'
      let a := (I.permute σ).currentColorCount n S'
      let z := ((I.permute σ).withProfit (pHat ∘ σ)).totalProfit S'
      ∃ (ht : S'.card ≤ n) (hd : d ≤ n) (ha : a ≤ stN.aMax)
          (hr : Int.toNat (z - zMin) < width),
        (stN.table.get (firstIdx n stN.aMax width S'.card d a (Int.toNat (z - zMin)))
          (firstIdx_lt ht hd ha hr)).1 ≤ ((I.permute σ).totalWeight S' : WithTop ℤ)) := by
  have hblk_le : ∀ (j : ℕ) (hj : j < n), blockSize.get j hj ≤ n := by
    intro j hj
    rw [hblk j hj]
    simpa using Finset.card_le_univ (I.colorClass (I.color (ord.get j hj)))
  let P : ℕ → List (FirstStage n width) → Prop := fun k hist ↦
    HistSound I pHat zMin zMax ord blockSize width k hist ∧
    (0 < k → ∀ (hk : k - 1 < n),
      ∃ st, hist.head? = some st ∧ st.aMax = blockSize.get (k - 1) hk) ∧
    (k ≤ n → ∃ st, hist.head? = some st ∧
      let Sk := S'.filter fun j ↦ j.val < k
      let d := (I.permute σ).maxColorCount Sk
      let a := (I.permute σ).currentColorCount k Sk
      let z := ((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk
      ∃ (ht : Sk.card ≤ n) (hd : d ≤ n) (ha : a ≤ st.aMax)
          (hr : Int.toNat (z - zMin) < width),
        (st.table.get (firstIdx n st.aMax width Sk.card d a (Int.toNat (z - zMin)))
          (firstIdx_lt ht hd ha hr)).1 ≤ ((I.permute σ).totalWeight Sk : WithTop ℤ))
  let st0 := (firstFPTASStage0 n width I.capacity zMin zMax).val
  have hS_cap_nonneg : (0 : ℤ) ≤ I.capacity := le_of_lt I.capacity_pos
  have hP0 : P 0 [st0] := by
    refine ⟨I.firstFPTASStage0_sound pHat zMin zMax ord blockSize width,
      fun hk _ ↦ by omega, fun hk0 ↦ ⟨st0, rfl, ?_⟩⟩
    have hSk : (S'.filter fun j : Fin n ↦ j.val < 0) = ∅ := by
      ext x; simp
    have hwin0 := hwin 0 hk0
    dsimp only at hwin0
    rw [hSk] at hwin0 ⊢
    simp only [maxColorCount_empty, currentColorCount_empty, totalProfit_empty,
      totalWeight_empty, Finset.card_empty] at hwin0 ⊢
    have hr0 : Int.toNat (0 - zMin) < width := by omega
    have h0 :
        zMin ≤ 0 ∧ 0 ≤ zMax ∧ (0 : ℤ) ≤ I.capacity ∧ Int.toNat (0 - zMin) < width :=
      ⟨hwin0.1, hwin0.2, hS_cap_nonneg, hr0⟩
    let arr0 := (SizedArray.mkTimed ((n + 1) * (n + 1) * 1 * width)
      ((⊤ : WithTop ℤ), (none : Option (Bool × ℕ × ℕ)))).val
    let tbl1 := (arr0.writeSA (firstIdx n 0 width 0 0 0 (Int.toNat (0 - zMin)))
      (firstIdx_lt (Nat.zero_le n) (Nat.zero_le n) (le_refl 0) hr0)
      ((0 : ℤ), some (false, 0, 0))).val
    have hst0_eq : st0 = ⟨0, tbl1⟩ := by
      dsimp only [st0]
      rw [firstFPTASStage0_def, Timed.bind_val, dite_eq_left_of_eq_true (eq_true h0)]
      rfl
    refine ⟨Nat.zero_le n, Nat.zero_le n, by rw [hst0_eq], hr0, ?_⟩
    suffices ∀ (st' : FirstStage n width)
        (tbl' : SizedArray (WithTop ℤ × Option (Bool × ℕ × ℕ))
          ((n + 1) * (n + 1) * (0 + 1) * width)),
        st' = ⟨0, tbl'⟩ →
        (tbl'.get (firstIdx n 0 width 0 0 0 (Int.toNat (0 - zMin)))
          (firstIdx_lt (Nat.zero_le n) (Nat.zero_le n) (le_refl 0) hr0)).1 ≤ (0 : ℤ) →
        ∀ (ht0 : (∅ : Finset (Fin n)).card ≤ n) (ha0 : 0 ≤ st'.aMax),
          (st'.table.get (firstIdx n st'.aMax width 0 0 0 (Int.toNat (0 - zMin)))
            (firstIdx_lt ht0 (Nat.zero_le n) ha0 hr0)).1 ≤ ((0 : ℤ) : WithTop ℤ) by
      have htbl1 : (tbl1.get (firstIdx n 0 width 0 0 0 (Int.toNat (0 - zMin)))
          (firstIdx_lt (Nat.zero_le n) (Nat.zero_le n) (le_refl 0) hr0)).1 ≤ (0 : ℤ) := by
        dsimp only [tbl1]
        rw [SizedArray.writeSA_val, SizedArray.get_set_self]
      exact this st0 tbl1 hst0_eq htbl1 (Nat.zero_le n) (by rw [hst0_eq])
    rintro st' tbl' rfl hle ht0 ha0
    exact hle
  have hspec := stepRange_invariant P 1
    (I.firstFPTASPushStage pHat zMin zMax ord blockSize width) n 0 [st0] hP0
    fun k hist _ hk ⟨hsnd, _, hcomp⟩ ↦ by
      have hkn : k < n := by omega
      obtain ⟨st, hhead_eq, hst_comp⟩ := hcomp (le_of_lt hkn)
      rcases hist with _ | ⟨st', rest⟩
      · simp at hhead_eq
      · simp only [List.head?_cons, Option.some.injEq] at hhead_eq
        subst hhead_eq
        have hstage := I.firstFPTASPushStage_spec pHat zMin zMax hwidth ord blockSize hkn hsnd
        rcases hstage with ⟨hsnd', ⟨nxt, hres_eq, hpf⟩, _⟩
        refine ⟨hsnd', fun _ _ ↦ ⟨nxt, by rw [hres_eq]; rfl, hpf.1⟩, fun hk1 ↦ ?_⟩
        refine ⟨nxt, by rw [hres_eq]; rfl, ?_⟩
        let Sk := S'.filter fun j ↦ j.val < k
        let Sk1 := S'.filter fun j ↦ j.val < k + 1
        have hSk_sub : Sk ⊆ S' := Finset.filter_subset _ S'
        have hSk1_sub : Sk1 ⊆ S' := Finset.filter_subset _ S'
        have hSk_wt_le : (I.permute σ).totalWeight Sk ≤ I.capacity := by
          refine le_trans ?_ hwcap
          rw [totalWeight_def, totalWeight_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hSk_sub
            fun x _ _ ↦ le_of_lt ((I.permute σ).weight_pos x)
        have hSk1_wt_le : (I.permute σ).totalWeight Sk1 ≤ I.capacity := by
          refine le_trans ?_ hwcap
          rw [totalWeight_def, totalWeight_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hSk1_sub
            fun x _ _ ↦ le_of_lt ((I.permute σ).weight_pos x)
        obtain ⟨ht_k, hd_k, ha_k, hr_k, htab_k⟩ := hst_comp
        have hfin_k : (st'.table.get (firstIdx n st'.aMax width Sk.card
            ((I.permute σ).maxColorCount Sk) ((I.permute σ).currentColorCount k Sk)
            (Int.toNat (((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk - zMin)))
            (firstIdx_lt ht_k hd_k ha_k hr_k)).1 < ⊤ :=
          lt_of_le_of_lt htab_k (WithTop.coe_lt_top _)
        let w0 := (st'.table.get (firstIdx n st'.aMax width Sk.card
            ((I.permute σ).maxColorCount Sk) ((I.permute σ).currentColorCount k Sk)
            (Int.toNat (((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk - zMin)))
            (firstIdx_lt ht_k hd_k ha_k hr_k)).1.untop (ne_of_lt hfin_k)
        have hst_eq : (st'.table.get (firstIdx n st'.aMax width Sk.card
            ((I.permute σ).maxColorCount Sk) ((I.permute σ).currentColorCount k Sk)
            (Int.toNat (((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk - zMin)))
            (firstIdx_lt ht_k hd_k ha_k hr_k)).1 = (w0 : WithTop ℤ) :=
          (WithTop.coe_untop _ (ne_of_lt hfin_k)).symm
        have hw0_le : w0 ≤ (I.permute σ).totalWeight Sk := by
          rw [← WithTop.coe_le_coe, ← hst_eq]
          exact htab_k
        have hw0_cap : w0 ≤ I.capacity := le_trans hw0_le hSk_wt_le
        have hwin_k := hwin k (le_of_lt hkn)
        have hwin_k1 := hwin (k + 1) hk1
        dsimp only at hwin_k hwin_k1
        have hpush := hpf.2.2 Sk.card ((I.permute σ).maxColorCount Sk)
          ((I.permute σ).currentColorCount k Sk)
          (Int.toNat (((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk - zMin))
          ht_k hd_k ha_k hr_k ⟨ht_k, hd_k, ha_k, hr_k⟩ w0 hst_eq
        have hSk_sub_k : ∀ j ∈ Sk, j.val < k := fun j hj ↦ (Finset.mem_filter.mp hj).2
        have hcc_eq :
            I.resetColorOrd ord k hkn ((I.permute σ).currentColorCount k Sk) =
              (I.permute σ).colorCount Sk ((I.permute σ).color ⟨k, hkn⟩) := by
          rw [I.resetColorOrd_eq σ ord hord k hkn,
            ← (I.permute σ).currentColorCount_succ_of_monotone hmono hkn hSk_sub_k,
            (I.permute σ).currentColorCount_succ hkn]
        have ha_next_card :
            (I.permute σ).colorCount Sk ((I.permute σ).color ⟨k, hkn⟩) +
                (if ⟨k, hkn⟩ ∈ S' then 1 else 0) ≤
              nxt.aMax := by
          rw [hpf.1, hblk k hkn]
          have hord_col : I.color (ord.get k hkn) = (I.permute σ).color ⟨k, hkn⟩ := by
            rw [permute_color, hord ⟨k, hkn⟩]
          rw [hord_col]
          have hcc_set :
              ((I.permute σ).colorClass ((I.permute σ).color ⟨k, hkn⟩)).card =
                (I.colorClass ((I.permute σ).color ⟨k, hkn⟩)).card := by
            refine Finset.card_bij (fun x _ ↦ σ x) ?_ ?_ ?_
            · intro x hx
              rw [(I.permute σ).mem_colorClass_iff] at hx
              rw [I.mem_colorClass_iff]
              exact hx
            · intro x₁ _ x₂ _ h; exact σ.injective h
            · intro y hy
              rw [I.mem_colorClass_iff] at hy
              refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
              rw [(I.permute σ).mem_colorClass_iff, permute_color, σ.apply_symm_apply]
              exact hy
          rw [← hcc_set]
          by_cases hkS : ⟨k, hkn⟩ ∈ S'
          · simp only [hkS, ↓reduceIte]
            have hnot : ⟨k, hkn⟩ ∉ Sk := fun h ↦ by
              dsimp only [Sk] at h
              rw [Finset.mem_filter] at h
              exact absurd h.2 (Nat.lt_irrefl k)
            rw [colorCount_def]
            have hsub : insert ⟨k, hkn⟩
                (Sk ∩ (I.permute σ).colorClass ((I.permute σ).color ⟨k, hkn⟩)) ⊆
                (I.permute σ).colorClass ((I.permute σ).color ⟨k, hkn⟩) := by
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact (I.permute σ).mem_colorClass_iff.mpr rfl
              · exact (Finset.mem_inter.mp hj').2
            have hcard_le := Finset.card_le_card hsub
            have hnot' : ⟨k, hkn⟩ ∉
                Sk ∩ (I.permute σ).colorClass ((I.permute σ).color ⟨k, hkn⟩) :=
              fun h ↦ hnot (Finset.mem_inter.mp h).1
            rwa [Finset.card_insert_of_notMem hnot'] at hcard_le
          · simp only [hkS, ↓reduceIte, Nat.add_zero]
            rw [colorCount_def]
            exact Finset.card_le_card Finset.inter_subset_right
        by_cases hkS : ⟨k, hkn⟩ ∈ S'
        · have hnot_mem : (⟨k, hkn⟩ : Fin n) ∉ Sk := fun h ↦ by
            dsimp only [Sk] at h
            rw [Finset.mem_filter] at h
            exact absurd h.2 (Nat.lt_irrefl k)
          have hSk1_eq : Sk1 = insert ⟨k, hkn⟩ Sk := by
            ext j
            simp only [Sk1, Sk, Finset.mem_insert, Finset.mem_filter]
            constructor
            · rintro ⟨hjS, hjk⟩
              rcases Nat.lt_succ_iff.mp hjk |> lt_or_eq_of_le with hlt | heq
              · exact Or.inr ⟨hjS, hlt⟩
              · exact Or.inl (Fin.ext (show j.val = (⟨k, hkn⟩ : Fin n).val from heq))
            · rintro (rfl | ⟨hjS, hjk⟩)
              · exact ⟨hkS, Nat.lt_succ_self k⟩
              · exact ⟨hjS, Nat.lt_trans hjk (Nat.lt_succ_self k)⟩
          have hcard1 : Sk1.card = Sk.card + 1 := by
            rw [hSk1_eq, Finset.card_insert_of_notMem hnot_mem]
          have hd1 : (I.permute σ).maxColorCount Sk1 =
              (I.permute σ).maxColorCount Sk +
                firstDPSigma (I.resetColorOrd ord k hkn ((I.permute σ).currentColorCount k Sk))
                  ((I.permute σ).maxColorCount Sk) := by
            rw [hSk1_eq, (I.permute σ).maxColorCount_insert_eq hnot_mem, hcc_eq]
          have ha1 : (I.permute σ).currentColorCount (k + 1) Sk1 =
              I.resetColorOrd ord k hkn ((I.permute σ).currentColorCount k Sk) + 1 := by
            rw [hSk1_eq, (I.permute σ).currentColorCount_succ hkn,
              (I.permute σ).colorCount_insert_of_eq hnot_mem, hcc_eq]
          have hz1 : ((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk1 =
              (zMin + (Int.toNat (((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk -
                zMin) : ℤ)) + pHat (ord.get k hkn) := by
            rw [hSk1_eq, totalProfit_insert _ hnot_mem]
            have hp_eq : ((I.permute σ).withProfit (pHat ∘ σ)).profit ⟨k, hkn⟩ =
                pHat (ord.get k hkn) := by
              rw [withProfit_profit, Function.comp_apply, hord ⟨k, hkn⟩]
            have hz_lo :
                zMin ≤ ((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk := hwin_k.1
            rw [hp_eq]
            omega
          have hwt1 : (I.permute σ).totalWeight Sk1 =
              (I.permute σ).totalWeight Sk + (I.permute σ).weight ⟨k, hkn⟩ := by
            rw [hSk1_eq, totalWeight_insert _ hnot_mem, add_comm]
          have hw_ord : I.weight (ord.get k hkn) = (I.permute σ).weight ⟨k, hkn⟩ := by
            rw [permute_weight, hord ⟨k, hkn⟩]
          have ht'_le : Sk.card + 1 ≤ n := by
            rw [← hcard1]; simpa using Finset.card_le_univ Sk1
          have hd'_le : (I.permute σ).maxColorCount Sk +
              firstDPSigma (I.resetColorOrd ord k hkn ((I.permute σ).currentColorCount k Sk))
                ((I.permute σ).maxColorCount Sk) ≤ n := by
            rw [← hd1]
            have hmc_le : (I.permute σ).maxColorCount Sk1 ≤ Sk1.card :=
              Finset.sup_le fun c _ ↦ (I.permute σ).colorCount_le_card Sk1 c
            exact le_trans hmc_le (by simpa using Finset.card_le_univ Sk1)
          have ha'_le : I.resetColorOrd ord k hkn ((I.permute σ).currentColorCount k Sk) + 1 ≤
              nxt.aMax := by
            rw [hcc_eq]
            simpa [hkS] using ha_next_card
          have hwin1_z :
              zMin ≤ ((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk1 ∧
              ((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk1 ≤ zMax := hwin_k1
          have hr'_lt :
              Int.toNat (((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk1 - zMin) <
                width := by
            omega
          have hpush_pk := hpush.2 ht'_le hd'_le ha'_le
            (by rw [← hz1]; exact hwin1_z.1) (by rw [← hz1]; exact hwin1_z.2)
            (by linarith [hw0_le, hSk1_wt_le, hwt1, hw_ord])
            (by rw [← hz1]; exact hr'_lt)
          refine ⟨by change Sk1.card ≤ n; rw [hcard1]; exact ht'_le,
            by change (I.permute σ).maxColorCount Sk1 ≤ n; rw [hd1]; exact hd'_le,
            by change (I.permute σ).currentColorCount (k + 1) Sk1 ≤ nxt.aMax
               rw [ha1]; exact ha'_le,
            hr'_lt, ?_⟩
          have hcast : ((w0 + I.weight (ord.get k hkn) : ℤ) : WithTop ℤ) ≤
              ((I.permute σ).totalWeight Sk1 : WithTop ℤ) := by
            exact_mod_cast (by rw [hwt1, hw_ord]; linarith [hw0_le])
          refine le_trans ?_ hcast
          change (nxt.table.get (firstIdx n nxt.aMax width Sk1.card
              ((I.permute σ).maxColorCount Sk1) ((I.permute σ).currentColorCount (k + 1) Sk1)
              (Int.toNat (((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk1 - zMin)))
            _).1 ≤ ((w0 + I.weight (ord.get k hkn) : ℤ) : WithTop ℤ)
          simp only [hcard1, hd1, ha1, hz1]
          exact hpush_pk
        · have hSk1_eq : Sk1 = Sk := by
            ext j
            simp only [Sk1, Sk, Finset.mem_filter]
            constructor
            · rintro ⟨hjS, hjk⟩
              rcases Nat.lt_succ_iff.mp hjk |> lt_or_eq_of_le with hlt | heq
              · exact ⟨hjS, hlt⟩
              · exact False.elim
                  (hkS (Fin.ext (show j.val = (⟨k, hkn⟩ : Fin n).val from heq) ▸ hjS))
            · rintro ⟨hjS, hjk⟩
              exact ⟨hjS, Nat.lt_trans hjk (Nat.lt_succ_self k)⟩
          have ha1 : (I.permute σ).currentColorCount (k + 1) Sk1 =
              I.resetColorOrd ord k hkn ((I.permute σ).currentColorCount k Sk) := by
            rw [hSk1_eq, (I.permute σ).currentColorCount_succ hkn, hcc_eq]
          have ha'_le : I.resetColorOrd ord k hkn ((I.permute σ).currentColorCount k Sk) ≤
              nxt.aMax := by
            rw [hcc_eq]
            simpa [hkS] using ha_next_card
          refine ⟨by change Sk1.card ≤ n; rw [hSk1_eq]; exact ht_k,
            by change (I.permute σ).maxColorCount Sk1 ≤ n; rw [hSk1_eq]; exact hd_k,
            by change (I.permute σ).currentColorCount (k + 1) Sk1 ≤ nxt.aMax
               rw [ha1]; exact ha'_le,
            by change Int.toNat (((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk1 - zMin) <
                width
               rw [hSk1_eq]; exact hr_k, ?_⟩
          have hcast : (w0 : WithTop ℤ) ≤ ((I.permute σ).totalWeight Sk1 : WithTop ℤ) := by
            exact_mod_cast (by rw [hSk1_eq]; exact hw0_le)
          refine le_trans ?_ hcast
          suffices ∀ (t1 d1 a1 r1 : ℕ) (ht1 : t1 ≤ n) (hd1 : d1 ≤ n)
              (ha1p : a1 ≤ nxt.aMax) (hr1 : r1 < width),
              t1 = Sk.card → d1 = (I.permute σ).maxColorCount Sk →
              a1 = I.resetColorOrd ord k hkn ((I.permute σ).currentColorCount k Sk) →
              r1 = Int.toNat (((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk - zMin) →
              (nxt.table.get (firstIdx n nxt.aMax width t1 d1 a1 r1)
                (firstIdx_lt ht1 hd1 ha1p hr1)).1 ≤ (w0 : WithTop ℤ) by
            exact this Sk1.card ((I.permute σ).maxColorCount Sk1)
              ((I.permute σ).currentColorCount (k + 1) Sk1)
              (Int.toNat (((I.permute σ).withProfit (pHat ∘ σ)).totalProfit Sk1 - zMin))
              (by rw [hSk1_eq]; exact ht_k) (by rw [hSk1_eq]; exact hd_k)
              (by rw [ha1]; exact ha'_le) (by rw [hSk1_eq]; exact hr_k)
              (by rw [hSk1_eq]) (by rw [hSk1_eq]) ha1 (by rw [hSk1_eq])
          rintro t1 d1 a1 r1 ht1 hd1 ha1p hr1 rfl rfl rfl rfl
          exact hpush.1 ha'_le hw0_cap
  have hS'_eq : (S'.filter fun j : Fin n ↦ j.val < n) = S' := by
    ext j; simp
  rcases hspec with ⟨hsndN, _, hcompN⟩
  have hsndN' : HistSound I pHat zMin zMax ord blockSize width n
      (stepRange 0 n 1 (I.firstFPTASPushStage pHat zMin zMax ord blockSize width) [st0]).val := by
    simpa [Nat.zero_add] using hsndN
  obtain ⟨stN, hheadN, hcomp_rest⟩ := hcompN (by omega)
  obtain ⟨stN', hheadN', hstN_a⟩ := histSound_head_lt I hblk_le hsndN'
  have heq_st : stN = stN' := by rw [hheadN] at hheadN'; injection hheadN'
  subst heq_st
  simp only [Nat.zero_add, hS'_eq] at hcomp_rest
  exact ⟨hsndN', stN, hheadN, hstN_a, hcomp_rest⟩

/-! ### Terminal Scan Specification -/

/-- Terminal scan returns a color- and capacity-feasible entry of maximum scaled profit level. -/
theorem firstFPTASTermScan_spec {width : ℕ} (stN : FirstStage n width) :
    (∀ t d a r,
      (I.firstFPTASTermScan width stN).val = some (t, d, a, r) →
      ∃ (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ stN.aMax) (hr : r < width),
        2 * d ≤ t + 1 ∧
        (stN.table.get (firstIdx n stN.aMax width t d a r)
          (firstIdx_lt ht hd ha hr)).1 ≤ (I.capacity : WithTop ℤ)) ∧
    (∀ (t d a r : ℕ) (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ stN.aMax) (hr : r < width),
      2 * d ≤ t + 1 →
      (stN.table.get (firstIdx n stN.aMax width t d a r)
        (firstIdx_lt ht hd ha hr)).1 ≤ (I.capacity : WithTop ℤ) →
      ∃ t' d' a' r',
        (I.firstFPTASTermScan width stN).val = some (t', d', a', r') ∧ r ≤ r') := by
  let Valid (t d a r : ℕ) : Prop :=
    ∃ (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ stN.aMax) (hr : r < width),
      2 * d ≤ t + 1 ∧
      (stN.table.get (firstIdx n stN.aMax width t d a r)
        (firstIdx_lt ht hd ha hr)).1 ≤ (I.capacity : WithTop ℤ)
  let GoodBest (Dom : ℕ → ℕ → ℕ → ℕ → Prop)
      (best : Option (ℕ × ℕ × ℕ × ℕ)) : Prop :=
    (∀ t d a r, best = some (t, d, a, r) → Valid t d a r) ∧
    (∀ t d a r, Dom t d a r → Valid t d a r →
      ∃ t' d' a' r', best = some (t', d', a', r') ∧ r ≤ r')
  have hGood_mono : ∀ {D₁ D₂ : ℕ → ℕ → ℕ → ℕ → Prop} {best},
      (∀ t d a r, D₂ t d a r → D₁ t d a r) → GoodBest D₁ best → GoodBest D₂ best :=
    fun himp ⟨h1, h2⟩ ↦ ⟨h1, fun t d a r hD hv ↦ h2 t d a r (himp t d a r hD) hv⟩
  have hstep : ∀ {Dom} (t d a r : ℕ) (ht : t ≤ n) (hd : d ≤ n) (ha : a ≤ stN.aMax)
      (hr : r < width) (best : Option (ℕ × ℕ × ℕ × ℕ)),
      GoodBest Dom best →
      GoodBest (fun t' d' a' r' ↦ Dom t' d' a' r' ∨ (t' = t ∧ d' = d ∧ a' = a ∧ r' = r))
        (I.firstFPTASTermStep stN t d a r best).val := by
    intro Dom t d a r ht hd ha hr best ⟨h1, h2⟩
    have hb : t ≤ n ∧ d ≤ n ∧ a ≤ stN.aMax ∧ r < width := ⟨ht, hd, ha, hr⟩
    rw [I.firstFPTASTermStep_def]
    rw [dite_eq_left_of_eq_true (eq_true hb)]
    dsimp only
    split_ifs with hok
    · have hval : Valid t d a r := ⟨ht, hd, ha, hr, hok.1, hok.2⟩
      cases best with
      | none =>
          simp only [Timed.tick_val, Timed.pure_val]
          refine ⟨?_, ?_⟩
          · intro t' d' a' r' heq
            injection heq with hq
            rcases Prod.ext_iff.mp hq with ⟨rfl, hq2⟩
            rcases Prod.ext_iff.mp hq2 with ⟨rfl, hq3⟩
            rcases Prod.ext_iff.mp hq3 with ⟨rfl, rfl⟩
            exact hval
          · intro t' d' a' r' hD hv'
            rcases hD with hD_old | ⟨rfl, rfl, rfl, rfl⟩
            · obtain ⟨t0, d0, a0, r0, hnone, _⟩ := h2 t' d' a' r' hD_old hv'
              cases hnone
            · exact ⟨t', d', a', r', rfl, le_refl r'⟩
      | some br_tup =>
          rcases br_tup with ⟨bt, bd, ba, br⟩
          by_cases hlt : br < r
          · simp only [hlt, ↓reduceIte, Timed.tick_val, Timed.pure_val]
            refine ⟨?_, ?_⟩
            · intro t' d' a' r' heq
              injection heq with hq
              rcases Prod.ext_iff.mp hq with ⟨rfl, hq2⟩
              rcases Prod.ext_iff.mp hq2 with ⟨rfl, hq3⟩
              rcases Prod.ext_iff.mp hq3 with ⟨rfl, rfl⟩
              exact hval
            · intro t' d' a' r' hD hv'
              rcases hD with hD_old | ⟨rfl, rfl, rfl, rfl⟩
              · obtain ⟨t0, d0, a0, r0, hsome, hr0⟩ := h2 t' d' a' r' hD_old hv'
                injection hsome with hq
                rcases Prod.ext_iff.mp hq with ⟨_, hq2⟩
                rcases Prod.ext_iff.mp hq2 with ⟨_, hq3⟩
                rcases Prod.ext_iff.mp hq3 with ⟨_, rfl⟩
                exact ⟨t, d, a, r, rfl, le_trans hr0 (le_of_lt hlt)⟩
              · exact ⟨t', d', a', r', rfl, le_refl r'⟩
          · simp only [hlt, ↓reduceIte, Timed.tick_val, Timed.pure_val]
            refine ⟨h1, ?_⟩
            intro t' d' a' r' hD hv'
            rcases hD with hD_old | ⟨rfl, rfl, rfl, rfl⟩
            · exact h2 t' d' a' r' hD_old hv'
            · exact ⟨bt, bd, ba, br, rfl, by omega⟩
    · rw [Timed.tick_val, Timed.pure_val]
      refine ⟨h1, ?_⟩
      intro t' d' a' r' hD hv'
      rcases hD with hD_old | ⟨rfl, rfl, rfl, rfl⟩
      · exact h2 t' d' a' r' hD_old hv'
      · rcases hv' with ⟨_, _, _, _, h1', h2'⟩
        exact absurd ⟨h1', h2'⟩ hok
  let PT : ℕ → Option (ℕ × ℕ × ℕ × ℕ) → Prop := fun kT best ↦
    GoodBest (fun t' d' a' r' ↦ t' < kT ∧ d' ≤ n ∧ a' ≤ stN.aMax ∧ r' < width) best
  have hPT0 : PT 0 none := ⟨fun _ _ _ _ h ↦ (by cases h), fun _ _ _ _ h _ ↦ by omega⟩
  have hloop := stepRange_invariant PT 1
    (fun t bT ↦
      stepRange 0 (n + 1) 1 (fun d bD ↦
        stepRange 0 (stN.aMax + 1) 1 (fun a bA ↦
          stepRange 0 width 1 (fun r bR ↦ I.firstFPTASTermStep stN t d a r bR) bA) bD) bT)
    (n + 1) 0 none hPT0
    fun t bT _ ht hPT => by
      have ht_le : t ≤ n := by omega
      let PD : ℕ → Option (ℕ × ℕ × ℕ × ℕ) → Prop := fun kD best ↦
        GoodBest (fun t' d' a' r' ↦
          (t' < t ∨ (t' = t ∧ d' < kD)) ∧ d' ≤ n ∧ a' ≤ stN.aMax ∧ r' < width) best
      have hPD0 : PD 0 bT := hGood_mono
        (fun t' d' a' r' h ↦ by
          rcases h with ⟨h1 | ⟨_, h2⟩, h3⟩
          · exact ⟨h1, h3⟩
          · omega) hPT
      have hD := stepRange_invariant PD 1
        (fun d bD ↦ stepRange 0 (stN.aMax + 1) 1 (fun a bA ↦
          stepRange 0 width 1 (fun r bR ↦ I.firstFPTASTermStep stN t d a r bR) bA) bD)
        (n + 1) 0 bT hPD0
        fun d bD _ hd hPD => by
          have hd_le : d ≤ n := by omega
          let PA : ℕ → Option (ℕ × ℕ × ℕ × ℕ) → Prop := fun kA best ↦
            GoodBest (fun t' d' a' r' ↦
              (t' < t ∨ (t' = t ∧ d' < d) ∨ (t' = t ∧ d' = d ∧ a' < kA)) ∧
                d' ≤ n ∧ a' ≤ stN.aMax ∧ r' < width) best
          have hPA0 : PA 0 bD := hGood_mono
            (fun t' d' a' r' h ↦ by
              rcases h with ⟨h1 | h2 | ⟨_, _, h3⟩, h4⟩
              · exact ⟨Or.inl h1, h4⟩
              · exact ⟨Or.inr h2, h4⟩
              · omega) hPD
          have hA := stepRange_invariant PA 1
            (fun a bA ↦ stepRange 0 width 1 (fun r bR ↦ I.firstFPTASTermStep stN t d a r bR) bA)
            (stN.aMax + 1) 0 bD hPA0
            fun a bA _ ha hPA => by
              have ha_le : a ≤ stN.aMax := by omega
              let PR : ℕ → Option (ℕ × ℕ × ℕ × ℕ) → Prop := fun kR best ↦
                GoodBest (fun t' d' a' r' ↦
                  (t' < t ∨ (t' = t ∧ d' < d) ∨ (t' = t ∧ d' = d ∧ a' < a) ∨
                    (t' = t ∧ d' = d ∧ a' = a ∧ r' < kR)) ∧
                    d' ≤ n ∧ a' ≤ stN.aMax ∧ r' < width) best
              have hPR0 : PR 0 bA := hGood_mono
                (fun t' d' a' r' h ↦ by
                  rcases h with ⟨h1 | h2 | h3 | ⟨_, _, _, h4⟩, h5⟩
                  · exact ⟨Or.inl h1, h5⟩
                  · exact ⟨Or.inr (Or.inl h2), h5⟩
                  · exact ⟨Or.inr (Or.inr h3), h5⟩
                  · omega) hPA
              have hR := stepRange_invariant PR 1
                (fun r bR ↦ I.firstFPTASTermStep stN t d a r bR)
                width 0 bA hPR0
                fun r bR _ hr hPR => by
                  have hr_lt : r < width := by omega
                  have hs1 := hstep t d a r ht_le hd_le ha_le hr_lt bR hPR
                  change PR (r + 1) (I.firstFPTASTermStep stN t d a r bR).val
                  refine hGood_mono (fun t' d' a' r' h ↦ ?_) hs1
                  rcases h with ⟨h1 | h2 | h3 | ⟨rfl, rfl, rfl, h4⟩, h5⟩
                  · exact Or.inl ⟨Or.inl h1, h5⟩
                  · exact Or.inl ⟨Or.inr (Or.inl h2), h5⟩
                  · exact Or.inl ⟨Or.inr (Or.inr (Or.inl h3)), h5⟩
                  · rcases Nat.lt_succ_iff.mp h4 |> lt_or_eq_of_le with hlt | rfl
                    · exact Or.inl ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hlt⟩)), h5⟩
                    · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
              rw [Nat.zero_add] at hR
              change PA (a + 1)
                (stepRange 0 width 1 (fun r bR ↦ I.firstFPTASTermStep stN t d a r bR) bA).val
              refine hGood_mono (fun t' d' a' r' h ↦ ?_) hR
              rcases h with ⟨h1 | h2 | ⟨rfl, rfl, h3⟩, h4⟩
              · exact ⟨Or.inl h1, h4⟩
              · exact ⟨Or.inr (Or.inl h2), h4⟩
              · rcases Nat.lt_succ_iff.mp h3 |> lt_or_eq_of_le with hlt | rfl
                · exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hlt⟩)), h4⟩
                · exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h4.2.2⟩)), h4⟩
          rw [Nat.zero_add] at hA
          change PD (d + 1)
            (stepRange 0 (stN.aMax + 1) 1 (fun a bA ↦
              stepRange 0 width 1 (fun r bR ↦ I.firstFPTASTermStep stN t d a r bR) bA) bD).val
          refine hGood_mono (fun t' d' a' r' h ↦ ?_) hA
          rcases h with ⟨h1 | ⟨rfl, h2⟩, h3⟩
          · exact ⟨Or.inl h1, h3⟩
          · rcases Nat.lt_succ_iff.mp h2 |> lt_or_eq_of_le with hlt | rfl
            · exact ⟨Or.inr (Or.inl ⟨rfl, hlt⟩), h3⟩
            · exact ⟨Or.inr (Or.inr ⟨rfl, rfl, Nat.lt_succ_of_le h3.2.1⟩), h3⟩
      rw [Nat.zero_add] at hD
      change PT (t + 1)
        (stepRange 0 (n + 1) 1 (fun d bD ↦
          stepRange 0 (stN.aMax + 1) 1 (fun a bA ↦
            stepRange 0 width 1 (fun r bR ↦ I.firstFPTASTermStep stN t d a r bR) bA) bD)
          bT).val
      refine hGood_mono (fun t' d' a' r' h ↦ ?_) hD
      rcases Nat.lt_succ_iff.mp h.1 |> lt_or_eq_of_le with hlt | rfl
      · exact ⟨Or.inl hlt, h.2⟩
      · exact ⟨Or.inr ⟨rfl, Nat.lt_succ_of_le h.2.1⟩, h.2⟩
  rw [Nat.zero_add] at hloop
  have hloop' :
      GoodBest (fun t' d' a' r' ↦ t' < n + 1 ∧ d' ≤ n ∧ a' ≤ stN.aMax ∧ r' < width)
        (I.firstFPTASTermScan width stN).val := hloop
  exact ⟨hloop'.1, fun t d a r ht hd ha hr hcf hle ↦
    hloop'.2 t d a r ⟨Nat.lt_succ_of_le ht, hd, ha, hr⟩ ⟨ht, hd, ha, hr, hcf, hle⟩⟩

end ColoredKnapsack

end Papers.arxiv_2609_17713
