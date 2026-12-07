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
public import Papers.arxiv_2609_17713.StepModel
public import Papers.arxiv_2609_17713.SecondFPTASExec

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Inner DP and Bucket Extraction Proofs for `secondFPTASExec`

This module establishes the correctness invariants for all phases of
`ColoredKnapsack.secondFPTASCore` (`SecondFPTASExec.lean`):
- Inner bucket DP soundness and subset completeness (`innerDPBuild_spec`),
- Attainable-pair extraction soundness and completeness (`extractTriples_spec`),
- Phase-2 bucket list construction invariants (`buildAllBuckets_spec`),
- Bucket list construction invariants (`buildAllBuckets_spec`).
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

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

/-! ### Inner DP Stage Soundness and Completeness -/

private theorem innerStage0_sound (pHat : Fin n → ℤ) (zMin zMax : ℤ) (bLen width : ℕ) :
    I.InnerHistSound pHat zMin zMax bLen width []
      [(innerStage0 bLen width I.capacity zMin zMax).val] := by
  refine InnerHistSound.nil _ ?_
  intro k r hk hr
  dsimp only
  intro hfin
  rw [innerStage0_def, Timed.bind_val] at hfin ⊢
  by_cases h0 : zMin ≤ 0 ∧ 0 ≤ zMax ∧ (0 : ℤ) ≤ I.capacity ∧
      Int.toNat (0 - zMin) < width
  · rw [dite_eq_left_of_eq_true (eq_true h0)] at hfin ⊢
    let arr := (SizedArray.mkTimed ((bLen + 1) * width)
      ((⊤ : WithTop ℤ), (none : Option Bool))).val
    let idx0 := innerIdx width 0 (Int.toNat (0 - zMin))
    let idx := innerIdx width k r
    by_cases heq : idx = idx0
    · obtain ⟨hk0, hr0⟩ := innerIdx_inj hr h0.2.2.2 heq
      subst hk0; subst hr0
      have hget : ((arr.writeSA idx0 (innerIdx_lt (Nat.zero_le bLen) h0.2.2.2)
          (((0 : ℤ) : WithTop ℤ), some false)).val.get idx (innerIdx_lt hk hr)) =
          (((0 : ℤ) : WithTop ℤ), some false) := by
        rw [SizedArray.writeSA_val]
        exact SizedArray.get_set_self arr idx0 _ _
      refine ⟨0, ?_, h0.2.2.1, rfl, ?_, rfl⟩
      · exact congrArg Prod.fst hget
      · omega
    · have hget : ((arr.writeSA idx0 (innerIdx_lt (Nat.zero_le bLen) h0.2.2.2)
          (((0 : ℤ) : WithTop ℤ), some false)).val.get idx (innerIdx_lt hk hr)) =
          ((⊤ : WithTop ℤ), (none : Option Bool)) := by
        rw [SizedArray.writeSA_val, SizedArray.get_set_ne arr _ (innerIdx_lt hk hr) heq]
        exact SizedArray.get_mkTimed ((bLen + 1) * width) _ idx (innerIdx_lt hk hr)
      change ((arr.writeSA idx0 _ _).val.get idx (innerIdx_lt hk hr)).1 < ⊤ at hfin
      rw [hget] at hfin
      simp at hfin
  · rw [dite_eq_right_of_eq_false (eq_false h0), Timed.pure_val] at hfin
    rw [SizedArray.get_mkTimed] at hfin
    simp at hfin

private theorem innerStageSound_relax_noPack {pHat : Fin n → ℤ} {zMin zMax : ℤ}
    {bLen width : ℕ} {item : Fin n} {prev nxt : InnerTbl bLen width}
    (hsnd : I.InnerStageSound pHat zMin zMax bLen width item prev nxt)
    {k r : ℕ} (hk : k ≤ bLen) (hr : r < width) {w : ℤ}
    (hprev : (prev.get (innerIdx width k r) (innerIdx_lt hk hr)).1 = (w : WithTop ℤ))
    (hwcap : w ≤ I.capacity) :
    I.InnerStageSound pHat zMin zMax bLen width item prev
      (nxt.relaxSA (innerIdx width k r) (innerIdx_lt hk hr) w false).val := by
  intro k' r' hk' hr'
  dsimp only
  intro hfin'
  let idx := innerIdx width k r
  let idx' := innerIdx width k' r'
  rcases SizedArray.get_relaxSA_eq_or nxt idx idx' (innerIdx_lt hk hr) (innerIdx_lt hk' hr')
      w false with heq | ⟨hidx_eq, hnew⟩
  · have hget : (nxt.relaxSA idx (innerIdx_lt hk hr) w false).val.get idx'
        (innerIdx_lt hk' hr') = nxt.get idx' (innerIdx_lt hk' hr') := heq
    have hfin0 : (nxt.get idx' (innerIdx_lt hk' hr')).1 < ⊤ := by
      rw [← hget]; exact hfin'
    rcases hsnd k' r' hk' hr' hfin0 with ⟨w1, hw1, hcap1, take, htake, hrest⟩
    refine ⟨w1, ?_, hcap1, take, ?_, hrest⟩
    · change ((nxt.relaxSA idx (innerIdx_lt hk hr) w false).val.get idx'
        (innerIdx_lt hk' hr')).1 = (w1 : WithTop ℤ)
      rw [hget]; exact hw1
    · change ((nxt.relaxSA idx (innerIdx_lt hk hr) w false).val.get idx'
        (innerIdx_lt hk' hr')).2 = some take
      rw [hget]; exact htake
  · obtain ⟨hk_eq, hr_eq⟩ := innerIdx_inj hr' hr hidx_eq
    have hnew' : (nxt.relaxSA idx (innerIdx_lt hk hr) w false).val.get idx'
        (innerIdx_lt hk' hr') = ((w : WithTop ℤ), some false) := hnew
    rw [hnew']
    refine ⟨w, rfl, hwcap, false, rfl, Or.inl ⟨rfl, ?_⟩⟩
    simpa [hk_eq, hr_eq] using hprev

private theorem innerStageSound_relax_pack {pHat : Fin n → ℤ} {zMin zMax : ℤ}
    {bLen width : ℕ} (hwidth : width = Int.toNat (zMax - zMin + 1))
    {item : Fin n} {prev nxt : InnerTbl bLen width}
    (hsnd : I.InnerStageSound pHat zMin zMax bLen width item prev nxt)
    {k r : ℕ} (hk : k ≤ bLen) (hr : r < width) {w0 : ℤ}
    (hprev : (prev.get (innerIdx width k r) (innerIdx_lt hk hr)).1 = (w0 : WithTop ℤ))
    (hpk : k + 1 ≤ bLen ∧ zMin ≤ (zMin + (r : ℤ)) + pHat item ∧
      (zMin + (r : ℤ)) + pHat item ≤ zMax ∧ w0 + I.weight item ≤ I.capacity ∧
      Int.toNat ((zMin + (r : ℤ)) + pHat item - zMin) < width) :
    I.InnerStageSound pHat zMin zMax bLen width item prev
      (nxt.relaxSA (innerIdx width (k + 1) (Int.toNat ((zMin + (r : ℤ)) + pHat item - zMin)))
        (innerIdx_lt hpk.1 hpk.2.2.2.2) (w0 + I.weight item) true).val := by
  intro k' r' hk' hr'
  dsimp only
  intro hfin'
  let z' := (zMin + (r : ℤ)) + pHat item
  let r't := Int.toNat (z' - zMin)
  let w' := w0 + I.weight item
  let idx := innerIdx width (k + 1) r't
  let idx' := innerIdx width k' r'
  rcases SizedArray.get_relaxSA_eq_or nxt idx idx' (innerIdx_lt hpk.1 hpk.2.2.2.2)
      (innerIdx_lt hk' hr') w' true with heq | ⟨hidx_eq, hnew⟩
  · have hget : (nxt.relaxSA idx (innerIdx_lt hpk.1 hpk.2.2.2.2) w' true).val.get idx'
        (innerIdx_lt hk' hr') = nxt.get idx' (innerIdx_lt hk' hr') := heq
    have hfin0 : (nxt.get idx' (innerIdx_lt hk' hr')).1 < ⊤ := by
      rw [← hget]; exact hfin'
    rcases hsnd k' r' hk' hr' hfin0 with ⟨w1, hw1, hcap1, take, htake, hrest⟩
    refine ⟨w1, ?_, hcap1, take, ?_, hrest⟩
    · change ((nxt.relaxSA idx (innerIdx_lt hpk.1 hpk.2.2.2.2) w' true).val.get idx'
        (innerIdx_lt hk' hr')).1 = (w1 : WithTop ℤ)
      rw [hget]; exact hw1
    · change ((nxt.relaxSA idx (innerIdx_lt hpk.1 hpk.2.2.2.2) w' true).val.get idx'
        (innerIdx_lt hk' hr')).2 = some take
      rw [hget]; exact htake
  · obtain ⟨hk_eq, hr_eq⟩ := innerIdx_inj hr' hpk.2.2.2.2 hidx_eq
    have hnew' : (nxt.relaxSA idx (innerIdx_lt hpk.1 hpk.2.2.2.2) w' true).val.get idx'
        (innerIdx_lt hk' hr') = ((w' : WithTop ℤ), some true) := hnew
    rw [hnew']
    refine ⟨w', rfl, hpk.2.2.2.1, true, rfl, Or.inr ⟨rfl, by omega, ?_, w0, ?_, rfl⟩⟩
    · have hback : (zMin + (r' : ℤ)) - pHat item = zMin + (r : ℤ) := by
        have hz_lo : zMin ≤ z' := hpk.2.1
        rw [hr_eq]
        dsimp only [r't, z'] at hz_lo ⊢
        omega
      rw [hback]
      have hz_hi : zMin + (r : ℤ) ≤ zMax := by
        rw [hwidth] at hr
        omega
      refine ⟨by omega, hz_hi, by simpa using hr⟩
    · have hback : (zMin + (r' : ℤ)) - pHat item = zMin + (r : ℤ) := by
        have hz_lo : zMin ≤ z' := hpk.2.1
        rw [hr_eq]
        dsimp only [r't, z'] at hz_lo ⊢
        omega
      have hr_back : Int.toNat (((zMin + (r' : ℤ)) - pHat item) - zMin) = r := by
        rw [hback]; omega
      have hk_back : k' - 1 = k := by omega
      simpa [hk_back, hr_back] using hprev

private theorem innerPushCell_preserves_sound {pHat : Fin n → ℤ} {zMin zMax : ℤ}
    {bLen width : ℕ} (hwidth : width = Int.toNat (zMax - zMin + 1))
    {item : Fin n} (kMax k r : ℕ) (prev nxt : InnerTbl bLen width)
    (hsnd : I.InnerStageSound pHat zMin zMax bLen width item prev nxt) :
    I.InnerStageSound pHat zMin zMax bLen width item prev
      (I.innerPushCell pHat zMin zMax bLen width item kMax k r prev nxt).val := by
  rw [I.innerPushCell_def]
  by_cases hb : k ≤ kMax ∧ k ≤ bLen ∧ r < width
  · rw [dite_eq_left_of_eq_true (eq_true hb)]
    by_cases hfin : (prev.get (innerIdx width k r) (innerIdx_lt hb.2.1 hb.2.2)).1 < ⊤
    · rw [dite_eq_left_of_eq_true (eq_true hfin), Timed.tick_val, Timed.bind_val]
      dsimp only
      let w := (prev.get (innerIdx width k r) (innerIdx_lt hb.2.1 hb.2.2)).1.untop
        (ne_of_lt hfin)
      have hprev : (prev.get (innerIdx width k r) (innerIdx_lt hb.2.1 hb.2.2)).1 =
          (w : WithTop ℤ) := (WithTop.coe_untop _ (ne_of_lt hfin)).symm
      by_cases hw : w ≤ I.capacity
      · have h1 := I.innerStageSound_relax_noPack hsnd hb.2.1 hb.2.2 hprev hw
        rw [dite_eq_left_of_eq_true (eq_true hw)]
        by_cases hpk : k + 1 ≤ bLen ∧ zMin ≤ (zMin + (r : ℤ)) + pHat item ∧
            (zMin + (r : ℤ)) + pHat item ≤ zMax ∧ w + I.weight item ≤ I.capacity ∧
            Int.toNat ((zMin + (r : ℤ)) + pHat item - zMin) < width
        · rw [dite_eq_left_of_eq_true (eq_true hpk)]
          exact I.innerStageSound_relax_pack hwidth h1 hb.2.1 hb.2.2 hprev hpk
        · rw [dite_eq_right_of_eq_false (eq_false hpk)]
          exact h1
      · rw [dite_eq_right_of_eq_false (eq_false hw)]
        by_cases hpk : k + 1 ≤ bLen ∧ zMin ≤ (zMin + (r : ℤ)) + pHat item ∧
            (zMin + (r : ℤ)) + pHat item ≤ zMax ∧ w + I.weight item ≤ I.capacity ∧
            Int.toNat ((zMin + (r : ℤ)) + pHat item - zMin) < width
        · rw [dite_eq_left_of_eq_true (eq_true hpk)]
          exact I.innerStageSound_relax_pack hwidth hsnd hb.2.1 hb.2.2 hprev hpk
        · rw [dite_eq_right_of_eq_false (eq_false hpk)]
          exact hsnd
    · rw [dite_eq_right_of_eq_false (eq_false hfin), Timed.tick_val, Timed.pure_val]
      exact hsnd
  · rw [dite_eq_right_of_eq_false (eq_false hb), Timed.pure_val]
    exact hsnd

private theorem innerPushCell_mono {pHat : Fin n → ℤ} {zMin zMax : ℤ} {bLen width : ℕ}
    (item : Fin n) (kMax k r : ℕ) (prev nxt : InnerTbl bLen width)
    {k' r' : ℕ} (hk' : k' ≤ bLen) (hr' : r' < width) :
    ((I.innerPushCell pHat zMin zMax bLen width item kMax k r prev nxt).val.get
        (innerIdx width k' r') (innerIdx_lt hk' hr')).1 ≤
      (nxt.get (innerIdx width k' r') (innerIdx_lt hk' hr')).1 := by
  rw [I.innerPushCell_def]
  by_cases hb : k ≤ kMax ∧ k ≤ bLen ∧ r < width
  · rw [dite_eq_left_of_eq_true (eq_true hb)]
    dsimp only
    by_cases hfin : (prev.get (innerIdx width k r) (innerIdx_lt hb.2.1 hb.2.2)).1 < ⊤
    · rw [dite_eq_left_of_eq_true (eq_true hfin), Timed.tick_val, Timed.bind_val]
      have h1 : ((if _hw : (prev.get (innerIdx width k r)
            (innerIdx_lt hb.2.1 hb.2.2)).1.untop (ne_of_lt hfin) ≤ I.capacity then
          nxt.relaxSA (innerIdx width k r) (innerIdx_lt hb.2.1 hb.2.2)
            ((prev.get (innerIdx width k r)
              (innerIdx_lt hb.2.1 hb.2.2)).1.untop (ne_of_lt hfin)) false
        else Timed.pure nxt).val.get (innerIdx width k' r') (innerIdx_lt hk' hr')).1 ≤
          (nxt.get (innerIdx width k' r') (innerIdx_lt hk' hr')).1 := by
        split_ifs
        · exact SizedArray.get_relaxSA_mono nxt _ _ (innerIdx_lt hb.2.1 hb.2.2)
            (innerIdx_lt hk' hr') _ _
        · exact le_refl _
      refine le_trans ?_ h1
      by_cases hpk : k + 1 ≤ bLen ∧ zMin ≤ (zMin + (r : ℤ)) + pHat item ∧
          (zMin + (r : ℤ)) + pHat item ≤ zMax ∧
          (prev.get (innerIdx width k r) (innerIdx_lt hb.2.1 hb.2.2)).1.untop
            (ne_of_lt hfin) + I.weight item ≤ I.capacity ∧
          Int.toNat ((zMin + (r : ℤ)) + pHat item - zMin) < width
      · rw [dite_eq_left_of_eq_true (eq_true hpk)]
        exact SizedArray.get_relaxSA_mono _ _ _ _ (innerIdx_lt hk' hr') _ _
      · rw [dite_eq_right_of_eq_false (eq_false hpk), Timed.pure_val]
    · rw [dite_eq_right_of_eq_false (eq_false hfin)]; simp
  · rw [dite_eq_right_of_eq_false (eq_false hb)]; simp

private theorem innerPushCell_noPack_le {pHat : Fin n → ℤ} {zMin zMax : ℤ} {bLen width : ℕ}
    (item : Fin n) (kMax k r : ℕ) (hk : k ≤ kMax) (hk_le : k ≤ bLen) (hr : r < width)
    (prev nxt : InnerTbl bLen width) (w0 : ℤ)
    (hprev : (prev.get (innerIdx width k r) (innerIdx_lt hk_le hr)).1 = (w0 : WithTop ℤ))
    (hwcap : w0 ≤ I.capacity) :
    ((I.innerPushCell pHat zMin zMax bLen width item kMax k r prev nxt).val.get
        (innerIdx width k r) (innerIdx_lt hk_le hr)).1 ≤ (w0 : WithTop ℤ) := by
  have hb : k ≤ kMax ∧ k ≤ bLen ∧ r < width := ⟨hk, hk_le, hr⟩
  have hfin : (prev.get (innerIdx width k r) (innerIdx_lt hk_le hr)).1 < ⊤ := by
    rw [hprev]; exact WithTop.coe_lt_top w0
  let w := (prev.get (innerIdx width k r) (innerIdx_lt hk_le hr)).1.untop (ne_of_lt hfin)
  have hw_eq : w = w0 := WithTop.coe_eq_coe.mp (by rw [← hprev, WithTop.coe_untop])
  rw [I.innerPushCell_def, dite_eq_left_of_eq_true (eq_true hb),
    dite_eq_left_of_eq_true (eq_true hfin), Timed.tick_val, Timed.bind_val]
  dsimp only
  have hnp : w ≤ I.capacity := by rw [hw_eq]; exact hwcap
  rw [dite_eq_left_of_eq_true (eq_true hnp)]
  have h1 : ((nxt.relaxSA (innerIdx width k r) (innerIdx_lt hk_le hr) w false).val.get
      (innerIdx width k r) (innerIdx_lt hk_le hr)).1 ≤ (w0 : WithTop ℤ) := by
    rw [← hw_eq]
    exact SizedArray.get_relaxSA_self_le nxt (innerIdx width k r) (innerIdx_lt hk_le hr) w false
  refine le_trans ?_ h1
  split_ifs
  · exact SizedArray.get_relaxSA_mono _ _ _ _ (innerIdx_lt hk_le hr) _ _
  · exact le_refl _

private theorem innerPushCell_pack_le {pHat : Fin n → ℤ} {zMin zMax : ℤ} {bLen width : ℕ}
    (item : Fin n) (kMax k r : ℕ) (hk : k ≤ kMax) (hk_le : k ≤ bLen) (hr : r < width)
    (prev nxt : InnerTbl bLen width) (w0 : ℤ)
    (hprev : (prev.get (innerIdx width k r) (innerIdx_lt hk_le hr)).1 = (w0 : WithTop ℤ))
    (hpk : k + 1 ≤ bLen ∧ zMin ≤ (zMin + (r : ℤ)) + pHat item ∧
      (zMin + (r : ℤ)) + pHat item ≤ zMax ∧ w0 + I.weight item ≤ I.capacity ∧
      Int.toNat ((zMin + (r : ℤ)) + pHat item - zMin) < width) :
    ((I.innerPushCell pHat zMin zMax bLen width item kMax k r prev nxt).val.get
        (innerIdx width (k + 1) (Int.toNat ((zMin + (r : ℤ)) + pHat item - zMin)))
        (innerIdx_lt hpk.1 hpk.2.2.2.2)).1 ≤
      ((w0 + I.weight item : ℤ) : WithTop ℤ) := by
  have hb : k ≤ kMax ∧ k ≤ bLen ∧ r < width := ⟨hk, hk_le, hr⟩
  have hfin : (prev.get (innerIdx width k r) (innerIdx_lt hk_le hr)).1 < ⊤ := by
    rw [hprev]; exact WithTop.coe_lt_top w0
  let w := (prev.get (innerIdx width k r) (innerIdx_lt hk_le hr)).1.untop (ne_of_lt hfin)
  have hw_eq : w = w0 := WithTop.coe_eq_coe.mp (by rw [← hprev, WithTop.coe_untop])
  rw [I.innerPushCell_def, dite_eq_left_of_eq_true (eq_true hb),
    dite_eq_left_of_eq_true (eq_true hfin), Timed.tick_val, Timed.bind_val]
  dsimp only
  have hpk' : k + 1 ≤ bLen ∧ zMin ≤ (zMin + (r : ℤ)) + pHat item ∧
      (zMin + (r : ℤ)) + pHat item ≤ zMax ∧ w + I.weight item ≤ I.capacity ∧
      Int.toNat ((zMin + (r : ℤ)) + pHat item - zMin) < width := by
    rw [hw_eq]; exact hpk
  rw [dite_eq_left_of_eq_true (eq_true hpk')]
  let baseTbl := (if _hw : w ≤ I.capacity then
    nxt.relaxSA (innerIdx width k r) (innerIdx_lt hk_le hr) w false
    else Timed.pure nxt).val
  have hget_le := SizedArray.get_relaxSA_self_le baseTbl
    (innerIdx width (k + 1) (Int.toNat ((zMin + (r : ℤ)) + pHat item - zMin)))
    (innerIdx_lt hpk'.1 hpk'.2.2.2.2) (w + I.weight item) true
  calc ((baseTbl.relaxSA
        (innerIdx width (k + 1) (Int.toNat ((zMin + (r : ℤ)) + pHat item - zMin)))
        (innerIdx_lt hpk'.1 hpk'.2.2.2.2) (w + I.weight item) true).val.get
        (innerIdx width (k + 1) (Int.toNat ((zMin + (r : ℤ)) + pHat item - zMin)))
        (innerIdx_lt hpk'.1 hpk'.2.2.2.2)).1
      ≤ ((w + I.weight item : ℤ) : WithTop ℤ) := hget_le
    _ = ((w0 + I.weight item : ℤ) : WithTop ℤ) := by rw [hw_eq]

private def InnerPushedFrom (pHat : Fin n → ℤ) (zMin zMax : ℤ) (bLen width : ℕ)
    (item : Fin n) (kMax : ℕ) (Done : ℕ → ℕ → Prop)
    (prev nxt : InnerTbl bLen width) : Prop :=
  I.InnerStageSound pHat zMin zMax bLen width item prev nxt ∧
  ∀ k r (_hk : k ≤ kMax) (hk_le : k ≤ bLen) (hr : r < width), Done k r →
    ∀ w0 : ℤ, (prev.get (innerIdx width k r) (innerIdx_lt hk_le hr)).1 = (w0 : WithTop ℤ) →
      (w0 ≤ I.capacity →
        (nxt.get (innerIdx width k r) (innerIdx_lt hk_le hr)).1 ≤ (w0 : WithTop ℤ)) ∧
      (∀ (hk1 : k + 1 ≤ bLen),
        zMin ≤ (zMin + (r : ℤ)) + pHat item →
        (zMin + (r : ℤ)) + pHat item ≤ zMax →
        w0 + I.weight item ≤ I.capacity →
        ∀ (hr' : Int.toNat ((zMin + (r : ℤ)) + pHat item - zMin) < width),
          (nxt.get (innerIdx width (k + 1) (Int.toNat ((zMin + (r : ℤ)) + pHat item - zMin)))
            (innerIdx_lt hk1 hr')).1 ≤ ((w0 + I.weight item : ℤ) : WithTop ℤ))

private theorem innerPushedFrom_mono {pHat : Fin n → ℤ} {zMin zMax : ℤ} {bLen width : ℕ}
    {item : Fin n} {kMax : ℕ} {D₁ D₂ : ℕ → ℕ → Prop}
    (himp : ∀ k r, D₂ k r → D₁ k r) {prev nxt : InnerTbl bLen width}
    (hp : I.InnerPushedFrom pHat zMin zMax bLen width item kMax D₁ prev nxt) :
    I.InnerPushedFrom pHat zMin zMax bLen width item kMax D₂ prev nxt :=
  ⟨hp.1, fun k r hk hk_le hr hD ↦ hp.2 k r hk hk_le hr (himp k r hD)⟩

private theorem innerPushedFrom_stepCell {pHat : Fin n → ℤ} {zMin zMax : ℤ} {bLen width : ℕ}
    (hwidth : width = Int.toNat (zMax - zMin + 1)) {item : Fin n} {kMax : ℕ}
    {Done : ℕ → ℕ → Prop} (k r : ℕ) (hk : k ≤ kMax)
    (hk_le : k ≤ bLen) (hr : r < width)
    (prev nxt : InnerTbl bLen width)
    (hp : I.InnerPushedFrom pHat zMin zMax bLen width item kMax Done prev nxt) :
    I.InnerPushedFrom pHat zMin zMax bLen width item kMax
      (fun k' r' ↦ Done k' r' ∨ (k' = k ∧ r' = r)) prev
      (I.innerPushCell pHat zMin zMax bLen width item kMax k r prev nxt).val := by
  refine ⟨I.innerPushCell_preserves_sound hwidth kMax k r prev nxt hp.1, ?_⟩
  intro k' r' hk' hk'_le hr' hD w0 hprev
  rcases hD with hD_old | ⟨rfl, rfl⟩
  · have hold := hp.2 k' r' hk' hk'_le hr' hD_old w0 hprev
    refine ⟨fun hwcap ↦ le_trans (I.innerPushCell_mono item kMax k r prev nxt hk'_le hr')
        (hold.1 hwcap),
      fun hk1 hzlo hzhi hwcap hr1 ↦
        le_trans (I.innerPushCell_mono item kMax k r prev nxt hk1 hr1)
          (hold.2 hk1 hzlo hzhi hwcap hr1)⟩
  · refine ⟨fun hwcap ↦ I.innerPushCell_noPack_le item kMax k' r' hk' hk'_le hr' prev nxt
        w0 hprev hwcap,
      fun hk1 hzlo hzhi hwcap hr1 ↦ I.innerPushCell_pack_le item kMax k' r' hk' hk'_le hr'
        prev nxt w0 hprev ⟨hk1, hzlo, hzhi, hwcap, hr1⟩⟩

private theorem innerPushStep_spec {pHat : Fin n → ℤ} {zMin zMax : ℤ} {bLen width : ℕ}
    (hwidth : width = Int.toNat (zMax - zMin + 1)) (item : Fin n) {kMax : ℕ}
    (hkMax : kMax ≤ bLen) {items : List (Fin n)} {prev : InnerTbl bLen width}
    {rest : List (InnerTbl bLen width)}
    (hprev : I.InnerHistSound pHat zMin zMax bLen width items (prev :: rest)) :
    let res := I.innerPushStep pHat zMin zMax bLen width item kMax (prev :: rest)
    I.InnerHistSound pHat zMin zMax bLen width (item :: items) res.val ∧
    ∃ nxt, res.val = nxt :: prev :: rest ∧
      I.InnerPushedFrom pHat zMin zMax bLen width item kMax
        (fun k r ↦ k ≤ kMax ∧ k ≤ bLen ∧ r < width) prev nxt := by
  let initTbl := (SizedArray.mkTimed ((bLen + 1) * width)
    ((⊤ : WithTop ℤ), (none : Option Bool))).val
  have hp0 : I.InnerPushedFrom pHat zMin zMax bLen width item kMax (fun _ _ ↦ False)
      prev initTbl := by
    refine ⟨?_, fun _ _ _ _ _ hF ↦ False.elim hF⟩
    intro k r hk hr
    dsimp only
    intro hfin
    change (initTbl.get (innerIdx width k r) (innerIdx_lt hk hr)).1 < ⊤ at hfin
    rw [SizedArray.get_mkTimed] at hfin
    simp at hfin
  let PK : ℕ → InnerTbl bLen width → Prop := fun kLim nxt ↦
    I.InnerPushedFrom pHat zMin zMax bLen width item kMax
      (fun k r ↦ k < kLim ∧ k ≤ bLen ∧ r < width) prev nxt
  have hPK0 : PK 0 initTbl := I.innerPushedFrom_mono (fun _ _ h ↦ by omega) hp0
  have hloop := stepRange_invariant PK 1
    (fun k nxtK ↦ stepRange 0 width 1 (fun r nxtR ↦
      I.innerPushCell pHat zMin zMax bLen width item kMax k r prev nxtR) nxtK)
    (kMax + 1) 0 initTbl hPK0
    fun k nxtK _ hk hPK ↦ by
      have hk_le_kMax : k ≤ kMax := by omega
      have hk_le_bLen : k ≤ bLen := le_trans hk_le_kMax hkMax
      let PR : ℕ → InnerTbl bLen width → Prop := fun rLim nxt ↦
        I.InnerPushedFrom pHat zMin zMax bLen width item kMax
          (fun k' r' ↦ (k' < k ∨ (k' = k ∧ r' < rLim)) ∧
            k' ≤ bLen ∧ r' < width) prev nxt
      have hPR0 : PR 0 nxtK := I.innerPushedFrom_mono (fun k' r' h ↦ by
          rcases h with ⟨h1 | ⟨_, h2⟩, h3⟩
          · exact ⟨h1, h3⟩
          · omega) hPK
      have hR := stepRange_invariant PR 1
        (fun r nxtR ↦ I.innerPushCell pHat zMin zMax bLen width item kMax k r prev nxtR)
        width 0 nxtK hPR0
        fun r nxtR _ hr hPR ↦ by
          have hr_lt : r < width := by omega
          have hstep := I.innerPushedFrom_stepCell hwidth k r hk_le_kMax hk_le_bLen hr_lt
            prev nxtR hPR
          exact I.innerPushedFrom_mono (fun k' r' h ↦ by
            rcases h with ⟨h1 | ⟨hk_eq, h2⟩, h3⟩
            · exact Or.inl ⟨Or.inl h1, h3⟩
            · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | hr_eq
              · exact Or.inl ⟨Or.inr ⟨hk_eq, hlt⟩, h3⟩
              · exact Or.inr ⟨hk_eq, hr_eq⟩) hstep
      exact I.innerPushedFrom_mono (fun k' r' h ↦ by
        rcases h with ⟨hk_lt, h3⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk_lt) with hlt | hk_eq
        · exact ⟨Or.inl hlt, h3⟩
        · exact ⟨Or.inr ⟨hk_eq, by omega⟩, h3⟩) hR
  rw [Nat.zero_add] at hloop
  let nxtFin := (stepRange 0 (kMax + 1) 1
    (fun k nxtK ↦ stepRange 0 width 1 (fun r nxtR ↦
      I.innerPushCell pHat zMin zMax bLen width item kMax k r prev nxtR) nxtK) initTbl).val
  have hpf_fin : I.InnerPushedFrom pHat zMin zMax bLen width item kMax
      (fun k r ↦ k ≤ kMax ∧ k ≤ bLen ∧ r < width) prev nxtFin :=
    I.innerPushedFrom_mono (fun k r h ↦ ⟨by omega, h.2⟩) hloop
  have hres_eq :
      (I.innerPushStep pHat zMin zMax bLen width item kMax (prev :: rest)).val =
        nxtFin :: prev :: rest := rfl
  refine ⟨?_, nxtFin, hres_eq, hpf_fin⟩
  rw [hres_eq]
  exact InnerHistSound.cons hprev nxtFin hpf_fin.1

/-- Soundness and subset completeness of `innerDPBuild` over any bucket `items`. -/
theorem innerDPBuild_spec {pHat : Fin n → ℤ} {zMin zMax : ℤ} {bLen width : ℕ}
    (hwidth : width = Int.toNat (zMax - zMin + 1)) :
    ∀ (items : List (Fin n)),
      items.length ≤ bLen →
      let hist := (I.innerDPBuild pHat zMin zMax bLen width items).val
      I.InnerHistSound pHat zMin zMax bLen width items hist ∧
      ∃ st, hist.head? = some st ∧
        ∀ T : Finset (Fin n),
          T ⊆ items.toFinset →
          I.totalWeight T ≤ I.capacity →
          (∀ U ⊆ T, zMin ≤ (I.withProfit pHat).totalProfit U ∧
            (I.withProfit pHat).totalProfit U ≤ zMax) →
          let z := (I.withProfit pHat).totalProfit T
          ∃ (ht : T.card ≤ bLen) (hr : Int.toNat (z - zMin) < width),
            (st.get (innerIdx width T.card (Int.toNat (z - zMin))) (innerIdx_lt ht hr)).1 ≤
              (I.totalWeight T : WithTop ℤ)
  | [], _ => by
      have hsnd0 := I.innerStage0_sound pHat zMin zMax bLen width
      refine ⟨hsnd0, (innerStage0 bLen width I.capacity zMin zMax).val, rfl, ?_⟩
      intro T hT_sub hT_wt hT_win
      have hT_eq : T = ∅ := by simpa using hT_sub
      subst hT_eq
      have hw0 := hT_win ∅ (Finset.Subset.refl ∅)
      simp only [totalProfit_empty, totalWeight_empty, Finset.card_empty] at hw0 ⊢
      have hr0 : Int.toNat (0 - zMin) < width := by omega
      have h0 : zMin ≤ 0 ∧ 0 ≤ zMax ∧ (0 : ℤ) ≤ I.capacity ∧
          Int.toNat (0 - zMin) < width :=
        ⟨hw0.1, hw0.2, by simpa [totalWeight_empty] using hT_wt, hr0⟩
      refine ⟨Nat.zero_le bLen, hr0, ?_⟩
      rw [innerStage0_def, Timed.bind_val, dite_eq_left_of_eq_true (eq_true h0)]
      rw [SizedArray.writeSA_val, SizedArray.get_set_self]
  | x :: xs, hlen => by
      have hxs_len : xs.length ≤ bLen := by simp only [List.length_cons] at hlen; omega
      obtain ⟨ih_snd, stPrev, hhead_prev, ih_comp⟩ := innerDPBuild_spec hwidth xs hxs_len
      have hhead' : (I.innerDPBuild pHat zMin zMax bLen width xs).val.head? = some stPrev :=
        hhead_prev
      rcases hhist_eq : (I.innerDPBuild pHat zMin zMax bLen width xs).val with _ | ⟨stP, restP⟩
      · rw [hhist_eq] at hhead'; simp at hhead'
      · rw [hhist_eq] at hhead'
        simp only [List.head?_cons, Option.some.injEq] at hhead'
        have hstP_eq : stP = stPrev := hhead'
        rw [hstP_eq] at hhist_eq
        have hstep := I.innerPushStep_spec hwidth x hxs_len (by rw [← hhist_eq]; exact ih_snd)
        rcases hstep with ⟨hsnd', nxt, hres_eq, hpf⟩
        have hres_eq' : (I.innerDPBuild pHat zMin zMax bLen width (x :: xs)).val =
            nxt :: stPrev :: restP := by
          change (I.innerPushStep pHat zMin zMax bLen width x xs.length
            (I.innerDPBuild pHat zMin zMax bLen width xs).val).val = nxt :: stPrev :: restP
          rw [hhist_eq]; exact hres_eq
        refine ⟨by rw [hres_eq', ← hres_eq]; exact hsnd',
          nxt, by rw [hres_eq']; rfl, ?_⟩
        intro T hT_sub hT_wt hT_win
        let Txs := T.erase x
        have hTxs_sub_T : Txs ⊆ T := Finset.erase_subset x T
        have hTxs_sub_xs : Txs ⊆ xs.toFinset := by
          intro y hy
          rcases Finset.mem_erase.mp hy with ⟨hyx, hyT⟩
          have hy_mem := hT_sub hyT
          simp only [List.toFinset_cons, Finset.mem_insert] at hy_mem
          rcases hy_mem with rfl | hy_xs
          · exact False.elim (hyx rfl)
          · exact hy_xs
        have hTxs_wt : I.totalWeight Txs ≤ I.capacity := by
          refine le_trans ?_ hT_wt
          rw [totalWeight_def, totalWeight_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hTxs_sub_T
            fun y _ _ ↦ le_of_lt (I.weight_pos y)
        have hTxs_win : ∀ U ⊆ Txs, zMin ≤ (I.withProfit pHat).totalProfit U ∧
            (I.withProfit pHat).totalProfit U ≤ zMax :=
          fun U hU ↦ hT_win U (Finset.Subset.trans hU hTxs_sub_T)
        obtain ⟨ht_xs, hr_xs, htab_xs⟩ := ih_comp Txs hTxs_sub_xs hTxs_wt hTxs_win
        have hxs_card_le : Txs.card ≤ xs.length :=
          le_trans (Finset.card_le_card hTxs_sub_xs) (List.toFinset_card_le xs)
        have hfin_xs : (stPrev.get (innerIdx width Txs.card
            (Int.toNat ((I.withProfit pHat).totalProfit Txs - zMin)))
            (innerIdx_lt ht_xs hr_xs)).1 < ⊤ :=
          lt_of_le_of_lt htab_xs (WithTop.coe_lt_top (I.totalWeight Txs))
        let w0 := (stPrev.get (innerIdx width Txs.card
          (Int.toNat ((I.withProfit pHat).totalProfit Txs - zMin)))
          (innerIdx_lt ht_xs hr_xs)).1.untop (ne_of_lt hfin_xs)
        have hw0_eq : (stPrev.get (innerIdx width Txs.card
            (Int.toNat ((I.withProfit pHat).totalProfit Txs - zMin)))
            (innerIdx_lt ht_xs hr_xs)).1 = (w0 : WithTop ℤ) :=
          (WithTop.coe_untop _ (ne_of_lt hfin_xs)).symm
        have hw0_le : w0 ≤ I.totalWeight Txs :=
          WithTop.coe_le_coe.mp (by rw [← hw0_eq]; exact htab_xs)
        have hw0_cap : w0 ≤ I.capacity := le_trans hw0_le hTxs_wt
        have hpush := hpf.2 Txs.card (Int.toNat ((I.withProfit pHat).totalProfit Txs - zMin))
          hxs_card_le ht_xs hr_xs ⟨hxs_card_le, ht_xs, hr_xs⟩ w0 hw0_eq
        by_cases hxT : x ∈ T
        · have hx_not : x ∉ Txs := Finset.notMem_erase x T
          have hT_ins : T = insert x Txs := (Finset.insert_erase hxT).symm
          have hcard_eq : T.card = Txs.card + 1 := by
            rw [hT_ins, Finset.card_insert_of_notMem hx_not]
          have hprof_eq : (I.withProfit pHat).totalProfit T =
              (I.withProfit pHat).totalProfit Txs + pHat x := by
            rw [hT_ins, totalProfit_insert _ hx_not, withProfit_profit, add_comm]
          have hwt_eq : I.totalWeight T = I.totalWeight Txs + I.weight x := by
            rw [hT_ins, totalWeight_insert _ hx_not, add_comm]
          have hwin_T := hT_win T (Finset.Subset.refl T)
          have hwin_Txs := hT_win Txs hTxs_sub_T
          have hz_r : zMin + (Int.toNat ((I.withProfit pHat).totalProfit Txs - zMin) : ℤ) =
              (I.withProfit pHat).totalProfit Txs := by
            have := hwin_Txs.1; omega
          have hz_sum : (zMin + (Int.toNat ((I.withProfit pHat).totalProfit Txs - zMin) : ℤ)) +
              pHat x = (I.withProfit pHat).totalProfit T := by
            rw [hz_r, hprof_eq]
          have hht : T.card ≤ bLen := by
            have : T.card ≤ (x :: xs).length :=
              le_trans (Finset.card_le_card hT_sub) (List.toFinset_card_le (x :: xs))
            exact le_trans this hlen
          have hhr : Int.toNat ((I.withProfit pHat).totalProfit T - zMin) < width := by
            rw [hwidth]; omega
          have hw_sum_cap : w0 + I.weight x ≤ I.capacity := by
            rw [hwt_eq] at hT_wt; omega
          have hpk_res := hpush.2 (by omega) (by rw [hz_sum]; exact hwin_T.1)
            (by rw [hz_sum]; exact hwin_T.2) hw_sum_cap (by rw [hz_sum]; exact hhr)
          refine ⟨hht, hhr, ?_⟩
          have hcast :
              ((w0 + I.weight x : ℤ) : WithTop ℤ) ≤ (I.totalWeight T : WithTop ℤ) := by
            exact_mod_cast (by rw [hwt_eq]; omega)
          refine le_trans ?_ hcast
          suffices ∀ (k1 r1 : ℕ) (hk1 : k1 ≤ bLen) (hr1 : r1 < width),
              k1 = Txs.card + 1 →
              r1 = Int.toNat
                ((zMin + (Int.toNat ((I.withProfit pHat).totalProfit Txs - zMin) : ℤ)) +
                pHat x - zMin) →
              (nxt.get (innerIdx width k1 r1) (innerIdx_lt hk1 hr1)).1 ≤
                ((w0 + I.weight x : ℤ) : WithTop ℤ) by
            exact this T.card (Int.toNat ((I.withProfit pHat).totalProfit T - zMin)) hht hhr
              hcard_eq (by rw [hz_sum])
          rintro k1 r1 hk1 hr1 rfl rfl
          exact hpk_res
        · have hT_eq : T = Txs := (Finset.erase_eq_of_notMem hxT).symm
          have hht : T.card ≤ bLen := by rw [hT_eq]; exact ht_xs
          have hhr : Int.toNat ((I.withProfit pHat).totalProfit T - zMin) < width := by
            rw [hT_eq]; exact hr_xs
          refine ⟨hht, hhr, ?_⟩
          have hcast : (w0 : WithTop ℤ) ≤ (I.totalWeight T : WithTop ℤ) := by
            exact_mod_cast (by rw [hT_eq]; exact hw0_le)
          refine le_trans ?_ hcast
          suffices ∀ (k1 r1 : ℕ) (hk1 : k1 ≤ bLen) (hr1 : r1 < width),
              k1 = Txs.card →
              r1 = Int.toNat ((I.withProfit pHat).totalProfit Txs - zMin) →
              (nxt.get (innerIdx width k1 r1) (innerIdx_lt hk1 hr1)).1 ≤ (w0 : WithTop ℤ) by
            exact this T.card (Int.toNat ((I.withProfit pHat).totalProfit T - zMin)) hht hhr
              (by rw [hT_eq]) (by rw [hT_eq])
          rintro k1 r1 hk1 hr1 rfl rfl
          exact hpush.1 hw0_cap

/-! ### Attainable Triple Extraction and Bucket List Invariants -/

private def ExtractSound (bLen width : ℕ) (tbl : InnerTbl bLen width)
    (acc : List (ℕ × ℕ × ℤ)) : Prop :=
  ∀ tr ∈ acc, ∃ (hk : tr.1 ≤ bLen) (hr : tr.2.1 < width),
    (tbl.get (innerIdx width tr.1 tr.2.1) (innerIdx_lt hk hr)).1 = (tr.2.2 : WithTop ℤ) ∧
      tr.2.2 ≤ I.capacity

private theorem extractTriplesStep_mem (bLen width k r : ℕ) (tbl : InnerTbl bLen width)
    (acc : List (ℕ × ℕ × ℤ)) {x : ℕ × ℕ × ℤ} (hx : x ∈ acc) :
    x ∈ (I.extractTriplesStep bLen width k r tbl acc).val := by
  rw [I.extractTriplesStep_def]
  by_cases hb : k ≤ bLen ∧ r < width
  · rw [dite_eq_left_of_eq_true (eq_true hb)]
    dsimp only
    split_ifs <;> simp [hx]
  · rw [dite_eq_right_of_eq_false (eq_false hb)]
    simp [hx]

private theorem extractTriplesStep_sound (bLen width k r : ℕ) (tbl : InnerTbl bLen width)
    (acc : List (ℕ × ℕ × ℤ)) (hs : I.ExtractSound bLen width tbl acc) :
    I.ExtractSound bLen width tbl (I.extractTriplesStep bLen width k r tbl acc).val := by
  rw [I.extractTriplesStep_def]
  by_cases hb : k ≤ bLen ∧ r < width
  · rw [dite_eq_left_of_eq_true (eq_true hb)]
    dsimp only
    by_cases hle : (tbl.get (innerIdx width k r) (innerIdx_lt hb.1 hb.2)).1 ≤
        (I.capacity : WithTop ℤ)
    · rw [dite_eq_left_of_eq_true (eq_true hle), Timed.tick_val, Timed.pure_val]
      intro tr htr
      rcases List.mem_cons.mp htr with rfl | hmem
      · refine ⟨hb.1, hb.2, ?_, ?_⟩
        · exact (WithTop.coe_untop _ _).symm
        · exact_mod_cast le_trans (le_of_eq (WithTop.coe_untop _ _)) hle
      · exact hs tr hmem
    · rw [dite_eq_right_of_eq_false (eq_false hle), Timed.tick_val, Timed.pure_val]
      exact hs
  · rw [dite_eq_right_of_eq_false (eq_false hb), Timed.pure_val]
    exact hs

private theorem extractTriplesStep_hit (bLen width k r : ℕ) (hk : k ≤ bLen) (hr : r < width)
    (tbl : InnerTbl bLen width) (w : ℤ)
    (hw_eq : (tbl.get (innerIdx width k r) (innerIdx_lt hk hr)).1 = (w : WithTop ℤ))
    (hw_cap : w ≤ I.capacity) (acc : List (ℕ × ℕ × ℤ)) :
    (k, r, w) ∈ (I.extractTriplesStep bLen width k r tbl acc).val := by
  have hb : k ≤ bLen ∧ r < width := ⟨hk, hr⟩
  have hle : (tbl.get (innerIdx width k r) (innerIdx_lt hk hr)).1 ≤
      (I.capacity : WithTop ℤ) := by
    rw [hw_eq]; exact_mod_cast hw_cap
  rw [I.extractTriplesStep_def, dite_eq_left_of_eq_true (eq_true hb)]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hle), Timed.tick_val, Timed.pure_val]
  have hw_untop : (tbl.get (innerIdx width k r) (innerIdx_lt hk hr)).1.untop
      (ne_of_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top I.capacity))) = w := by
    apply WithTop.coe_eq_coe.mp
    rw [WithTop.coe_untop, hw_eq]
  rw [hw_untop]
  exact List.Mem.head _

/-- Soundness and completeness of `extractTriples` for capacity-feasible inner DP states. -/
theorem extractTriples_spec (bLen width : ℕ) (tbl : InnerTbl bLen width) :
    (∀ tr ∈ (I.extractTriples bLen width tbl).val,
      ∃ (hk : tr.1 ≤ bLen) (hr : tr.2.1 < width),
        (tbl.get (innerIdx width tr.1 tr.2.1) (innerIdx_lt hk hr)).1 = (tr.2.2 : WithTop ℤ) ∧
          tr.2.2 ≤ I.capacity) ∧
    (∀ (k r : ℕ) (hk : k ≤ bLen) (hr : r < width) (w : ℤ),
      (tbl.get (innerIdx width k r) (innerIdx_lt hk hr)).1 = (w : WithTop ℤ) →
      w ≤ I.capacity →
      (k, r, w) ∈ (I.extractTriples bLen width tbl).val) := by
  let PK : ℕ → List (ℕ × ℕ × ℤ) → Prop := fun kLim acc ↦
    I.ExtractSound bLen width tbl acc ∧
    ∀ k r (hk : k < kLim) (hk' : k ≤ bLen) (hr : r < width) (w : ℤ),
      (tbl.get (innerIdx width k r) (innerIdx_lt hk' hr)).1 = (w : WithTop ℤ) →
      w ≤ I.capacity → (k, r, w) ∈ acc
  have hPK0 : PK 0 [] := ⟨(fun _ h ↦ by cases h), (fun _ _ hk ↦ by omega)⟩
  have hloop := stepRange_invariant PK 1
    (fun k accK ↦ stepRange 0 width 1
      (fun r accR ↦ I.extractTriplesStep bLen width k r tbl accR) accK)
    (bLen + 1) 0 [] hPK0
    fun k accK _ hk hPK ↦ by
      let PR : ℕ → List (ℕ × ℕ × ℤ) → Prop := fun rLim acc ↦
        I.ExtractSound bLen width tbl acc ∧
        (∀ k0 r0 (hk0 : k0 < k) (hk0' : k0 ≤ bLen) (hr0 : r0 < width) (w : ℤ),
          (tbl.get (innerIdx width k0 r0) (innerIdx_lt hk0' hr0)).1 = (w : WithTop ℤ) →
          w ≤ I.capacity → (k0, r0, w) ∈ acc) ∧
        (∀ r0 (hr0_lim : r0 < rLim) (hr0 : r0 < width) (hk_le : k ≤ bLen) (w : ℤ),
          (tbl.get (innerIdx width k r0) (innerIdx_lt hk_le hr0)).1 = (w : WithTop ℤ) →
          w ≤ I.capacity → (k, r0, w) ∈ acc)
      have hPR0 : PR 0 accK :=
        ⟨hPK.1, hPK.2, fun _ hr0 ↦ by omega⟩
      have hR := stepRange_invariant PR 1
        (fun r accR ↦ I.extractTriplesStep bLen width k r tbl accR)
        width 0 accK hPR0
        fun r accR _ hr hPR ↦ by
          refine ⟨I.extractTriplesStep_sound bLen width k r tbl accR hPR.1, ?_, ?_⟩
          · intro k0 r0 hk0 hk0' hr0 w hw hc
            exact I.extractTriplesStep_mem bLen width k r tbl accR
              (hPR.2.1 k0 r0 hk0 hk0' hr0 w hw hc)
          · intro r0 hr0_lim hr0 hk_le w hw hc
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr0_lim) with hlt | rfl
            · exact I.extractTriplesStep_mem bLen width k r tbl accR
                (hPR.2.2 r0 hlt hr0 hk_le w hw hc)
            · exact I.extractTriplesStep_hit bLen width k r0 hk_le hr0 tbl w hw hc accR
      rw [Nat.zero_add] at hR
      refine ⟨hR.1, fun k0 r0 hk0 hk0' hr0 w hw hc ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk0) with hlt | hk_eq
      · exact hR.2.1 k0 r0 hlt hk0' hr0 w hw hc
      · subst hk_eq
        exact hR.2.2 r0 hr0 hr0 hk0' w hw hc
  rw [Nat.zero_add] at hloop
  exact ⟨hloop.1, fun k r hk hr w hw hc ↦ hloop.2 k r (by omega) hk hr w hw hc⟩

private theorem buildBucketData_spec (pHat : Fin n → ℤ) (zMin zMax : ℤ) {width : ℕ}
    (hwidth : width = Int.toNat (zMax - zMin + 1)) (items : List (Fin n)) :
    let b := (I.buildBucketData pHat zMin zMax width items).val
    b.items = items ∧
    I.InnerHistSound pHat zMin zMax b.items.length width b.items b.hist ∧
    (∃ bHead, b.hist.head? = some bHead ∧
      b.triples = (I.extractTriples b.items.length width bHead).val) ∧
    b.triples.length ≤ (b.items.length + 1) * width ∧
    (∀ tr ∈ b.triples, ∃ (hk : tr.1 ≤ b.items.length) (hr : tr.2.1 < width)
        (bHead : InnerTbl b.items.length width), b.hist.head? = some bHead ∧
      (bHead.get (innerIdx width tr.1 tr.2.1) (innerIdx_lt hk hr)).1 = (tr.2.2 : WithTop ℤ) ∧
        tr.2.2 ≤ I.capacity) ∧
    (∀ T : Finset (Fin n),
      T ⊆ items.toFinset →
      I.totalWeight T ≤ I.capacity →
      (∀ U ⊆ T, zMin ≤ (I.withProfit pHat).totalProfit U ∧
        (I.withProfit pHat).totalProfit U ≤ zMax) →
      ∃ w : ℤ, w ≤ I.totalWeight T ∧ w ≤ I.capacity ∧
        (T.card, Int.toNat ((I.withProfit pHat).totalProfit T - zMin), w) ∈ b.triples) := by
  obtain ⟨hsnd, bHead, hhead, hcomp⟩ := I.innerDPBuild_spec hwidth items (le_refl items.length)
  have hhead' : (I.innerDPBuild pHat zMin zMax items.length width items).val.head? = some bHead :=
    hhead
  rcases hhist_eq : (I.innerDPBuild pHat zMin zMax items.length width items).val with
      _ | ⟨tbl, rest⟩
  · rw [hhist_eq] at hhead'; simp at hhead'
  · rw [hhist_eq] at hhead'
    simp only [List.head?_cons, Option.some.injEq] at hhead'
    have htbl_eq : tbl = bHead := hhead'
    rw [htbl_eq] at hhist_eq
    have htr_spec := I.extractTriples_spec items.length width bHead
    have htr_len := I.extractTriples_len_le items.length width bHead
    have hb_eq : (I.buildBucketData pHat zMin zMax width items).val =
        ⟨items, bHead :: rest, (I.extractTriples items.length width bHead).val⟩ := by
      rw [I.buildBucketData_def, Timed.bind_val, hhist_eq]
      rfl
    rw [hb_eq]
    refine ⟨rfl, ?_, ⟨bHead, rfl, rfl⟩, htr_len, ?_, ?_⟩
    · rw [← hhist_eq]; exact hsnd
    · intro tr htr
      obtain ⟨hk, hr, hget, hcap⟩ := htr_spec.1 tr htr
      exact ⟨hk, hr, bHead, rfl, hget, hcap⟩
    · intro T hT_sub hT_wt hT_win
      obtain ⟨ht, hr, htab⟩ := hcomp T hT_sub hT_wt hT_win
      have hfin : (bHead.get (innerIdx width T.card
          (Int.toNat ((I.withProfit pHat).totalProfit T - zMin)))
          (innerIdx_lt ht hr)).1 < ⊤ :=
        lt_of_le_of_lt htab (WithTop.coe_lt_top (I.totalWeight T))
      let w := (bHead.get (innerIdx width T.card
        (Int.toNat ((I.withProfit pHat).totalProfit T - zMin)))
        (innerIdx_lt ht hr)).1.untop (ne_of_lt hfin)
      have hw_eq : (bHead.get (innerIdx width T.card
          (Int.toNat ((I.withProfit pHat).totalProfit T - zMin)))
          (innerIdx_lt ht hr)).1 = (w : WithTop ℤ) :=
        (WithTop.coe_untop _ (ne_of_lt hfin)).symm
      have hw_le : w ≤ I.totalWeight T :=
        WithTop.coe_le_coe.mp (by rw [← hw_eq]; exact htab)
      have hw_cap : w ≤ I.capacity := le_trans hw_le hT_wt
      exact ⟨w, hw_le, hw_cap, htr_spec.2 T.card _ ht hr w hw_eq hw_cap⟩

/-- Soundness, monotonicity, color-partitioning, and subset completeness of
`buildAllBuckets`. -/
theorem buildAllBuckets_spec (pHat : Fin n → ℤ) (zMin zMax : ℤ) {width : ℕ}
    (hwidth : width = Int.toNat (zMax - zMin + 1)) :
    ∀ (bs : List (List (Fin n))),
      (∀ l ∈ bs, l ≠ []) →
      (∀ l ∈ bs, l.Nodup) →
      (∀ l ∈ bs, ∃ c : Fin m, ∀ x ∈ l, I.color x = c) →
      bs.Pairwise (fun l₁ l₂ ↦ ∀ x ∈ l₁, ∀ y ∈ l₂, I.color x ≠ I.color y) →
      let out := (I.buildAllBuckets pHat zMin zMax width bs).val
      out.map SecondBucket.items = bs ∧
      (∀ b ∈ out, b.items ≠ [] ∧ b.items.Nodup ∧
        I.InnerHistSound pHat zMin zMax b.items.length width b.items b.hist ∧
        (∃ c : Fin m, ∀ x ∈ b.items, I.color x = c) ∧
        b.triples.length ≤ (b.items.length + 1) * width ∧
        (∀ tr ∈ b.triples, ∃ (hk : tr.1 ≤ b.items.length) (hr : tr.2.1 < width)
            (bHead : InnerTbl b.items.length width), b.hist.head? = some bHead ∧
          (bHead.get (innerIdx width tr.1 tr.2.1)
            (innerIdx_lt hk hr)).1 = (tr.2.2 : WithTop ℤ) ∧
            tr.2.2 ≤ I.capacity) ∧
        (∀ T : Finset (Fin n),
          T ⊆ b.items.toFinset →
          I.totalWeight T ≤ I.capacity →
          (∀ U ⊆ T, zMin ≤ (I.withProfit pHat).totalProfit U ∧
            (I.withProfit pHat).totalProfit U ≤ zMax) →
          ∃ w : ℤ, w ≤ I.totalWeight T ∧
            (T.card, Int.toNat ((I.withProfit pHat).totalProfit T - zMin), w) ∈ b.triples)) ∧
      out.Pairwise
        (fun b₁ b₂ ↦ ∀ x ∈ b₁.items, ∀ y ∈ b₂.items, I.color x ≠ I.color y)
  | [], _, _, _, _ => by simp [I.buildAllBuckets_nil]
  | b :: bs, hne, hnd, hmono, hpw => by
      have hpw_cons := List.pairwise_cons.mp hpw
      have ih := buildAllBuckets_spec pHat zMin zMax hwidth bs
        (fun l hl ↦ hne l (List.mem_cons_of_mem b hl))
        (fun l hl ↦ hnd l (List.mem_cons_of_mem b hl))
        (fun l hl ↦ hmono l (List.mem_cons_of_mem b hl))
        hpw_cons.2
      have hb_spec := I.buildBucketData_spec pHat zMin zMax hwidth b
      let bData := (I.buildBucketData pHat zMin zMax width b).val
      let restOut := (I.buildAllBuckets pHat zMin zMax width bs).val
      have hout_eq : (I.buildAllBuckets pHat zMin zMax width (b :: bs)).val = bData :: restOut := by
        rw [I.buildAllBuckets_cons, Timed.bind_val, Timed.tick_val, Timed.map_val]
      rw [hout_eq]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons]
        dsimp only [bData, restOut]
        rw [hb_spec.1, ih.1]
      · intro b' hb'
        rcases List.mem_cons.mp hb' with rfl | hb_rest
        · have hb_items : bData.items = b := hb_spec.1
          have hne_b : bData.items ≠ [] := by rw [hb_items]; exact hne b (List.Mem.head _)
          have hnd_b : bData.items.Nodup := by rw [hb_items]; exact hnd b (List.Mem.head _)
          have hmono_b : ∃ c : Fin m, ∀ x ∈ bData.items, I.color x = c := by
            rw [hb_items]; exact hmono b (List.Mem.head _)
          refine ⟨hne_b, hnd_b, hb_spec.2.1, hmono_b, hb_spec.2.2.2.1, hb_spec.2.2.2.2.1, ?_⟩
          intro T hT_sub hT_wt hT_win
          have hT_sub' : T ⊆ b.toFinset := by rwa [← hb_items]
          obtain ⟨w, hw_le, _, hmem⟩ := hb_spec.2.2.2.2.2 T hT_sub' hT_wt hT_win
          exact ⟨w, hw_le, hmem⟩
        · exact ih.2.1 b' hb_rest
      · refine List.pairwise_cons.mpr ⟨?_, ih.2.2⟩
        intro b' hb' x hx y hy
        rw [hb_spec.1] at hx
        have hb'_mem : b'.items ∈ bs := by
          rw [← ih.1]
          exact List.mem_map_of_mem hb'
        exact hpw_cons.1 b'.items hb'_mem x hx y hy


end ColoredKnapsack

end Papers.arxiv_2609_17713
