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

public import Papers.arxiv_2609_17713.SecondFPTASExecInnerProofs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Soundness and Completeness Proofs for `secondFPTASExec`

This module establishes the correctness invariants for all phases of
`ColoredKnapsack.secondFPTASCore` (`SecondFPTASExec.lean`):
- Inner bucket DP soundness and subset completeness (`innerDPBuild_spec`),
- Attainable-pair extraction soundness and completeness (`extractTriples_spec`),
- Phase-2 bucket list construction invariants (`buildAllBuckets_spec`),
- Outer DP bucket-push soundness and subset completeness (`outerDPBuild_spec`),
- Terminal outer DP scan correctness (`outerTermScan_spec`).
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

private lemma outerDone_d_succ {t d width t' d' r' : ℕ} (hr' : r' < width)
    (h : t' < t ∨ (t' = t ∧ d' < d + 1)) :
    t' < t ∨ (t' = t ∧ d' < d) ∨ (t' = t ∧ d' = d ∧ r' < 0 + width) := by
  rcases h with h1 | ⟨ht_eq, h2⟩
  · exact Or.inl h1
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | hd_eq
    · exact Or.inr (Or.inl ⟨ht_eq, hlt⟩)
    · exact Or.inr (Or.inr ⟨ht_eq, hd_eq, by omega⟩)

private theorem outerStage0_sound (pHat : Fin n → ℤ) (zMin zMax : ℤ) (width : ℕ) :
    I.OuterHistSound pHat zMin zMax width [] [(outerStage0 n width I.capacity zMin zMax).val] := by
  refine OuterHistSound.nil _ ?_
  intro t d r ht hd hr
  dsimp only
  intro hfin
  rw [outerStage0_def, Timed.bind_val] at hfin ⊢
  by_cases h0 : zMin ≤ 0 ∧ 0 ≤ zMax ∧ (0 : ℤ) ≤ I.capacity ∧
      Int.toNat (0 - zMin) < width
  · rw [dite_eq_left_of_eq_true (eq_true h0)] at hfin ⊢
    let arr := (SizedArray.mkTimed ((n + 1) * (n + 1) * width)
      ((⊤ : WithTop ℤ), (none : Option (ℕ × ℕ × ℕ × ℤ)))).val
    let idx0 := outerIdx n width 0 0 (Int.toNat (0 - zMin))
    let idx := outerIdx n width t d r
    by_cases heq : idx = idx0
    · obtain ⟨ht0, hd0, hr0⟩ := outerIdx_inj hd (Nat.zero_le n) hr h0.2.2.2 heq
      subst ht0; subst hd0; subst hr0
      have hget : ((arr.writeSA idx0 (outerIdx_lt (Nat.zero_le n) (Nat.zero_le n) h0.2.2.2)
          (((0 : ℤ) : WithTop ℤ), some (0, 0, 0, 0))).val.get idx (outerIdx_lt ht hd hr)) =
          (((0 : ℤ) : WithTop ℤ), some (0, 0, 0, 0)) := by
        rw [SizedArray.writeSA_val]
        exact SizedArray.get_set_self arr idx0 _ _
      refine ⟨0, ?_, h0.2.2.1, rfl, rfl, ?_, rfl⟩
      · exact congrArg Prod.fst hget
      · omega
    · have hget : ((arr.writeSA idx0 (outerIdx_lt (Nat.zero_le n) (Nat.zero_le n) h0.2.2.2)
          (((0 : ℤ) : WithTop ℤ), some (0, 0, 0, 0))).val.get idx (outerIdx_lt ht hd hr)) =
          ((⊤ : WithTop ℤ), (none : Option (ℕ × ℕ × ℕ × ℤ))) := by
        rw [SizedArray.writeSA_val, SizedArray.get_set_ne arr _ (outerIdx_lt ht hd hr) heq]
        exact SizedArray.get_mkTimed ((n + 1) * (n + 1) * width) _ idx (outerIdx_lt ht hd hr)
      change ((arr.writeSA idx0 _ _).val.get idx (outerIdx_lt ht hd hr)).1 < ⊤ at hfin
      rw [hget] at hfin
      simp at hfin
  · rw [dite_eq_right_of_eq_false (eq_false h0), Timed.pure_val] at hfin
    rw [SizedArray.get_mkTimed] at hfin
    simp at hfin

private theorem outerStageSound_relax_skip {zMin zMax : ℤ} {width : ℕ}
    {bData : SecondBucket n width} {prev nxt : OuterTbl n width}
    (hsnd : I.OuterStageSound zMin zMax width bData prev nxt)
    {t d r : ℕ} (ht : t ≤ n) (hd : d ≤ n) (hr : r < width) {w : ℤ}
    (hprev : (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 = (w : WithTop ℤ))
    (hwcap : w ≤ I.capacity) :
    I.OuterStageSound zMin zMax width bData prev
      (nxt.relaxSA (outerIdx n width t d r) (outerIdx_lt ht hd hr) w (t, d, 0, 0)).val := by
  intro t' d' r' ht' hd' hr'
  dsimp only
  intro hfin'
  let idx := outerIdx n width t d r
  let idx' := outerIdx n width t' d' r'
  rcases SizedArray.get_relaxSA_eq_or nxt idx idx' (outerIdx_lt ht hd hr) (outerIdx_lt ht' hd' hr')
      w (t, d, 0, 0) with heq | ⟨hidx_eq, hnew⟩
  · have hget : (nxt.relaxSA idx (outerIdx_lt ht hd hr) w (t, d, 0, 0)).val.get idx'
        (outerIdx_lt ht' hd' hr') = nxt.get idx' (outerIdx_lt ht' hd' hr') := heq
    have hfin0 : (nxt.get idx' (outerIdx_lt ht' hd' hr')).1 < ⊤ := by
      rw [← hget]; exact hfin'
    rcases hsnd t' d' r' ht' hd' hr' hfin0 with
      ⟨w1, hw1, hcap1, t0, d0, k0, ζB0, hbp, ht0, hd0, hrest⟩
    refine ⟨w1, ?_, hcap1, t0, d0, k0, ζB0, ?_, ht0, hd0, hrest⟩
    · change ((nxt.relaxSA idx (outerIdx_lt ht hd hr) w (t, d, 0, 0)).val.get idx'
        (outerIdx_lt ht' hd' hr')).1 = (w1 : WithTop ℤ)
      rw [hget]; exact hw1
    · change ((nxt.relaxSA idx (outerIdx_lt ht hd hr) w (t, d, 0, 0)).val.get idx'
        (outerIdx_lt ht' hd' hr')).2 = some (t0, d0, k0, ζB0)
      rw [hget]; exact hbp
  · obtain ⟨ht_eq, hd_eq, hr_eq⟩ := outerIdx_inj hd' hd hr' hr hidx_eq
    have hnew' : (nxt.relaxSA idx (outerIdx_lt ht hd hr) w (t, d, 0, 0)).val.get idx'
        (outerIdx_lt ht' hd' hr') = ((w : WithTop ℤ), some (t, d, 0, 0)) := hnew
    rw [hnew']
    refine ⟨w, rfl, hwcap, t, d, 0, 0, rfl, ht, hd,
      Or.inl ⟨rfl, ht_eq.symm, hd_eq.symm, rfl, ?_⟩⟩
    simpa [ht_eq, hd_eq, hr_eq] using hprev

private theorem outerPushSkipCell_preserves_sound {zMin zMax : ℤ} {width : ℕ}
    {bData : SecondBucket n width} (t d r : ℕ) (prev nxt : OuterTbl n width)
    (hsnd : I.OuterStageSound zMin zMax width bData prev nxt) :
    I.OuterStageSound zMin zMax width bData prev
      (I.outerPushSkipCell width t d r prev nxt).val := by
  rw [I.outerPushSkipCell_def]
  by_cases hb : t ≤ n ∧ d ≤ n ∧ r < width
  · rw [dite_eq_left_of_eq_true (eq_true hb)]
    dsimp only
    by_cases hfin : (prev.get (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2)).1 < ⊤
    · rw [dite_eq_left_of_eq_true (eq_true hfin)]
      let w := (prev.get (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2)).1.untop
        (ne_of_lt hfin)
      have hprev : (prev.get (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2)).1 =
          (w : WithTop ℤ) := (WithTop.coe_untop _ (ne_of_lt hfin)).symm
      by_cases hw : w ≤ I.capacity
      · rw [dite_eq_left_of_eq_true (eq_true hw), Timed.tick_val]
        exact I.outerStageSound_relax_skip hsnd hb.1 hb.2.1 hb.2.2 hprev hw
      · rw [dite_eq_right_of_eq_false (eq_false hw), Timed.tick_val, Timed.pure_val]
        exact hsnd
    · rw [dite_eq_right_of_eq_false (eq_false hfin), Timed.tick_val, Timed.pure_val]
      exact hsnd
  · rw [dite_eq_right_of_eq_false (eq_false hb), Timed.pure_val]
    exact hsnd

private theorem outerPushSkipCell_mono (width t d r : ℕ) (prev nxt : OuterTbl n width)
    {t' d' r' : ℕ} (ht' : t' ≤ n) (hd' : d' ≤ n) (hr' : r' < width) :
    ((I.outerPushSkipCell width t d r prev nxt).val.get
        (outerIdx n width t' d' r') (outerIdx_lt ht' hd' hr')).1 ≤
      (nxt.get (outerIdx n width t' d' r') (outerIdx_lt ht' hd' hr')).1 := by
  rw [I.outerPushSkipCell_def]
  split_ifs with hb
  · dsimp only
    split_ifs
    · exact SizedArray.get_relaxSA_mono nxt _ _ _ (outerIdx_lt ht' hd' hr') _ _
    · simp
    · simp
  · simp

private theorem outerPushSkipCell_le (width t d r : ℕ)
    (ht : t ≤ n) (hd : d ≤ n) (hr : r < width)
    (prev nxt : OuterTbl n width) (w : ℤ)
    (hprev : (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 = (w : WithTop ℤ))
    (hwcap : w ≤ I.capacity) :
    ((I.outerPushSkipCell width t d r prev nxt).val.get
        (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 ≤ (w : WithTop ℤ) := by
  have hb : t ≤ n ∧ d ≤ n ∧ r < width := ⟨ht, hd, hr⟩
  have hfin : (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 < ⊤ := by
    rw [hprev]; exact WithTop.coe_lt_top w
  let w0 := (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1.untop (ne_of_lt hfin)
  have hw_eq : w0 = w := WithTop.coe_eq_coe.mp (by rw [← hprev, WithTop.coe_untop])
  have hw0_cap : w0 ≤ I.capacity := by rw [hw_eq]; exact hwcap
  rw [I.outerPushSkipCell_def, dite_eq_left_of_eq_true (eq_true hb),
    dite_eq_left_of_eq_true (eq_true hfin)]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hw0_cap), Timed.tick_val, ← hw_eq]
  exact SizedArray.get_relaxSA_self_le nxt _ (outerIdx_lt ht hd hr) _ _

private theorem outerStageSound_relax_triple {zMin zMax : ℤ} {width : ℕ}
    (hwidth : width = Int.toNat (zMax - zMin + 1))
    {bData : SecondBucket n width} {prev nxt : OuterTbl n width}
    (hsnd : I.OuterStageSound zMin zMax width bData prev nxt)
    {k rB : ℕ} {wB : ℤ}
    (hk_pos : 0 < k) (hk_le : k ≤ bData.items.length) (hrB : rB < width)
    (bHead : InnerTbl bData.items.length width) (hbHead : bData.hist.head? = some bHead)
    (hwB_eq : (bHead.get (innerIdx width k rB) (innerIdx_lt hk_le hrB)).1 = (wB : WithTop ℤ))
    (hwB_cap : wB ≤ I.capacity)
    {t d r : ℕ} (ht : t ≤ n) (hd : d ≤ n) (hr : r < width) {wP : ℤ}
    (hprev : (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 = (wP : WithTop ℤ))
    (hpk : t + k ≤ n ∧ max d k ≤ n ∧ zMin ≤ (zMin + (r : ℤ)) + (zMin + (rB : ℤ)) ∧
      (zMin + (r : ℤ)) + (zMin + (rB : ℤ)) ≤ zMax ∧ wP + wB ≤ I.capacity ∧
      Int.toNat ((zMin + (r : ℤ)) + (zMin + (rB : ℤ)) - zMin) < width) :
    I.OuterStageSound zMin zMax width bData prev
      (nxt.relaxSA
        (outerIdx n width (t + k) (max d k)
          (Int.toNat ((zMin + (r : ℤ)) + (zMin + (rB : ℤ)) - zMin)))
        (outerIdx_lt hpk.1 hpk.2.1 hpk.2.2.2.2.2) (wP + wB) (t, d, k, zMin + (rB : ℤ))).val := by
  intro t' d' r' ht' hd' hr'
  dsimp only
  intro hfin'
  let zB := zMin + (rB : ℤ)
  let z' := (zMin + (r : ℤ)) + zB
  let r't := Int.toNat (z' - zMin)
  let w' := wP + wB
  let idx := outerIdx n width (t + k) (max d k) r't
  let idx' := outerIdx n width t' d' r'
  rcases SizedArray.get_relaxSA_eq_or nxt idx idx' (outerIdx_lt hpk.1 hpk.2.1 hpk.2.2.2.2.2)
      (outerIdx_lt ht' hd' hr') w' (t, d, k, zB) with heq | ⟨hidx_eq, hnew⟩
  · have hget : (nxt.relaxSA idx (outerIdx_lt hpk.1 hpk.2.1 hpk.2.2.2.2.2) w'
        (t, d, k, zB)).val.get idx' (outerIdx_lt ht' hd' hr') =
        nxt.get idx' (outerIdx_lt ht' hd' hr') := heq
    have hfin0 : (nxt.get idx' (outerIdx_lt ht' hd' hr')).1 < ⊤ := by
      rw [← hget]; exact hfin'
    rcases hsnd t' d' r' ht' hd' hr' hfin0 with
      ⟨w1, hw1, hcap1, t0, d0, k0, ζB0, hbp, ht0, hd0, hrest⟩
    refine ⟨w1, ?_, hcap1, t0, d0, k0, ζB0, ?_, ht0, hd0, hrest⟩
    · change ((nxt.relaxSA idx (outerIdx_lt hpk.1 hpk.2.1 hpk.2.2.2.2.2) w'
        (t, d, k, zB)).val.get idx' (outerIdx_lt ht' hd' hr')).1 = (w1 : WithTop ℤ)
      rw [hget]; exact hw1
    · change ((nxt.relaxSA idx (outerIdx_lt hpk.1 hpk.2.1 hpk.2.2.2.2.2) w'
        (t, d, k, zB)).val.get idx' (outerIdx_lt ht' hd' hr')).2 = some (t0, d0, k0, ζB0)
      rw [hget]; exact hbp
  · obtain ⟨ht_eq, hd_eq, hr_eq⟩ := outerIdx_inj hd' hpk.2.1 hr' hpk.2.2.2.2.2 hidx_eq
    have hnew' : (nxt.relaxSA idx (outerIdx_lt hpk.1 hpk.2.1 hpk.2.2.2.2.2) w'
        (t, d, k, zB)).val.get idx' (outerIdx_lt ht' hd' hr') =
        ((w' : WithTop ℤ), some (t, d, k, zB)) := hnew
    rw [hnew']
    have hzB_hi : zB ≤ zMax := by rw [hwidth] at hrB; omega
    have hzB_rng : zMin ≤ zB ∧ zB ≤ zMax ∧ Int.toNat (zB - zMin) < width :=
      ⟨by omega, hzB_hi, by simpa [zB] using hrB⟩
    have hrB_eq : Int.toNat (zB - zMin) = rB := by dsimp only [zB]; omega
    have hzP_eq : (zMin + (r' : ℤ)) - zB = zMin + (r : ℤ) := by
      have hz_lo : zMin ≤ z' := hpk.2.2.1
      rw [hr_eq]
      dsimp only [r't, z'] at hz_lo ⊢
      omega
    have hz_hi : zMin + (r : ℤ) ≤ zMax := by rw [hwidth] at hr; omega
    have hzP_rng : zMin ≤ (zMin + (r' : ℤ)) - zB ∧ (zMin + (r' : ℤ)) - zB ≤ zMax ∧
        Int.toNat (((zMin + (r' : ℤ)) - zB) - zMin) < width := by
      rw [hzP_eq]
      exact ⟨by omega, hz_hi, by simpa using hr⟩
    refine ⟨w', rfl, hpk.2.2.2.2.1, t, d, k, zB, rfl, ht, hd, Or.inr
      ⟨hk_pos, hk_le, ht_eq.symm, hd_eq.symm, bHead, hbHead, hzB_rng, wB, ?_, hwB_cap,
        hzP_rng, wP, ?_, rfl⟩⟩
    · simpa [hrB_eq] using hwB_eq
    · have hrP_eq : Int.toNat (((zMin + (r' : ℤ)) - zB) - zMin) = r := by
        rw [hzP_eq]; omega
      simpa [hrP_eq] using hprev

private theorem outerPushTripleCell_preserves_sound {zMin zMax : ℤ} {width : ℕ}
    (hwidth : width = Int.toNat (zMax - zMin + 1))
    {bData : SecondBucket n width} (k rB : ℕ) (wB : ℤ)
    (htr : 0 < k → ∃ (hk_le : k ≤ bData.items.length) (hrB : rB < width)
      (bHead : InnerTbl bData.items.length width), bData.hist.head? = some bHead ∧
      (bHead.get (innerIdx width k rB) (innerIdx_lt hk_le hrB)).1 = (wB : WithTop ℤ) ∧
      wB ≤ I.capacity)
    (t d r : ℕ) (prev nxt : OuterTbl n width)
    (hsnd : I.OuterStageSound zMin zMax width bData prev nxt) :
    I.OuterStageSound zMin zMax width bData prev
      (I.outerPushTripleCell zMin zMax width k rB wB t d r prev nxt).val := by
  rw [I.outerPushTripleCell_def]
  by_cases hb : t ≤ n ∧ d ≤ n ∧ r < width ∧ 0 < k
  · rw [dite_eq_left_of_eq_true (eq_true hb)]
    dsimp only
    obtain ⟨hk_le, hrB, bHead, hbHead, hwB_eq, hwB_cap⟩ := htr hb.2.2.2
    by_cases hfin : (prev.get (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2.1)).1 < ⊤
    · rw [dite_eq_left_of_eq_true (eq_true hfin)]
      let wP := (prev.get (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2.1)).1.untop
        (ne_of_lt hfin)
      have hprev : (prev.get (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2.1)).1 =
          (wP : WithTop ℤ) := (WithTop.coe_untop _ (ne_of_lt hfin)).symm
      by_cases hpk : t + k ≤ n ∧ max d k ≤ n ∧
          zMin ≤ (zMin + (r : ℤ)) + (zMin + (rB : ℤ)) ∧
          (zMin + (r : ℤ)) + (zMin + (rB : ℤ)) ≤ zMax ∧ wP + wB ≤ I.capacity ∧
          Int.toNat ((zMin + (r : ℤ)) + (zMin + (rB : ℤ)) - zMin) < width
      · rw [dite_eq_left_of_eq_true (eq_true hpk), Timed.tick_val]
        exact I.outerStageSound_relax_triple hwidth hsnd hb.2.2.2 hk_le hrB bHead hbHead
          hwB_eq hwB_cap hb.1 hb.2.1 hb.2.2.1 hprev hpk
      · rw [dite_eq_right_of_eq_false (eq_false hpk), Timed.tick_val, Timed.pure_val]
        exact hsnd
    · rw [dite_eq_right_of_eq_false (eq_false hfin), Timed.tick_val, Timed.pure_val]
      exact hsnd
  · rw [dite_eq_right_of_eq_false (eq_false hb), Timed.pure_val]
    exact hsnd

private theorem outerPushTripleCell_mono (zMin zMax : ℤ) (width k rB : ℕ) (wB : ℤ)
    (t d r : ℕ) (prev nxt : OuterTbl n width)
    {t' d' r' : ℕ} (ht' : t' ≤ n) (hd' : d' ≤ n) (hr' : r' < width) :
    ((I.outerPushTripleCell zMin zMax width k rB wB t d r prev nxt).val.get
        (outerIdx n width t' d' r') (outerIdx_lt ht' hd' hr')).1 ≤
      (nxt.get (outerIdx n width t' d' r') (outerIdx_lt ht' hd' hr')).1 := by
  rw [I.outerPushTripleCell_def]
  split_ifs with hb
  · dsimp only
    split_ifs
    · exact SizedArray.get_relaxSA_mono nxt _ _ _ (outerIdx_lt ht' hd' hr') _ _
    · simp
    · simp
  · simp

private theorem outerPushTripleCell_le (zMin zMax : ℤ) (width k rB : ℕ) (wB : ℤ)
    (t d r : ℕ) (ht : t ≤ n) (hd : d ≤ n) (hr : r < width) (hk0 : 0 < k)
    (prev nxt : OuterTbl n width) (wP : ℤ)
    (hprev : (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 = (wP : WithTop ℤ))
    (hpk : t + k ≤ n ∧ max d k ≤ n ∧ zMin ≤ (zMin + (r : ℤ)) + (zMin + (rB : ℤ)) ∧
      (zMin + (r : ℤ)) + (zMin + (rB : ℤ)) ≤ zMax ∧ wP + wB ≤ I.capacity ∧
      Int.toNat ((zMin + (r : ℤ)) + (zMin + (rB : ℤ)) - zMin) < width) :
    ((I.outerPushTripleCell zMin zMax width k rB wB t d r prev nxt).val.get
        (outerIdx n width (t + k) (max d k)
          (Int.toNat ((zMin + (r : ℤ)) + (zMin + (rB : ℤ)) - zMin)))
        (outerIdx_lt hpk.1 hpk.2.1 hpk.2.2.2.2.2)).1 ≤ ((wP + wB : ℤ) : WithTop ℤ) := by
  have hb : t ≤ n ∧ d ≤ n ∧ r < width ∧ 0 < k := ⟨ht, hd, hr, hk0⟩
  have hfin : (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 < ⊤ := by
    rw [hprev]; exact WithTop.coe_lt_top wP
  let w0 := (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1.untop (ne_of_lt hfin)
  have hw_eq : w0 = wP := WithTop.coe_eq_coe.mp (by rw [← hprev, WithTop.coe_untop])
  have hpk' : t + k ≤ n ∧ max d k ≤ n ∧
      zMin ≤ (zMin + (r : ℤ)) + (zMin + (rB : ℤ)) ∧
      (zMin + (r : ℤ)) + (zMin + (rB : ℤ)) ≤ zMax ∧ w0 + wB ≤ I.capacity ∧
      Int.toNat ((zMin + (r : ℤ)) + (zMin + (rB : ℤ)) - zMin) < width := by
    rw [hw_eq]; exact hpk
  rw [I.outerPushTripleCell_def, dite_eq_left_of_eq_true (eq_true hb),
    dite_eq_left_of_eq_true (eq_true hfin)]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hpk'), Timed.tick_val]
  have hget_le := SizedArray.get_relaxSA_self_le nxt _
    (outerIdx_lt hpk'.1 hpk'.2.1 hpk'.2.2.2.2.2) (w0 + wB) (t, d, k, zMin + (rB : ℤ))
  calc ((nxt.relaxSA
        (outerIdx n width (t + k) (max d k)
          (Int.toNat ((zMin + (r : ℤ)) + (zMin + (rB : ℤ)) - zMin)))
        (outerIdx_lt hpk'.1 hpk'.2.1 hpk'.2.2.2.2.2) (w0 + wB) (t, d, k, zMin + (rB : ℤ))).val.get
        (outerIdx n width (t + k) (max d k)
          (Int.toNat ((zMin + (r : ℤ)) + (zMin + (rB : ℤ)) - zMin)))
        (outerIdx_lt hpk'.1 hpk'.2.1 hpk'.2.2.2.2.2)).1
      ≤ ((w0 + wB : ℤ) : WithTop ℤ) := hget_le
    _ = ((wP + wB : ℤ) : WithTop ℤ) := by rw [hw_eq]

private theorem outerSkipPass_spec {zMin zMax : ℤ} {width : ℕ}
    (bData : SecondBucket n width) (prev initTbl : OuterTbl n width)
    (hsnd0 : I.OuterStageSound zMin zMax width bData prev initTbl) :
    let tblSkip := (stepRange 0 (n + 1) 1 (fun t nxtT ↦
      stepRange 0 (n + 1) 1 (fun d nxtD ↦
        stepRange 0 width 1 (fun r nxtR ↦
          I.outerPushSkipCell width t d r prev nxtR) nxtD) nxtT) initTbl).val
    I.OuterStageSound zMin zMax width bData prev tblSkip ∧
    ∀ t d r (ht : t ≤ n) (hd : d ≤ n) (hr : r < width) (w : ℤ),
      (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 = (w : WithTop ℤ) →
      w ≤ I.capacity →
      (tblSkip.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 ≤ (w : WithTop ℤ) := by
  let P : (ℕ → ℕ → ℕ → Prop) → OuterTbl n width → Prop := fun Done nxt ↦
    I.OuterStageSound zMin zMax width bData prev nxt ∧
    ∀ t d r (ht : t ≤ n) (hd : d ≤ n) (hr : r < width), Done t d r →
      ∀ w : ℤ, (prev.get (outerIdx n width t d r)
          (outerIdx_lt ht hd hr)).1 = (w : WithTop ℤ) →
        w ≤ I.capacity →
        (nxt.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 ≤ (w : WithTop ℤ)
  have hP_mono : ∀ {D₁ D₂ : ℕ → ℕ → ℕ → Prop} {nxt},
      (∀ t d r, t ≤ n → d ≤ n → r < width → D₂ t d r → D₁ t d r) →
      P D₁ nxt → P D₂ nxt :=
    fun himp hp ↦
      ⟨hp.1, fun t d r ht hd hr hD ↦ hp.2 t d r ht hd hr (himp t d r ht hd hr hD)⟩
  have hP0 : P (fun _ _ _ ↦ False) initTbl := ⟨hsnd0, fun _ _ _ _ _ _ hF ↦ False.elim hF⟩
  have hT := stepRange_invariant (fun tLim nxt ↦ P (fun t _ _ ↦ t < tLim) nxt) 1
    (fun t nxtT ↦ stepRange 0 (n + 1) 1 (fun d nxtD ↦ stepRange 0 width 1
      (fun r nxtR ↦ I.outerPushSkipCell width t d r prev nxtR) nxtD) nxtT)
    (n + 1) 0 initTbl (hP_mono (fun _ _ _ _ _ _ h ↦ by omega) hP0)
    fun t nxtT _ ht hPT ↦ by
      have hD := stepRange_invariant
        (fun dLim nxt ↦ P (fun t' d' _ ↦ t' < t ∨ (t' = t ∧ d' < dLim)) nxt) 1
        (fun d nxtD ↦ stepRange 0 width 1
          (fun r nxtR ↦ I.outerPushSkipCell width t d r prev nxtR) nxtD)
        (n + 1) 0 nxtT
        (hP_mono (fun _ _ _ _ _ _ h ↦ by
          rcases h with h1 | ⟨_, h2⟩
          · exact h1
          · omega) hPT)
        fun d nxtD _ hd hPD ↦ by
          have hR := stepRange_invariant
            (fun rLim nxt ↦ P (fun t' d' r' ↦
              t' < t ∨ (t' = t ∧ d' < d) ∨ (t' = t ∧ d' = d ∧ r' < rLim)) nxt) 1
            (fun r nxtR ↦ I.outerPushSkipCell width t d r prev nxtR)
            width 0 nxtD
            (hP_mono (fun _ _ _ _ _ _ h ↦ by
              rcases h with h1 | ⟨ht_eq, h2⟩ | ⟨_, _, h3⟩
              · exact Or.inl h1
              · exact Or.inr ⟨ht_eq, h2⟩
              · omega) hPD)
            fun r nxtR _ hr hPR ↦ by
              refine ⟨I.outerPushSkipCell_preserves_sound t d r prev nxtR hPR.1, ?_⟩
              intro t' d' r' ht' hd' hr' hDone w hprev hwcap
              rcases hDone with h1 | ⟨ht_eq, h2⟩ | ⟨ht_eq, hd_eq, h3⟩
              · exact le_trans (I.outerPushSkipCell_mono width t d r prev nxtR ht' hd' hr')
                  (hPR.2 t' d' r' ht' hd' hr' (Or.inl h1) w hprev hwcap)
              · exact le_trans (I.outerPushSkipCell_mono width t d r prev nxtR ht' hd' hr')
                  (hPR.2 t' d' r' ht' hd' hr' (Or.inr (Or.inl ⟨ht_eq, h2⟩)) w hprev hwcap)
              · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h3) with hlt | hr_eq
                · exact le_trans (I.outerPushSkipCell_mono width t d r prev nxtR ht' hd' hr')
                    (hPR.2 t' d' r' ht' hd' hr' (Or.inr (Or.inr ⟨ht_eq, hd_eq, hlt⟩))
                      w hprev hwcap)
                · rw [← ht_eq, ← hd_eq, ← hr_eq]
                  exact I.outerPushSkipCell_le width t' d' r' ht' hd' hr' prev nxtR w hprev hwcap
          exact hP_mono (fun _ _ _ _ _ hr' h ↦ outerDone_d_succ hr' h) hR
      exact hP_mono (fun t' d' r' _ hd' _ h ↦ by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | ht_eq
        · exact Or.inl hlt
        · exact Or.inr ⟨ht_eq, by omega⟩) hD
  rw [Nat.zero_add] at hT
  exact ⟨hT.1, fun t d r ht hd hr w hprev hwcap ↦
    hT.2 t d r ht hd hr (by omega) w hprev hwcap⟩

private theorem outerTriplePass_spec {zMin zMax : ℤ} {width : ℕ}
    (hwidth : width = Int.toNat (zMax - zMin + 1))
    (bData : SecondBucket n width) (k rB : ℕ) (wB : ℤ)
    (htr : 0 < k → ∃ (hk_le : k ≤ bData.items.length) (hrB : rB < width)
      (bHead : InnerTbl bData.items.length width), bData.hist.head? = some bHead ∧
      (bHead.get (innerIdx width k rB) (innerIdx_lt hk_le hrB)).1 = (wB : WithTop ℤ) ∧
      wB ≤ I.capacity)
    (prev acc : OuterTbl n width)
    (hsnd0 : I.OuterStageSound zMin zMax width bData prev acc) :
    let nxt := (stepRange 0 (n + 1) 1 (fun t nxtT ↦
      stepRange 0 (n + 1) 1 (fun d nxtD ↦
        stepRange 0 width 1 (fun r nxtR ↦
          I.outerPushTripleCell zMin zMax width k rB wB t d r prev nxtR) nxtD) nxtT) acc).val
    I.OuterStageSound zMin zMax width bData prev nxt ∧
    (∀ t' d' r' (ht' : t' ≤ n) (hd' : d' ≤ n) (hr' : r' < width),
      (nxt.get (outerIdx n width t' d' r') (outerIdx_lt ht' hd' hr')).1 ≤
        (acc.get (outerIdx n width t' d' r') (outerIdx_lt ht' hd' hr')).1) ∧
    (0 < k → ∀ t d r (ht : t ≤ n) (hd : d ≤ n) (hr : r < width) (wP : ℤ),
      (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 = (wP : WithTop ℤ) →
      ∀ hpk : t + k ≤ n ∧ max d k ≤ n ∧
        zMin ≤ (zMin + (r : ℤ)) + (zMin + (rB : ℤ)) ∧
        (zMin + (r : ℤ)) + (zMin + (rB : ℤ)) ≤ zMax ∧ wP + wB ≤ I.capacity ∧
        Int.toNat ((zMin + (r : ℤ)) + (zMin + (rB : ℤ)) - zMin) < width,
      (nxt.get (outerIdx n width (t + k) (max d k)
          (Int.toNat ((zMin + (r : ℤ)) + (zMin + (rB : ℤ)) - zMin)))
        (outerIdx_lt hpk.1 hpk.2.1 hpk.2.2.2.2.2)).1 ≤ ((wP + wB : ℤ) : WithTop ℤ)) := by
  let P : (ℕ → ℕ → ℕ → Prop) → OuterTbl n width → Prop := fun Done nxt ↦
    I.OuterStageSound zMin zMax width bData prev nxt ∧
    (∀ t' d' r' (ht' : t' ≤ n) (hd' : d' ≤ n) (hr' : r' < width),
      (nxt.get (outerIdx n width t' d' r') (outerIdx_lt ht' hd' hr')).1 ≤
        (acc.get (outerIdx n width t' d' r') (outerIdx_lt ht' hd' hr')).1) ∧
    (0 < k → ∀ t d r (ht : t ≤ n) (hd : d ≤ n) (hr : r < width), Done t d r →
      ∀ wP : ℤ,
      (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 = (wP : WithTop ℤ) →
      ∀ hpk : t + k ≤ n ∧ max d k ≤ n ∧
        zMin ≤ (zMin + (r : ℤ)) + (zMin + (rB : ℤ)) ∧
        (zMin + (r : ℤ)) + (zMin + (rB : ℤ)) ≤ zMax ∧ wP + wB ≤ I.capacity ∧
        Int.toNat ((zMin + (r : ℤ)) + (zMin + (rB : ℤ)) - zMin) < width,
      (nxt.get (outerIdx n width (t + k) (max d k)
          (Int.toNat ((zMin + (r : ℤ)) + (zMin + (rB : ℤ)) - zMin)))
        (outerIdx_lt hpk.1 hpk.2.1 hpk.2.2.2.2.2)).1 ≤ ((wP + wB : ℤ) : WithTop ℤ))
  have hP_mono : ∀ {D₁ D₂ : ℕ → ℕ → ℕ → Prop} {nxt},
      (∀ t d r, t ≤ n → d ≤ n → r < width → D₂ t d r → D₁ t d r) →
      P D₁ nxt → P D₂ nxt :=
    fun himp hp ↦ ⟨hp.1, hp.2.1, fun hk0 t d r ht hd hr hD ↦
      hp.2.2 hk0 t d r ht hd hr (himp t d r ht hd hr hD)⟩
  have hP0 : P (fun _ _ _ ↦ False) acc :=
    ⟨hsnd0, fun _ _ _ _ _ _ ↦ le_refl _, fun _ _ _ _ _ _ _ hF ↦ False.elim hF⟩
  have hT := stepRange_invariant (fun tLim nxt ↦ P (fun t _ _ ↦ t < tLim) nxt) 1
    (fun t nxtT ↦ stepRange 0 (n + 1) 1 (fun d nxtD ↦ stepRange 0 width 1
      (fun r nxtR ↦ I.outerPushTripleCell zMin zMax width k rB wB t d r prev nxtR) nxtD) nxtT)
    (n + 1) 0 acc (hP_mono (fun _ _ _ _ _ _ h ↦ by omega) hP0)
    fun t nxtT _ ht hPT ↦ by
      have hD := stepRange_invariant
        (fun dLim nxt ↦ P (fun t' d' _ ↦ t' < t ∨ (t' = t ∧ d' < dLim)) nxt) 1
        (fun d nxtD ↦ stepRange 0 width 1
          (fun r nxtR ↦ I.outerPushTripleCell zMin zMax width k rB wB t d r prev nxtR) nxtD)
        (n + 1) 0 nxtT
        (hP_mono (fun _ _ _ _ _ _ h ↦ by
          rcases h with h1 | ⟨_, h2⟩
          · exact h1
          · omega) hPT)
        fun d nxtD _ hd hPD ↦ by
          have hR := stepRange_invariant
            (fun rLim nxt ↦ P (fun t' d' r' ↦
              t' < t ∨ (t' = t ∧ d' < d) ∨ (t' = t ∧ d' = d ∧ r' < rLim)) nxt) 1
            (fun r nxtR ↦ I.outerPushTripleCell zMin zMax width k rB wB t d r prev nxtR)
            width 0 nxtD
            (hP_mono (fun _ _ _ _ _ _ h ↦ by
              rcases h with h1 | ⟨ht_eq, h2⟩ | ⟨_, _, h3⟩
              · exact Or.inl h1
              · exact Or.inr ⟨ht_eq, h2⟩
              · omega) hPD)
            fun r nxtR _ hr hPR ↦ by
              refine ⟨I.outerPushTripleCell_preserves_sound
                  hwidth k rB wB htr t d r prev nxtR hPR.1,
                fun t' d' r' ht' hd' hr' ↦
                  le_trans (I.outerPushTripleCell_mono zMin zMax width k rB wB t d r prev nxtR
                    ht' hd' hr') (hPR.2.1 t' d' r' ht' hd' hr'),
                ?_⟩
              intro hk0 t' d' r' ht' hd' hr' hDone wP hprev hpk
              rcases hDone with h1 | ⟨ht_eq, h2⟩ | ⟨ht_eq, hd_eq, h3⟩
              · exact le_trans (I.outerPushTripleCell_mono zMin zMax width k rB wB t d r prev nxtR
                    hpk.1 hpk.2.1 hpk.2.2.2.2.2)
                  (hPR.2.2 hk0 t' d' r' ht' hd' hr' (Or.inl h1) wP hprev hpk)
              · exact le_trans (I.outerPushTripleCell_mono zMin zMax width k rB wB t d r prev nxtR
                    hpk.1 hpk.2.1 hpk.2.2.2.2.2)
                  (hPR.2.2 hk0 t' d' r' ht' hd' hr' (Or.inr (Or.inl ⟨ht_eq, h2⟩)) wP hprev hpk)
              · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h3) with hlt | hr_eq
                · exact le_trans (I.outerPushTripleCell_mono zMin zMax width k rB wB t d r prev
                      nxtR hpk.1 hpk.2.1 hpk.2.2.2.2.2)
                    (hPR.2.2 hk0 t' d' r' ht' hd' hr' (Or.inr (Or.inr ⟨ht_eq, hd_eq, hlt⟩))
                      wP hprev hpk)
                · rw [← ht_eq, ← hd_eq, ← hr_eq]
                  exact I.outerPushTripleCell_le zMin zMax width k rB wB t' d' r' ht' hd' hr' hk0
                    prev nxtR wP hprev hpk
          exact hP_mono (fun _ _ _ _ _ hr' h ↦ outerDone_d_succ hr' h) hR
      exact hP_mono (fun t' d' r' _ hd' _ h ↦ by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | ht_eq
        · exact Or.inl hlt
        · exact Or.inr ⟨ht_eq, by omega⟩) hD
  rw [Nat.zero_add] at hT
  exact ⟨hT.1, hT.2.1, fun hk0 t d r ht hd hr wP hprev hpk ↦
    hT.2.2 hk0 t d r ht hd hr (by omega) wP hprev hpk⟩

private theorem outerPushBucket_spec {pHat : Fin n → ℤ} {zMin zMax : ℤ} {width : ℕ}
    (hwidth : width = Int.toNat (zMax - zMin + 1))
    {b : SecondBucket n width} {bs : List (SecondBucket n width)}
    {prev : OuterTbl n width} {rest : List (OuterTbl n width)}
    (hprev : I.OuterHistSound pHat zMin zMax width bs (prev :: rest))
    (hb_ne : b.items ≠ []) (hb_nd : b.items.Nodup)
    (hb_inner : I.InnerHistSound pHat zMin zMax b.items.length width b.items b.hist)
    (hb_mono : ∃ c : Fin m, ∀ x ∈ b.items, I.color x = c)
    (hb_disj : ∀ b' ∈ bs, ∀ x ∈ b.items, ∀ y ∈ b'.items, I.color x ≠ I.color y)
    (hb_tr : ∀ tr ∈ b.triples, ∃ (hk_le : tr.1 ≤ b.items.length) (hrB : tr.2.1 < width)
      (bHead : InnerTbl b.items.length width), b.hist.head? = some bHead ∧
      (bHead.get (innerIdx width tr.1 tr.2.1)
        (innerIdx_lt hk_le hrB)).1 = (tr.2.2 : WithTop ℤ) ∧
      tr.2.2 ≤ I.capacity) :
    let res := I.outerPushBucket zMin zMax width b (prev :: rest)
    I.OuterHistSound pHat zMin zMax width (b :: bs) res.val ∧
    ∃ st, res.val = st :: prev :: rest ∧
      (∀ t d r (ht : t ≤ n) (hd : d ≤ n) (hr : r < width) (w : ℤ),
        (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 = (w : WithTop ℤ) →
        w ≤ I.capacity →
        (st.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 ≤ (w : WithTop ℤ)) ∧
      (∀ tr ∈ b.triples, 0 < tr.1 →
        ∀ t d r (ht : t ≤ n) (hd : d ≤ n) (hr : r < width) (wP : ℤ),
          (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 = (wP : WithTop ℤ) →
          ∀ hpk : t + tr.1 ≤ n ∧ max d tr.1 ≤ n ∧
            zMin ≤ (zMin + (r : ℤ)) + (zMin + (tr.2.1 : ℤ)) ∧
            (zMin + (r : ℤ)) + (zMin + (tr.2.1 : ℤ)) ≤ zMax ∧ wP + tr.2.2 ≤ I.capacity ∧
            Int.toNat ((zMin + (r : ℤ)) + (zMin + (tr.2.1 : ℤ)) - zMin) < width,
          (st.get (outerIdx n width (t + tr.1) (max d tr.1)
              (Int.toNat ((zMin + (r : ℤ)) + (zMin + (tr.2.1 : ℤ)) - zMin)))
            (outerIdx_lt hpk.1 hpk.2.1 hpk.2.2.2.2.2)).1 ≤
              ((wP + tr.2.2 : ℤ) : WithTop ℤ)) := by
  let _ := hb_ne
  let initTbl := (SizedArray.mkTimed ((n + 1) * (n + 1) * width)
    ((⊤ : WithTop ℤ), (none : Option (ℕ × ℕ × ℕ × ℤ)))).val
  have hsnd0 : I.OuterStageSound zMin zMax width b prev initTbl := by
    intro t d r ht hd hr
    dsimp only
    intro hfin
    change (initTbl.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 < ⊤ at hfin
    rw [SizedArray.get_mkTimed] at hfin
    simp at hfin
  have hskip := I.outerSkipPass_spec b prev initTbl hsnd0
  let tblSkip := (stepRange 0 (n + 1) 1 (fun t nxtT ↦
    stepRange 0 (n + 1) 1 (fun d nxtD ↦
      stepRange 0 width 1 (fun r nxtR ↦
        I.outerPushSkipCell width t d r prev nxtR) nxtD) nxtT) initTbl).val
  let PF : List (ℕ × ℕ × ℤ) → OuterTbl n width → Prop := fun pref nxt ↦
    I.OuterStageSound zMin zMax width b prev nxt ∧
    (∀ t' d' r' (ht' : t' ≤ n) (hd' : d' ≤ n) (hr' : r' < width),
      (nxt.get (outerIdx n width t' d' r') (outerIdx_lt ht' hd' hr')).1 ≤
        (tblSkip.get (outerIdx n width t' d' r') (outerIdx_lt ht' hd' hr')).1) ∧
    (∀ tr ∈ pref, 0 < tr.1 →
      ∀ t d r (ht : t ≤ n) (hd : d ≤ n) (hr : r < width) (wP : ℤ),
        (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 = (wP : WithTop ℤ) →
        ∀ hpk : t + tr.1 ≤ n ∧ max d tr.1 ≤ n ∧
          zMin ≤ (zMin + (r : ℤ)) + (zMin + (tr.2.1 : ℤ)) ∧
          (zMin + (r : ℤ)) + (zMin + (tr.2.1 : ℤ)) ≤ zMax ∧ wP + tr.2.2 ≤ I.capacity ∧
          Int.toNat ((zMin + (r : ℤ)) + (zMin + (tr.2.1 : ℤ)) - zMin) < width,
        (nxt.get (outerIdx n width (t + tr.1) (max d tr.1)
            (Int.toNat ((zMin + (r : ℤ)) + (zMin + (tr.2.1 : ℤ)) - zMin)))
          (outerIdx_lt hpk.1 hpk.2.1 hpk.2.2.2.2.2)).1 ≤ ((wP + tr.2.2 : ℤ) : WithTop ℤ))
  have hPF0 : PF [] tblSkip := ⟨hskip.1, fun _ _ _ _ _ _ ↦ le_refl _, fun _ h ↦ by cases h⟩
  have hfold := stepFoldl_prefix_spec PF 1
    (fun tr acc ↦ stepRange 0 (n + 1) 1 (fun t nxtT ↦
      stepRange 0 (n + 1) 1 (fun d nxtD ↦
        stepRange 0 width 1 (fun r nxtR ↦
          I.outerPushTripleCell zMin zMax width tr.1 tr.2.1 tr.2.2 t d r prev nxtR)
          nxtD) nxtT) acc)
    ((n + 1) * (n + 1) * (4 * width + 2)) b.triples tblSkip hPF0
    fun pref tr acc htr_mem hPF ↦ by
      have hpass := I.outerTriplePass_spec hwidth b tr.1 tr.2.1 tr.2.2
        (fun _ ↦ hb_tr tr htr_mem) prev acc hPF.1
      have hmono : ∀ t' d' r' (ht' : t' ≤ n) (hd' : d' ≤ n) (hr' : r' < width),
          ((stepRange 0 (n + 1) 1 (fun t nxtT ↦ stepRange 0 (n + 1) 1 (fun d nxtD ↦
              stepRange 0 width 1 (fun r nxtR ↦
                I.outerPushTripleCell zMin zMax width tr.1 tr.2.1 tr.2.2 t d r prev nxtR)
                nxtD) nxtT) acc).val.get
              (outerIdx n width t' d' r') (outerIdx_lt ht' hd' hr')).1 ≤
            (tblSkip.get (outerIdx n width t' d' r') (outerIdx_lt ht' hd' hr')).1 :=
        fun t' d' r' ht' hd' hr' ↦
          le_trans (hpass.2.1 t' d' r' ht' hd' hr') (hPF.2.1 t' d' r' ht' hd' hr')
      have hpref : ∀ tr' ∈ pref ++ [tr], 0 < tr'.1 →
          ∀ t d r (ht : t ≤ n) (hd : d ≤ n) (hr : r < width) (wP : ℤ),
            (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 = (wP : WithTop ℤ) →
            ∀ hpk : t + tr'.1 ≤ n ∧ max d tr'.1 ≤ n ∧
              zMin ≤ (zMin + (r : ℤ)) + (zMin + (tr'.2.1 : ℤ)) ∧
              (zMin + (r : ℤ)) + (zMin + (tr'.2.1 : ℤ)) ≤ zMax ∧
              wP + tr'.2.2 ≤ I.capacity ∧
              Int.toNat ((zMin + (r : ℤ)) + (zMin + (tr'.2.1 : ℤ)) - zMin) < width,
            ((stepRange 0 (n + 1) 1 (fun t nxtT ↦ stepRange 0 (n + 1) 1 (fun d nxtD ↦
                stepRange 0 width 1 (fun r nxtR ↦
                  I.outerPushTripleCell zMin zMax width tr.1 tr.2.1 tr.2.2 t d r prev nxtR)
                  nxtD) nxtT) acc).val.get
                (outerIdx n width (t + tr'.1) (max d tr'.1)
                  (Int.toNat ((zMin + (r : ℤ)) + (zMin + (tr'.2.1 : ℤ)) - zMin)))
                (outerIdx_lt hpk.1 hpk.2.1 hpk.2.2.2.2.2)).1 ≤
              ((wP + tr'.2.2 : ℤ) : WithTop ℤ) := by
        intro tr' htr' hk0 t d r ht hd hr wP hprevP hpk
        rcases List.mem_append.mp htr' with hmem_p | hmem_s
        · exact le_trans (hpass.2.1 _ _ _ hpk.1 hpk.2.1 hpk.2.2.2.2.2)
            (hPF.2.2 tr' hmem_p hk0 t d r ht hd hr wP hprevP hpk)
        · rw [List.mem_singleton] at hmem_s
          subst hmem_s
          exact hpass.2.2 hk0 t d r ht hd hr wP hprevP hpk
      refine ⟨⟨hpass.1, hmono, hpref⟩, ?_⟩
      have hl := (stepRange_const_spec (fun _ _ ↦ True) 1 ((n + 1) * (width * 4 + 1))
        (fun t nxtT ↦ stepRange 0 (n + 1) 1 (fun d nxtD ↦ stepRange 0 width 1
          (fun r nxtR ↦
            I.outerPushTripleCell zMin zMax width tr.1 tr.2.1 tr.2.2 t d r prev nxtR)
          nxtD) nxtT)
        (n + 1) 0 acc trivial
        fun t nxtT _ _ _ ↦ by
          refine ⟨trivial, ?_⟩
          exact (stepRange_const_spec (fun _ _ ↦ True) 1 (width * 4)
            (fun d nxtD ↦ stepRange 0 width 1
              (fun r nxtR ↦
                I.outerPushTripleCell zMin zMax width tr.1 tr.2.1 tr.2.2 t d r prev nxtR)
              nxtD)
            (n + 1) 0 nxtT trivial
            fun d nxtD _ _ _ ↦ by
              refine ⟨trivial, ?_⟩
              exact (stepRange_const_spec (fun _ _ ↦ True) 1 3
                (fun r nxtR ↦
                  I.outerPushTripleCell zMin zMax width tr.1 tr.2.1 tr.2.2 t d r prev nxtR)
                width 0 nxtD trivial
                fun r nxtR _ _ _ ↦ ⟨trivial,
                  I.outerPushTripleCell_steps_le zMin zMax width tr.1 tr.2.1 tr.2.2
                    t d r prev nxtR⟩).2).2).2
      have hnn : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hmul : (n + 1) * ((n + 1) * (width * 4 + 1) + 1) =
          (n + 1) * (n + 1) * (4 * width + 1) + (n + 1) := by ring
      nlinarith
  let st := (stepFoldl b.triples 1
    (fun tr acc ↦ stepRange 0 (n + 1) 1 (fun t nxtT ↦ stepRange 0 (n + 1) 1 (fun d nxtD ↦
      stepRange 0 width 1 (fun r nxtR ↦
        I.outerPushTripleCell zMin zMax width tr.1 tr.2.1 tr.2.2 t d r prev nxtR)
        nxtD) nxtT) acc) tblSkip).val
  have hres_eq :
      (I.outerPushBucket zMin zMax width b (prev :: rest)).val = st :: prev :: rest := rfl
  refine ⟨?_, st, hres_eq, ?_, hfold.1.2.2⟩
  · rw [hres_eq]
    exact OuterHistSound.cons hprev hb_nd hb_inner hb_mono hb_disj st hfold.1.1
  · intro t d r ht hd hr w hprev_w hwcap
    exact le_trans (hfold.1.2.1 t d r ht hd hr) (hskip.2 t d r ht hd hr w hprev_w hwcap)

private theorem maxColorCount_union_mono (S₁ S₂ : Finset (Fin n)) (c : Fin m)
    (hc1 : ∀ x ∈ S₁, I.color x = c) (hc2 : ∀ y ∈ S₂, I.color y ≠ c) :
    I.maxColorCount (S₁ ∪ S₂) = max (I.maxColorCount S₂) S₁.card := by
  apply le_antisymm
  · rw [maxColorCount_le_iff]
    intro c'
    rw [colorCount_def]
    by_cases hcc : c' = c
    · subst hcc
      have hfil : (S₁ ∪ S₂) ∩ I.colorClass c' = S₁ := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union, mem_colorClass_iff]
        constructor
        · rintro ⟨hi | hi, hc⟩
          · exact hi
          · exact False.elim (hc2 i hi hc)
        · intro hi
          exact ⟨Or.inl hi, hc1 i hi⟩
      rw [hfil]
      exact le_max_right _ _
    · have hfil : (S₁ ∪ S₂) ∩ I.colorClass c' = S₂ ∩ I.colorClass c' := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union, mem_colorClass_iff]
        constructor
        · rintro ⟨hi | hi, hc⟩
          · exact False.elim (hcc (hc ▸ hc1 i hi))
          · exact ⟨hi, hc⟩
        · rintro ⟨hi, hc⟩
          exact ⟨Or.inr hi, hc⟩
      rw [hfil, ← colorCount_def]
      exact le_trans (I.colorCount_le_maxColorCount S₂ c') (le_max_left _ _)
  · refine max_le ?_ ?_
    · rw [maxColorCount_le_iff]
      intro c'
      by_cases hcc : c' = c
      · subst hcc
        have h0 : I.colorCount S₂ c' = 0 := by
          rw [colorCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro y hy
          rw [Finset.mem_inter, mem_colorClass_iff] at hy
          exact hc2 y hy.1 hy.2
        omega
      · have hle : I.colorCount S₂ c' ≤ I.colorCount (S₁ ∪ S₂) c' := by
          rw [colorCount_def, colorCount_def]
          exact Finset.card_le_card
            (Finset.inter_subset_inter Finset.subset_union_right Finset.Subset.rfl)
        exact le_trans hle (I.colorCount_le_maxColorCount _ c')
    · have hcS : I.colorCount (S₁ ∪ S₂) c = S₁.card := by
        rw [colorCount_def]
        have hfil : (S₁ ∪ S₂) ∩ I.colorClass c = S₁ := by
          ext i; simp only [Finset.mem_inter, Finset.mem_union, mem_colorClass_iff]
          constructor
          · rintro ⟨hi | hi, hc⟩
            · exact hi
            · exact False.elim (hc2 i hi hc)
          · intro hi
            exact ⟨Or.inl hi, hc1 i hi⟩
        rw [hfil]
      rw [← hcS]
      exact I.colorCount_le_maxColorCount _ c

/-- Soundness and subset completeness of `outerDPBuild` across any valid bucket list. -/
theorem outerDPBuild_spec {pHat : Fin n → ℤ} {zMin zMax : ℤ} {width : ℕ}
    (hwidth : width = Int.toNat (zMax - zMin + 1)) :
    ∀ (bs : List (SecondBucket n width)),
      (∀ b ∈ bs, b.items ≠ [] ∧ b.items.Nodup ∧
        I.InnerHistSound pHat zMin zMax b.items.length width b.items b.hist ∧
        (∃ c : Fin m, ∀ x ∈ b.items, I.color x = c) ∧
        (∀ tr ∈ b.triples, ∃ (hk_le : tr.1 ≤ b.items.length) (hrB : tr.2.1 < width)
            (bHead : InnerTbl b.items.length width), b.hist.head? = some bHead ∧
          (bHead.get (innerIdx width tr.1 tr.2.1)
        (innerIdx_lt hk_le hrB)).1 = (tr.2.2 : WithTop ℤ) ∧
            tr.2.2 ≤ I.capacity) ∧
        (∀ T : Finset (Fin n),
          T ⊆ b.items.toFinset →
          I.totalWeight T ≤ I.capacity →
          (∀ U ⊆ T, zMin ≤ (I.withProfit pHat).totalProfit U ∧
            (I.withProfit pHat).totalProfit U ≤ zMax) →
          ∃ w : ℤ, w ≤ I.totalWeight T ∧
            (T.card, Int.toNat ((I.withProfit pHat).totalProfit T - zMin), w) ∈ b.triples)) →
      bs.Pairwise
        (fun b₁ b₂ ↦ ∀ x ∈ b₁.items, ∀ y ∈ b₂.items, I.color x ≠ I.color y) →
      let hist := (I.outerDPBuild zMin zMax width bs).val
      I.OuterHistSound pHat zMin zMax width bs hist ∧
      ∃ st, hist.head? = some st ∧
        ∀ S : Finset (Fin n),
          (∀ x ∈ S, ∃ b ∈ bs, x ∈ b.items) →
          I.totalWeight S ≤ I.capacity →
          (∀ U ⊆ S, zMin ≤ (I.withProfit pHat).totalProfit U ∧
            (I.withProfit pHat).totalProfit U ≤ zMax) →
          let z := (I.withProfit pHat).totalProfit S
          ∃ (ht : S.card ≤ n) (hd : I.maxColorCount S ≤ n)
            (hr : Int.toNat (z - zMin) < width),
            (st.get (outerIdx n width S.card (I.maxColorCount S) (Int.toNat (z - zMin)))
              (outerIdx_lt ht hd hr)).1 ≤ (I.totalWeight S : WithTop ℤ)
  | [], _, _ => by
      have hsnd0 := I.outerStage0_sound pHat zMin zMax width
      refine ⟨hsnd0, (outerStage0 n width I.capacity zMin zMax).val, rfl, ?_⟩
      intro S hS_mem hS_wt hS_win
      have hS_eq : S = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        obtain ⟨b, hb, _⟩ := hS_mem x hx
        cases hb
      subst hS_eq
      have hw0 := hS_win ∅ (Finset.Subset.refl ∅)
      simp only [totalProfit_empty, totalWeight_empty, Finset.card_empty,
        maxColorCount_empty] at hw0 ⊢
      have hr0 : Int.toNat (0 - zMin) < width := by omega
      have h0 : zMin ≤ 0 ∧ 0 ≤ zMax ∧ (0 : ℤ) ≤ I.capacity ∧
          Int.toNat (0 - zMin) < width :=
        ⟨hw0.1, hw0.2, by simpa [totalWeight_empty] using hS_wt, hr0⟩
      refine ⟨Nat.zero_le n, Nat.zero_le n, hr0, ?_⟩
      rw [outerStage0_def, Timed.bind_val, dite_eq_left_of_eq_true (eq_true h0)]
      rw [SizedArray.writeSA_val, SizedArray.get_set_self]
  | b :: bs, hvalid, hpw => by
      have hpw_cons := List.pairwise_cons.mp hpw
      have hvalid_rest := fun b' hb' ↦ hvalid b' (List.mem_cons_of_mem b hb')
      obtain ⟨ih_snd, stPrev, hhead_prev, ih_comp⟩ := outerDPBuild_spec hwidth bs hvalid_rest
        hpw_cons.2
      have hhead' : (I.outerDPBuild zMin zMax width bs).val.head? = some stPrev := hhead_prev
      rcases hhist_eq : (I.outerDPBuild zMin zMax width bs).val with _ | ⟨stP, restP⟩
      · rw [hhist_eq] at hhead'; simp at hhead'
      · rw [hhist_eq] at hhead'
        simp only [List.head?_cons, Option.some.injEq] at hhead'
        have hstP_eq : stP = stPrev := hhead'
        rw [hstP_eq] at hhist_eq
        obtain ⟨hb_ne, hb_nd, hb_inner, hb_mono, hb_tr, hb_comp⟩ :=
          hvalid b (List.Mem.head _)
        have hstep := I.outerPushBucket_spec hwidth (by rw [← hhist_eq]; exact ih_snd)
          hb_ne hb_nd hb_inner hb_mono hpw_cons.1 hb_tr
        rcases hstep with ⟨hsnd', stNxt, hres_eq, hskip_le, htr_le⟩
        have hres_eq' : (I.outerDPBuild zMin zMax width (b :: bs)).val =
            stNxt :: stPrev :: restP := by
          change (I.outerPushBucket zMin zMax width b
            (I.outerDPBuild zMin zMax width bs).val).val = stNxt :: stPrev :: restP
          rw [hhist_eq]; exact hres_eq
        refine ⟨by rw [hres_eq', ← hres_eq]; exact hsnd',
          stNxt, by rw [hres_eq']; rfl, ?_⟩
        intro S hS_mem hS_wt hS_win
        let Sb := S.filter (fun x ↦ x ∈ b.items)
        let Srest := S.filter (fun x ↦ x ∉ b.items)
        have hS_eq : Sb ∪ Srest = S := by
          ext x
          simp only [Sb, Srest, Finset.mem_union, Finset.mem_filter]
          tauto
        have hdisj : Disjoint Sb Srest := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Sb, Srest, Finset.mem_filter] at hx1 hx2
          exact hx2.2 hx1.2
        have hSb_sub_S : Sb ⊆ S := Finset.filter_subset _ S
        have hSr_sub_S : Srest ⊆ S := Finset.filter_subset _ S
        have hSr_mem : ∀ y ∈ Srest, ∃ b' ∈ bs, y ∈ b'.items := by
          intro y hy
          simp only [Srest, Finset.mem_filter] at hy
          obtain ⟨b', hb', hy'⟩ := hS_mem y hy.1
          rcases List.mem_cons.mp hb' with rfl | hb_rest
          · exact False.elim (hy.2 hy')
          · exact ⟨b', hb_rest, hy'⟩
        have hSr_wt : I.totalWeight Srest ≤ I.capacity := by
          refine le_trans ?_ hS_wt
          rw [totalWeight_def, totalWeight_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hSr_sub_S
            fun y _ _ ↦ le_of_lt (I.weight_pos y)
        have hSr_win : ∀ U ⊆ Srest, zMin ≤ (I.withProfit pHat).totalProfit U ∧
            (I.withProfit pHat).totalProfit U ≤ zMax :=
          fun U hU ↦ hS_win U (Finset.Subset.trans hU hSr_sub_S)
        obtain ⟨ht_sr, hd_sr, hr_sr, htab_sr⟩ := ih_comp Srest hSr_mem hSr_wt hSr_win
        have hfin_sr : (stPrev.get (outerIdx n width Srest.card (I.maxColorCount Srest)
            (Int.toNat ((I.withProfit pHat).totalProfit Srest - zMin)))
            (outerIdx_lt ht_sr hd_sr hr_sr)).1 < ⊤ :=
          lt_of_le_of_lt htab_sr (WithTop.coe_lt_top (I.totalWeight Srest))
        let wP := (stPrev.get (outerIdx n width Srest.card (I.maxColorCount Srest)
          (Int.toNat ((I.withProfit pHat).totalProfit Srest - zMin)))
          (outerIdx_lt ht_sr hd_sr hr_sr)).1.untop (ne_of_lt hfin_sr)
        have hwP_eq : (stPrev.get (outerIdx n width Srest.card (I.maxColorCount Srest)
            (Int.toNat ((I.withProfit pHat).totalProfit Srest - zMin)))
            (outerIdx_lt ht_sr hd_sr hr_sr)).1 = (wP : WithTop ℤ) :=
          (WithTop.coe_untop _ (ne_of_lt hfin_sr)).symm
        have hwP_le : wP ≤ I.totalWeight Srest :=
          WithTop.coe_le_coe.mp (by rw [← hwP_eq]; exact htab_sr)
        have hwP_cap : wP ≤ I.capacity := le_trans hwP_le hSr_wt
        by_cases hSb_empty : Sb = ∅
        · have hS_sr : S = Srest := by rw [← hS_eq, hSb_empty, Finset.empty_union]
          refine ⟨by rw [hS_sr]; exact ht_sr, by rw [hS_sr]; exact hd_sr,
            by rw [hS_sr]; exact hr_sr, ?_⟩
          have hskip := hskip_le Srest.card (I.maxColorCount Srest)
            (Int.toNat ((I.withProfit pHat).totalProfit Srest - zMin))
            ht_sr hd_sr hr_sr wP hwP_eq hwP_cap
          have hcast : (wP : WithTop ℤ) ≤ (I.totalWeight S : WithTop ℤ) := by
            exact_mod_cast (by rw [hS_sr]; exact hwP_le)
          refine le_trans ?_ hcast
          suffices ∀ (t1 d1 r1 : ℕ) (ht1 : t1 ≤ n) (hd1 : d1 ≤ n) (hr1 : r1 < width),
              t1 = Srest.card → d1 = I.maxColorCount Srest →
              r1 = Int.toNat ((I.withProfit pHat).totalProfit Srest - zMin) →
              (stNxt.get (outerIdx n width t1 d1 r1) (outerIdx_lt ht1 hd1 hr1)).1 ≤
                (wP : WithTop ℤ) by
            exact this S.card (I.maxColorCount S) _ (by rw [hS_sr]; exact ht_sr)
              (by rw [hS_sr]; exact hd_sr) (by rw [hS_sr]; exact hr_sr)
              (by rw [hS_sr]) (by rw [hS_sr]) (by rw [hS_sr])
          rintro t1 d1 r1 ht1 hd1 hr1 rfl rfl rfl
          exact hskip
        · have hSb_pos : 0 < Sb.card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSb_empty)
          have hSb_sub_b : Sb ⊆ b.items.toFinset := by
            intro x hx
            simp only [Sb, Finset.mem_filter] at hx
            exact List.mem_toFinset.mpr hx.2
          have hSb_wt : I.totalWeight Sb ≤ I.capacity := by
            refine le_trans ?_ hS_wt
            rw [totalWeight_def, totalWeight_def]
            exact Finset.sum_le_sum_of_subset_of_nonneg hSb_sub_S
              fun y _ _ ↦ le_of_lt (I.weight_pos y)
          have hSb_win : ∀ U ⊆ Sb, zMin ≤ (I.withProfit pHat).totalProfit U ∧
              (I.withProfit pHat).totalProfit U ≤ zMax :=
            fun U hU ↦ hS_win U (Finset.Subset.trans hU hSb_sub_S)
          obtain ⟨wB, hwB_le, htr_mem⟩ := hb_comp Sb hSb_sub_b hSb_wt hSb_win
          rcases hb_mono with ⟨c, hc_mono⟩
          have hc1 : ∀ x ∈ Sb, I.color x = c := fun x hx ↦
            hc_mono x ((Finset.mem_filter.mp hx).2)
          have hc2 : ∀ y ∈ Srest, I.color y ≠ c := by
            intro y hy
            obtain ⟨b', hb', hy'⟩ := hSr_mem y hy
            obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hSb_empty
            have hx0_b : x0 ∈ b.items := (Finset.mem_filter.mp hx0).2
            have hne := hpw_cons.1 b' hb' x0 hx0_b y hy'
            rw [hc_mono x0 hx0_b] at hne
            exact hne.symm
          have hcard_eq : S.card = Srest.card + Sb.card := by
            rw [← hS_eq, Finset.card_union_of_disjoint hdisj, add_comm]
          have hmaxc_eq : I.maxColorCount S = max (I.maxColorCount Srest) Sb.card := by
            rw [← hS_eq]
            exact I.maxColorCount_union_mono Sb Srest c hc1 hc2
          have hwt_eq : I.totalWeight S = I.totalWeight Srest + I.totalWeight Sb := by
            rw [← hS_eq, totalWeight_def, Finset.sum_union hdisj, ← totalWeight_def,
              ← totalWeight_def, add_comm]
          have hprof_eq : (I.withProfit pHat).totalProfit S =
              (I.withProfit pHat).totalProfit Srest + (I.withProfit pHat).totalProfit Sb := by
            rw [← hS_eq, totalProfit_def, Finset.sum_union hdisj, ← totalProfit_def,
              ← totalProfit_def, add_comm]
          have ht_S : S.card ≤ n := by
            simpa using Finset.card_le_univ S
          have hd_S : I.maxColorCount S ≤ n := by
            rw [maxColorCount_le_iff]
            intro c'
            exact le_trans (Finset.card_le_card (Finset.filter_subset _ S)) ht_S
          have hwin_S := hS_win S (Finset.Subset.refl S)
          have hr_S : Int.toNat ((I.withProfit pHat).totalProfit S - zMin) < width := by
            rw [hwidth]; omega
          have hwin_Sr := hS_win Srest hSr_sub_S
          have hwin_Sb := hS_win Sb hSb_sub_S
          have hz_sr : zMin + (Int.toNat ((I.withProfit pHat).totalProfit Srest - zMin) : ℤ) =
              (I.withProfit pHat).totalProfit Srest := by
            have := hwin_Sr.1; omega
          have hz_sb : zMin + (Int.toNat ((I.withProfit pHat).totalProfit Sb - zMin) : ℤ) =
              (I.withProfit pHat).totalProfit Sb := by
            have := hwin_Sb.1; omega
          have hz_sum :
              (zMin + (Int.toNat ((I.withProfit pHat).totalProfit Srest - zMin) : ℤ)) +
                (zMin + (Int.toNat ((I.withProfit pHat).totalProfit Sb - zMin) : ℤ)) =
              (I.withProfit pHat).totalProfit S := by
            rw [hz_sr, hz_sb, hprof_eq]
          have hw_sum_cap : wP + wB ≤ I.capacity := by
            have : wP + wB ≤ I.totalWeight S := by rw [hwt_eq]; omega
            exact le_trans this hS_wt
          have hpk :
              Srest.card + Sb.card ≤ n ∧ max (I.maxColorCount Srest) Sb.card ≤ n ∧
              zMin ≤ (zMin + (Int.toNat ((I.withProfit pHat).totalProfit Srest - zMin) : ℤ)) +
                (zMin + (Int.toNat ((I.withProfit pHat).totalProfit Sb - zMin) : ℤ)) ∧
              (zMin + (Int.toNat ((I.withProfit pHat).totalProfit Srest - zMin) : ℤ)) +
                (zMin + (Int.toNat ((I.withProfit pHat).totalProfit Sb - zMin) : ℤ)) ≤ zMax ∧
              wP + wB ≤ I.capacity ∧
              Int.toNat ((zMin + (Int.toNat ((I.withProfit pHat).totalProfit Srest - zMin) : ℤ)) +
                (zMin + (Int.toNat ((I.withProfit pHat).totalProfit Sb - zMin) : ℤ)) - zMin) <
                width :=
            ⟨by rw [← hcard_eq]; exact ht_S,
             by rw [← hmaxc_eq]; exact hd_S,
             by rw [hz_sum]; exact hwin_S.1,
             by rw [hz_sum]; exact hwin_S.2,
             hw_sum_cap,
             by rw [hz_sum]; exact hr_S⟩
          have hpush := htr_le (Sb.card, Int.toNat ((I.withProfit pHat).totalProfit Sb - zMin), wB)
            htr_mem hSb_pos Srest.card (I.maxColorCount Srest)
            (Int.toNat ((I.withProfit pHat).totalProfit Srest - zMin))
            ht_sr hd_sr hr_sr wP hwP_eq hpk
          refine ⟨ht_S, hd_S, hr_S, ?_⟩
          have hcast : ((wP + wB : ℤ) : WithTop ℤ) ≤ (I.totalWeight S : WithTop ℤ) := by
            exact_mod_cast (by rw [hwt_eq]; omega)
          refine le_trans ?_ hcast
          suffices ∀ (t1 d1 r1 : ℕ) (ht1 : t1 ≤ n) (hd1 : d1 ≤ n) (hr1 : r1 < width),
              t1 = Srest.card + Sb.card →
              d1 = max (I.maxColorCount Srest) Sb.card →
              r1 = Int.toNat
                ((zMin + (Int.toNat ((I.withProfit pHat).totalProfit Srest - zMin) : ℤ)) +
                  (zMin + (Int.toNat ((I.withProfit pHat).totalProfit Sb - zMin) : ℤ)) - zMin) →
              (stNxt.get (outerIdx n width t1 d1 r1) (outerIdx_lt ht1 hd1 hr1)).1 ≤
                ((wP + wB : ℤ) : WithTop ℤ) by
            exact this S.card (I.maxColorCount S)
              (Int.toNat ((I.withProfit pHat).totalProfit S - zMin)) ht_S hd_S hr_S
              hcard_eq hmaxc_eq (by rw [hz_sum])
          rintro t1 d1 r1 ht1 hd1 hr1 rfl rfl rfl
          exact hpush

/-! ### Terminal Outer DP Scan Specification -/

private theorem outerTermStep_spec {width : ℕ} (stN : OuterTbl n width) (t d r : ℕ)
    (best : Option (ℕ × ℕ × ℕ)) :
    (best = none ∨ ∃ (bt bd br : ℕ) (hbt : bt ≤ n) (hbd : bd ≤ n) (hbr : br < width),
      best = some (bt, bd, br) ∧ 2 * bd ≤ bt + 1 ∧
      (stN.get (outerIdx n width bt bd br) (outerIdx_lt hbt hbd hbr)).1 ≤
        (I.capacity : WithTop ℤ)) →
    let best' := (I.outerTermStep width stN t d r best).val
    (best' = none ∨ ∃ (bt bd br : ℕ) (hbt : bt ≤ n) (hbd : bd ≤ n) (hbr : br < width),
      best' = some (bt, bd, br) ∧ 2 * bd ≤ bt + 1 ∧
      (stN.get (outerIdx n width bt bd br) (outerIdx_lt hbt hbd hbr)).1 ≤
        (I.capacity : WithTop ℤ)) ∧
    (∀ bt bd br, best = some (bt, bd, br) →
      ∃ bt' bd' br', best' = some (bt', bd', br') ∧ br ≤ br') ∧
    (∀ (ht : t ≤ n) (hd : d ≤ n) (hr : r < width), 2 * d ≤ t + 1 →
      (stN.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 ≤
        (I.capacity : WithTop ℤ) →
      ∃ bt' bd' br', best' = some (bt', bd', br') ∧ r ≤ br') := by
  intro hinv
  rw [I.outerTermStep_def]
  by_cases hb : t ≤ n ∧ d ≤ n ∧ r < width
  · rw [dite_eq_left_of_eq_true (eq_true hb)]
    dsimp only
    by_cases hfeas : 2 * d ≤ t + 1 ∧
        (stN.get (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2)).1 ≤
          (I.capacity : WithTop ℤ)
    · simp only [hfeas]
      cases best with
      | none =>
          refine ⟨Or.inr ⟨t, d, r, hb.1, hb.2.1, hb.2.2, rfl, hfeas.1, hfeas.2⟩, ?_, ?_⟩
          · intro _ _ _ h; cases h
          · intro _ _ _ _ _; exact ⟨t, d, r, rfl, le_refl r⟩
      | some p =>
          rcases p with ⟨bt, bd, br⟩
          rcases hinv with hnone | ⟨bt0, bd0, br0, hbt0, hbd0, hbr0, heq0, hcf0, hcap0⟩
          · cases hnone
          · simp only [Option.some.injEq, Prod.mk.injEq] at heq0
            rcases heq0 with ⟨rfl, rfl, rfl⟩
            by_cases hlt : br < r
            · simp only [hlt, ↓reduceIte]
              refine ⟨Or.inr ⟨t, d, r, hb.1, hb.2.1, hb.2.2, rfl, hfeas.1, hfeas.2⟩, ?_, ?_⟩
              · intro _ _ _ h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                exact ⟨t, d, r, rfl, le_of_lt hlt⟩
              · intro _ _ _ _ _; exact ⟨t, d, r, rfl, le_refl r⟩
            · simp only [hlt, ↓reduceIte]
              refine ⟨Or.inr ⟨bt, bd, br, hbt0, hbd0, hbr0, rfl, hcf0, hcap0⟩, ?_, ?_⟩
              · intro _ _ _ h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                exact ⟨bt, bd, br, rfl, le_refl br⟩
              · intro _ _ _ _ _; exact ⟨bt, bd, br, rfl, by omega⟩
    · simp only [hfeas, ↓reduceIte, Timed.tick_val, Timed.pure_val]
      refine ⟨hinv, fun bt bd br h ↦ ⟨bt, bd, br, h, le_refl br⟩, ?_⟩
      intro ht hd hr hcf hcap
      exact False.elim (hfeas ⟨hcf, hcap⟩)
  · rw [dite_eq_right_of_eq_false (eq_false hb)]
    simp only [Timed.pure_val]
    refine ⟨hinv, fun bt bd br h ↦ ⟨bt, bd, br, h, le_refl br⟩, ?_⟩
    intro ht hd hr _ _
    exact False.elim (hb ⟨ht, hd, hr⟩)

/-- Soundness and optimality of the terminal outer DP scan `outerTermScan`. -/
theorem outerTermScan_spec {width : ℕ} (stN : OuterTbl n width) :
    (∀ t d r, (I.outerTermScan width stN).val = some (t, d, r) →
      ∃ (ht : t ≤ n) (hd : d ≤ n) (hr : r < width),
        2 * d ≤ t + 1 ∧
        (stN.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 ≤
          (I.capacity : WithTop ℤ)) ∧
    (∀ t d r (ht : t ≤ n) (hd : d ≤ n) (hr : r < width),
      2 * d ≤ t + 1 →
      (stN.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 ≤
        (I.capacity : WithTop ℤ) →
      ∃ t' d' r', (I.outerTermScan width stN).val = some (t', d', r') ∧ r ≤ r') := by
  let P : (ℕ → ℕ → ℕ → Prop) → Option (ℕ × ℕ × ℕ) → Prop :=
    fun Done best ↦
    (best = none ∨ ∃ (bt bd br : ℕ) (hbt : bt ≤ n) (hbd : bd ≤ n) (hbr : br < width),
      best = some (bt, bd, br) ∧ 2 * bd ≤ bt + 1 ∧
      (stN.get (outerIdx n width bt bd br) (outerIdx_lt hbt hbd hbr)).1 ≤
        (I.capacity : WithTop ℤ)) ∧
    ∀ t d r (ht : t ≤ n) (hd : d ≤ n) (hr : r < width), Done t d r →
      2 * d ≤ t + 1 →
      (stN.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 ≤
        (I.capacity : WithTop ℤ) →
      ∃ bt' bd' br', best = some (bt', bd', br') ∧ r ≤ br'
  have hP_mono : ∀ {D₁ D₂ : ℕ → ℕ → ℕ → Prop} {best},
      (∀ t d r, t ≤ n → d ≤ n → r < width → D₂ t d r → D₁ t d r) →
      P D₁ best → P D₂ best :=
    fun himp hp ↦
      ⟨hp.1, fun t d r ht hd hr hD ↦ hp.2 t d r ht hd hr (himp t d r ht hd hr hD)⟩
  have hP0 : P (fun _ _ _ ↦ False) none := ⟨Or.inl rfl, fun _ _ _ _ _ _ hF ↦ False.elim hF⟩
  have hT := stepRange_invariant (fun tLim best ↦ P (fun t _ _ ↦ t < tLim) best) 1
    (fun t bT ↦ stepRange 0 (n + 1) 1 (fun d bD ↦ stepRange 0 width 1
      (fun r bR ↦ I.outerTermStep width stN t d r bR) bD) bT)
    (n + 1) 0 none (hP_mono (fun _ _ _ _ _ _ h ↦ by omega) hP0)
    fun t bT _ ht hPT ↦ by
      have hD := stepRange_invariant
        (fun dLim best ↦ P (fun t' d' _ ↦ t' < t ∨ (t' = t ∧ d' < dLim)) best) 1
        (fun d bD ↦ stepRange 0 width 1
          (fun r bR ↦ I.outerTermStep width stN t d r bR) bD)
        (n + 1) 0 bT
        (hP_mono (fun _ _ _ _ _ _ h ↦ by
          rcases h with h1 | ⟨_, h2⟩
          · exact h1
          · omega) hPT)
        fun d bD _ hd hPD ↦ by
          have hR := stepRange_invariant
            (fun rLim best ↦ P (fun t' d' r' ↦
              t' < t ∨ (t' = t ∧ d' < d) ∨ (t' = t ∧ d' = d ∧ r' < rLim)) best) 1
            (fun r bR ↦ I.outerTermStep width stN t d r bR)
            width 0 bD
            (hP_mono (fun _ _ _ _ _ _ h ↦ by
              rcases h with h1 | ⟨ht_eq, h2⟩ | ⟨_, _, h3⟩
              · exact Or.inl h1
              · exact Or.inr ⟨ht_eq, h2⟩
              · omega) hPD)
            fun r bR _ hr hPR ↦ by
              have hstep := I.outerTermStep_spec stN t d r bR hPR.1
              refine ⟨hstep.1, ?_⟩
              intro t' d' r' ht' hd' hr' hDone hcf hcap
              rcases hDone with h1 | ⟨ht_eq, h2⟩ | ⟨ht_eq, hd_eq, h3⟩
              · obtain ⟨bt, bd, br, hbeq, hbr⟩ :=
                  hPR.2 t' d' r' ht' hd' hr' (Or.inl h1) hcf hcap
                obtain ⟨bt', bd', br', hbeq', hbr'⟩ := hstep.2.1 bt bd br hbeq
                exact ⟨bt', bd', br', hbeq', le_trans hbr hbr'⟩
              · obtain ⟨bt, bd, br, hbeq, hbr⟩ :=
                  hPR.2 t' d' r' ht' hd' hr' (Or.inr (Or.inl ⟨ht_eq, h2⟩)) hcf hcap
                obtain ⟨bt', bd', br', hbeq', hbr'⟩ := hstep.2.1 bt bd br hbeq
                exact ⟨bt', bd', br', hbeq', le_trans hbr hbr'⟩
              · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h3) with hlt | hr_eq
                · obtain ⟨bt, bd, br, hbeq, hbr⟩ :=
                    hPR.2 t' d' r' ht' hd' hr' (Or.inr (Or.inr ⟨ht_eq, hd_eq, hlt⟩)) hcf hcap
                  obtain ⟨bt', bd', br', hbeq', hbr'⟩ := hstep.2.1 bt bd br hbeq
                  exact ⟨bt', bd', br', hbeq', le_trans hbr hbr'⟩
                · suffices ∀ (t1 d1 r1 : ℕ) (ht1 : t1 ≤ n) (hd1 : d1 ≤ n)
                      (hr1 : r1 < width),
                      t1 = t → d1 = d → r1 = r → 2 * d1 ≤ t1 + 1 →
                      (stN.get (outerIdx n width t1 d1 r1) (outerIdx_lt ht1 hd1 hr1)).1 ≤
                        (I.capacity : WithTop ℤ) →
                      ∃ bt' bd' br', (I.outerTermStep width stN t d r bR).val =
                        some (bt', bd', br') ∧ r1 ≤ br' from
                    this t' d' r' ht' hd' hr' ht_eq hd_eq hr_eq hcf hcap
                  rintro t1 d1 r1 ht1 hd1 hr1 rfl rfl rfl hcf1 hcap1
                  exact hstep.2.2 ht1 hd1 hr1 hcf1 hcap1
          exact hP_mono (fun _ _ _ _ _ hr' h ↦ outerDone_d_succ hr' h) hR
      exact hP_mono (fun t' d' r' _ hd' _ h ↦ by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | ht_eq
        · exact Or.inl hlt
        · exact Or.inr ⟨ht_eq, by omega⟩) hD
  rw [Nat.zero_add] at hT
  refine ⟨?_, ?_⟩
  · intro t d r hsome
    rcases hT.1 with hnone | ⟨bt, bd, br, hbt, hbd, hbr, heq, hcf, hcap⟩
    · change (I.outerTermScan width stN).val = none at hnone
      rw [hnone] at hsome; cases hsome
    · change (I.outerTermScan width stN).val = some (bt, bd, br) at heq
      rw [hsome, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨hbt, hbd, hbr, hcf, hcap⟩
  · intro t d r ht hd hr hcf hcap
    exact hT.2 t d r ht hd hr (by omega) hcf hcap

end ColoredKnapsack

end Papers.arxiv_2609_17713
