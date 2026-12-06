module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15478.UpperBoundsPolyTime
public import Papers.arxiv_2610_15478.FullToWeakProof
public import Papers.arxiv_2610_15478.ComplexityUtils
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Controlled `EXPSPACE` Upper Bounds (Theorem 2 Upper Bound)

This file proves the `EXPSPACE` upper bounds for controlled weak and full execution-time opacity
of timed automata (`ET-opacity.tex:1490-1510`):

* `controlledWeakETOpacity_mem_EXPSPACE`: `ControlledWeakETOpacity ∈ EXPSPACE encConcreteTA`
* `controlledFullETOpacity_mem_EXPSPACE`: `ControlledFullETOpacity ∈ EXPSPACE encConcreteTA`

## Architecture

1. Encode each `BeliefState A` as a bitstring `v : List Bool` of width `W = 4 + stateCount A`:
   bits `0..1` encode `phase : Fin 3` (`(0,0) ↦ 0`, `(1,0) ↦ 1`, `(0,1) ↦ 2`; `(1,1)` invalid),
   bits `2..3` encode `(seenPriv, seenPub)`, and `v.drop 4` encodes `active : RegionState A → Bool`.
2. Define the polynomial-time flat belief edge predicate `flatBeliefEdge` using
   `Cslib.BitString.lowBits` to iterate over all `P.M = 2 ^ A.numActions` action subsets `B`, and
   prove exact correspondence with `beliefEdge` (`RegionBisim.lean`).
3. On a padded input `(A, pad)` with `P := mkFlatParams A pad.length` and witness
   `w : List Bool` of length `2 * (4 + P.S)` splitting into `(b, b')`, apply Savitch's algorithm
   (`Cslib.Reachability.exists_polyBounded_space_savitch`) twice to check reachability
   `flatInitBelief P →* b` and `b' →* b` in `≤ 2 ^ (4 + P.S)` steps, intersect with the
   polynomial-time check `A.wellFormedBool ∧ phase(b) = 0 ∧ flatBeliefEdge P b b'`, quantify out
   `w` via `Cslib.Complexity.setOf_exists_mem_PSPACE`, and remove the exponential pad via
   `preimage_pad_pair_mem_EXPSPACE` (`ComplexityUtils.lean`).
4. Derive `controlledFullETOpacity_mem_EXPSPACE` via
   `polyTimeReducible_controlledFull_controlledWeak` (`FullToWeakProof.lean`).
-/

public section

namespace Papers.arxiv_2610_15478

open Turing.MultiTapeTM Cslib.Complexity Cslib.Reachability

/-! ### Bit-level belief-state encoding and flat transition predicate -/

/-- Pad or truncate a bitstring `v` to exact length `n`. -/
@[expose] def padOrTake (n : ℕ) (v : List Bool) : List Bool :=
  (v ++ List.replicate n false).take n

/-- Test equality of the first `n` bits of two bitvectors. -/
@[expose] def flatBitsEq (n : ℕ) (a b : List Bool) : Bool :=
  (List.range n).all fun i ↦ decide (a.getD i false = b.getD i false)

/-- Flat bitstring encoding of the initial belief state `initBelief A hw`. -/
@[expose] def flatInitBelief (P : FlatParams) : List Bool :=
  [false, false, false, false] ++ flatInitVec P

/-- Flat polynomial-time edge test on bitstrings of width `4 + P.S`, faithfully mirroring
`beliefEdge` from `RegionBisim.lean`. -/
@[expose] def flatBeliefEdge (P : FlatParams) (v₁ v₂ : List Bool) : Bool :=
  let p10 := v₁.getD 0 false
  let p11 := v₁.getD 1 false
  let sp1 := v₁.getD 2 false
  let sq1 := v₁.getD 3 false
  let act1 := v₁.drop 4
  let p20 := v₂.getD 0 false
  let p21 := v₂.getD 1 false
  let sp2 := v₂.getD 2 false
  let sq2 := v₂.getD 3 false
  let act2 := v₂.drop 4
  let is01 :=
    (!p10) && (!p11) && p20 && (!p21) && (!sp2) && (!sq2) &&
    (List.range P.M).any fun m ↦
      let B := Cslib.BitString.lowBits P.ta.numActions m
      let Spost := flatCloseDiscrete P B act1
      flatIsOpaqueSet P Spost && flatBitsEq P.S act2 (flatEnterOpen P Spost)
  let is12 :=
    p10 && (!p11) && (!p20) && p21 &&
    (List.range P.M).any fun m ↦
      let B := Cslib.BitString.lowBits P.ta.numActions m
      let S0 := flatCloseOpen P B act1
      flatBitsEq P.S act2 S0 &&
      decide (sp2 = flatHasPrivFinal P S0) &&
      decide (sq2 = flatHasPubFinal P S0)
  let is22 :=
    (!p10) && p11 && (!p20) && p21 &&
    (List.range P.M).any fun m ↦
      let B := Cslib.BitString.lowBits P.ta.numActions m
      let S' := flatCloseOpen P B (flatAdvancePos P act1)
      flatBitsEq P.S act2 S' &&
      decide (sp2 = (sp1 || flatHasPrivFinal P S')) &&
      decide (sq2 = (sq1 || flatHasPubFinal P S'))
  let is20 :=
    (!p10) && p11 && (!p20) && (!p21) &&
    ((!sp1) || sq1) && (!sp2) && (!sq2) &&
    flatBitsEq P.S act2 (flatLeaveOpen P act1)
  is01 || is12 || is22 || is20

/-! ### Phase decoding and `FlatBeliefMatches` correspondence -/

private def decodePhase (b0 b1 : Bool) : Option (Fin 3) :=
  match b0, b1 with
  | false, false => some 0
  | true, false => some 1
  | false, true => some 2
  | true, true => none

private def encodePhase (p : Fin 3) : List Bool :=
  match p.val with
  | 0 => [false, false]
  | 1 => [true, false]
  | _ => [false, true]

/-- Predicate asserting that bitstring `v` faithfully encodes `b : BeliefState A`. -/
private def FlatBeliefMatches {A : ConcreteTA} (b : BeliefState A) (v : List Bool) : Prop :=
  v.length = 4 + stateCount A ∧
  decodePhase (v.getD 0 false) (v.getD 1 false) = some b.phase ∧
  v.getD 2 false = b.seenPriv ∧
  v.getD 3 false = b.seenPub ∧
  FlatVecMatches b.active (v.drop 4)

private lemma padOrTake_length (n : ℕ) (v : List Bool) : (padOrTake n v).length = n := by
  simp only [padOrTake, List.length_take, List.length_append, List.length_replicate]
  omega

private lemma padOrTake_of_length {n : ℕ} {v : List Bool} (h : v.length = n) :
    padOrTake n v = v := by
  simp only [padOrTake]
  rw [List.take_append_of_le_length (by omega), ← h, List.take_length]

private lemma flatInitBelief_length (P : FlatParams) : (flatInitBelief P).length = 4 + P.S := by
  simp [flatInitBelief, flatInitVec_def]
  omega

private lemma flatInitBelief_matches {P : FlatParams} (hP : P.Exact) :
    FlatBeliefMatches (initBelief P.ta hP.1) (flatInitBelief P) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · simp [flatInitBelief, flatInitVec_def, hP.2.2.2.2.1]; omega
  · have hact : (initBelief P.ta hP.1).active = initSet P.ta hP.1 := by
      funext s; simp [initBelief_def, initSet_def]
    rw [hact]
    simpa [flatInitBelief] using flatInitVec_matches hP

private lemma flatBitsEq_iff {A : ConcreteTA} (hL : 0 < A.numLocs)
    {f g : RegionState A → Bool} {a b : List Bool}
    (ha : FlatVecMatches f a) (hb : FlatVecMatches g b) :
    flatBitsEq (stateCount A) a b = true ↔ f = g := by
  simp only [flatBitsEq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h
    funext s
    have hi := h (encodeState A s).val (encodeState A s).isLt
    rw [ha.2 s, hb.2 s] at hi
    exact hi
  · rintro rfl i hi
    let s := decodeState A hL ⟨i, hi⟩
    have hs : (encodeState A s).val = i := by
      have := encodeState_decodeState hL ⟨i, hi⟩
      exact congrArg Fin.val this
    rw [← hs, ha.2 s, hb.2 s]

private lemma lowBits_getD (k m a : ℕ) :
    (Cslib.BitString.lowBits k m).getD a false = if a < k then m.testBit a else false := by
  unfold Cslib.BitString.lowBits
  by_cases ha : a < k
  · simp [List.getD_eq_getElem?_getD, ha]
  · have hge : ((List.range k).map fun i ↦ m.testBit i).length ≤ a := by simp; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge,
      Option.getD_none, ha, ↓reduceIte]

private lemma exists_nat_testBit_eq (k : ℕ) (B : Fin k → Bool) :
    ∃ m < 2 ^ k, ∀ i : Fin k, m.testBit i.val = B i := by
  induction k with
  | zero => exact ⟨0, by norm_num, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨m0, hm0, htest⟩ := ih (fun i : Fin k ↦ B i.succ)
    let m := 2 * m0 + if B 0 then 1 else 0
    refine ⟨m, ?_, fun i ↦ ?_⟩
    · rw [pow_succ']
      dsimp only [m]
      cases B 0 <;> (simp; omega)
    · cases i using Fin.cases with
      | zero =>
        dsimp only [m]
        cases h0 : B 0
        · simp [Nat.testBit_zero]
        · simp [Nat.testBit_zero]
      | succ j =>
        dsimp only [m]
        rw [Fin.val_succ, Nat.testBit_succ]
        have hdiv : (2 * m0 + if B 0 then 1 else 0) / 2 = m0 := by
          cases B 0
          · simp
          · simp; omega
        rw [hdiv]
        exact htest j

private lemma lowBits_pred_eq {A : ConcreteTA} (m : ℕ) :
    (fun a : ℕ ↦ (Cslib.BitString.lowBits A.numActions m).getD a false) =
      finActToPred (A := A) (fun i : Fin A.numActions ↦ m.testBit i.val) := by
  funext a
  rw [lowBits_getD]
  simp only [finActToPred_def]
  split_ifs <;> rfl

private lemma encodeBelief_matches {A : ConcreteTA} (hL : 0 < A.numLocs) (b : BeliefState A) :
    ∃ v : List Bool, FlatBeliefMatches b v := by
  let vec := (List.range (stateCount A)).map fun i ↦
    if h : i < stateCount A then b.active (decodeState A hL ⟨i, h⟩) else false
  let v := encodePhase b.phase ++ [b.seenPriv, b.seenPub] ++ vec
  have hph : (encodePhase b.phase).length = 2 := by
    rcases b.phase with ⟨p, hp⟩
    interval_cases p <;> rfl
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · simp [v, hph, vec]; omega
  · rcases b with ⟨⟨p, hp⟩, sp, sq, act⟩
    interval_cases p <;> rfl
  · rcases b with ⟨⟨p, hp⟩, sp, sq, act⟩
    interval_cases p <;> rfl
  · rcases b with ⟨⟨p, hp⟩, sp, sq, act⟩
    interval_cases p <;> rfl
  · have hdrop : v.drop 4 = vec := by
      rcases b with ⟨⟨p, hp⟩, sp, sq, act⟩
      interval_cases p <;> rfl
    rw [hdrop]
    refine ⟨by simp [vec], fun s ↦ ?_⟩
    simp only [vec, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (encodeState A s).isLt, Option.map_some, Option.getD_some,
      (encodeState A s).isLt, ↓reduceDIte, Fin.eta, decodeState_encodeState hL]

private lemma decodeBelief_of_valid {A : ConcreteTA} (_ : 0 < A.numLocs) {v : List Bool}
    (hlen : v.length = 4 + stateCount A) {ph : Fin 3}
    (hph : decodePhase (v.getD 0 false) (v.getD 1 false) = some ph) :
    ∃ b : BeliefState A, FlatBeliefMatches b v := by
  refine ⟨⟨ph, v.getD 2 false, v.getD 3 false,
    fun s ↦ (v.drop 4).getD (encodeState A s).val false⟩,
    hlen, hph, rfl, rfl, ⟨by simp [hlen], fun _ ↦ rfl⟩⟩

private lemma flatBeliefMatches_unique {A : ConcreteTA} {b₁ b₂ : BeliefState A} {v : List Bool}
    (h1 : FlatBeliefMatches b₁ v) (h2 : FlatBeliefMatches b₂ v) : b₁ = b₂ := by
  apply BeliefState.ext
  · have := h1.2.1.symm.trans h2.2.1; exact Option.some.inj this
  · exact h1.2.2.1.symm.trans h2.2.2.1
  · exact h1.2.2.2.1.symm.trans h2.2.2.2.1
  · funext s; exact (h1.2.2.2.2.2 s).symm.trans (h2.2.2.2.2.2 s)

private lemma flatBeliefEdge_valid_target {P : FlatParams} {v₁ v₂ : List Bool}
    (h : flatBeliefEdge P v₁ v₂ = true) :
    (∃ ph1, decodePhase (v₁.getD 0 false) (v₁.getD 1 false) = some ph1) ∧
    (∃ ph2, decodePhase (v₂.getD 0 false) (v₂.getD 1 false) = some ph2) := by
  unfold flatBeliefEdge at h
  dsimp only at h
  cases hp10 : v₁.getD 0 false <;> cases hp11 : v₁.getD 1 false <;>
    cases hp20 : v₂.getD 0 false <;> cases hp21 : v₂.getD 1 false <;>
    simp only [hp10, hp11, hp20, hp21, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false,
      Bool.false_eq_true] at h
  all_goals exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

private lemma flatBeliefEdge_iff {P : FlatParams} (hP : P.Exact)
    {b₁ b₂ : BeliefState P.ta} {v₁ v₂ : List Bool}
    (h1 : FlatBeliefMatches b₁ v₁) (h2 : FlatBeliefMatches b₂ v₂) :
    flatBeliefEdge P v₁ v₂ = true ↔
      beliefEdge P.ta (numLocs_pos_of_wellFormed hP.1) b₁ b₂ := by
  have hL := numLocs_pos_of_wellFormed hP.1
  have hS : P.S = stateCount P.ta := hP.2.2.2.2.1
  have hM : P.M = 2 ^ P.ta.numActions := hP.2.2.2.2.2
  have hph1 := h1.2.1
  have hph2 := h2.2.1
  have hsp1 := h1.2.2.1
  have hsq1 := h1.2.2.2.1
  have hact1 := h1.2.2.2.2
  have hsp2 := h2.2.2.1
  have hsq2 := h2.2.2.2.1
  have hact2 := h2.2.2.2.2
  unfold flatBeliefEdge; simp only [beliefEdge_def]
  conv_lhs => rw [hsp1, hsq1, hsp2, hsq2, hS, hM]
  -- Case split on the 4 phase-bit combinations of `v₁` and `v₂`.
  cases hp10 : v₁.getD 0 false <;> cases hp11 : v₁.getD 1 false <;>
    cases hp20 : v₂.getD 0 false <;> cases hp21 : v₂.getD 1 false <;>
    simp only [hp10, hp11, hp20, hp21, decodePhase, Option.some.injEq,
      reduceCtorEq] at hph1 hph2
  all_goals
    rw [← hph1, ← hph2]
    simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
      Bool.false_or, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true,
      Bool.false_eq_true, iff_self, List.any_eq_true, List.mem_range, decide_eq_true_eq,
      Fin.reduceEq, false_and, or_false, false_or, true_and]
  · -- `0 → 1`
    constructor
    · rintro ⟨⟨hsp2f, hsq2f⟩, m, _, hop, heq⟩
      have hcd := flatCloseDiscrete_matches hP (Cslib.BitString.lowBits P.ta.numActions m) hact1
      rw [lowBits_pred_eq] at hcd
      have hop' := flatIsOpaqueSet_eq hP hcd
      have hent := flatEnterOpen_matches hP hcd
      have heq' := (flatBitsEq_iff hL hact2 hent).mp heq
      exact ⟨by simpa using hsp2f, by simpa using hsq2f,
        fun i ↦ m.testBit i.val, by rwa [← hop'], heq'⟩
    · rintro ⟨hsp2f, hsq2f, B, hop, heq⟩
      obtain ⟨m, hm, htest⟩ := exists_nat_testBit_eq P.ta.numActions B
      have hB : (fun i : Fin P.ta.numActions ↦ m.testBit i.val) = B := funext htest
      refine ⟨⟨by simp [hsp2f], by simp [hsq2f]⟩, m, hm, ?_, ?_⟩
      · have hcd := flatCloseDiscrete_matches hP (Cslib.BitString.lowBits P.ta.numActions m) hact1
        rw [lowBits_pred_eq, hB] at hcd
        rw [flatIsOpaqueSet_eq hP hcd]; exact hop
      · have hcd := flatCloseDiscrete_matches hP (Cslib.BitString.lowBits P.ta.numActions m) hact1
        rw [lowBits_pred_eq, hB] at hcd
        have hent := flatEnterOpen_matches hP hcd
        exact (flatBitsEq_iff hL hact2 hent).mpr heq
  · -- `2 → 0`
    have hlv := flatLeaveOpen_matches hP hact1
    rw [flatBitsEq_iff hL hact2 hlv]
    constructor
    · rintro ⟨⟨⟨himp, hsp2f⟩, hsq2f⟩, heq⟩
      refine ⟨?_, by simpa using hsp2f, by simpa using hsq2f, heq⟩
      intro hsp1t
      rcases himp with h | h
      · rw [hsp1t] at h; cases h
      · exact h
    · rintro ⟨himp, hsp2f, hsq2f, heq⟩
      refine ⟨⟨⟨?_, by simp [hsp2f]⟩, by simp [hsq2f]⟩, heq⟩
      cases hb : b₁.seenPriv
      · left; rfl
      · right; exact himp hb
  · -- `2 → 2`
    constructor
    · rintro ⟨m, _, ⟨heq, hsp2_eq⟩, hsq2_eq⟩
      have hadv := flatAdvancePos_matches hP hact1
      have hco := flatCloseOpen_matches hP (Cslib.BitString.lowBits P.ta.numActions m) hadv
      rw [lowBits_pred_eq] at hco
      exact ⟨fun i ↦ m.testBit i.val,
        (flatBitsEq_iff hL hact2 hco).mp heq,
        by rwa [flatHasPrivFinal_eq hP hco] at hsp2_eq,
        by rwa [flatHasPubFinal_eq hP hco] at hsq2_eq⟩
    · rintro ⟨B, heq, hsp2_eq, hsq2_eq⟩
      obtain ⟨m, hm, htest⟩ := exists_nat_testBit_eq P.ta.numActions B
      have hB : (fun i : Fin P.ta.numActions ↦ m.testBit i.val) = B := funext htest
      have hadv := flatAdvancePos_matches hP hact1
      have hco := flatCloseOpen_matches hP (Cslib.BitString.lowBits P.ta.numActions m) hadv
      rw [lowBits_pred_eq, hB] at hco
      exact ⟨m, hm, ⟨(flatBitsEq_iff hL hact2 hco).mpr heq,
        by rw [flatHasPrivFinal_eq hP hco]; exact hsp2_eq⟩,
        by rw [flatHasPubFinal_eq hP hco]; exact hsq2_eq⟩
  · -- `1 → 2`
    constructor
    · rintro ⟨m, _, ⟨heq, hsp2_eq⟩, hsq2_eq⟩
      have hco := flatCloseOpen_matches hP (Cslib.BitString.lowBits P.ta.numActions m) hact1
      rw [lowBits_pred_eq] at hco
      exact ⟨fun i ↦ m.testBit i.val,
        (flatBitsEq_iff hL hact2 hco).mp heq,
        by rwa [flatHasPrivFinal_eq hP hco] at hsp2_eq,
        by rwa [flatHasPubFinal_eq hP hco] at hsq2_eq⟩
    · rintro ⟨B, heq, hsp2_eq, hsq2_eq⟩
      obtain ⟨m, hm, htest⟩ := exists_nat_testBit_eq P.ta.numActions B
      have hB : (fun i : Fin P.ta.numActions ↦ m.testBit i.val) = B := funext htest
      have hco := flatCloseOpen_matches hP (Cslib.BitString.lowBits P.ta.numActions m) hact1
      rw [lowBits_pred_eq, hB] at hco
      exact ⟨m, hm, ⟨(flatBitsEq_iff hL hact2 hco).mpr heq,
        by rw [flatHasPrivFinal_eq hP hco]; exact hsp2_eq⟩,
        by rw [flatHasPubFinal_eq hP hco]; exact hsq2_eq⟩

/-! ### Path correspondence between `PathOfLen` and `Relation.RelatesWithinSteps` -/

private lemma pathOfLen_to_relatesWithinSteps {P : FlatParams} (hP : P.Exact)
    {k N : ℕ} (hk : k ≤ N) {b₁ b₂ : BeliefState P.ta}
    (hp : PathOfLen (beliefEdge P.ta (numLocs_pos_of_wellFormed hP.1)) k b₁ b₂)
    {v₁ v₂ : List Bool} (h1 : FlatBeliefMatches b₁ v₁) (h2 : FlatBeliefMatches b₂ v₂) :
    Relation.RelatesWithinSteps
      (fun a b ↦ a.length = 4 + P.S ∧ b.length = 4 + P.S ∧ flatBeliefEdge P a b = true)
      v₁ v₂ N := by
  have hL := numLocs_pos_of_wellFormed hP.1
  have hS : P.S = stateCount P.ta := hP.2.2.2.2.1
  have hsteps : ∀ {m : ℕ} {x y : BeliefState P.ta},
      PathOfLen (beliefEdge P.ta hL) m x y →
      ∀ {ux uy : List Bool}, FlatBeliefMatches x ux → FlatBeliefMatches y uy →
        Relation.RelatesInSteps
          (fun a b ↦ a.length = 4 + P.S ∧ b.length = 4 + P.S ∧ flatBeliefEdge P a b = true)
          ux uy m := by
    intro m x y p
    induction p with
    | zero x =>
      intro ux uy hx hy
      have hux_uy : ux = uy := by
        apply List.ext_getElem (hx.1.trans hy.1.symm)
        intro i hi1 hi2
        have hlen1 := hx.1
        by_cases hi4 : i < 4
        · have hget : ∀ (w : List Bool) (hw : i < w.length), w[i]'hw = w.getD i false :=
            fun w hw ↦ by simp [List.getD_eq_getElem?_getD, hw]
          have hinj : ∀ {a0 a1 b0 b1 : Bool} {p : Fin 3},
              decodePhase a0 a1 = some p → decodePhase b0 b1 = some p → a0 = b0 ∧ a1 = b1 := by
            intro a0 a1 b0 b1 p ha hb
            cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
              simp only [decodePhase, Option.some.injEq, reduceCtorEq] at ha hb
            all_goals try exact ⟨rfl, rfl⟩
            all_goals (rw [← ha] at hb; exact absurd hb (by decide))
          rw [hget ux hi1, hget uy hi2]
          interval_cases i
          · exact (hinj hx.2.1 hy.2.1).1
          · exact (hinj hx.2.1 hy.2.1).2
          · exact hx.2.2.1.trans hy.2.2.1.symm
          · exact hx.2.2.2.1.trans hy.2.2.2.1.symm
        · have hge : 4 ≤ i := by omega
          have hiS : i - 4 < stateCount P.ta := by omega
          let s := decodeState P.ta hL ⟨i - 4, hiS⟩
          have hs : (encodeState P.ta s).val = i - 4 :=
            congrArg Fin.val (encodeState_decodeState hL ⟨i - 4, hiS⟩)
          have hfx := hx.2.2.2.2.2 s
          have hfy := hy.2.2.2.2.2 s
          rw [hs] at hfx hfy
          have h1' : (ux.drop 4).getD (i - 4) false = ux[i] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_cancel' hge, hi1]
          have h2' : (uy.drop 4).getD (i - 4) false = uy[i] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_cancel' hge, hi2]
          rw [← h1', ← h2', hfx, hfy]
      subst hux_uy
      exact Relation.RelatesInSteps.refl ux
    | @succ m x z y hxz pzy ih =>
      intro ux uy hx hy
      obtain ⟨uz, hz⟩ := encodeBelief_matches hL z
      have hedge : flatBeliefEdge P ux uz = true := (flatBeliefEdge_iff hP hx hz).mpr hxz
      have hstep : ux.length = 4 + P.S ∧ uz.length = 4 + P.S ∧ flatBeliefEdge P ux uz = true :=
        ⟨by rw [hS]; exact hx.1, by rw [hS]; exact hz.1, hedge⟩
      have hrest := ih hz hy
      have h1s : Relation.RelatesInSteps
          (fun a b ↦ a.length = 4 + P.S ∧ b.length = 4 + P.S ∧ flatBeliefEdge P a b = true)
          ux uz 1 :=
        Relation.RelatesInSteps.single
          (r := fun a b ↦ a.length = 4 + P.S ∧ b.length = 4 + P.S ∧ flatBeliefEdge P a b = true)
          hstep
      exact Nat.add_comm 1 m ▸ h1s.trans hrest
  exact ⟨k, hk, hsteps hp h1 h2⟩

private lemma relatesWithinSteps_to_pathOfLen {P : FlatParams} (hP : P.Exact)
    {N : ℕ} {b₁ b₂ : BeliefState P.ta} {v₁ v₂ : List Bool}
    (h1 : FlatBeliefMatches b₁ v₁) (h2 : FlatBeliefMatches b₂ v₂)
    (hr : Relation.RelatesWithinSteps
      (fun a b ↦ a.length = 4 + P.S ∧ b.length = 4 + P.S ∧ flatBeliefEdge P a b = true)
      v₁ v₂ N) :
    ∃ k ≤ N, PathOfLen (beliefEdge P.ta (numLocs_pos_of_wellFormed hP.1)) k b₁ b₂ := by
  have hL := numLocs_pos_of_wellFormed hP.1
  have hS : P.S = stateCount P.ta := hP.2.2.2.2.1
  obtain ⟨m, hm, hrel⟩ := hr
  refine ⟨m, hm, ?_⟩
  have haux : ∀ {k : ℕ} {u v : List Bool},
      Relation.RelatesInSteps
        (fun a b ↦ a.length = 4 + P.S ∧ b.length = 4 + P.S ∧ flatBeliefEdge P a b = true)
        u v k →
      ∀ {bu bv : BeliefState P.ta}, FlatBeliefMatches bu u → FlatBeliefMatches bv v →
        PathOfLen (beliefEdge P.ta hL) k bu bv := by
    intro k u v h
    induction h with
    | refl =>
      intro bu bv hbu hbv
      have heq := flatBeliefMatches_unique hbu hbv
      subst heq; exact PathOfLen.zero bu
    | tail _ _ _ _ hstep ih =>
      intro bu bv hbu hbv
      obtain ⟨hw_len, _, hfe⟩ := hstep
      obtain ⟨⟨phw, hphw⟩, _⟩ := flatBeliefEdge_valid_target hfe
      obtain ⟨bw, hbw⟩ := decodeBelief_of_valid hL (by rw [hw_len, hS]) hphw
      have hp1 := ih hbu hbw
      have hedge := (flatBeliefEdge_iff hP hbw hbv).mp hfe
      have happ : ∀ {n : ℕ} {x y z : BeliefState P.ta},
          PathOfLen (beliefEdge P.ta hL) n x y → beliefEdge P.ta hL y z →
          PathOfLen (beliefEdge P.ta hL) (n + 1) x z := by
        intro n x y z p
        induction p with
        | zero _ => intro he; exact PathOfLen.succ he (PathOfLen.zero _)
        | succ h _ ihp => intro he; exact PathOfLen.succ h (ihp he)
      exact happ hp1 hedge
  exact haux hrel h1 h2

private lemma shorten_belief_path {A : ConcreteTA} (hL : 0 < A.numLocs)
    {k : ℕ} {x y : BeliefState A} (hp : PathOfLen (beliefEdge A hL) k x y) :
    (∃ k' < 2 ^ (4 + stateCount A), PathOfLen (beliefEdge A hL) k' x y) ∧
    (0 < k → ∃ k', 1 ≤ k' ∧ k' ≤ 2 ^ (4 + stateCount A) ∧ PathOfLen (beliefEdge A hL) k' x y) := by
  classical
  let _ : Fintype (BeliefState A) := fintypeBeliefState A hL
  have hcard := card_beliefState_le A hL
  have htrans : ∀ {k₁ k₂ : ℕ} {u v w : BeliefState A},
      PathOfLen (beliefEdge A hL) k₁ u v → PathOfLen (beliefEdge A hL) k₂ v w →
      PathOfLen (beliefEdge A hL) (k₁ + k₂) u w := by
    intro k₁ k₂ u v w p q
    induction p with
    | zero _ => simpa using q
    | succ h _ ih => rw [Nat.succ_add]; exact PathOfLen.succ h (ih q)
  have hsub : ∀ {m : ℕ} {u v : BeliefState A}, PathOfLen (beliefEdge A hL) m u v →
      ∀ i ≤ m, ∃ w : BeliefState A,
        PathOfLen (beliefEdge A hL) i u w ∧ PathOfLen (beliefEdge A hL) (m - i) w v := by
    intro m u v p
    induction p with
    | zero z =>
      intro i hi; obtain rfl := Nat.eq_zero_of_le_zero hi
      exact ⟨z, PathOfLen.zero z, PathOfLen.zero z⟩
    | @succ m' u w v hstep p' ih =>
      intro i hi
      cases i with
      | zero => exact ⟨u, PathOfLen.zero u, PathOfLen.succ hstep p'⟩
      | succ i' =>
        obtain ⟨z, p1, p2⟩ := ih i' (Nat.le_of_succ_le_succ hi)
        exact ⟨z, PathOfLen.succ hstep p1, by simpa [Nat.succ_sub_succ] using p2⟩
  constructor
  · have hex : ∃ m, PathOfLen (beliefEdge A hL) m x y := ⟨k, hp⟩
    let m₀ := Nat.find hex
    have hm₀ : PathOfLen (beliefEdge A hL) m₀ x y := Nat.find_spec hex
    refine ⟨m₀, lt_of_lt_of_le ?_ hcard, hm₀⟩
    by_contra hge; push Not at hge
    let vert : Fin (Fintype.card (BeliefState A) + 1) → BeliefState A := fun i ↦
      (hsub hm₀ i.val (le_trans (Nat.lt_succ_iff.mp i.isLt) hge)).choose
    have hlt_c : Fintype.card (BeliefState A) <
        Fintype.card (Fin (Fintype.card (BeliefState A) + 1)) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt vert hlt_c
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hne.symm hij.symm
        (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne (Fin.ext h.symm)))
    have hp1 := (hsub hm₀ i.val (le_trans (Nat.lt_succ_iff.mp i.isLt) hge)).choose_spec.1
    have hp2 := (hsub hm₀ j.val (le_trans (Nat.lt_succ_iff.mp j.isLt) hge)).choose_spec.2
    have hp2' : PathOfLen (beliefEdge A hL) (m₀ - j.val) (vert i) y := by rw [hij]; exact hp2
    have hmlt : i.val + (m₀ - j.val) < m₀ := by
      have hj_le : j.val ≤ m₀ := le_trans (Nat.lt_succ_iff.mp j.isLt) hge; omega
    exact Nat.find_min hex hmlt (htrans hp1 hp2')
  · intro hkpos
    have hex : ∃ m, 1 ≤ m ∧ PathOfLen (beliefEdge A hL) m x y := ⟨k, hkpos, hp⟩
    let m₀ := Nat.find hex
    obtain ⟨hm₀_pos, hm₀⟩ := Nat.find_spec hex
    refine ⟨m₀, hm₀_pos, le_trans ?_ hcard, hm₀⟩
    by_contra hgt; push Not at hgt
    let vert : Fin (Fintype.card (BeliefState A) + 1) → BeliefState A := fun i ↦
      (hsub hm₀ i.val (le_trans (Nat.lt_succ_iff.mp i.isLt) hgt.le)).choose
    have hlt_c : Fintype.card (BeliefState A) <
        Fintype.card (Fin (Fintype.card (BeliefState A) + 1)) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt vert hlt_c
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hne.symm hij.symm
        (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne (Fin.ext h.symm)))
    have hp1 := (hsub hm₀ i.val (le_trans (Nat.lt_succ_iff.mp i.isLt) hgt.le)).choose_spec.1
    have hp2 := (hsub hm₀ j.val (le_trans (Nat.lt_succ_iff.mp j.isLt) hgt.le)).choose_spec.2
    have hp2' : PathOfLen (beliefEdge A hL) (m₀ - j.val) (vert i) y := by rw [hij]; exact hp2
    have hj_le : j.val ≤ m₀ := le_trans (Nat.lt_succ_iff.mp j.isLt) hgt.le
    have hpos' : 1 ≤ i.val + (m₀ - j.val) := by
      have hcard_lt : j.val ≤ Fintype.card (BeliefState A) := Nat.lt_succ_iff.mp j.isLt
      omega
    have hmlt : i.val + (m₀ - j.val) < m₀ := by omega
    exact Nat.find_min hex hmlt ⟨hpos', htrans hp1 hp2'⟩

/-! ### Polynomial-time computability certificates for controlled belief-graph primitives -/

@[fun_prop]
private lemma computableInPolyTime_padOrTake :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ padOrTake p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold padOrTake
  have hrep : ComputableInPolyTime (fun p : ℕ × List Bool ↦ List.replicate p.1 false)
      (encPair encUnary encBits) encBits := by fun_prop
  have happ : ComputableInPolyTime
      (fun p : ℕ × List Bool ↦ p.2 ++ List.replicate p.1 false)
      (encPair encUnary encBits) encBits := by fun_prop
  have htake : ComputableInPolyTime (fun q : List Bool × ℕ ↦ q.1.take q.2)
      (encPair encBits encUnary) encBits := by fun_prop
  have h := htake.comp (happ.prod (ComputableInPolyTime.fst encUnary encBits))
  convert h using 1
  funext p; simp only [Function.comp_apply]

@[fun_prop]
private lemma computableInPolyTime_flatBitsEq :
    ComputableInPolyTime (fun q : ℕ × List Bool × List Bool ↦ flatBitsEq q.1 q.2.1 q.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool := by
  unfold flatBitsEq
  let encQ := encPair encUnary (encPair encBits encBits)
  exact ComputableInPolyTime.allWith (encIn := encQ) (encP := encQ) (encA := encUnary)
    (test := fun r ↦ decide (r.1.2.1.getD r.2 false = r.1.2.2.getD r.2 false))
    (by fun_prop) ComputableInPolyTime.id' (by fun_prop)

@[fun_prop]
private lemma computableInPolyTime_flatInitBelief :
    ComputableInPolyTime flatInitBelief encFlatParams encBits := by
  unfold flatInitBelief
  have hc : ComputableInPolyTime (fun _ : FlatParams ↦ [false, false, false, false])
      encFlatParams encBits := ComputableInPolyTime.const _
  have happ : ComputableInPolyTime (fun p : List Bool × List Bool ↦ p.1 ++ p.2)
      (encPair encBits encBits) encBits := by fun_prop
  have h := happ.comp (hc.prod computableInPolyTime_flatInitVec)
  convert h using 1
  funext P; simp only [Function.comp_apply]

@[fun_prop]
private lemma computableInPolyTime_flatBeliefEdge :
    ComputableInPolyTime
      (fun q : FlatParams × List Bool × List Bool ↦ flatBeliefEdge q.1 q.2.1 q.2.2)
      (encEdgeArgs encFlatParams) encBool := by
  unfold flatBeliefEdge
  let encQ := encPair encFlatParams (encPair encBits encBits)
  let encR := encPair encQ encUnary
  have hP_q : ComputableInPolyTime (fun q : FlatParams × List Bool × List Bool ↦ q.1)
      encQ encFlatParams := ComputableInPolyTime.fst encFlatParams (encPair encBits encBits)
  have hv1_q : ComputableInPolyTime (fun q : FlatParams × List Bool × List Bool ↦ q.2.1)
      encQ encBits := by fun_prop
  have hv2_q : ComputableInPolyTime (fun q : FlatParams × List Bool × List Bool ↦ q.2.2)
      encQ encBits := by fun_prop
  have hp10 : ComputableInPolyTime (fun q : FlatParams × List Bool × List Bool ↦ q.2.1.getD 0 false)
      encQ encBool := by fun_prop
  have hp11 : ComputableInPolyTime (fun q : FlatParams × List Bool × List Bool ↦ q.2.1.getD 1 false)
      encQ encBool := by fun_prop
  have hsp1 : ComputableInPolyTime (fun q : FlatParams × List Bool × List Bool ↦ q.2.1.getD 2 false)
      encQ encBool := by fun_prop
  have hsq1 : ComputableInPolyTime (fun q : FlatParams × List Bool × List Bool ↦ q.2.1.getD 3 false)
      encQ encBool := by fun_prop
  have hp20 : ComputableInPolyTime (fun q : FlatParams × List Bool × List Bool ↦ q.2.2.getD 0 false)
      encQ encBool := by fun_prop
  have hp21 : ComputableInPolyTime (fun q : FlatParams × List Bool × List Bool ↦ q.2.2.getD 1 false)
      encQ encBool := by fun_prop
  have hsp2 : ComputableInPolyTime (fun q : FlatParams × List Bool × List Bool ↦ q.2.2.getD 2 false)
      encQ encBool := by fun_prop
  have hsq2 : ComputableInPolyTime (fun q : FlatParams × List Bool × List Bool ↦ q.2.2.getD 3 false)
      encQ encBool := by fun_prop
  have hact1_q : ComputableInPolyTime (fun q : FlatParams × List Bool × List Bool ↦ q.2.1.drop 4)
      encQ encBits := by fun_prop
  have hact2_q : ComputableInPolyTime (fun q : FlatParams × List Bool × List Bool ↦ q.2.2.drop 4)
      encQ encBits := by fun_prop
  have hrangeM : ComputableInPolyTime
      (fun q : FlatParams × List Bool × List Bool ↦ List.range q.1.M)
      encQ (encList encUnary) := by fun_prop
  -- Common sub-computations on `r : (FlatParams × List Bool × List Bool) × ℕ`.
  have hP_r : ComputableInPolyTime (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦ r.1.1)
      encR encFlatParams := hP_q.comp (ComputableInPolyTime.fst encQ encUnary)
  have hS_r : ComputableInPolyTime (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦ r.1.1.S)
      encR encUnary := by fun_prop
  have hact1_r : ComputableInPolyTime
      (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦ r.1.2.1.drop 4) encR encBits :=
    hact1_q.comp (ComputableInPolyTime.fst encQ encUnary)
  have hact2_r : ComputableInPolyTime
      (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦ r.1.2.2.drop 4) encR encBits :=
    hact2_q.comp (ComputableInPolyTime.fst encQ encUnary)
  have hB_r : ComputableInPolyTime
      (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
        Cslib.BitString.lowBits r.1.1.ta.numActions r.2) encR encBits :=
    ComputableInPolyTime.bitsLow (by fun_prop)
      (computableInPolyTime_unaryToBinary.comp (ComputableInPolyTime.snd encQ encUnary))
  -- Branch `0 → 1`:
  have h01_any : ComputableInPolyTime
      (fun q : FlatParams × List Bool × List Bool ↦
        (List.range q.1.M).any fun m ↦
          let B := Cslib.BitString.lowBits q.1.ta.numActions m
          let Spost := flatCloseDiscrete q.1 B (q.2.1.drop 4)
          flatIsOpaqueSet q.1 Spost && flatBitsEq q.1.S (q.2.2.drop 4) (flatEnterOpen q.1 Spost))
      encQ encBool := by
    have hSpost : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          flatCloseDiscrete r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
            (r.1.2.1.drop 4)) encR encBits := by
      have h := computableInPolyTime_flatCloseDiscrete.comp ((hP_r.prod hB_r).prod hact1_r)
      convert h using 1; funext r; simp only [Function.comp_apply]
    have hop : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          flatIsOpaqueSet r.1.1
            (flatCloseDiscrete r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
              (r.1.2.1.drop 4))) encR encBool := by
      have h := computableInPolyTime_flatIsOpaqueSet.comp (hP_r.prod hSpost)
      convert h using 1; funext r; simp only [Function.comp_apply]
    have hent : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          flatEnterOpen r.1.1
            (flatCloseDiscrete r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
              (r.1.2.1.drop 4))) encR encBits := by
      have h := computableInPolyTime_flatEnterOpen.comp (hP_r.prod hSpost)
      convert h using 1; funext r; simp only [Function.comp_apply]
    have heq : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          flatBitsEq r.1.1.S (r.1.2.2.drop 4)
            (flatEnterOpen r.1.1
              (flatCloseDiscrete r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                (r.1.2.1.drop 4)))) encR encBool := by
      have h := computableInPolyTime_flatBitsEq.comp (hS_r.prod (hact2_r.prod hent))
      convert h using 1; funext r; simp only [Function.comp_apply]
    exact ComputableInPolyTime.anyWith (encIn := encQ) (encP := encQ) (encA := encUnary)
      (pt_and hop heq) ComputableInPolyTime.id' hrangeM
  have his01 : ComputableInPolyTime
      (fun q : FlatParams × List Bool × List Bool ↦
        !q.2.1.getD 0 false && !q.2.1.getD 1 false && q.2.2.getD 0 false &&
        !q.2.2.getD 1 false && !q.2.2.getD 2 false && !q.2.2.getD 3 false &&
        (List.range q.1.M).any fun m ↦
          let B := Cslib.BitString.lowBits q.1.ta.numActions m
          let Spost := flatCloseDiscrete q.1 B (q.2.1.drop 4)
          flatIsOpaqueSet q.1 Spost && flatBitsEq q.1.S (q.2.2.drop 4) (flatEnterOpen q.1 Spost))
      encQ encBool :=
    pt_and (pt_and (pt_and (pt_and (pt_and (pt_and (pt_not hp10) (pt_not hp11)) hp20)
      (pt_not hp21)) (pt_not hsp2)) (pt_not hsq2)) h01_any
  -- Branch `1 → 2`:
  have h12_any : ComputableInPolyTime
      (fun q : FlatParams × List Bool × List Bool ↦
        (List.range q.1.M).any fun m ↦
          let B := Cslib.BitString.lowBits q.1.ta.numActions m
          let S0 := flatCloseOpen q.1 B (q.2.1.drop 4)
          flatBitsEq q.1.S (q.2.2.drop 4) S0 &&
          decide (q.2.2.getD 2 false = flatHasPrivFinal q.1 S0) &&
          decide (q.2.2.getD 3 false = flatHasPubFinal q.1 S0))
      encQ encBool := by
    have hS0 : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
            (r.1.2.1.drop 4)) encR encBits := by
      have h := computableInPolyTime_flatCloseOpen.comp ((hP_r.prod hB_r).prod hact1_r)
      convert h using 1; funext r; simp only [Function.comp_apply]
    have heq : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          flatBitsEq r.1.1.S (r.1.2.2.drop 4)
            (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
              (r.1.2.1.drop 4))) encR encBool := by
      have h := computableInPolyTime_flatBitsEq.comp (hS_r.prod (hact2_r.prod hS0))
      convert h using 1; funext r; simp only [Function.comp_apply]
    have hpf : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          flatHasPrivFinal r.1.1
            (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
              (r.1.2.1.drop 4))) encR encBool := by
      have h := computableInPolyTime_flatHasPrivFinal.comp (hP_r.prod hS0)
      convert h using 1; funext r; simp only [Function.comp_apply]
    have hqf : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          flatHasPubFinal r.1.1
            (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
              (r.1.2.1.drop 4))) encR encBool := by
      have h := computableInPolyTime_flatHasPubFinal.comp (hP_r.prod hS0)
      convert h using 1; funext r; simp only [Function.comp_apply]
    have hsp2_r : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦ r.1.2.2.getD 2 false) encR encBool :=
      hsp2.comp (ComputableInPolyTime.fst encQ encUnary)
    have hsq2_r : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦ r.1.2.2.getD 3 false) encR encBool :=
      hsq2.comp (ComputableInPolyTime.fst encQ encUnary)
    have hbe1 : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          decide (r.1.2.2.getD 2 false =
            flatHasPrivFinal r.1.1
              (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                (r.1.2.1.drop 4)))) encR encBool := by
      have heq' : (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
            decide (r.1.2.2.getD 2 false =
              flatHasPrivFinal r.1.1
                (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                  (r.1.2.1.drop 4)))) =
          fun r ↦ if r.1.2.2.getD 2 false then
              flatHasPrivFinal r.1.1
                (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                  (r.1.2.1.drop 4))
            else !flatHasPrivFinal r.1.1
              (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                (r.1.2.1.drop 4)) := by
        funext r; cases r.1.2.2.getD 2 false <;> cases flatHasPrivFinal .. <;> rfl
      rw [heq']; exact ComputableInPolyTime.ite' hsp2_r hpf (pt_not hpf)
    have hbe2 : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          decide (r.1.2.2.getD 3 false =
            flatHasPubFinal r.1.1
              (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                (r.1.2.1.drop 4)))) encR encBool := by
      have heq' : (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
            decide (r.1.2.2.getD 3 false =
              flatHasPubFinal r.1.1
                (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                  (r.1.2.1.drop 4)))) =
          fun r ↦ if r.1.2.2.getD 3 false then
              flatHasPubFinal r.1.1
                (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                  (r.1.2.1.drop 4))
            else !flatHasPubFinal r.1.1
              (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                (r.1.2.1.drop 4)) := by
        funext r; cases r.1.2.2.getD 3 false <;> cases flatHasPubFinal .. <;> rfl
      rw [heq']; exact ComputableInPolyTime.ite' hsq2_r hqf (pt_not hqf)
    exact ComputableInPolyTime.anyWith (encIn := encQ) (encP := encQ) (encA := encUnary)
      (pt_and (pt_and heq hbe1) hbe2) ComputableInPolyTime.id' hrangeM
  have his12 : ComputableInPolyTime
      (fun q : FlatParams × List Bool × List Bool ↦
        q.2.1.getD 0 false && !q.2.1.getD 1 false && !q.2.2.getD 0 false && q.2.2.getD 1 false &&
        (List.range q.1.M).any fun m ↦
          let B := Cslib.BitString.lowBits q.1.ta.numActions m
          let S0 := flatCloseOpen q.1 B (q.2.1.drop 4)
          flatBitsEq q.1.S (q.2.2.drop 4) S0 &&
          decide (q.2.2.getD 2 false = flatHasPrivFinal q.1 S0) &&
          decide (q.2.2.getD 3 false = flatHasPubFinal q.1 S0))
      encQ encBool :=
    pt_and (pt_and (pt_and (pt_and hp10 (pt_not hp11)) (pt_not hp20)) hp21) h12_any
  -- Branch `2 → 2`:
  have h22_any : ComputableInPolyTime
      (fun q : FlatParams × List Bool × List Bool ↦
        (List.range q.1.M).any fun m ↦
          let B := Cslib.BitString.lowBits q.1.ta.numActions m
          let S' := flatCloseOpen q.1 B (flatAdvancePos q.1 (q.2.1.drop 4))
          flatBitsEq q.1.S (q.2.2.drop 4) S' &&
          decide (q.2.2.getD 2 false = (q.2.1.getD 2 false || flatHasPrivFinal q.1 S')) &&
          decide (q.2.2.getD 3 false = (q.2.1.getD 3 false || flatHasPubFinal q.1 S')))
      encQ encBool := by
    have hadv : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          flatAdvancePos r.1.1 (r.1.2.1.drop 4)) encR encBits := by
      have h := computableInPolyTime_flatAdvancePos.comp (hP_r.prod hact1_r)
      convert h using 1; funext r; simp only [Function.comp_apply]
    have hS' : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
            (flatAdvancePos r.1.1 (r.1.2.1.drop 4))) encR encBits := by
      have h := computableInPolyTime_flatCloseOpen.comp ((hP_r.prod hB_r).prod hadv)
      convert h using 1; funext r; simp only [Function.comp_apply]
    have heq : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          flatBitsEq r.1.1.S (r.1.2.2.drop 4)
            (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
              (flatAdvancePos r.1.1 (r.1.2.1.drop 4)))) encR encBool := by
      have h := computableInPolyTime_flatBitsEq.comp (hS_r.prod (hact2_r.prod hS'))
      convert h using 1; funext r; simp only [Function.comp_apply]
    have hpf : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          flatHasPrivFinal r.1.1
            (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
              (flatAdvancePos r.1.1 (r.1.2.1.drop 4)))) encR encBool := by
      have h := computableInPolyTime_flatHasPrivFinal.comp (hP_r.prod hS')
      convert h using 1; funext r; simp only [Function.comp_apply]
    have hqf : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          flatHasPubFinal r.1.1
            (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
              (flatAdvancePos r.1.1 (r.1.2.1.drop 4)))) encR encBool := by
      have h := computableInPolyTime_flatHasPubFinal.comp (hP_r.prod hS')
      convert h using 1; funext r; simp only [Function.comp_apply]
    have hsp1_r : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦ r.1.2.1.getD 2 false) encR encBool :=
      hsp1.comp (ComputableInPolyTime.fst encQ encUnary)
    have hsq1_r : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦ r.1.2.1.getD 3 false) encR encBool :=
      hsq1.comp (ComputableInPolyTime.fst encQ encUnary)
    have hsp2_r : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦ r.1.2.2.getD 2 false) encR encBool :=
      hsp2.comp (ComputableInPolyTime.fst encQ encUnary)
    have hsq2_r : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦ r.1.2.2.getD 3 false) encR encBool :=
      hsq2.comp (ComputableInPolyTime.fst encQ encUnary)
    have hbe1 : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          decide (r.1.2.2.getD 2 false =
            (r.1.2.1.getD 2 false ||
              flatHasPrivFinal r.1.1
                (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                  (flatAdvancePos r.1.1 (r.1.2.1.drop 4)))))) encR encBool := by
      have hor := pt_or hsp1_r hpf
      have heq' : (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
            decide (r.1.2.2.getD 2 false =
              (r.1.2.1.getD 2 false ||
                flatHasPrivFinal r.1.1
                  (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                    (flatAdvancePos r.1.1 (r.1.2.1.drop 4)))))) =
          fun r ↦ if r.1.2.2.getD 2 false then
              (r.1.2.1.getD 2 false ||
                flatHasPrivFinal r.1.1
                  (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                    (flatAdvancePos r.1.1 (r.1.2.1.drop 4))))
            else !(r.1.2.1.getD 2 false ||
              flatHasPrivFinal r.1.1
                (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                  (flatAdvancePos r.1.1 (r.1.2.1.drop 4)))) := by
        funext r; cases r.1.2.2.getD 2 false <;> cases (r.1.2.1.getD 2 false || _) <;> rfl
      rw [heq']; exact ComputableInPolyTime.ite' hsp2_r hor (pt_not hor)
    have hbe2 : ComputableInPolyTime
        (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
          decide (r.1.2.2.getD 3 false =
            (r.1.2.1.getD 3 false ||
              flatHasPubFinal r.1.1
                (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                  (flatAdvancePos r.1.1 (r.1.2.1.drop 4)))))) encR encBool := by
      have hor := pt_or hsq1_r hqf
      have heq' : (fun r : (FlatParams × List Bool × List Bool) × ℕ ↦
            decide (r.1.2.2.getD 3 false =
              (r.1.2.1.getD 3 false ||
                flatHasPubFinal r.1.1
                  (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                    (flatAdvancePos r.1.1 (r.1.2.1.drop 4)))))) =
          fun r ↦ if r.1.2.2.getD 3 false then
              (r.1.2.1.getD 3 false ||
                flatHasPubFinal r.1.1
                  (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                    (flatAdvancePos r.1.1 (r.1.2.1.drop 4))))
            else !(r.1.2.1.getD 3 false ||
              flatHasPubFinal r.1.1
                (flatCloseOpen r.1.1 (Cslib.BitString.lowBits r.1.1.ta.numActions r.2)
                  (flatAdvancePos r.1.1 (r.1.2.1.drop 4)))) := by
        funext r; cases r.1.2.2.getD 3 false <;> cases (r.1.2.1.getD 3 false || _) <;> rfl
      rw [heq']; exact ComputableInPolyTime.ite' hsq2_r hor (pt_not hor)
    exact ComputableInPolyTime.anyWith (encIn := encQ) (encP := encQ) (encA := encUnary)
      (pt_and (pt_and heq hbe1) hbe2) ComputableInPolyTime.id' hrangeM
  have his22 : ComputableInPolyTime
      (fun q : FlatParams × List Bool × List Bool ↦
        !q.2.1.getD 0 false && q.2.1.getD 1 false && !q.2.2.getD 0 false && q.2.2.getD 1 false &&
        (List.range q.1.M).any fun m ↦
          let B := Cslib.BitString.lowBits q.1.ta.numActions m
          let S' := flatCloseOpen q.1 B (flatAdvancePos q.1 (q.2.1.drop 4))
          flatBitsEq q.1.S (q.2.2.drop 4) S' &&
          decide (q.2.2.getD 2 false = (q.2.1.getD 2 false || flatHasPrivFinal q.1 S')) &&
          decide (q.2.2.getD 3 false = (q.2.1.getD 3 false || flatHasPubFinal q.1 S')))
      encQ encBool :=
    pt_and (pt_and (pt_and (pt_and (pt_not hp10) hp11) (pt_not hp20)) hp21) h22_any
  -- Branch `2 → 0`:
  have hS_q : ComputableInPolyTime (fun q : FlatParams × List Bool × List Bool ↦ q.1.S)
      encQ encUnary := by fun_prop
  have hlv_q : ComputableInPolyTime
      (fun q : FlatParams × List Bool × List Bool ↦ flatLeaveOpen q.1 (q.2.1.drop 4))
      encQ encBits := by
    have h := computableInPolyTime_flatLeaveOpen.comp (hP_q.prod hact1_q)
    convert h using 1; funext q; simp only [Function.comp_apply]
  have h20_eq : ComputableInPolyTime
      (fun q : FlatParams × List Bool × List Bool ↦
        flatBitsEq q.1.S (q.2.2.drop 4) (flatLeaveOpen q.1 (q.2.1.drop 4))) encQ encBool := by
    have h := computableInPolyTime_flatBitsEq.comp (hS_q.prod (hact2_q.prod hlv_q))
    convert h using 1; funext q; simp only [Function.comp_apply]
  have his20 : ComputableInPolyTime
      (fun q : FlatParams × List Bool × List Bool ↦
        !q.2.1.getD 0 false && q.2.1.getD 1 false && !q.2.2.getD 0 false && !q.2.2.getD 1 false &&
        (!q.2.1.getD 2 false || q.2.1.getD 3 false) && !q.2.2.getD 2 false && !q.2.2.getD 3 false &&
        flatBitsEq q.1.S (q.2.2.drop 4) (flatLeaveOpen q.1 (q.2.1.drop 4)))
      encQ encBool :=
    pt_and (pt_and (pt_and (pt_and (pt_and (pt_and (pt_and (pt_not hp10) hp11)
      (pt_not hp20)) (pt_not hp21)) (pt_or (pt_not hsp1) hsq1)) (pt_not hsp2)) (pt_not hsq2)) h20_eq
  exact pt_or (pt_or (pt_or his01 his12) his22) his20

/-! ### Main `EXPSPACE` upper-bound theorems -/

private lemma pspace_of_polyBounded_savitch {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Bool}
    (h : ∃ t s, PolyBounded (fun x ↦ (encIn x).length) s ∧
      ComputableInTimeAndSpace f encIn encBool t s) :
    { x : γ | f x = true } ∈ PSPACE encIn := by
  obtain ⟨t, s, hs, hf⟩ := h
  refine mem_PSPACE_iff_computableInO.mpr ⟨f, t, s, ?_, hs, fun _ ↦ Iff.rfl⟩
  exact ⟨1, hf.mono (fun _ ↦ by omega) (fun _ ↦ by omega), fun _ ↦ by simp⟩

/-- **Controlled weak ET-opacity is in `EXPSPACE`** (Theorem 2 upper bound,
`ET-opacity.tex:1490-1510`). -/
theorem controlledWeakETOpacity_mem_EXPSPACE :
    ControlledWeakETOpacity ∈ EXPSPACE encConcreteTA := by
  let encAP := encPair encConcreteTA encBits
  let encQ := encPair encAP encBits
  -- Extract `FlatParams` and witness components on `q = ((A, pad), w)`.
  let getP : (ConcreteTA × List Bool) → FlatParams := fun p ↦ mkFlatParams p.1 p.2.length
  let getW : (ConcreteTA × List Bool) → ℕ := fun p ↦ 4 + (getP p).S
  let getB : (ConcreteTA × List Bool) × List Bool → List Bool :=
    fun q ↦ padOrTake (getW q.1) (q.2.take (getW q.1))
  let getB' : (ConcreteTA × List Bool) × List Bool → List Bool :=
    fun q ↦ padOrTake (getW q.1) (q.2.drop (getW q.1))
  have hP_ap : ComputableInPolyTime getP encAP encFlatParams := by
    have hlen : ComputableInPolyTime (fun p : ConcreteTA × List Bool ↦ p.2.length)
        encAP encUnary :=
      ((ComputableInPolyTime.length encBool).comp computableInPolyTime_bits_to_listBool).comp
        (ComputableInPolyTime.snd encConcreteTA encBits)
    have h := computableInPolyTime_mkFlatParams.comp
      ((ComputableInPolyTime.fst encConcreteTA encBits).prod hlen)
    convert h using 1; funext p; simp only [Function.comp_apply, getP]
  have hW_ap : ComputableInPolyTime getW encAP encUnary := by
    have hS : ComputableInPolyTime (fun P : FlatParams ↦ P.S) encFlatParams encUnary := by fun_prop
    have hadd : ComputableInPolyTime (fun n : ℕ ↦ 4 + n) encUnary encUnary := by fun_prop
    have h := hadd.comp (hS.comp hP_ap)
    convert h using 1; funext p; simp only [Function.comp_apply, getW]
  have hP_q : ComputableInPolyTime (fun q : (ConcreteTA × List Bool) × List Bool ↦ getP q.1)
      encQ encFlatParams := hP_ap.comp (ComputableInPolyTime.fst encAP encBits)
  have hW_q : ComputableInPolyTime (fun q : (ConcreteTA × List Bool) × List Bool ↦ getW q.1)
      encQ encUnary := hW_ap.comp (ComputableInPolyTime.fst encAP encBits)
  have hB_q : ComputableInPolyTime getB encQ encBits := by
    have htake : ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.1.take p.2)
        (encPair encBits encUnary) encBits := by fun_prop
    have ht := htake.comp ((ComputableInPolyTime.snd encAP encBits).prod hW_q)
    have h := computableInPolyTime_padOrTake.comp (hW_q.prod ht)
    convert h using 1; funext q; simp only [Function.comp_apply, getB]
  have hB'_q : ComputableInPolyTime getB' encQ encBits := by
    have hdrop : ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.1.drop p.2)
        (encPair encBits encUnary) encBits := by fun_prop
    have hd := hdrop.comp ((ComputableInPolyTime.snd encAP encBits).prod hW_q)
    have h := computableInPolyTime_padOrTake.comp (hW_q.prod hd)
    convert h using 1; funext q; simp only [Function.comp_apply, getB']
  have hInit_q : ComputableInPolyTime
      (fun q : (ConcreteTA × List Bool) × List Bool ↦ flatInitBelief (getP q.1))
      encQ encBits := computableInPolyTime_flatInitBelief.comp hP_q
  -- Part 1: polynomial-time check `A.WellFormed ∧ phase(b) = 0 ∧ flatBeliefEdge P b b'`.
  let checkFn : (ConcreteTA × List Bool) × List Bool → Bool := fun q ↦
    q.1.1.wellFormedBool &&
    (!(getB q).getD 0 false) && (!(getB q).getD 1 false) &&
    flatBeliefEdge (getP q.1) (getB q) (getB' q)
  have hcheck_pt : ComputableInPolyTime checkFn encQ encBool := by
    have hwf : ComputableInPolyTime
        (fun q : (ConcreteTA × List Bool) × List Bool ↦ q.1.1.wellFormedBool) encQ encBool :=
      computableInPolyTime_wellFormedBool.comp
        ((ComputableInPolyTime.fst encConcreteTA encBits).comp
          (ComputableInPolyTime.fst encAP encBits))
    have hb0 : ComputableInPolyTime
        (fun q : (ConcreteTA × List Bool) × List Bool ↦ (getB q).getD 0 false) encQ encBool :=
      computableInPolyTime_bitsGetD.comp (hB_q.prod (ComputableInPolyTime.const 0))
    have hb1 : ComputableInPolyTime
        (fun q : (ConcreteTA × List Bool) × List Bool ↦ (getB q).getD 1 false) encQ encBool :=
      computableInPolyTime_bitsGetD.comp (hB_q.prod (ComputableInPolyTime.const 1))
    have hedge : ComputableInPolyTime
        (fun q : (ConcreteTA × List Bool) × List Bool ↦
          flatBeliefEdge (getP q.1) (getB q) (getB' q)) encQ encBool := by
      have h := computableInPolyTime_flatBeliefEdge.comp (hP_q.prod (hB_q.prod hB'_q))
      convert h using 1; funext q; simp only [Function.comp_apply]
    exact pt_and (pt_and (pt_and hwf (pt_not hb0)) (pt_not hb1)) hedge
  have hS_check : { q | checkFn q = true } ∈ PSPACE encQ :=
    P_subset_PSPACE ⟨checkFn, hcheck_pt, fun _ ↦ Iff.rfl⟩
  -- Part 2: Savitch reachability `flatInitBelief P →* b` in `≤ 2 ^ W` steps.
  have hS_reach1 :
      { q : (ConcreteTA × List Bool) × List Bool |
        savitch (flatBeliefEdge (getP q.1)) (getW q.1) (getW q.1)
          (flatInitBelief (getP q.1)) (getB q) = true } ∈ PSPACE encQ :=
    pspace_of_polyBounded_savitch <|
      exists_polyBounded_space_savitch computableInPolyTime_flatBeliefEdge
        (hP_q.prod (hW_q.prod (hW_q.prod (hInit_q.prod hB_q))))
        (fun q ↦ flatInitBelief_length (getP q.1))
        (fun q ↦ padOrTake_length (getW q.1) _)
  -- Part 3: Savitch reachability `b' →* b` in `≤ 2 ^ W` steps.
  have hS_reach2 :
      { q : (ConcreteTA × List Bool) × List Bool |
        savitch (flatBeliefEdge (getP q.1)) (getW q.1) (getW q.1)
          (getB' q) (getB q) = true } ∈ PSPACE encQ :=
    pspace_of_polyBounded_savitch <|
      exists_polyBounded_space_savitch computableInPolyTime_flatBeliefEdge
        (hP_q.prod (hW_q.prod (hW_q.prod (hB'_q.prod hB_q))))
        (fun q ↦ padOrTake_length (getW q.1) _)
        (fun q ↦ padOrTake_length (getW q.1) _)
  -- Intersect and existentially quantify over `w` of length `2 * getW p`.
  have hB_pspace := inter_mem_PSPACE (inter_mem_PSPACE hS_check hS_reach1) hS_reach2
  have hlen2 : ComputableInPolyTime (fun p : ConcreteTA × List Bool ↦ 2 * getW p)
      encAP encUnary := by
    have hmul : ComputableInPolyTime (fun n : ℕ ↦ 2 * n) encUnary encUnary := by fun_prop
    exact hmul.comp hW_ap
  have hEx_pspace := setOf_exists_mem_PSPACE hB_pspace hlen2
  -- Remove the exponential padding `List.replicate (2 ^ padExp |enc A|) true`.
  have hpad_pt : ComputableInPolyTime padExp encUnary encUnary := by
    change ComputableInPolyTime (fun n ↦ padExp n) encUnary encUnary
    simp only [padExp_def]; fun_prop
  have hExpspace := preimage_pad_pair_mem_EXPSPACE hEx_pspace hpad_pt le_padExp
  have hset : ControlledWeakETOpacity =
      { A : ConcreteTA | (A, List.replicate (2 ^ padExp (encConcreteTA A).length) true) ∈
          { p : ConcreteTA × List Bool | ∃ w : List Bool, w.length = 2 * getW p ∧
              (p, w) ∈ ({ q | checkFn q = true } ∩
                { q | savitch (flatBeliefEdge (getP q.1)) (getW q.1) (getW q.1)
                  (flatInitBelief (getP q.1)) (getB q) = true }) ∩
                { q | savitch (flatBeliefEdge (getP q.1)) (getW q.1) (getW q.1)
                  (getB' q) (getB q) = true } } } := by
    ext A
    simp only [ControlledWeakETOpacity_def, Set.mem_ofPred_eq, Set.mem_inter_iff]
    have hpad_len_raw : (List.replicate (2 ^ padExp (encConcreteTA A).length) true).length =
        2 ^ padExp (encConcreteTA A).length := by simp
    generalize hpad_eq : List.replicate (2 ^ padExp (encConcreteTA A).length) true = pad
    have hpad_len : pad.length = 2 ^ padExp (encConcreteTA A).length := hpad_eq ▸ hpad_len_raw
    by_cases hw : A.WellFormed
    · have hL := numLocs_pos_of_wellFormed hw
      have hP : (getP (A, pad)).Exact := mkFlatParams_exact hw hpad_len.ge
      have hP_S : (getP (A, pad)).S = stateCount A := hP.2.2.2.2.1
      have hW_eq : getW (A, pad) = 4 + stateCount A := by simp only [getW, hP_S]
      have hiff_ex : (∃ (h : A.WellFormed), ExistsWeakStrategy (A.toTA h)) ↔
          ∃ σ : SequentialStrategy (Fin A.numActions), WeaklyETOpaqueUnder (A.toTA hw) σ := by
        constructor
        · rintro ⟨_, σ, hσ⟩; exact ⟨σ, hσ⟩
        · rintro ⟨σ, hσ⟩; exact ⟨hw, σ, hσ⟩
      rw [hiff_ex, existsWeakStrategy_iff_beliefLasso hw]
      constructor
      · rintro ⟨b, hb0, ⟨k1, hk1, p1⟩, ⟨k2, hk2_pos, hk2_le, p2⟩⟩
        -- Peel off the first step `b → b'` of the positive-length cycle `p2`.
        cases p2 with
        | zero => omega
        | @succ k2' _ b' _ hedge p2' =>
          obtain ⟨vb, hvb⟩ := encodeBelief_matches hL b
          obtain ⟨vb', hvb'⟩ := encodeBelief_matches hL b'
          let w := vb ++ vb'
          have hvb_len : vb.length = getW (A, pad) := by rw [hvb.1, hW_eq]
          have hvb'_len : vb'.length = getW (A, pad) := by rw [hvb'.1, hW_eq]
          have hw_len : w.length = 2 * getW (A, pad) := by
            simp only [w, List.length_append, hvb_len, hvb'_len]; omega
          have hgetB : getB ((A, pad), w) = vb := by
            dsimp only [getB, w]
            rw [List.take_append_of_le_length (by omega), ← hvb_len, List.take_length]
            exact padOrTake_of_length rfl
          have hgetB' : getB' ((A, pad), w) = vb' := by
            dsimp only [getB', w]
            rw [List.drop_append_of_le_length (by omega), ← hvb_len, List.drop_length,
              List.nil_append]
            exact padOrTake_of_length (hvb'_len.trans hvb_len.symm)
          refine ⟨w, hw_len, ⟨⟨?_, ?_⟩, ?_⟩⟩
          · -- `checkFn`
            dsimp only [checkFn]
            rw [hgetB, hgetB']
            have hwf_t : A.wellFormedBool = true := hw
            have hph_vb : vb.getD 0 false = false ∧ vb.getD 1 false = false := by
              have hph := hvb.2.1; rw [hb0] at hph
              unfold decodePhase at hph
              cases h0 : vb.getD 0 false <;> cases h1 : vb.getD 1 false <;>
                simp only [h0, h1, Option.some.injEq, reduceCtorEq, Fin.reduceEq] at hph ⊢
              exact ⟨trivial, trivial⟩
            have hfe : flatBeliefEdge (getP (A, pad)) vb vb' = true :=
              (flatBeliefEdge_iff hP hvb hvb').mpr hedge
            simp only [hwf_t, hph_vb.1, hph_vb.2, hfe, Bool.not_false, Bool.and_self]
          · -- `savitch init b`
            rw [hgetB, savitch_iff (flatInitBelief_length _) hvb_len]
            exact pathOfLen_to_relatesWithinSteps hP (by rw [hW_eq]; omega) p1
              (flatInitBelief_matches hP) hvb
          · -- `savitch b' b`
            rw [hgetB, hgetB', savitch_iff hvb'_len hvb_len]
            exact pathOfLen_to_relatesWithinSteps hP (by rw [hW_eq]; omega) p2' hvb' hvb
      · rintro ⟨w, hw_len, ⟨⟨hchk, hr1⟩, hr2⟩⟩
        set vb := getB ((A, pad), w)
        set vb' := getB' ((A, pad), w)
        have hvb_len : vb.length = 4 + stateCount A := by rw [← hW_eq]; exact padOrTake_length ..
        have hvb'_len : vb'.length = 4 + stateCount A := by rw [← hW_eq]; exact padOrTake_length ..
        dsimp only [checkFn] at hchk
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
        obtain ⟨⟨⟨_, hb0⟩, hb1⟩, hfe⟩ := hchk
        have hph_vb : decodePhase (vb.getD 0 false) (vb.getD 1 false) = some 0 := by
          rw [hb0, hb1]; rfl
        obtain ⟨b, hvb⟩ := decodeBelief_of_valid hL hvb_len hph_vb
        obtain ⟨_, ⟨ph', hph'⟩⟩ := flatBeliefEdge_valid_target hfe
        obtain ⟨b', hvb'⟩ := decodeBelief_of_valid hL hvb'_len hph'
        have hb_phase : b.phase = 0 := Option.some.inj (hvb.2.1.symm.trans hph_vb)
        have hedge : beliefEdge A hL b b' := (flatBeliefEdge_iff hP hvb hvb').mp hfe
        rw [savitch_iff (flatInitBelief_length _) (padOrTake_length ..)] at hr1
        rw [savitch_iff (padOrTake_length ..) (padOrTake_length ..)] at hr2
        obtain ⟨k1, _, p1⟩ := relatesWithinSteps_to_pathOfLen hP (flatInitBelief_matches hP) hvb hr1
        obtain ⟨k2', _, p2'⟩ := relatesWithinSteps_to_pathOfLen hP hvb' hvb hr2
        have p2_full : PathOfLen (beliefEdge A hL) (k2' + 1) b b := PathOfLen.succ hedge p2'
        obtain ⟨k1s, hk1s, p1s⟩ := (shorten_belief_path hL p1).1
        obtain ⟨k2s, hk2s_pos, hk2s_le, p2s⟩ := (shorten_belief_path hL p2_full).2 (by omega)
        exact ⟨b, hb_phase, ⟨k1s, hk1s, p1s⟩, ⟨k2s, hk2s_pos, hk2s_le, p2s⟩⟩
    · have hwf_f : A.wellFormedBool = false := Bool.eq_false_iff.mpr hw
      constructor
      · rintro ⟨h, _⟩; exact (hw h).elim
      · rintro ⟨_, _, ⟨⟨hchk, _⟩, _⟩⟩
        simp [checkFn, hwf_f] at hchk
  rwa [hset]

/-- **Controlled full ET-opacity is in `EXPSPACE`** (Theorem 2 upper bound via Proposition 1,
`ET-opacity.tex:1490-1510`). -/
theorem controlledFullETOpacity_mem_EXPSPACE :
    ControlledFullETOpacity ∈ EXPSPACE encConcreteTA :=
  polyTimeReducible_mem_EXPSPACE polyTimeReducible_controlledFull_controlledWeak
    controlledWeakETOpacity_mem_EXPSPACE

end Papers.arxiv_2610_15478
