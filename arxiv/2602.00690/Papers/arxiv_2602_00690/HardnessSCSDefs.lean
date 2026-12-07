module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690 (v1), https://arxiv.org/abs/2602.00690. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# Definitions and Polytime Reduction for 3-Symbol No-Repeat SCS

This helper module defines the unary-budgeted 3-symbol no-repeat Shortest Common Supersequence
problem (`NoRepeatThreeSCSInstance`, `encNoRepeatThreeSCS`, `NoRepeatThreeSCSLang`), its
polynomial-time validity guards, and the polynomial-time reduction `oneInThreeToSCS` from
`Cslib.Complexity.PositiveOneInExactThreeSAT`.

## Main definitions

* `NoRepeatThreeSCSInstance`, `encNoRepeatThreeSCS`, `IsValidNoRepeatThreeWord`,
  `NoRepeatThreeSCSLang`: 3-symbol no-repeat SCS over `{0, 1, 2}` with unary target length and
  first symbol `≠ 2`.
* `isValidNoRepeatThreeWord`, `isValidNoRepeatThreeSCS`: polynomial-time validity guards.
* `oneInThreeToSCS`: reduction from `PositiveOneInExactThreeSAT` to `NoRepeatThreeSCSLang`.

## Main results

* `isValidNoRepeatThreeWord_eq_true_iff`, `computableInPolyTime_isValidNoRepeatThreeSCS`:
  correctness and polynomial-time computability of the validity guards.
* `computableInPolyTime_oneInThreeToSCS`: `oneInThreeToSCS` runs in polynomial time.
-/

public section

namespace Papers.arxiv_2602_00690

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- Encoding of a word of unary symbols over `{0, 1, 2}`. -/
abbrev encUnaryWord : List ℕ ↪ List Bool := encList encUnary

/-- Encoding of a list of unary-symbol words. -/
abbrev encUnaryWordList : List (List ℕ) ↪ List Bool := encList encUnaryWord

/-- An instance `(words, bound)` of 3-symbol no-repeat Shortest Common Supersequence. -/
@[ext]
structure NoRepeatThreeSCSInstance where
  /-- Input words over `{0, 1, 2}`. -/
  words : List (List ℕ)
  /-- Target supersequence length bound. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `NoRepeatThreeSCSInstance` with unary symbols and unary target length. -/
enc_structure encNoRepeatThreeSCS : NoRepeatThreeSCSInstance where
  words : encUnaryWordList,
  bound : encUnary

/-- A word over `{0, 1, 2}` with no adjacent equal symbols and first symbol `≠ 2`. -/
def IsValidNoRepeatThreeWord (w : List ℕ) : Prop :=
  (∀ c ∈ w, c < 3) ∧
  (∀ i (hi : i + 1 < w.length), w[i] ≠ w[i + 1]) ∧
  (∀ h : 0 < w.length, w[0] ≠ 2)

/-- Specification lemma for `IsValidNoRepeatThreeWord`. -/
theorem isValidNoRepeatThreeWord_iff (w : List ℕ) :
    IsValidNoRepeatThreeWord w ↔
      (∀ c ∈ w, c < 3) ∧
      (∀ i (hi : i + 1 < w.length), w[i] ≠ w[i + 1]) ∧
      (∀ h : 0 < w.length, w[0] ≠ 2) := Iff.rfl

/-- The 3-symbol no-repeat Shortest Common Supersequence language. -/
def NoRepeatThreeSCSLang : Set NoRepeatThreeSCSInstance :=
  {x | (∀ w ∈ x.words, IsValidNoRepeatThreeWord w) ∧
    ∃ seq : List ℕ, seq.length ≤ x.bound ∧ (∀ c ∈ seq, c < 3) ∧
      ∀ w ∈ x.words, w.Sublist seq}

/-- Specification lemma for `NoRepeatThreeSCSLang`. -/
theorem mem_noRepeatThreeSCSLang_iff (x : NoRepeatThreeSCSInstance) :
    x ∈ NoRepeatThreeSCSLang ↔
      (∀ w ∈ x.words, IsValidNoRepeatThreeWord w) ∧
      ∃ seq : List ℕ, seq.length ≤ x.bound ∧ (∀ c ∈ seq, c < 3) ∧
        ∀ w ∈ x.words, w.Sublist seq := by rfl

/-- Computable Boolean guard checking `IsValidNoRepeatThreeWord`. -/
def isValidNoRepeatThreeWord (w : List ℕ) : Bool :=
  (w.all fun c ↦ decide (c < 3)) &&
  (w.zipIdx.all fun p ↦
    if decide (p.2 + 1 < w.length) then !decide (p.1 = w.getD (p.2 + 1) 3) else true) &&
  (if w.isEmpty then true else !decide (w.getD 0 3 = 2))

/-- Computable Boolean guard checking validity of every word in `x.words`. -/
def isValidNoRepeatThreeSCS (x : NoRepeatThreeSCSInstance) : Bool :=
  x.words.all isValidNoRepeatThreeWord

/-- Exact specification of `isValidNoRepeatThreeWord`. -/
theorem isValidNoRepeatThreeWord_eq_true_iff (w : List ℕ) :
    isValidNoRepeatThreeWord w = true ↔ IsValidNoRepeatThreeWord w := by
  unfold isValidNoRepeatThreeWord IsValidNoRepeatThreeWord
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hlt, hne⟩, hhead⟩
    refine ⟨hlt, ?_, ?_⟩
    · intro i hi
      have hmem : (w[i], i) ∈ w.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp)
      have hchk := hne (w[i], i) hmem
      simp only [hi, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at hchk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hchk
      exact hchk
    · intro hpos
      have hne0 : w.isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hpos)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
        decide_eq_false_iff_not] at hhead
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some] at hhead
      exact hhead
  · rintro ⟨hlt, hne, hhead⟩
    refine ⟨⟨hlt, ?_⟩, ?_⟩
    · rintro ⟨a, i⟩ hmem
      have hget := List.mem_zipIdx_iff_getElem?.mp hmem
      rcases List.getElem?_eq_some_iff.mp hget with ⟨hi_lt, ha⟩
      dsimp only at ha
      by_cases hi1 : i + 1 < w.length
      · simp only [hi1, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some, ← ha]
        exact hne i hi1
      · simp [hi1]
    · cases w with
      | nil => simp
      | cons c cs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
          decide_eq_false_iff_not, List.getD_cons_zero]
        exact hhead (Nat.zero_lt_succ _)

/-- Exact specification of `isValidNoRepeatThreeSCS`. -/
theorem isValidNoRepeatThreeSCS_eq_true_iff (x : NoRepeatThreeSCSInstance) :
    isValidNoRepeatThreeSCS x = true ↔ ∀ w ∈ x.words, IsValidNoRepeatThreeWord w := by
  cases x
  unfold isValidNoRepeatThreeSCS
  simp only [List.all_eq_true, isValidNoRepeatThreeWord_eq_true_iff]

/-- `isValidNoRepeatThreeWord` is computable in polynomial time. -/
theorem computableInPolyTime_isValidNoRepeatThreeWord :
    ComputableInPolyTime isValidNoRepeatThreeWord encUnaryWord encBool := by
  unfold isValidNoRepeatThreeWord encUnaryWord
  have h1 : ComputableInPolyTime (fun w : List ℕ ↦ w.all fun c ↦ decide (c < 3))
      (encList encUnary) encBool := by
    refine ComputableInPolyTime.allWithInput ComputableInPolyTime.id' ?_
    exact ComputableInPolyTime.unary_lt' (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const 3)
  have hzip : ComputableInPolyTime (fun w : List ℕ ↦ w.zipIdx)
      (encList encUnary) (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.zipIdx encUnary
  have h2 : ComputableInPolyTime
      (fun w : List ℕ ↦ w.zipIdx.all fun p ↦
        if decide (p.2 + 1 < w.length) then !decide (p.1 = w.getD (p.2 + 1) 3) else true)
      (encList encUnary) encBool := by
    refine ComputableInPolyTime.allWithInput hzip ?_
    set ep := encPair encUnary encUnary
    set e := encPair (encList encUnary) ep
    have hw : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) ↦ q.1) e (encList encUnary) :=
      ComputableInPolyTime.fst _ _
    have hp : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) ↦ q.2) e ep :=
      ComputableInPolyTime.snd _ _
    have hp1 : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) ↦ q.2.1) e encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp hp
    have hp2 : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) ↦ q.2.2) e encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp hp
    have hp21 := ComputableInPolyTime.unary_add' hp2 (ComputableInPolyTime.const 1)
    have hlen := (ComputableInPolyTime.length_list encUnary).comp hw
    have hcond := ComputableInPolyTime.unary_lt' hp21 hlen
    have hnext : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) ↦ q.1.getD (q.2.2 + 1) 3)
        e encUnary :=
      (ComputableInPolyTime.listGetD (encA := encUnary) (encL := encList encUnary) 3).comp
        (hw.prod hp21)
    have hneq := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_eq' hp1 hnext)
    exact ComputableInPolyTime.ite' hcond hneq (ComputableInPolyTime.const true)
  have h3 : ComputableInPolyTime
      (fun w : List ℕ ↦ if w.isEmpty then true else !decide (w.getD 0 3 = 2))
      (encList encUnary) encBool := by
    have hemp := ComputableInPolyTime.listIsEmpty' encUnary
    have hget0 : ComputableInPolyTime (fun w : List ℕ ↦ w.getD 0 3) (encList encUnary) encUnary :=
      (ComputableInPolyTime.listGetD (encA := encUnary) (encL := encList encUnary) 3).comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0))
    have hne2 := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.unary_eq' hget0 (ComputableInPolyTime.const 2))
    exact ComputableInPolyTime.ite' hemp (ComputableInPolyTime.const true) hne2
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)

/-- `isValidNoRepeatThreeSCS` is computable in polynomial time. -/
theorem computableInPolyTime_isValidNoRepeatThreeSCS :
    ComputableInPolyTime isValidNoRepeatThreeSCS encNoRepeatThreeSCS encBool := by
  unfold isValidNoRepeatThreeSCS
  have hw := encNoRepeatThreeSCS_words_polyTime ComputableInPolyTime.id'
  exact ComputableInPolyTime.allWithInput hw
    (computableInPolyTime_isValidNoRepeatThreeWord.comp (ComputableInPolyTime.snd _ _))

/-- Alternating word `(0 2)^t`. -/
@[expose] def scsAlt02 (t : ℕ) : List ℕ := (List.replicate t [0, 2]).flatten

/-- Alternating word `(1 2)^t`. -/
@[expose] def scsAlt12 (t : ℕ) : List ℕ := (List.replicate t [1, 2]).flatten

/-- Alternating word `(2 0)^t`. -/
@[expose] def scsAlt20 (t : ℕ) : List ℕ := (List.replicate t [2, 0]).flatten

/-- Separator word `2 (0 2)^{t-1}`. -/
@[expose] def scsMid2 (t : ℕ) : List ℕ := 2 :: scsAlt02 (t - 1)

/-- Sort three natural numbers into ascending order. -/
@[expose] def scsSort3 (a b c : ℕ) : ℕ × (ℕ × ℕ) :=
  let ab := if decide (a ≤ b) then (a, b) else (b, a)
  if decide (c ≤ ab.1) then (c, (ab.1, ab.2))
  else if decide (c ≤ ab.2) then (ab.1, (c, ab.2))
  else (ab.1, (ab.2, c))

/-- Clause word enforcing `b_i ∨ b_j ∨ b_k`. -/
@[expose] def scsPosClauseWord (N i j k : ℕ) : List ℕ :=
  scsAlt02 i ++ [0, 1] ++ scsMid2 (j - i - 1) ++ [0, 1] ++ scsMid2 (k - j - 1) ++ [0, 1] ++
    scsAlt20 (N - 1 - k)

/-- Clause word enforcing `¬b_p ∨ ¬b_q`. -/
@[expose] def scsNegClauseWord (N p q : ℕ) : List ℕ :=
  scsAlt02 p ++ [1, 0] ++ scsMid2 (q - p - 1) ++ [1, 0] ++ scsAlt20 (N - 1 - q)

/-- Four words encoding a positive exact-one 3-clause. -/
@[expose] def scsClauseToWords (V : List ℕ) (N : ℕ) (c : Clause ℕ) : List (List ℕ) :=
  let vs := c.map Prod.fst
  let v0 := V.idxOf (vs.getD 0 0)
  let v1 := V.idxOf (vs.getD 1 0)
  let v2 := V.idxOf (vs.getD 2 0)
  let s := scsSort3 v0 v1 v2
  let i := 2 * s.1
  let j := 2 * s.2.1
  let k := 2 * s.2.2
  [scsPosClauseWord N i j k, scsNegClauseWord N i j,
   scsNegClauseWord N i k, scsNegClauseWord N j k]

/-- Main SCS instance built from a non-empty syntactically valid positive exact-3 CNF. -/
@[expose] def buildOneInThreeSCS (φ : CNF ℕ) : NoRepeatThreeSCSInstance :=
  let V := φ.distinctVars
  let n := V.length
  let N := 2 * n - 1
  let u0 := scsAlt02 (N - 1) ++ [0]
  let u1 := scsAlt12 (N - 1) ++ [1]
  ⟨u0 :: u1 :: φ.flatMap (scsClauseToWords V N), 3 * N - 1⟩

/-- Polynomial-time reduction from `PositiveOneInExactThreeSAT` to `NoRepeatThreeSCSLang`. -/
@[expose] def oneInThreeToSCS (φ : CNF ℕ) : NoRepeatThreeSCSInstance :=
  if !PositiveOneInExactThreeSAT.syntaxCheck φ then ⟨[[0, 1]], 1⟩
  else if φ.isEmpty then ⟨[[0]], 1⟩
  else buildOneInThreeSCS φ

private theorem computableInPolyTime_scsAlt02 {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x ↦ scsAlt02 (f x)) encIn encUnaryWord :=
  (ComputableInPolyTime.flatten encUnary).comp
    (ComputableInPolyTime.replicate hf (ComputableInPolyTime.const [0, 2]))

private theorem computableInPolyTime_scsAlt12 {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x ↦ scsAlt12 (f x)) encIn encUnaryWord :=
  (ComputableInPolyTime.flatten encUnary).comp
    (ComputableInPolyTime.replicate hf (ComputableInPolyTime.const [1, 2]))

private theorem computableInPolyTime_scsAlt20 {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x ↦ scsAlt20 (f x)) encIn encUnaryWord :=
  (ComputableInPolyTime.flatten encUnary).comp
    (ComputableInPolyTime.replicate hf (ComputableInPolyTime.const [2, 0]))

private theorem computableInPolyTime_scsMid2 {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x ↦ scsMid2 (f x)) encIn encUnaryWord :=
  ComputableInPolyTime.cons' (ComputableInPolyTime.const 2)
    (computableInPolyTime_scsAlt02
      (ComputableInPolyTime.unary_sub' hf (ComputableInPolyTime.const 1)))

private theorem computableInPolyTime_scsSort3 {α : Type} {encIn : α ↪ List Bool}
    {fa fb fc : α → ℕ}
    (ha : ComputableInPolyTime fa encIn encUnary)
    (hb : ComputableInPolyTime fb encIn encUnary)
    (hc : ComputableInPolyTime fc encIn encUnary) :
    ComputableInPolyTime (fun x ↦ scsSort3 (fa x) (fb x) (fc x))
      encIn (encPair encUnary (encPair encUnary encUnary)) := by
  unfold scsSort3
  have hab : ComputableInPolyTime
      (fun x ↦ if decide (fa x ≤ fb x) then (fa x, fb x) else (fb x, fa x))
      encIn (encPair encUnary encUnary) :=
    ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' ha hb)
      (ComputableInPolyTime.pair (enc := encPair encUnary encUnary) ha hb)
      (ComputableInPolyTime.pair (enc := encPair encUnary encUnary) hb ha)
  have hab1 := (ComputableInPolyTime.fst encUnary encUnary).comp hab
  have hab2 := (ComputableInPolyTime.snd encUnary encUnary).comp hab
  exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc hab1)
    (ComputableInPolyTime.pair (enc := encPair encUnary (encPair encUnary encUnary)) hc
      (ComputableInPolyTime.pair (enc := encPair encUnary encUnary) hab1 hab2))
    (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hc hab2)
      (ComputableInPolyTime.pair (enc := encPair encUnary (encPair encUnary encUnary)) hab1
        (ComputableInPolyTime.pair (enc := encPair encUnary encUnary) hc hab2))
      (ComputableInPolyTime.pair (enc := encPair encUnary (encPair encUnary encUnary)) hab1
        (ComputableInPolyTime.pair (enc := encPair encUnary encUnary) hab2 hc)))

/-- `oneInThreeToSCS` is computable in polynomial time. -/
theorem computableInPolyTime_oneInThreeToSCS :
    ComputableInPolyTime oneInThreeToSCS encCNF encNoRepeatThreeSCS := by
  unfold oneInThreeToSCS
  have hsyn := ComputableInPolyTime.bool_not.comp
    PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck
  have hemp : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.isEmpty) encCNF encBool :=
    ComputableInPolyTime.listIsEmpty' (encClause encNat)
  have hbuild : ComputableInPolyTime buildOneInThreeSCS encCNF encNoRepeatThreeSCS := by
    unfold buildOneInThreeSCS
    have hV : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars) encCNF (encList encNat) :=
      SAT.computableInPolyTime_distinctVars
    have hn : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
      (ComputableInPolyTime.length_list encNat).comp hV
    have hN : ComputableInPolyTime (fun φ : CNF ℕ ↦ 2 * φ.distinctVars.length - 1)
        encCNF encUnary :=
      ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
        (ComputableInPolyTime.const 1)
    have hN1 := ComputableInPolyTime.unary_sub' hN (ComputableInPolyTime.const 1)
    have hu0 := ComputableInPolyTime.listAppend'
      (computableInPolyTime_scsAlt02 hN1) (ComputableInPolyTime.const [0])
    have hu1 := ComputableInPolyTime.listAppend'
      (computableInPolyTime_scsAlt12 hN1) (ComputableInPolyTime.const [1])
    have hcl : ComputableInPolyTime
        (fun φ : CNF ℕ ↦
          φ.flatMap (scsClauseToWords φ.distinctVars (2 * φ.distinctVars.length - 1)))
        encCNF encUnaryWordList := by
      refine ComputableInPolyTime.flatMapWithInput (encA := encClause encNat)
        ComputableInPolyTime.id' ?_
      unfold scsClauseToWords
      set e := encPair encCNF (encClause encNat)
      have hφ : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ ↦ p.1) e encCNF :=
        ComputableInPolyTime.fst _ _
      have hc : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ ↦ p.2) e (encClause encNat) :=
        ComputableInPolyTime.snd _ _
      have hV1 := hV.comp hφ
      have hN_e := hN.comp hφ
      have hN1_e := ComputableInPolyTime.unary_sub' hN_e (ComputableInPolyTime.const 1)
      have hvs : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ ↦ p.2.map Prod.fst)
          e (encList encNat) := by
        refine ComputableInPolyTime.mapWithInput (encA := encPair encNat encBool) hc ?_
        exact (ComputableInPolyTime.fst encNat encBool).comp (ComputableInPolyTime.snd _ _)
      have hidx (t : ℕ) : ComputableInPolyTime
          (fun p : CNF ℕ × Clause ℕ ↦ p.1.distinctVars.idxOf ((p.2.map Prod.fst).getD t 0))
          e encUnary :=
        ComputableInPolyTime.idxOfWithInput hV1
          ((ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
            (hvs.prod (ComputableInPolyTime.const t)))
      have hs := computableInPolyTime_scsSort3 (hidx 0) (hidx 1) (hidx 2)
      have hs1 := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hs
      have hs2 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hs
      have hs21 := (ComputableInPolyTime.fst encUnary encUnary).comp hs2
      have hs22 := (ComputableInPolyTime.snd encUnary encUnary).comp hs2
      have hi := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hs1
      have hj := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hs21
      have hk := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hs22
      have hpos : ComputableInPolyTime
          (fun p : CNF ℕ × Clause ℕ ↦
            let vs := p.2.map Prod.fst
            let s := scsSort3 (p.1.distinctVars.idxOf (vs.getD 0 0))
              (p.1.distinctVars.idxOf (vs.getD 1 0))
              (p.1.distinctVars.idxOf (vs.getD 2 0))
            scsPosClauseWord (2 * p.1.distinctVars.length - 1) (2 * s.1) (2 * s.2.1) (2 * s.2.2))
          e encUnaryWord := by
        unfold scsPosClauseWord
        have a1 := computableInPolyTime_scsAlt02 hi
        have a2 := ComputableInPolyTime.const (α := CNF ℕ × Clause ℕ) (encIn := e)
          (encOut := encUnaryWord) [0, 1]
        have a3 := computableInPolyTime_scsMid2
          (ComputableInPolyTime.unary_sub'
            (ComputableInPolyTime.unary_sub' hj hi) (ComputableInPolyTime.const 1))
        have a4 := computableInPolyTime_scsMid2
          (ComputableInPolyTime.unary_sub'
            (ComputableInPolyTime.unary_sub' hk hj) (ComputableInPolyTime.const 1))
        have a5 := computableInPolyTime_scsAlt20 (ComputableInPolyTime.unary_sub' hN1_e hk)
        exact ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend'
            (ComputableInPolyTime.listAppend'
              (ComputableInPolyTime.listAppend'
                (ComputableInPolyTime.listAppend'
                  (ComputableInPolyTime.listAppend' a1 a2) a3) a2) a4) a2) a5
      have hneg {fp fq : CNF ℕ × Clause ℕ → ℕ}
          (hp : ComputableInPolyTime fp e encUnary) (hq : ComputableInPolyTime fq e encUnary) :
          ComputableInPolyTime
            (fun p ↦ scsNegClauseWord (2 * p.1.distinctVars.length - 1) (fp p) (fq p))
            e encUnaryWord := by
        unfold scsNegClauseWord
        have a1 := computableInPolyTime_scsAlt02 hp
        have a2 := ComputableInPolyTime.const (α := CNF ℕ × Clause ℕ) (encIn := e)
          (encOut := encUnaryWord) [1, 0]
        have a3 := computableInPolyTime_scsMid2
          (ComputableInPolyTime.unary_sub'
            (ComputableInPolyTime.unary_sub' hq hp) (ComputableInPolyTime.const 1))
        have a4 := computableInPolyTime_scsAlt20 (ComputableInPolyTime.unary_sub' hN1_e hq)
        exact ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend'
            (ComputableInPolyTime.listAppend'
              (ComputableInPolyTime.listAppend' a1 a2) a3) a2) a4
      exact ComputableInPolyTime.cons' hpos
        (ComputableInPolyTime.cons' (hneg hi hj)
          (ComputableInPolyTime.cons' (hneg hi hk)
            (ComputableInPolyTime.cons' (hneg hj hk) (ComputableInPolyTime.const []))))
    have hwords := ComputableInPolyTime.cons' hu0 (ComputableInPolyTime.cons' hu1 hcl)
    have hbound := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hN)
      (ComputableInPolyTime.const 1)
    exact encNoRepeatThreeSCS_mk_polyTime hwords hbound
  exact ComputableInPolyTime.ite' hsyn
    (ComputableInPolyTime.const (⟨[[0, 1]], 1⟩ : NoRepeatThreeSCSInstance))
    (ComputableInPolyTime.ite' hemp
      (ComputableInPolyTime.const (⟨[[0]], 1⟩ : NoRepeatThreeSCSInstance)) hbuild)

/-- Base equation `scsAlt02 0 = []`. -/
@[simp] theorem scsAlt02_zero : scsAlt02 0 = [] := rfl

/-- Step equation `scsAlt02 (t + 1) = 0 :: 2 :: scsAlt02 t`. -/
theorem scsAlt02_succ (t : ℕ) : scsAlt02 (t + 1) = 0 :: 2 :: scsAlt02 t := by
  simp [scsAlt02, List.replicate_succ]

/-- Base equation `scsAlt12 0 = []`. -/
@[simp] theorem scsAlt12_zero : scsAlt12 0 = [] := rfl

/-- Step equation `scsAlt12 (t + 1) = 1 :: 2 :: scsAlt12 t`. -/
theorem scsAlt12_succ (t : ℕ) : scsAlt12 (t + 1) = 1 :: 2 :: scsAlt12 t := by
  simp [scsAlt12, List.replicate_succ]

/-- Base equation `scsAlt20 0 = []`. -/
@[simp] theorem scsAlt20_zero : scsAlt20 0 = [] := rfl

/-- Step equation `scsAlt20 (t + 1) = 2 :: 0 :: scsAlt20 t`. -/
theorem scsAlt20_succ (t : ℕ) : scsAlt20 (t + 1) = 2 :: 0 :: scsAlt20 t := by
  simp [scsAlt20, List.replicate_succ]

/-- Cons expansion of `scsMid2 t`. -/
theorem scsMid2_eq_cons (t : ℕ) : scsMid2 t = 2 :: scsAlt02 (t - 1) := rfl

/-- Head of `scsMid2 t` is always `some 2`. -/
theorem head?_scsMid2 (t : ℕ) : (scsMid2 t).head? = some 2 := rfl

/-- Specification of `scsSort3` on three pairwise distinct naturals. -/
theorem scsSort3_spec {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let s := scsSort3 a b c
    s.1 < s.2.1 ∧ s.2.1 < s.2.2 ∧
      ({s.1, s.2.1, s.2.2} : Finset ℕ) = {a, b, c} := by
  unfold scsSort3
  dsimp only
  by_cases h1 : a ≤ b
  · simp only [h1, decide_true, ↓reduceIte]
    by_cases h2 : c ≤ a
    · simp only [h2, decide_true, ↓reduceIte]
      refine ⟨by omega, by omega, ?_⟩
      ext x; simp [or_left_comm, or_comm]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : c ≤ b
      · simp only [h3, decide_true, ↓reduceIte]
        refine ⟨by omega, by omega, ?_⟩
        ext x; simp [or_comm]
      · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by omega, trivial⟩
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c ≤ b
    · simp only [h2, decide_true, ↓reduceIte]
      refine ⟨by omega, by omega, ?_⟩
      ext x; simp [or_left_comm, or_comm]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : c ≤ a
      · simp only [h3, decide_true, ↓reduceIte]
        refine ⟨by omega, by omega, ?_⟩
        ext x; simp [or_left_comm, or_comm]
      · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by omega, by omega, ?_⟩
        ext x; simp [or_left_comm]

/-- Expansion of `scsPosClauseWord` as an explicit concatenation. -/
theorem scsPosClauseWord_eq_append (N i j k : ℕ) :
    scsPosClauseWord N i j k =
      scsAlt02 i ++ [0, 1] ++ scsMid2 (j - i - 1) ++ [0, 1] ++
        scsMid2 (k - j - 1) ++ [0, 1] ++ scsAlt20 (N - 1 - k) :=
  rfl

/-- Expansion of `scsNegClauseWord` as an explicit concatenation. -/
theorem scsNegClauseWord_eq_append (N p q : ℕ) :
    scsNegClauseWord N p q =
      scsAlt02 p ++ [1, 0] ++ scsMid2 (q - p - 1) ++ [1, 0] ++ scsAlt20 (N - 1 - q) :=
  rfl

/-- Explicit 4-element list characterization of `scsClauseToWords`. -/
theorem scsClauseToWords_eq_list (V : List ℕ) (N : ℕ) (c : Clause ℕ) :
    scsClauseToWords V N c =
      let s := scsSort3 (V.idxOf ((c.map Prod.fst).getD 0 0))
        (V.idxOf ((c.map Prod.fst).getD 1 0)) (V.idxOf ((c.map Prod.fst).getD 2 0))
      [scsPosClauseWord N (2 * s.1) (2 * s.2.1) (2 * s.2.2),
       scsNegClauseWord N (2 * s.1) (2 * s.2.1),
       scsNegClauseWord N (2 * s.1) (2 * s.2.2),
       scsNegClauseWord N (2 * s.2.1) (2 * s.2.2)] :=
  rfl

/-- Case 1 equation for `oneInThreeToSCS`: invalid syntax maps to the trivial NO-instance. -/
theorem oneInThreeToSCS_of_syntaxCheck_false {φ : CNF ℕ}
    (h : PositiveOneInExactThreeSAT.syntaxCheck φ = false) :
    oneInThreeToSCS φ = ⟨[[0, 1]], 1⟩ := by
  unfold oneInThreeToSCS; simp [h]

/-- Case 2 equation for `oneInThreeToSCS`: empty valid formula maps to the trivial YES-instance. -/
theorem oneInThreeToSCS_of_isEmpty {φ : CNF ℕ}
    (hsyn : PositiveOneInExactThreeSAT.syntaxCheck φ = true) (hemp : φ.isEmpty = true) :
    oneInThreeToSCS φ = ⟨[[0]], 1⟩ := by
  unfold oneInThreeToSCS; simp [hsyn, hemp]

/-- Main-branch equation for `oneInThreeToSCS`. -/
theorem oneInThreeToSCS_of_nonempty {φ : CNF ℕ}
    (hsyn : PositiveOneInExactThreeSAT.syntaxCheck φ = true) (hne : φ.isEmpty = false) :
    oneInThreeToSCS φ = buildOneInThreeSCS φ := by
  unfold oneInThreeToSCS; simp [hsyn, hne]

end Papers.arxiv_2602_00690
