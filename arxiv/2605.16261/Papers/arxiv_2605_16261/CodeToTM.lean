module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Milovanov, "Limit on the
   computational power of $\mathrm{C}$-random strings", arXiv:2605.16261v1,
   https://arxiv.org/abs/2605.16261v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting
public import Mathlib.Computability.Halting
public import Mathlib.Computability.PartrecCode
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.SMN
import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Compiling `Nat.Partrec.Code` to Binary Multi-Tape Turing Machines

This module compiles any partial recursive code `c : Nat.Partrec.Code` into a finite-state binary
multi-tape Turing machine (`Turing.MultiTapeTM`) using a first-order CEK stack machine and
`Turing.MultiTapeTM.exists_partial_iterateWhile`. Combined with the polynomial-time s-m-n
construction (`Turing.MultiTapeTM.Universal.hardwire`), this gives polynomial-time many-one
reductions from recursively enumerable predicates on `ℕ × ℕ` to the empty-input halting problem
`emptyHaltingProblem` (`H := {x | program x halts on the empty input}`, `arXiv:2605.16261`, §1,
Lemma `lem:impl`).

## Main definitions

* `Papers.«arxiv-2605.16261».emptyHaltingProblem`: the set of encoded binary multi-tape Turing
  machine descriptions that halt on the empty input.

## Main results

* `Papers.«arxiv-2605.16261».computableInPolyTime_binary_unpair`: `Nat.unpair` is computable in
  polynomial time on binary naturals `encNat`.
* `Papers.«arxiv-2605.16261».exists_multiTapeTM_of_code`: every `c : Nat.Partrec.Code` is
  computed by a finite-state binary `MultiTapeTM` (halting with `encNat y` iff `y ∈ c.eval n`).
* `Papers.«arxiv-2605.16261».exists_polyTime_reduction_emptyHaltingProblem_of_rePred`: every
  `REPred` on `ℕ × ℕ` has a polynomial-time many-one reduction (from `encPair encUnary encNat`)
  to `emptyHaltingProblem`.
-/

public section

namespace Papers.arxiv_2605_16261

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.Complexity

/-- The empty-input Halting Problem `H := {x | program x halts on the empty input}` for native
encoded multi-tape Turing machines (`arXiv:2605.16261`, §1). -/
def emptyHaltingProblem : Set (List Bool) :=
  {w | (decodeDesc w).Halts []}

/-- Membership characterization for `emptyHaltingProblem`. -/
theorem mem_emptyHaltingProblem_iff {w : List Bool} :
    w ∈ emptyHaltingProblem ↔ (decodeDesc w).Halts [] :=
  Iff.rfl

/-- `Nat.unpair` is computable in polynomial time on binary naturals (`encNat`). -/
theorem computableInPolyTime_binary_unpair :
    ComputableInPolyTime Nat.unpair encNat (encPair encNat encNat) := by
  have hs : ComputableInPolyTime Nat.sqrt encNat encNat := binary_sqrt
  have hsq : ComputableInPolyTime (fun n : ℕ ↦ n.sqrt * n.sqrt) encNat encNat :=
    binary_mul' hs hs
  have hd : ComputableInPolyTime (fun n : ℕ ↦ n - n.sqrt * n.sqrt) encNat encNat :=
    binary_sub' id' hsq
  have hcond : ComputableInPolyTime (fun n : ℕ ↦ decide (n - n.sqrt * n.sqrt < n.sqrt))
      encNat encBool :=
    binary_lt' hd hs
  have h1 : ComputableInPolyTime (fun n : ℕ ↦ (n - n.sqrt * n.sqrt, n.sqrt))
      encNat (encPair encNat encNat) :=
    hd.prod hs
  have h2 : ComputableInPolyTime (fun n : ℕ ↦ (n.sqrt, n - n.sqrt * n.sqrt - n.sqrt))
      encNat (encPair encNat encNat) :=
    hs.prod (binary_sub' hd hs)
  have hite := ite' hcond h1 h2
  refine hite.of_enc_eq fun n ↦ ?_
  unfold Nat.unpair
  dsimp only
  by_cases h : n - n.sqrt * n.sqrt < n.sqrt <;> simp [h]

/-! ### First-order CEK interpreter for `Nat.Partrec.Code` -/

/-- A CEK continuation frame encoded as a 4-tuple of natural numbers `(tag, f1, f2, f3)`. -/
private abbrev CEKFrame := ℕ × ℕ × ℕ × ℕ

/-- A CEK machine configuration `(mode, code, val, stack)`. -/
private abbrev CEKConfig := ℕ × ℕ × ℕ × List CEKFrame

private def encCEKFrame : CEKFrame ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat encNat))

private def encCEKConfig : CEKConfig ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encList encCEKFrame)))

private def encCEKState : List CEKConfig ↪ List Bool :=
  encList encCEKConfig

private def cekEvalCompound (code val : ℕ) (stk : List CEKFrame) : CEKConfig :=
  if decide ((code - 4) % 4 = 0) then
    (0, ((code - 4) / 4).unpair.1, val, (0, ((code - 4) / 4).unpair.2, val, 0) :: stk)
  else if decide ((code - 4) % 4 = 1) then
    if decide (val.unpair.2 = 0) then (0, ((code - 4) / 4).unpair.1, val.unpair.1, stk)
    else (0, code, Nat.pair val.unpair.1 (val.unpair.2 - 1),
      (3, ((code - 4) / 4).unpair.2, val.unpair.1, val.unpair.2 - 1) :: stk)
  else if decide ((code - 4) % 4 = 2) then
    (0, ((code - 4) / 4).unpair.2, val, (2, ((code - 4) / 4).unpair.1, 0, 0) :: stk)
  else
    (0, (code - 4) / 4, Nat.pair val.unpair.1 val.unpair.2,
      (4, (code - 4) / 4, val.unpair.1, val.unpair.2) :: stk)

private def cekEvalStep (code val : ℕ) (stk : List CEKFrame) : CEKConfig :=
  if decide (code = 0) then (1, 0, 0, stk)
  else if decide (code = 1) then (1, 0, val + 1, stk)
  else if decide (code = 2) then (1, 0, val.unpair.1, stk)
  else if decide (code = 3) then (1, 0, val.unpair.2, stk)
  else cekEvalCompound code val stk

private def cekRetBranch (val : ℕ) (fr : CEKFrame) (rest : List CEKFrame) : CEKConfig :=
  if decide (fr.1 = 0) then (0, fr.2.1, fr.2.2.1, (1, val, 0, 0) :: rest)
  else if decide (fr.1 = 1) then (1, 0, Nat.pair fr.2.1 val, rest)
  else if decide (fr.1 = 2) then (0, fr.2.1, val, rest)
  else if decide (fr.1 = 3) then (0, fr.2.1, Nat.pair fr.2.2.1 (Nat.pair fr.2.2.2 val), rest)
  else if decide (val = 0) then (1, 0, fr.2.2.2, rest)
  else (0, fr.2.1, Nat.pair fr.2.2.1 (fr.2.2.2 + 1),
    (4, fr.2.1, fr.2.2.1, fr.2.2.2 + 1) :: rest)

private def cekRetStep (val : ℕ) (stk : List CEKFrame) : CEKConfig :=
  if stk.isEmpty then (2, 0, val, [])
  else cekRetBranch val (stk.headD (0, 0, 0, 0)) stk.tail

private def cekStep (s : List CEKConfig) : List CEKConfig :=
  if s.isEmpty then []
  else if decide ((s.headD (2, 0, 0, [])).1 = 0) then
    [cekEvalStep (s.headD (2, 0, 0, [])).2.1 (s.headD (2, 0, 0, [])).2.2.1
      (s.headD (2, 0, 0, [])).2.2.2]
  else if decide ((s.headD (2, 0, 0, [])).1 = 1) then
    [cekRetStep (s.headD (2, 0, 0, [])).2.2.1 (s.headD (2, 0, 0, [])).2.2.2]
  else []

private def cekInit (c : ℕ) (n : ℕ) : List CEKConfig :=
  [(0, c, n, [])]

private def cekFin (s : List CEKConfig) : ℕ :=
  (s.headD (2, 0, 0, [])).2.2.1

/-! ### Polynomial-time certificates for `cekInit`, `cekStep`, and `cekFin` -/

private theorem binary_eq_pt {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun a ↦ decide (f a = g a)) encIn encBool := by
  have h1 : ComputableInPolyTime (fun a ↦ decide (f a ≤ g a) && decide (g a ≤ f a))
      encIn encBool :=
    bool_and.comp ((binary_le' hf hg).prod (binary_le' hg hf))
  refine h1.of_enc_eq fun a ↦ congrArg encBool ?_
  by_cases h : f a = g a
  · simp [h]
  · have : ¬(f a ≤ g a ∧ g a ≤ f a) := fun ⟨h1, h2⟩ ↦ h (Nat.le_antisymm h1 h2)
    by_cases hle : f a ≤ g a <;> simp_all

private theorem binary_unpair1_pt {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun a ↦ (f a).unpair.1) encIn encNat :=
  (fst encNat encNat).comp (computableInPolyTime_binary_unpair.comp hf)

private theorem binary_unpair2_pt {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun a ↦ (f a).unpair.2) encIn encNat :=
  (snd encNat encNat).comp (computableInPolyTime_binary_unpair.comp hf)

private theorem cekFrame_mk_pt {α : Type} {encIn : α ↪ List Bool}
    {t f1 f2 f3 : α → ℕ}
    (ht : ComputableInPolyTime t encIn encNat) (h1 : ComputableInPolyTime f1 encIn encNat)
    (h2 : ComputableInPolyTime f2 encIn encNat) (h3 : ComputableInPolyTime f3 encIn encNat) :
    ComputableInPolyTime (fun a ↦ (t a, f1 a, f2 a, f3 a)) encIn encCEKFrame :=
  (ht.prod (h1.prod (h2.prod h3))).of_enc_eq fun _ ↦ rfl

private theorem cekConfig_mk_pt {α : Type} {encIn : α ↪ List Bool}
    {m c v : α → ℕ} {stk : α → List CEKFrame}
    (hm : ComputableInPolyTime m encIn encNat) (hc : ComputableInPolyTime c encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat)
    (hstk : ComputableInPolyTime stk encIn (encList encCEKFrame)) :
    ComputableInPolyTime (fun a ↦ (m a, c a, v a, stk a)) encIn encCEKConfig :=
  (hm.prod (hc.prod (hv.prod hstk))).of_enc_eq fun _ ↦ rfl

private def cekEvalBranch1 (code val : ℕ) (stk : List CEKFrame) : CEKConfig :=
  if decide (val.unpair.2 = 0) then (0, ((code - 4) / 4).unpair.1, val.unpair.1, stk)
  else (0, code, Nat.pair val.unpair.1 (val.unpair.2 - 1),
    (3, ((code - 4) / 4).unpair.2, val.unpair.1, val.unpair.2 - 1) :: stk)

private def cekEvalBranch23 (code val : ℕ) (stk : List CEKFrame) : CEKConfig :=
  if decide ((code - 4) % 4 = 2) then
    (0, ((code - 4) / 4).unpair.2, val, (2, ((code - 4) / 4).unpair.1, 0, 0) :: stk)
  else
    (0, (code - 4) / 4, Nat.pair val.unpair.1 val.unpair.2,
      (4, (code - 4) / 4, val.unpair.1, val.unpair.2) :: stk)

private abbrev encCEKInput : (ℕ × ℕ × List CEKFrame) ↪ List Bool :=
  encPair encNat (encPair encNat (encList encCEKFrame))

private theorem cekIn_code_pt :
    ComputableInPolyTime (fun x : ℕ × ℕ × List CEKFrame ↦ x.1) encCEKInput encNat :=
  fst _ _

private theorem cekIn_val_pt :
    ComputableInPolyTime (fun x : ℕ × ℕ × List CEKFrame ↦ x.2.1) encCEKInput encNat :=
  (fst _ _).comp (snd _ _)

private theorem cekIn_stk_pt :
    ComputableInPolyTime (fun x : ℕ × ℕ × List CEKFrame ↦ x.2.2)
      encCEKInput (encList encCEKFrame) :=
  (snd _ _).comp (snd _ _)

private theorem computableInPolyTime_cekEvalBranch1 :
    ComputableInPolyTime (fun x : ℕ × ℕ × List CEKFrame ↦ cekEvalBranch1 x.1 x.2.1 x.2.2)
      encCEKInput encCEKConfig := by
  have hm := binary_div' (binary_sub' cekIn_code_pt (const 4)) (const 4)
  have hm1 := binary_unpair1_pt hm
  have hm2 := binary_unpair2_pt hm
  have ha := binary_unpair1_pt cekIn_val_pt
  have hk := binary_unpair2_pt cekIn_val_pt
  have hk1 := binary_sub' hk (const 1)
  have hb10 := cekConfig_mk_pt (const 0) hm1 ha cekIn_stk_pt
  have hb11 := cekConfig_mk_pt (const 0) cekIn_code_pt (binary_pair' ha hk1)
    ((cons encCEKFrame).comp ((cekFrame_mk_pt (const 3) hm2 ha hk1).prod cekIn_stk_pt))
  exact (ite' (binary_eq_pt hk (const 0)) hb10 hb11).of_enc_eq fun _ ↦
    congrArg encCEKConfig rfl

private theorem computableInPolyTime_cekEvalBranch23 :
    ComputableInPolyTime (fun x : ℕ × ℕ × List CEKFrame ↦ cekEvalBranch23 x.1 x.2.1 x.2.2)
      encCEKInput encCEKConfig := by
  have hr := binary_sub' cekIn_code_pt (const 4)
  have htag := binary_mod' hr (const 4)
  have hm := binary_div' hr (const 4)
  have hm1 := binary_unpair1_pt hm
  have hm2 := binary_unpair2_pt hm
  have ha := binary_unpair1_pt cekIn_val_pt
  have hk := binary_unpair2_pt cekIn_val_pt
  have hb2 := cekConfig_mk_pt (const 0) hm2 cekIn_val_pt
    ((cons encCEKFrame).comp ((cekFrame_mk_pt (const 2) hm1 (const 0) (const 0)).prod cekIn_stk_pt))
  have hb3 := cekConfig_mk_pt (const 0) hm (binary_pair' ha hk)
    ((cons encCEKFrame).comp ((cekFrame_mk_pt (const 4) hm ha hk).prod cekIn_stk_pt))
  exact (ite' (binary_eq_pt htag (const 2)) hb2 hb3).of_enc_eq fun _ ↦
    congrArg encCEKConfig rfl

private theorem computableInPolyTime_cekEvalCompound :
    ComputableInPolyTime (fun x : ℕ × ℕ × List CEKFrame ↦ cekEvalCompound x.1 x.2.1 x.2.2)
      encCEKInput encCEKConfig := by
  have hr := binary_sub' cekIn_code_pt (const 4)
  have htag := binary_mod' hr (const 4)
  have hm := binary_div' hr (const 4)
  have hb0 := cekConfig_mk_pt (const 0) (binary_unpair1_pt hm) cekIn_val_pt
    ((cons encCEKFrame).comp
      ((cekFrame_mk_pt (const 0) (binary_unpair2_pt hm) cekIn_val_pt (const 0)).prod cekIn_stk_pt))
  have h123 := ite' (binary_eq_pt htag (const 1))
    computableInPolyTime_cekEvalBranch1 computableInPolyTime_cekEvalBranch23
  exact (ite' (binary_eq_pt htag (const 0)) hb0 h123).of_enc_eq fun x ↦
    congrArg encCEKConfig (by unfold cekEvalCompound cekEvalBranch1 cekEvalBranch23; rfl)

private theorem computableInPolyTime_cekEvalStep :
    ComputableInPolyTime (fun x : ℕ × ℕ × List CEKFrame ↦ cekEvalStep x.1 x.2.1 x.2.2)
      encCEKInput encCEKConfig := by
  have hc0 := cekConfig_mk_pt (const 1) (const 0) (const 0) cekIn_stk_pt
  have hc1 := cekConfig_mk_pt (const 1) (const 0) (binary_add' cekIn_val_pt (const 1)) cekIn_stk_pt
  have hc2 := cekConfig_mk_pt (const 1) (const 0) (binary_unpair1_pt cekIn_val_pt) cekIn_stk_pt
  have hc3 := cekConfig_mk_pt (const 1) (const 0) (binary_unpair2_pt cekIn_val_pt) cekIn_stk_pt
  have h3 := ite' (binary_eq_pt cekIn_code_pt (const 3)) hc3 computableInPolyTime_cekEvalCompound
  have h2 := ite' (binary_eq_pt cekIn_code_pt (const 2)) hc2 h3
  have h1 := ite' (binary_eq_pt cekIn_code_pt (const 1)) hc1 h2
  exact (ite' (binary_eq_pt cekIn_code_pt (const 0)) hc0 h1).of_enc_eq fun _ ↦
    congrArg encCEKConfig rfl

private theorem computableInPolyTime_cekRetBranch :
    ComputableInPolyTime
      (fun x : ℕ × CEKFrame × List CEKFrame ↦ cekRetBranch x.1 x.2.1 x.2.2)
      (encPair encNat (encPair encCEKFrame (encList encCEKFrame))) encCEKConfig := by
  let encIn := encPair encNat (encPair encCEKFrame (encList encCEKFrame))
  have hval : ComputableInPolyTime (fun x : ℕ × CEKFrame × List CEKFrame ↦ x.1) encIn encNat :=
    fst _ _
  have hfr : ComputableInPolyTime (fun x : ℕ × CEKFrame × List CEKFrame ↦ x.2.1)
      encIn (encPair encNat (encPair encNat (encPair encNat encNat))) :=
    ((fst encCEKFrame (encList encCEKFrame)).comp (snd _ _)).of_enc_eq fun _ ↦ rfl
  have hrest : ComputableInPolyTime (fun x : ℕ × CEKFrame × List CEKFrame ↦ x.2.2)
      encIn (encList encCEKFrame) :=
    (snd encCEKFrame (encList encCEKFrame)).comp (snd _ _)
  have htag := (fst _ _).comp hfr
  have hf1 := ((fst _ _).comp (snd _ _)).comp hfr
  have hf2 := ((fst _ _).comp ((snd _ _).comp (snd _ _))).comp hfr
  have hf3 := ((snd _ _).comp ((snd _ _).comp (snd _ _))).comp hfr
  have hf31 := binary_add' hf3 (const 1)
  have hb0 := cekConfig_mk_pt (const 0) hf1 hf2
    ((cons encCEKFrame).comp ((cekFrame_mk_pt (const 1) hval (const 0) (const 0)).prod hrest))
  have hb1 := cekConfig_mk_pt (const 1) (const 0) (binary_pair' hf1 hval) hrest
  have hb2 := cekConfig_mk_pt (const 0) hf1 hval hrest
  have hb3 := cekConfig_mk_pt (const 0) hf1 (binary_pair' hf2 (binary_pair' hf3 hval)) hrest
  have hb40 := cekConfig_mk_pt (const 1) (const 0) hf3 hrest
  have hb41 := cekConfig_mk_pt (const 0) hf1 (binary_pair' hf2 hf31)
    ((cons encCEKFrame).comp ((cekFrame_mk_pt (const 4) hf1 hf2 hf31).prod hrest))
  have hb4 := ite' (binary_eq_pt hval (const 0)) hb40 hb41
  have h3 := ite' (binary_eq_pt htag (const 3)) hb3 hb4
  have h2 := ite' (binary_eq_pt htag (const 2)) hb2 h3
  have h1 := ite' (binary_eq_pt htag (const 1)) hb1 h2
  exact (ite' (binary_eq_pt htag (const 0)) hb0 h1).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_cekRetStep :
    ComputableInPolyTime (fun x : ℕ × List CEKFrame ↦ cekRetStep x.1 x.2)
      (encPair encNat (encList encCEKFrame)) encCEKConfig := by
  let encIn := encPair encNat (encList encCEKFrame)
  have hval : ComputableInPolyTime (fun x : ℕ × List CEKFrame ↦ x.1) encIn encNat := fst _ _
  have hstk : ComputableInPolyTime (fun x : ℕ × List CEKFrame ↦ x.2)
      encIn (encList encCEKFrame) := snd _ _
  have hempty := (listIsEmpty' encCEKFrame).comp hstk
  have hfr := (headD (encA := encCEKFrame) (encL := encList encCEKFrame) (0, 0, 0, 0)).comp hstk
  have hrest := (listTail encCEKFrame).comp hstk
  have hdone := cekConfig_mk_pt (const 2) (const 0) hval (const [])
  have hbr := computableInPolyTime_cekRetBranch.comp (hval.prod (hfr.prod hrest))
  exact (ite' hempty hdone hbr).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_cekStep :
    ComputableInPolyTime cekStep encCEKState encCEKState := by
  have hid : ComputableInPolyTime (id : List CEKConfig → List CEKConfig)
      encCEKState (encList encCEKConfig) := of_eq fun _ ↦ rfl
  have hempty : ComputableInPolyTime (List.isEmpty (α := CEKConfig)) encCEKState encBool :=
    (listIsEmpty' encCEKConfig).comp hid
  have hcfg : ComputableInPolyTime (fun s : List CEKConfig ↦ s.headD (2, 0, 0, []))
      encCEKState (encPair encNat (encPair encNat (encPair encNat (encList encCEKFrame)))) :=
    ((headD (encA := encCEKConfig) (encL := encList encCEKConfig) (2, 0, 0, [])).comp hid).of_enc_eq
      fun _ ↦ rfl
  have hmode := (fst _ _).comp hcfg
  have htail := (snd _ _).comp hcfg
  have hretIn := (snd _ _).comp htail
  have hsing (f : List CEKConfig → CEKConfig)
      (hf : ComputableInPolyTime f encCEKState encCEKConfig) :
      ComputableInPolyTime (fun s ↦ [f s]) encCEKState encCEKState :=
    ((cons encCEKConfig).comp (hf.prod (const []))).of_enc_eq fun _ ↦ rfl
  have hnil : ComputableInPolyTime (fun _ : List CEKConfig ↦ ([] : List CEKConfig))
      encCEKState encCEKState := const []
  have h1 := ite' (binary_eq_pt hmode (const 1))
    (hsing _ (computableInPolyTime_cekRetStep.comp hretIn)) hnil
  have h0 := ite' (binary_eq_pt hmode (const 0))
    (hsing _ (computableInPolyTime_cekEvalStep.comp htail)) h1
  exact (ite' hempty hnil h0).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_cekInit (c : ℕ) :
    ComputableInPolyTime (cekInit c) encNat encCEKState :=
  ((cons encCEKConfig).comp
    ((cekConfig_mk_pt (const 0) (const c) id' (const [])).prod (const []))).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_cekFin :
    ComputableInPolyTime cekFin encCEKState encNat := by
  have hid : ComputableInPolyTime (id : List CEKConfig → List CEKConfig)
      encCEKState (encList encCEKConfig) := of_eq fun _ ↦ rfl
  have hcfg : ComputableInPolyTime (fun s : List CEKConfig ↦ s.headD (2, 0, 0, []))
      encCEKState (encPair encNat (encPair encNat (encPair encNat (encList encCEKFrame)))) :=
    ((headD (encA := encCEKConfig) (encL := encList encCEKConfig) (2, 0, 0, [])).comp hid).of_enc_eq
      fun _ ↦ rfl
  exact ((fst _ _).comp ((snd _ _).comp (snd _ _))).comp hcfg

/-! ### Semantic equivalence between the CEK machine and `Nat.Partrec.Code.eval` -/

private theorem encodeCode_ge_four_fields (c : Nat.Partrec.Code) :
    (∀ cf cg, c = .pair cf cg →
      let e := c.encodeCode
      e ≥ 4 ∧ (e - 4) % 4 = 0 ∧
        ((e - 4) / 4).unpair = (cf.encodeCode, cg.encodeCode)) ∧
    (∀ cf cg, c = .prec cf cg →
      let e := c.encodeCode
      e ≥ 4 ∧ (e - 4) % 4 = 1 ∧
        ((e - 4) / 4).unpair = (cf.encodeCode, cg.encodeCode)) ∧
    (∀ cf cg, c = .comp cf cg →
      let e := c.encodeCode
      e ≥ 4 ∧ (e - 4) % 4 = 2 ∧
        ((e - 4) / 4).unpair = (cf.encodeCode, cg.encodeCode)) ∧
    (∀ cf, c = .rfind' cf →
      let e := c.encodeCode
      e ≥ 4 ∧ (e - 4) % 4 = 3 ∧ (e - 4) / 4 = cf.encodeCode) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro cf cg rfl
    simp only [Nat.Partrec.Code.encodeCode]
    refine ⟨by omega, by omega, ?_⟩
    have : (2 * (2 * cf.encodeCode.pair cg.encodeCode) + 4 - 4) / 4 =
        cf.encodeCode.pair cg.encodeCode := by omega
    rw [this, Nat.unpair_pair]
  · rintro cf cg rfl
    simp only [Nat.Partrec.Code.encodeCode]
    refine ⟨by omega, by omega, ?_⟩
    have : (2 * (2 * cf.encodeCode.pair cg.encodeCode) + 1 + 4 - 4) / 4 =
        cf.encodeCode.pair cg.encodeCode := by omega
    rw [this, Nat.unpair_pair]
  · rintro cf cg rfl
    simp only [Nat.Partrec.Code.encodeCode]
    refine ⟨by omega, by omega, ?_⟩
    have : (2 * (2 * cf.encodeCode.pair cg.encodeCode + 1) + 4 - 4) / 4 =
        cf.encodeCode.pair cg.encodeCode := by omega
    rw [this, Nat.unpair_pair]
  · rintro cf rfl
    simp only [Nat.Partrec.Code.encodeCode]
    exact ⟨by omega, by omega, by omega⟩

/-- Big-step semantics of a continuation stack receiving return value `v` to yield `y`. -/
private def StackEval : List CEKFrame → ℕ → ℕ → Prop
  | [], v, y => v = y
  | (tag, f1, f2, f3) :: stk, v, y =>
    if tag = 0 then
      ∃ v2 ∈ (Nat.Partrec.Code.ofNatCode f1).eval f2, StackEval stk (Nat.pair v v2) y
    else if tag = 1 then
      StackEval stk (Nat.pair f1 v) y
    else if tag = 2 then
      ∃ w ∈ (Nat.Partrec.Code.ofNatCode f1).eval v, StackEval stk w y
    else if tag = 3 then
      ∃ w ∈ (Nat.Partrec.Code.ofNatCode f1).eval (Nat.pair f2 (Nat.pair f3 v)), StackEval stk w y
    else
      (v = 0 ∧ StackEval stk f3 y) ∨
        (v ≠ 0 ∧ ∃ w ∈ (Nat.Partrec.Code.rfind' (Nat.Partrec.Code.ofNatCode f1)).eval
          (Nat.pair f2 (f3 + 1)), StackEval stk w y)

/-- Big-step semantics of a single `CEKConfig` yielding final answer `y`. -/
private def ConfigEval (cfg : CEKConfig) (y : ℕ) : Prop :=
  if cfg.1 = 0 then
    ∃ v ∈ (Nat.Partrec.Code.ofNatCode cfg.2.1).eval cfg.2.2.1, StackEval cfg.2.2.2 v y
  else if cfg.1 = 1 then
    StackEval cfg.2.2.2 cfg.2.2.1 y
  else
    cfg.1 = 2 ∧ cfg.2.2.1 = y

private theorem bodd_eq_decide_mod_two (n : ℕ) : n.bodd = decide (n % 2 = 1) := by
  have h := Nat.mod_two_of_bodd n
  cases hb : n.bodd <;> simp [hb] at h ⊢ <;> omega

private theorem ofNatCode_decode (e : ℕ) (he : 4 ≤ e) :
    let r := e - 4
    let m := r / 4
    ((r % 4 = 0 → Nat.Partrec.Code.ofNatCode e =
        .pair (Nat.Partrec.Code.ofNatCode m.unpair.1) (Nat.Partrec.Code.ofNatCode m.unpair.2)) ∧
     (r % 4 = 1 → Nat.Partrec.Code.ofNatCode e =
        .prec (Nat.Partrec.Code.ofNatCode m.unpair.1) (Nat.Partrec.Code.ofNatCode m.unpair.2)) ∧
     (r % 4 = 2 → Nat.Partrec.Code.ofNatCode e =
        .comp (Nat.Partrec.Code.ofNatCode m.unpair.1) (Nat.Partrec.Code.ofNatCode m.unpair.2)) ∧
     (r % 4 = 3 → Nat.Partrec.Code.ofNatCode e =
        .rfind' (Nat.Partrec.Code.ofNatCode m))) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' he
  have hsub : r + 4 - 4 = r := Nat.add_sub_cancel r 4
  have hdiv : r.div2.div2 = r / 4 := by
    simp only [Nat.div2_val, Nat.div_div_eq_div_mul]
  have hb0 := bodd_eq_decide_mod_two r
  have hb1 : r.div2.bodd = decide ((r / 2) % 2 = 1) := by
    rw [Nat.div2_val, bodd_eq_decide_mod_two]
  dsimp only
  rw [hsub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : r.bodd = false := by rw [hb0]; simp [show r % 2 = 0 by omega]
    have h2 : r.div2.bodd = false := by rw [hb1]; simp [show (r / 2) % 2 = 0 by omega]
    rw [Nat.Partrec.Code.ofNatCode.eq_5, h1, h2, hdiv]
  · intro h
    have h1 : r.bodd = true := by rw [hb0]; simp [show r % 2 = 1 by omega]
    have h2 : r.div2.bodd = false := by rw [hb1]; simp [show (r / 2) % 2 = 0 by omega]
    rw [Nat.Partrec.Code.ofNatCode.eq_5, h1, h2, hdiv]
  · intro h
    have h1 : r.bodd = false := by rw [hb0]; simp [show r % 2 = 0 by omega]
    have h2 : r.div2.bodd = true := by rw [hb1]; simp [show (r / 2) % 2 = 1 by omega]
    rw [Nat.Partrec.Code.ofNatCode.eq_5, h1, h2, hdiv]
  · intro h
    have h1 : r.bodd = true := by rw [hb0]; simp [show r % 2 = 1 by omega]
    have h2 : r.div2.bodd = true := by rw [hb1]; simp [show (r / 2) % 2 = 1 by omega]
    rw [Nat.Partrec.Code.ofNatCode.eq_5, h1, h2, hdiv]

private theorem mem_eval_rfind'_iff (cf : Nat.Partrec.Code) (a m w : ℕ) :
    w ∈ (Nat.Partrec.Code.rfind' cf).eval (Nat.pair a m) ↔
      ∃ t : ℕ, t + m = w ∧
        (0 ∈ cf.eval (Nat.pair a (t + m))) ∧
        ∀ j < t, ∃ u, u ≠ 0 ∧ u ∈ cf.eval (Nat.pair a (j + m)) := by
  let p : ℕ →. Bool := fun n ↦ (fun v : ℕ ↦ decide (v = 0)) <$> cf.eval (Nat.pair a (n + m))
  have hdef : (Nat.Partrec.Code.rfind' cf).eval (Nat.pair a m) = (Nat.rfind p).map (· + m) := by
    simp [Nat.Partrec.Code.eval, Nat.unpaired, p]
  rw [hdef, Part.mem_map_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have htr := Nat.mem_rfind.mp ht
    refine ⟨t, rfl, ?_, fun j hj ↦ ?_⟩
    · obtain ⟨v, hv, hv0⟩ := (Part.mem_map_iff _).mp htr.1
      have : v = 0 := of_decide_eq_true (by simpa using hv0)
      rwa [this] at hv
    · obtain ⟨v, hv, hv0⟩ := (Part.mem_map_iff _).mp (htr.2 hj)
      exact ⟨v, fun h0 ↦ by simp [h0] at hv0, hv⟩
  · rintro ⟨t, rfl, ht0, hlt⟩
    refine ⟨t, Nat.mem_rfind.mpr ⟨(Part.mem_map_iff _).mpr ⟨0, ht0, by simp⟩, fun {j} hj ↦ ?_⟩, rfl⟩
    obtain ⟨u, hu0, hu⟩ := hlt j hj
    exact (Part.mem_map_iff _).mpr ⟨u, hu, by simp [hu0]⟩

private theorem mem_eval_pair_of_mem {cf cg : Nat.Partrec.Code} {val v1 v2 : ℕ}
    (hv1 : v1 ∈ cf.eval val) (hv2 : v2 ∈ cg.eval val) :
    Nat.pair v1 v2 ∈ (Nat.Partrec.Code.pair cf cg).eval val := by
  rw [Nat.Partrec.Code.eval]
  change Nat.pair v1 v2 ∈ (Nat.pair <$> cf.eval val).bind fun f ↦ f <$> cg.eval val
  exact Part.mem_bind_iff.mpr
    ⟨Nat.pair v1, (Part.mem_map_iff _).mpr ⟨v1, hv1, rfl⟩,
      (Part.mem_map_iff _).mpr ⟨v2, hv2, rfl⟩⟩

/-- Backward soundness of `cekEvalStep`. -/
private theorem configEval_of_cekEvalStep {code val : ℕ} {stk : List CEKFrame} {y : ℕ}
    (h : ConfigEval (cekEvalStep code val stk) y) :
    ConfigEval (0, code, val, stk) y := by
  simp only [ConfigEval, ↓reduceIte]
  unfold cekEvalStep at h
  by_cases h0 : code = 0
  · subst h0
    simp only [decide_true, ↓reduceIte, ConfigEval, Nat.one_ne_zero] at h
    refine ⟨0, ?_, h⟩
    rw [Nat.Partrec.Code.ofNatCode]
    change 0 ∈ (Nat.Partrec.Code.const 0).eval val
    rw [Nat.Partrec.Code.eval_const]
    exact Part.mem_some 0
  by_cases h1 : code = 1
  · subst h1
    simp only [decide_true, ↓reduceIte, ConfigEval] at h
    exact ⟨val + 1, by simp [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.eval], h⟩
  by_cases h2 : code = 2
  · subst h2
    simp only [decide_true, ↓reduceIte, ConfigEval] at h
    exact ⟨val.unpair.1, by simp [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.eval], h⟩
  by_cases h3 : code = 3
  · subst h3
    simp only [decide_true, ↓reduceIte, ConfigEval] at h
    exact ⟨val.unpair.2, by simp [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.eval], h⟩
  have hge : 4 ≤ code := by omega
  simp only [h0, h1, h2, h3, decide_false, Bool.false_eq_true, ↓reduceIte] at h
  unfold cekEvalCompound at h
  obtain ⟨hd0, hd1, hd2, hd3⟩ := ofNatCode_decode code hge
  by_cases ht0 : (code - 4) % 4 = 0
  · simp only [ht0, decide_true, ↓reduceIte, ConfigEval, StackEval] at h
    obtain ⟨v1, hv1, v2, hv2, hstk⟩ := h
    rw [hd0 ht0]
    exact ⟨Nat.pair v1 v2, mem_eval_pair_of_mem hv1 hv2, hstk⟩
  by_cases ht1 : (code - 4) % 4 = 1
  · simp only [ht1, decide_true, ↓reduceIte] at h
    rw [hd1 ht1]
    by_cases hk : val.unpair.2 = 0
    · simp only [hk, decide_true, ↓reduceIte, ConfigEval] at h
      obtain ⟨v, hv, hstk⟩ := h
      refine ⟨v, ?_, hstk⟩
      conv_lhs => rw [← Nat.pair_unpair val, hk]
      simpa [Nat.Partrec.Code.eval_prec_zero] using hv
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, ConfigEval, StackEval,
        Nat.reduceEqDiff] at h
      obtain ⟨ih, hih, w, hw, hstk⟩ := h
      rw [hd1 ht1] at hih
      obtain ⟨k', hk'⟩ : ∃ k', val.unpair.2 = k' + 1 := ⟨val.unpair.2 - 1, by omega⟩
      have hsub : val.unpair.2 - 1 = k' := by omega
      rw [hsub] at hih hw
      refine ⟨w, ?_, hstk⟩
      conv_lhs => rw [← Nat.pair_unpair val, hk']
      rw [Nat.Partrec.Code.eval_prec_succ]
      exact Part.mem_bind_iff.mpr ⟨ih, hih, hw⟩
  by_cases ht2 : (code - 4) % 4 = 2
  · simp only [ht2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      ConfigEval, StackEval, Nat.reduceEqDiff] at h
    obtain ⟨v, hv, w, hw, hstk⟩ := h
    rw [hd2 ht2, Nat.Partrec.Code.eval]
    exact ⟨w, Part.mem_bind_iff.mpr ⟨v, hv, hw⟩, hstk⟩
  · have ht3 : (code - 4) % 4 = 3 := by omega
    simp only [ht0, ht1, ht2, decide_false, Bool.false_eq_true, ↓reduceIte, ConfigEval,
      StackEval, Nat.reduceEqDiff] at h
    obtain ⟨v, hv, hcases⟩ := h
    rw [hd3 ht3]
    rcases hcases with ⟨rfl, hstk⟩ | ⟨hvne, w, hw, hstk⟩
    · refine ⟨val.unpair.2, ?_, hstk⟩
      conv_lhs => rw [← Nat.pair_unpair val]
      rw [mem_eval_rfind'_iff]
      exact ⟨0, by omega, by simpa using hv, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
    · refine ⟨w, ?_, hstk⟩
      conv_lhs => rw [← Nat.pair_unpair val]
      rw [mem_eval_rfind'_iff] at hw ⊢
      obtain ⟨t, rfl, ht0, hlt⟩ := hw
      refine ⟨t + 1, by omega, ?_, fun j hj ↦ ?_⟩
      · simpa [Nat.add_assoc, Nat.add_comm 1 val.unpair.2] using ht0
      · cases j with
        | zero => exact ⟨v, hvne, by simpa using hv⟩
        | succ j' =>
          have hjj := hlt j' (by omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 val.unpair.2] using hjj

/-- Backward soundness of `cekRetStep`. -/
private theorem configEval_of_cekRetStep {val : ℕ} {stk : List CEKFrame} {y : ℕ}
    (h : ConfigEval (cekRetStep val stk) y) :
    ConfigEval (1, 0, val, stk) y := by
  simp only [ConfigEval, Nat.one_ne_zero, ↓reduceIte]
  unfold cekRetStep at h
  cases stk with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, ConfigEval, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, true_and] at h
    exact h
  | cons fr rest =>
    rcases fr with ⟨tag, f1, f2, f3⟩
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons] at h
    unfold cekRetBranch at h
    simp only [StackEval]
    by_cases ht0 : tag = 0
    · simp only [ht0, decide_true, ↓reduceIte, ConfigEval, StackEval, Nat.one_ne_zero] at h ⊢
      exact h
    by_cases ht1 : tag = 1
    · simp only [ht1, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, ConfigEval,
        Nat.one_ne_zero] at h ⊢
      exact h
    by_cases ht2 : tag = 2
    · simp only [ht2, decide_true, ↓reduceIte, ConfigEval] at h ⊢
      exact h
    by_cases ht3 : tag = 3
    · simp only [ht3, decide_true, ↓reduceIte, ConfigEval] at h ⊢
      exact h
    · simp only [ht0, ht1, ht2, ht3, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hv0 : val = 0
      · simp only [hv0, decide_true, ↓reduceIte, ConfigEval, Nat.one_ne_zero] at h
        exact Or.inl ⟨hv0, h⟩
      · simp only [hv0, decide_false, Bool.false_eq_true, ↓reduceIte, ConfigEval, StackEval,
          Nat.reduceEqDiff] at h
        obtain ⟨v', hv', hcases⟩ := h
        refine Or.inr ⟨hv0, ?_⟩
        rcases hcases with ⟨rfl, hstk⟩ | ⟨hv'ne, w, hw, hstk⟩
        · refine ⟨f3 + 1, ?_, hstk⟩
          rw [mem_eval_rfind'_iff]
          exact ⟨0, by omega, by simpa using hv', fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
        · refine ⟨w, ?_, hstk⟩
          rw [mem_eval_rfind'_iff] at hw ⊢
          obtain ⟨t, rfl, ht0, hlt⟩ := hw
          refine ⟨t + 1, by omega, ?_, fun j hj ↦ ?_⟩
          · simpa [Nat.add_assoc, Nat.add_comm 1 (f3 + 1)] using ht0
          · cases j with
            | zero => exact ⟨v', hv'ne, by simpa using hv'⟩
            | succ j' =>
              have hjj := hlt j' (by omega)
              simpa [Nat.add_assoc, Nat.add_comm 1 (f3 + 1)] using hjj

/-- Backward soundness of one `cekStep` transition on singleton states. -/
private theorem configEval_of_cekStep {cfg cfg' : CEKConfig} {y : ℕ}
    (hstep : cekStep [cfg] = [cfg']) (heval : ConfigEval cfg' y) :
    ConfigEval cfg y := by
  unfold cekStep at hstep
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons] at hstep
  by_cases hm0 : cfg.1 = 0
  · simp only [hm0, decide_true, ↓reduceIte, List.cons.injEq, and_true] at hstep
    subst hstep
    rcases cfg with ⟨m, c, v, stk⟩
    simp only at hm0
    subst hm0
    exact configEval_of_cekEvalStep heval
  · by_cases hm1 : cfg.1 = 1
    · simp only [hm1, Nat.one_ne_zero, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        List.cons.injEq, and_true] at hstep
      subst hstep
      rcases cfg with ⟨m, c, v, stk⟩
      simp only at hm1
      subst hm1
      simpa [ConfigEval] using configEval_of_cekRetStep heval
    · simp [hm0, hm1] at hstep

private theorem cekStep_compose {s₀ s₁ s₂ : List CEKConfig} {t₁ t₂ : ℕ}
    (h1 : cekStep^[t₁] s₀ = s₁) (hne1 : ∀ i ≤ t₁, cekStep^[i] s₀ ≠ [])
    (h2 : cekStep^[t₂] s₁ = s₂) (hne2 : ∀ i ≤ t₂, cekStep^[i] s₁ ≠ []) :
    ∃ t, cekStep^[t] s₀ = s₂ ∧ ∀ i ≤ t, cekStep^[i] s₀ ≠ [] := by
  refine ⟨t₁ + t₂, ?_, fun i hi ↦ ?_⟩
  · rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]
  · by_cases hi1 : i ≤ t₁
    · exact hne1 i hi1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show t₁ ≤ i by omega)
      rw [Nat.add_comm, Function.iterate_add_apply, h1]
      exact hne2 j (by omega)

private theorem cekStep_one {cfg : CEKConfig} {s₁ : List CEKConfig}
    (hs : cekStep [cfg] = s₁) (hsne : s₁ ≠ []) :
    ∃ t, cekStep^[t] [cfg] = s₁ ∧ ∀ i ≤ t, cekStep^[i] [cfg] ≠ [] := by
  refine ⟨1, by simpa using hs, fun i hi ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
  · simp
  · simpa [hs] using hsne

/-- Forward completeness: if `y ∈ c.evaln k n`, then `cekStep` transitions `[(0, c.encodeCode, n,
stk)]` to `[(1, 0, y, stk)]` in finitely many steps without ever hitting `[]`. -/
private theorem cekStep_complete_evaln (k : ℕ) :
    ∀ (c : Nat.Partrec.Code) (n y : ℕ) (stk : List CEKFrame),
      y ∈ c.evaln k n →
      ∃ t : ℕ, cekStep^[t] [(0, c.encodeCode, n, stk)] = [(1, 0, y, stk)] ∧
        ∀ i ≤ t, cekStep^[i] [(0, c.encodeCode, n, stk)] ≠ [] := by
  induction k with
  | zero =>
    intro c n y stk h
    simp [Nat.Partrec.Code.evaln] at h
  | succ k ihK =>
    intro c
    induction c with
    | zero =>
      intro n y stk h
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.guard_eq_some',
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, -, rfl⟩ := h
      exact cekStep_one (by simp [cekStep, cekEvalStep, Nat.Partrec.Code.encodeCode]) (by simp)
    | succ =>
      intro n y stk h
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.guard_eq_some',
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, -, rfl⟩ := h
      exact cekStep_one (by simp [cekStep, cekEvalStep, Nat.Partrec.Code.encodeCode]) (by simp)
    | left =>
      intro n y stk h
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.guard_eq_some',
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, -, rfl⟩ := h
      exact cekStep_one (by simp [cekStep, cekEvalStep, Nat.Partrec.Code.encodeCode]) (by simp)
    | right =>
      intro n y stk h
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.guard_eq_some',
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, -, rfl⟩ := h
      exact cekStep_one (by simp [cekStep, cekEvalStep, Nat.Partrec.Code.encodeCode]) (by simp)
    | pair cf cg ihf ihg =>
      intro n y stk h
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, -, hseq⟩ := h
      have hseq' : ∃ v1, cf.evaln (k + 1) n = some v1 ∧
          ∃ v2, cg.evaln (k + 1) n = some v2 ∧ Nat.pair v1 v2 = y := by
        cases h1 : cf.evaln (k + 1) n with
        | none => simp [h1, Seq.seq] at hseq
        | some v1 =>
          cases h2 : cg.evaln (k + 1) n with
          | none => simp [h1, h2, Seq.seq] at hseq
          | some v2 =>
            simp only [h1, h2, Seq.seq, Option.map_eq_map, Option.map_some, Option.bind_some,
              Option.some.injEq] at hseq
            exact ⟨v1, rfl, v2, rfl, hseq⟩
      obtain ⟨v1, hv1, v2, hv2, rfl⟩ := hseq'
      obtain ⟨hge, hmod, hunp⟩ := (encodeCode_ge_four_fields (.pair cf cg)).1 cf cg rfl
      have hs0 : cekStep [(0, (Nat.Partrec.Code.pair cf cg).encodeCode, n, stk)] =
          [(0, cf.encodeCode, n, (0, cg.encodeCode, n, 0) :: stk)] := by
        have hne0 : (Nat.Partrec.Code.pair cf cg).encodeCode ≠ 0 := by omega
        have hne1 : (Nat.Partrec.Code.pair cf cg).encodeCode ≠ 1 := by omega
        have hne2 : (Nat.Partrec.Code.pair cf cg).encodeCode ≠ 2 := by omega
        have hne3 : (Nat.Partrec.Code.pair cf cg).encodeCode ≠ 3 := by omega
        simp [cekStep, cekEvalStep, cekEvalCompound, hne0, hne1, hne2, hne3, hmod, hunp]
      obtain ⟨t0, ht0, hn0⟩ := cekStep_one hs0 (by simp)
      obtain ⟨t1, ht1, hn1⟩ := ihf n v1 ((0, cg.encodeCode, n, 0) :: stk) hv1
      obtain ⟨t2, ht2, hn2⟩ := cekStep_one
        (by simp [cekStep, cekRetStep, cekRetBranch] :
          cekStep [(1, 0, v1, (0, cg.encodeCode, n, 0) :: stk)] =
            [(0, cg.encodeCode, n, (1, v1, 0, 0) :: stk)]) (by simp)
      obtain ⟨t3, ht3, hn3⟩ := ihg n v2 ((1, v1, 0, 0) :: stk) hv2
      obtain ⟨t4, ht4, hn4⟩ := cekStep_one
        (by simp [cekStep, cekRetStep, cekRetBranch] :
          cekStep [(1, 0, v2, (1, v1, 0, 0) :: stk)] = [(1, 0, Nat.pair v1 v2, stk)]) (by simp)
      obtain ⟨ta, hta, hna⟩ := cekStep_compose ht0 hn0 ht1 hn1
      obtain ⟨tb, htb, hnb⟩ := cekStep_compose hta hna ht2 hn2
      obtain ⟨tc, htc, hnc⟩ := cekStep_compose htb hnb ht3 hn3
      exact cekStep_compose htc hnc ht4 hn4
    | comp cf cg ihf ihg =>
      intro n y stk h
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, -, v, hv, hw⟩ := h
      obtain ⟨hge, hmod, hunp⟩ := (encodeCode_ge_four_fields (.comp cf cg)).2.2.1 cf cg rfl
      have hs0 : cekStep [(0, (Nat.Partrec.Code.comp cf cg).encodeCode, n, stk)] =
          [(0, cg.encodeCode, n, (2, cf.encodeCode, 0, 0) :: stk)] := by
        have hne0 : (Nat.Partrec.Code.comp cf cg).encodeCode ≠ 0 := by omega
        have hne1 : (Nat.Partrec.Code.comp cf cg).encodeCode ≠ 1 := by omega
        have hne2 : (Nat.Partrec.Code.comp cf cg).encodeCode ≠ 2 := by omega
        have hne3 : (Nat.Partrec.Code.comp cf cg).encodeCode ≠ 3 := by omega
        simp [cekStep, cekEvalStep, cekEvalCompound, hne0, hne1, hne2, hne3, hmod, hunp]
      obtain ⟨t0, ht0, hn0⟩ := cekStep_one hs0 (by simp)
      obtain ⟨t1, ht1, hn1⟩ := ihg n v ((2, cf.encodeCode, 0, 0) :: stk) hv
      obtain ⟨t2, ht2, hn2⟩ := cekStep_one
        (by simp [cekStep, cekRetStep, cekRetBranch] :
          cekStep [(1, 0, v, (2, cf.encodeCode, 0, 0) :: stk)] = [(0, cf.encodeCode, v, stk)])
        (by simp)
      obtain ⟨t3, ht3, hn3⟩ := ihf v y stk hw
      obtain ⟨ta, hta, hna⟩ := cekStep_compose ht0 hn0 ht1 hn1
      obtain ⟨tb, htb, hnb⟩ := cekStep_compose hta hna ht2 hn2
      exact cekStep_compose htb hnb ht3 hn3
    | prec cf cg ihf ihg =>
      intro n y stk h
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, -, hbody⟩ := h
      rw [Nat.unpaired] at hbody
      obtain ⟨hge, hmod, hunp⟩ := (encodeCode_ge_four_fields (.prec cf cg)).2.1 cf cg rfl
      have hne0 : (Nat.Partrec.Code.prec cf cg).encodeCode ≠ 0 := by omega
      have hne1 : (Nat.Partrec.Code.prec cf cg).encodeCode ≠ 1 := by omega
      have hne2 : (Nat.Partrec.Code.prec cf cg).encodeCode ≠ 2 := by omega
      have hne3 : (Nat.Partrec.Code.prec cf cg).encodeCode ≠ 3 := by omega
      cases hm : n.unpair.2 with
      | zero =>
        rw [hm] at hbody
        have hs0 : cekStep [(0, (Nat.Partrec.Code.prec cf cg).encodeCode, n, stk)] =
            [(0, cf.encodeCode, n.unpair.1, stk)] := by
          simp [cekStep, cekEvalStep, cekEvalCompound, hne0, hne1, hne2, hne3, hmod, hunp, hm]
        obtain ⟨t0, ht0, hn0⟩ := cekStep_one hs0 (by simp)
        obtain ⟨t1, ht1, hn1⟩ := ihf n.unpair.1 y stk hbody
        exact cekStep_compose ht0 hn0 ht1 hn1
      | succ m =>
        rw [hm] at hbody
        simp only [Option.bind_eq_some_iff] at hbody
        obtain ⟨ihVal, hihVal, hy⟩ := hbody
        have hs0 : cekStep [(0, (Nat.Partrec.Code.prec cf cg).encodeCode, n, stk)] =
            [(0, (Nat.Partrec.Code.prec cf cg).encodeCode, Nat.pair n.unpair.1 m,
              (3, cg.encodeCode, n.unpair.1, m) :: stk)] := by
          simp [cekStep, cekEvalStep, cekEvalCompound, hne0, hne1, hne2, hne3, hmod, hunp, hm]
        obtain ⟨t0, ht0, hn0⟩ := cekStep_one hs0 (by simp)
        obtain ⟨t1, ht1, hn1⟩ := ihK (.prec cf cg) (Nat.pair n.unpair.1 m) ihVal
          ((3, cg.encodeCode, n.unpair.1, m) :: stk) hihVal
        obtain ⟨t2, ht2, hn2⟩ := cekStep_one
          (by simp [cekStep, cekRetStep, cekRetBranch] :
            cekStep [(1, 0, ihVal, (3, cg.encodeCode, n.unpair.1, m) :: stk)] =
              [(0, cg.encodeCode, Nat.pair n.unpair.1 (Nat.pair m ihVal), stk)]) (by simp)
        obtain ⟨t3, ht3, hn3⟩ := ihg (Nat.pair n.unpair.1 (Nat.pair m ihVal)) y stk hy
        obtain ⟨ta, hta, hna⟩ := cekStep_compose ht0 hn0 ht1 hn1
        obtain ⟨tb, htb, hnb⟩ := cekStep_compose hta hna ht2 hn2
        exact cekStep_compose htb hnb ht3 hn3
    | rfind' cf ihf =>
      intro n y stk h
      simp only [Nat.Partrec.Code.evaln, Option.mem_def, bind, Nat.unpaired,
        Option.bind_eq_some_iff] at h
      obtain ⟨_, -, v, hv, hbody⟩ := h
      obtain ⟨hge, hmod, hdiv⟩ := (encodeCode_ge_four_fields (.rfind' cf)).2.2.2 cf rfl
      have hne0 : (Nat.Partrec.Code.rfind' cf).encodeCode ≠ 0 := by omega
      have hne1 : (Nat.Partrec.Code.rfind' cf).encodeCode ≠ 1 := by omega
      have hne2 : (Nat.Partrec.Code.rfind' cf).encodeCode ≠ 2 := by omega
      have hne3 : (Nat.Partrec.Code.rfind' cf).encodeCode ≠ 3 := by omega
      have hs0 : cekStep [(0, (Nat.Partrec.Code.rfind' cf).encodeCode, n, stk)] =
          [(0, cf.encodeCode, Nat.pair n.unpair.1 n.unpair.2,
            (4, cf.encodeCode, n.unpair.1, n.unpair.2) :: stk)] := by
        simp [cekStep, cekEvalStep, cekEvalCompound, hne0, hne1, hne2, hne3, hmod, hdiv]
      obtain ⟨t0, ht0, hn0⟩ := cekStep_one hs0 (by simp)
      obtain ⟨t1, ht1, hn1⟩ := ihf (Nat.pair n.unpair.1 n.unpair.2) v
        ((4, cf.encodeCode, n.unpair.1, n.unpair.2) :: stk) hv
      cases v with
      | zero =>
        simp only [↓reduceIte, Option.pure_def, Option.some.injEq] at hbody
        subst hbody
        obtain ⟨t2, ht2, hn2⟩ := cekStep_one
          (by simp [cekStep, cekRetStep, cekRetBranch] :
            cekStep [(1, 0, 0, (4, cf.encodeCode, n.unpair.1, n.unpair.2) :: stk)] =
              [(1, 0, n.unpair.2, stk)]) (by simp)
        obtain ⟨ta, hta, hna⟩ := cekStep_compose ht0 hn0 ht1 hn1
        exact cekStep_compose hta hna ht2 hn2
      | succ v' =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte] at hbody
        obtain ⟨t2, ht2, hn2⟩ := cekStep_one
          (by simp [cekStep, cekRetStep, cekRetBranch] :
            cekStep [(1, 0, v' + 1, (4, cf.encodeCode, n.unpair.1, n.unpair.2) :: stk)] =
              [(0, cf.encodeCode, Nat.pair n.unpair.1 (n.unpair.2 + 1),
                (4, cf.encodeCode, n.unpair.1, n.unpair.2 + 1) :: stk)]) (by simp)
        obtain ⟨t3, ht3, hn3⟩ := ihK (.rfind' cf) (Nat.pair n.unpair.1 (n.unpair.2 + 1)) y stk hbody
        have hsNext : cekStep [(0, (Nat.Partrec.Code.rfind' cf).encodeCode,
            Nat.pair n.unpair.1 (n.unpair.2 + 1), stk)] =
            [(0, cf.encodeCode, Nat.pair n.unpair.1 (n.unpair.2 + 1),
              (4, cf.encodeCode, n.unpair.1, n.unpair.2 + 1) :: stk)] := by
          simp [cekStep, cekEvalStep, cekEvalCompound, hne0, hne1, hne2, hne3, hmod, hdiv]
        cases t3 with
        | zero => simp at ht3
        | succ t3' =>
          rw [Function.iterate_succ_apply, hsNext] at ht3
          have hn3' : ∀ i ≤ t3', cekStep^[i]
              [(0, cf.encodeCode, Nat.pair n.unpair.1 (n.unpair.2 + 1),
                (4, cf.encodeCode, n.unpair.1, n.unpair.2 + 1) :: stk)] ≠ [] := fun i hi ↦ by
            have := hn3 (i + 1) (by omega)
            rwa [Function.iterate_succ_apply, hsNext] at this
          obtain ⟨ta, hta, hna⟩ := cekStep_compose ht0 hn0 ht1 hn1
          obtain ⟨tb, htb, hnb⟩ := cekStep_compose hta hna ht2 hn2
          exact cekStep_compose htb hnb ht3 hn3'

private theorem encCEKState_eq_nil_iff (s : List CEKConfig) : encCEKState s = [] ↔ s = [] := by
  cases s with
  | nil => simp [encCEKState]
  | cons a l =>
    simp only [encCEKState, encList_cons, List.append_eq_nil_iff, reduceCtorEq, iff_false, not_and]
    intro h
    have hlen : (frame (encCEKConfig a)).length = 0 := by simp [h]
    rw [length_frame] at hlen
    omega

private theorem le_foldr_max {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact (ih hx').trans (le_max_right _ _)

private theorem cek_not_nil_of_not_dom (c : Nat.Partrec.Code) (n : ℕ)
    (hNotDom : ¬(c.eval n).Dom) (i : ℕ) :
    encCEKState (cekStep^[i + 1] (cekInit c.encodeCode n)) ≠ [] := by
  intro hi
  have hnil : cekStep^[i + 1] (cekInit c.encodeCode n) = [] := (encCEKState_eq_nil_iff _).mp hi
  have hex : ∃ r, cekStep^[r] (cekInit c.encodeCode n) = [] := ⟨i + 1, hnil⟩
  classical
  let r := Nat.find hex
  have hr : cekStep^[r] (cekInit c.encodeCode n) = [] := Nat.find_spec hex
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    simp [hr0, cekInit] at hr
  obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hsing : ∀ j ≤ r', ∃ cfg, cekStep^[j] (cekInit c.encodeCode n) = [cfg] := by
    intro j hj
    induction j with
    | zero => exact ⟨(0, c.encodeCode, n, []), rfl⟩
    | succ j ih =>
      obtain ⟨cfg, hcfg⟩ := ih (by omega)
      have hstep_ne : cekStep [cfg] ≠ [] := by
        have hiter : cekStep [cfg] = cekStep^[j + 1] (cekInit c.encodeCode n) := by
          rw [Function.iterate_succ_apply', hcfg]
        rw [hiter]
        exact Nat.find_min hex (by omega)
      unfold cekStep at hstep_ne
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons] at hstep_ne
      by_cases hm0 : cfg.1 = 0
      · exact ⟨cekEvalStep cfg.2.1 cfg.2.2.1 cfg.2.2.2,
          by rw [Function.iterate_succ_apply', hcfg]; simp [cekStep, hm0]⟩
      · by_cases hm1 : cfg.1 = 1
        · exact ⟨cekRetStep cfg.2.2.1 cfg.2.2.2,
            by rw [Function.iterate_succ_apply', hcfg]; simp [cekStep, hm1]⟩
        · simp [hm0, hm1] at hstep_ne
  obtain ⟨cfgLast, hcfgLast⟩ := hsing r' le_rfl
  have hlast_nil : cekStep [cfgLast] = [] := by
    have hiter : cekStep [cfgLast] = cekStep^[r' + 1] (cekInit c.encodeCode n) := by
      rw [Function.iterate_succ_apply', hcfgLast]
    rw [hiter, ← hr', hr]
  have hmode_le : ∀ j ≤ r', ∀ cfg, cekStep^[j] (cekInit c.encodeCode n) = [cfg] → cfg.1 ≤ 2 := by
    intro j hj
    induction j with
    | zero =>
      intro cfg hcfg
      simp only [Function.iterate_zero, id_eq, cekInit, List.cons.injEq, and_true] at hcfg
      subst hcfg
      omega
    | succ j ih =>
      intro cfg hcfg
      obtain ⟨cfgPrev, hcfgPrev⟩ := hsing j (by omega)
      rw [Function.iterate_succ_apply', hcfgPrev] at hcfg
      unfold cekStep at hcfg
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons] at hcfg
      by_cases hm0 : cfgPrev.1 = 0
      · simp only [hm0, decide_true, ↓reduceIte, List.cons.injEq, and_true] at hcfg
        subst hcfg
        unfold cekEvalStep cekEvalCompound
        split_ifs <;> simp
      · by_cases hm1 : cfgPrev.1 = 1
        · simp only [hm1, Nat.one_ne_zero, decide_false, decide_true, Bool.false_eq_true,
            ↓reduceIte, List.cons.injEq, and_true] at hcfg
          subst hcfg
          unfold cekRetStep cekRetBranch
          split_ifs <;> simp
        · simp [hm0, hm1] at hcfg
  have hmle := hmode_le r' le_rfl cfgLast hcfgLast
  have hm2 : cfgLast.1 = 2 := by
    unfold cekStep at hlast_nil
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons] at hlast_nil
    by_cases hm0 : cfgLast.1 = 0
    · simp [hm0] at hlast_nil
    · by_cases hm1 : cfgLast.1 = 1
      · simp [hm1] at hlast_nil
      · omega
  have hback : ∀ d ≤ r', ∀ cfg, cekStep^[r' - d] (cekInit c.encodeCode n) = [cfg] →
      ConfigEval cfg cfgLast.2.2.1 := by
    intro d hd
    induction d with
    | zero =>
      intro cfg hcfg
      simp only [Nat.sub_zero] at hcfg
      rw [hcfgLast] at hcfg
      obtain rfl : cfgLast = cfg := (List.cons.inj hcfg).1
      simp [ConfigEval, hm2]
    | succ d ih =>
      intro cfg hcfg
      have hlt : r' - (d + 1) + 1 = r' - d := by omega
      obtain ⟨cfgNext, hcfgNext⟩ := hsing (r' - d) (by omega)
      have hstepEq : cekStep [cfg] = [cfgNext] := by
        have hiter : cekStep [cfg] = cekStep^[r' - (d + 1) + 1] (cekInit c.encodeCode n) := by
          rw [Function.iterate_succ_apply', hcfg]
        rw [hiter, hlt, hcfgNext]
      exact configEval_of_cekStep hstepEq (ih (by omega) cfgNext hcfgNext)
  have hinitEval := hback r' le_rfl (0, c.encodeCode, n, []) (by simp [cekInit])
  have hdec : Nat.Partrec.Code.ofNatCode c.encodeCode = c := by
    rw [← Nat.Partrec.Code.ofNatCode_eq, ← Nat.Partrec.Code.encodeCode_eq]
    exact Denumerable.ofNat_encode c
  simp only [ConfigEval, ↓reduceIte, hdec, StackEval] at hinitEval
  obtain ⟨v, hv, _⟩ := hinitEval
  exact hNotDom (Part.dom_iff_mem.mpr ⟨v, hv⟩)

/-- Every partial recursive code `c : Nat.Partrec.Code` composed with a polynomial-time input map
`arg : α → ℕ` is computed by a finite-state binary `MultiTapeTM`: it halts on `encIn a` with output
`encNat y` iff `y ∈ c.eval (arg a)`, and diverges iff `¬(c.eval (arg a)).Dom`. -/
theorem exists_multiTapeTM_of_code_comp {α : Type} {encIn : α ↪ List Bool}
    {arg : α → ℕ} (harg : ComputableInPolyTime arg encIn encNat) (c : Nat.Partrec.Code) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
      (∀ a y, y ∈ c.eval (arg a) → tm.Computes (encIn a) (encNat y)) ∧
      (∀ a, tm.Halts (encIn a) ↔ (c.eval (arg a)).Dom) := by
  have hinit : ComputableInPolyTime (fun a ↦ cekInit c.encodeCode (arg a)) encIn encCEKState :=
    (computableInPolyTime_cekInit c.encodeCode).comp harg
  obtain ⟨k, State, hFin, tm, _, _, hterm, hdiv⟩ :=
    exists_partial_iterateWhile hinit computableInPolyTime_cekStep computableInPolyTime_cekFin
  have hcomp : ∀ a y, y ∈ c.eval (arg a) → tm.Computes (encIn a) (encNat y) := by
    intro a y hy
    obtain ⟨fuel, hfuel⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    obtain ⟨t, ht, hne⟩ := cekStep_complete_evaln fuel c (arg a) y [] hfuel
    have ht1 : cekStep^[t + 1] (cekInit c.encodeCode (arg a)) = [(2, 0, y, [])] := by
      rw [Function.iterate_succ_apply', cekInit, ht]
      simp [cekStep, cekRetStep]
    have ht2 : cekStep^[t + 2] (cekInit c.encodeCode (arg a)) = [] := by
      rw [Function.iterate_succ_apply', ht1]
      simp [cekStep]
    let lens := (List.range (t + 2)).map fun j ↦
      (encCEKState (cekStep^[j] (cekInit c.encodeCode (arg a)))).length
    let l := lens.foldr max 0
    have hl : ∀ i ≤ t + 1,
        (encCEKState (cekStep^[i] (cekInit c.encodeCode (arg a)))).length ≤ l := fun i hi ↦
      le_foldr_max (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
    have hne' : ∀ i < t + 1,
        encCEKState (cekStep^[i + 1] (cekInit c.encodeCode (arg a))) ≠ [] := by
      intro i hi
      rw [ne_eq, encCEKState_eq_nil_iff]
      by_cases hle : i + 1 ≤ t
      · exact hne (i + 1) hle
      · have heq : i + 1 = t + 1 := by omega
        rw [heq, ht1]
        simp
    have hnil' : encCEKState (cekStep^[t + 1 + 1] (cekInit c.encodeCode (arg a))) = [] :=
      (encCEKState_eq_nil_iff _).mpr ht2
    have hrun := (hterm a (t + 1) l hl hne' hnil').1
    simpa [ht1, cekFin] using hrun
  refine ⟨k, State, hFin, tm, hcomp, fun a ↦ ⟨fun hHalts ↦ ?_, fun hDom ↦
    (hcomp a (Part.get (c.eval (arg a)) hDom) (Part.get_mem hDom)).halts⟩⟩
  by_contra hNotDom
  exact hdiv a (cek_not_nil_of_not_dom c (arg a) hNotDom) hHalts

/-- Every partial recursive code `c : Nat.Partrec.Code` is computed by a finite-state binary
`MultiTapeTM`: it halts on `encNat n` with output `encNat y` iff `y ∈ c.eval n`, and diverges
iff `¬(c.eval n).Dom`. -/
theorem exists_multiTapeTM_of_code (c : Nat.Partrec.Code) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
      (∀ n y, y ∈ c.eval n → tm.Computes (encNat n) (encNat y)) ∧
      (∀ n, tm.Halts (encNat n) ↔ (c.eval n).Dom) :=
  exists_multiTapeTM_of_code_comp (id' (encIn := encNat)) c

/-- Every recursively enumerable predicate `P : ℕ × ℕ → Prop` (`REPred P`) reduces in polynomial
time (with input encoding `encPair encUnary encNat`) to `emptyHaltingProblem`. -/
theorem exists_polyTime_reduction_emptyHaltingProblem_of_rePred {P : ℕ × ℕ → Prop}
    (hP : REPred P) :
    ∃ f : ℕ × ℕ → List Bool,
      ComputableInPolyTime f (encPair encUnary encNat) encBits ∧
      ∀ p, f p ∈ emptyHaltingProblem ↔ P p := by
  obtain ⟨c, hc⟩ := rePred_iff_exists_code.mp hP
  have harg : ComputableInPolyTime (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2)
      (encPair encUnary encNat) encNat :=
    binary_pair' (unary_to_binary.comp (fst encUnary encNat)) (snd encUnary encNat)
  obtain ⟨k, State, hFin, tm, _, hHalts⟩ := exists_multiTapeTM_of_code_comp harg c
  have : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d : Desc := desc eS eBit tm
  let f : ℕ × ℕ → List Bool := fun p ↦ eDesc (hardwire d (encPair encUnary encNat p))
  have hf_pt : ComputableInPolyTime f (encPair encUnary encNat) encBits := by
    have hhw : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ hardwire d (encPair encUnary encNat p))
        (encPair encUnary encNat) eDesc :=
      computableInPolyTime_hardwire.comp
        ((const (encIn := encPair encUnary encNat) (encOut := eDesc) d).prod
          (of_eq (encIn := encPair encUnary encNat) (encOut := encBits) fun _ ↦ rfl))
    exact hhw.of_enc_eq fun _ ↦ rfl
  refine ⟨f, hf_pt, fun p ↦ ?_⟩
  rw [mem_emptyHaltingProblem_iff]
  change (decodeDesc (eDesc (hardwire d (encPair encUnary encNat p)))).Halts [] ↔ P p
  rw [decodeDesc_eDesc]
  have hhw := Desc.halts_hardwire d (encPair encUnary encNat p) []
  simp only [List.append_nil, List.map_nil] at hhw
  rw [hhw, Desc.halts_desc, hHalts]
  exact (hc p).symm

end Papers.arxiv_2605_16261
