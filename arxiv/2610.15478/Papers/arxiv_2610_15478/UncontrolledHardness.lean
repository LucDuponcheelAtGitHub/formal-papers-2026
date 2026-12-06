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

public import Papers.arxiv_2610_15478.ComplexityUtils
public import Papers.arxiv_2610_15478.TimedAutomata
public import Papers.arxiv_2610_15478.SyncToOpacity
public import Papers.arxiv_2610_15478.NEXPToBitProg
public import Papers.arxiv_2610_15478.BitProgPolyTime
import Papers.arxiv_2610_15478.BitProgSoundness
import Papers.arxiv_2610_15478.FullToWeak
import Papers.arxiv_2610_15478.InterReducibility
import Papers.arxiv_2610_15478.UpperBoundsUncontrolled
import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Uncontrolled Execution-Time Opacity is `coNEXP`-Complete (Theorem 1)

This module completes the unconditional proof of Theorem 1 of `arXiv:2610.15478`:

* `computableInPolyTime_progOfDecoder`: compiling a succinct 3-CNF decoder circuit `(code, Q, L)`
  into a `BitProg` runs in polynomial time.
* `syncProblem_NEXPHard`: the synchronization problem for timed automata (`SyncProblem`) is
  `NEXP`-hard (self-contained proof of [QSW17, Theorem 3] via succinct tableau decoders,
  trial-division prime finding, and CRT assignment encoding).
* `weakETOpacityTA_coNEXPComplete`: uncontrolled weak ET-opacity is `coNEXP`-complete.
* `fullETOpacityTA_coNEXPComplete`: uncontrolled full ET-opacity is `coNEXP`-complete.
-/

public section

namespace Papers.arxiv_2610_15478

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL Cslib.Complexity

/-! ### Part 1: Polynomial-Time Combinators for `BitProg` Emitters -/

private lemma pt_uAdd {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a ↦ f a + g a) enc encUnary :=
  ComputableInPolyTime.unary_add.comp (hf.prod hg)

private lemma pt_uMul {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a ↦ f a * g a) enc encUnary :=
  ComputableInPolyTime.unary_mul.comp (hf.prod hg)

private lemma pt_uAddC {α : Type} {enc : α ↪ List Bool} {f : α → ℕ} (c : ℕ)
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a ↦ f a + c) enc encUnary :=
  pt_uAdd hf (ComputableInPolyTime.const c)

private lemma pt_cAddU {α : Type} {enc : α ↪ List Bool} {f : α → ℕ} (c : ℕ)
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a ↦ c + f a) enc encUnary :=
  pt_uAdd (ComputableInPolyTime.const c) hf

private lemma pt_cMulU {α : Type} {enc : α ↪ List Bool} {f : α → ℕ} (c : ℕ)
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a ↦ c * f a) enc encUnary :=
  pt_uMul (ComputableInPolyTime.const c) hf

private lemma pt_app {α : Type} {enc : α ↪ List Bool} {f g : α → List BitInstr}
    (hf : ComputableInPolyTime f enc encBitInstrList)
    (hg : ComputableInPolyTime g enc encBitInstrList) :
    ComputableInPolyTime (fun a ↦ f a ++ g a) enc encBitInstrList :=
  computableInPolyTime_append_comp hf hg

private lemma pt_cons {α : Type} {enc : α ↪ List Bool} {x : α → BitInstr} {xs : α → List BitInstr}
    (hx : ComputableInPolyTime x enc encBitInstr)
    (hxs : ComputableInPolyTime xs enc encBitInstrList) :
    ComputableInPolyTime (fun a ↦ x a :: xs a) enc encBitInstrList :=
  computableInPolyTime_cons_comp hx hxs

private lemma pt_single {α : Type} {enc : α ↪ List Bool} {x : α → BitInstr}
    (hx : ComputableInPolyTime x enc encBitInstr) :
    ComputableInPolyTime (fun a ↦ [x a]) enc encBitInstrList :=
  pt_cons hx (ComputableInPolyTime.const [])

private lemma pt_uLt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a ↦ decide (f a < g a)) enc encBool :=
  ComputableInPolyTime.unary_lt.comp (hf.prod hg)

private lemma pt_uEq {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a ↦ decide (f a = g a)) enc encBool :=
  (ComputableInPolyTime.unary_beq hf hg).of_enc_eq fun _ ↦ rfl

private lemma pt_unaryToBinary : ComputableInPolyTime (fun n : ℕ ↦ n) encUnary encNat := by
  have h1 : ComputableInPolyTime (fun n : ℕ ↦ (List.range n).map fun _ ↦ (1 : ℕ))
      encUnary (encList encNat) :=
    ComputableInPolyTime.mapWith (encP := encUnary) (encA := encUnary) (encB := encNat)
      (ComputableInPolyTime.const 1) ComputableInPolyTime.id' ComputableInPolyTime.range
  refine (ComputableInPolyTime.binary_sum.comp h1).of_enc_eq fun n ↦ congrArg encNat ?_
  simp

private lemma pt_uMax {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a ↦ max (f a) (g a)) enc encUnary := by
  have hle : ComputableInPolyTime (fun a ↦ decide (f a ≤ g a)) enc encBool :=
    ComputableInPolyTime.unary_le.comp (hf.prod hg)
  have hite := ComputableInPolyTime.ite hle hg hf
  refine hite.of_enc_eq fun a ↦ congrArg encUnary ?_
  by_cases h : f a ≤ g a
  · simp [h]
  · simp [h, max_eq_left (Nat.le_of_not_le h)]

private lemma pt_rangeMap {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {f : α → ℕ → BitInstr}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ ↦ f p.1 p.2) (encPair enc encUnary) encBitInstr) :
    ComputableInPolyTime (fun a ↦ (List.range (n a)).map (f a)) enc encBitInstrList :=
  ComputableInPolyTime.mapWith (encP := enc) (encA := encUnary) (encB := encBitInstr)
    hf ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hn)

private lemma pt_rangeFlatMap {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    {f : α → ℕ → List BitInstr}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime (fun p : α × ℕ ↦ f p.1 p.2)
      (encPair enc encUnary) encBitInstrList) :
    ComputableInPolyTime (fun a ↦ (List.range (n a)).flatMap (f a)) enc encBitInstrList :=
  ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) hf

private lemma pt_emitZeroW {α : Type} {enc : α ↪ List Bool} {base W pc0 : α → ℕ}
    (hb : ComputableInPolyTime base enc encUnary) (hW : ComputableInPolyTime W enc encUnary)
    (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun a ↦ emitZeroW (base a) (W a) (pc0 a)) enc encBitInstrList := by
  refine pt_rangeMap hW ?_
  have h1 := ComputableInPolyTime.fst enc encUnary
  have h2 := ComputableInPolyTime.snd enc encUnary
  exact computableInPolyTime_bitInstr_setConst
    (pt_uAdd (hb.comp h1) h2) (ComputableInPolyTime.const false)
    (pt_uAddC 1 (pt_uAdd (hp.comp h1) h2))

private lemma pt_emitSetTwoW {α : Type} {enc : α ↪ List Bool} {base W pc0 : α → ℕ}
    (hb : ComputableInPolyTime base enc encUnary) (hW : ComputableInPolyTime W enc encUnary)
    (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun a ↦ emitSetTwoW (base a) (W a) (pc0 a)) enc encBitInstrList := by
  refine pt_rangeMap hW ?_
  have h1 := ComputableInPolyTime.fst enc encUnary
  have h2 := ComputableInPolyTime.snd enc encUnary
  exact computableInPolyTime_bitInstr_setConst
    (pt_uAdd (hb.comp h1) h2) (pt_uEq h2 (ComputableInPolyTime.const 1))
    (pt_uAddC 1 (pt_uAdd (hp.comp h1) h2))

private lemma pt_emitCopyBit {α : Type} {enc : α ↪ List Bool} {dst src pc0 : α → ℕ}
    (hd : ComputableInPolyTime dst enc encUnary) (hs : ComputableInPolyTime src enc encUnary)
    (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun a ↦ emitCopyBit (dst a) (src a) (pc0 a)) enc encBitInstrList := by
  exact pt_cons (computableInPolyTime_bitInstr_nand hs hs (ComputableInPolyTime.const rTmp0)
      (pt_uAddC 1 hp))
    (pt_single (computableInPolyTime_bitInstr_nand (ComputableInPolyTime.const rTmp0)
      (ComputableInPolyTime.const rTmp0) hd (pt_uAddC 2 hp)))

private lemma pt_emitCopyW {α : Type} {enc : α ↪ List Bool} {dst src W pc0 : α → ℕ}
    (hd : ComputableInPolyTime dst enc encUnary) (hs : ComputableInPolyTime src enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary) (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun a ↦ emitCopyW (dst a) (src a) (W a) (pc0 a)) enc encBitInstrList := by
  refine pt_rangeFlatMap hW ?_
  have h1 := ComputableInPolyTime.fst enc encUnary
  have h2 := ComputableInPolyTime.snd enc encUnary
  exact pt_emitCopyBit (pt_uAdd (hd.comp h1) h2) (pt_uAdd (hs.comp h1) h2)
    (pt_uAdd (hp.comp h1) (pt_cMulU 2 h2))

private lemma pt_emitIncBit {α : Type} {enc : α ↪ List Bool} {bit pc0 : α → ℕ}
    (hb : ComputableInPolyTime bit enc encUnary) (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun a ↦ emitIncBit (bit a) (pc0 a)) enc encBitInstrList := by
  have hc := ComputableInPolyTime.const (encIn := enc) (encOut := encUnary)
  exact pt_cons (computableInPolyTime_bitInstr_nand hb (hc rCarry) (hc rTmp0) (pt_uAddC 1 hp))
    (pt_cons (computableInPolyTime_bitInstr_nand hb (hc rTmp0) (hc rTmp1) (pt_uAddC 2 hp))
      (pt_cons (computableInPolyTime_bitInstr_nand (hc rCarry) (hc rTmp0) (hc rCarry)
          (pt_uAddC 3 hp))
        (pt_cons (computableInPolyTime_bitInstr_nand (hc rTmp1) (hc rCarry) hb (pt_uAddC 4 hp))
          (pt_single (computableInPolyTime_bitInstr_nand (hc rTmp0) (hc rTmp0) (hc rCarry)
            (pt_uAddC 5 hp))))))

private lemma pt_emitIncW {α : Type} {enc : α ↪ List Bool} {base W pc0 : α → ℕ}
    (hb : ComputableInPolyTime base enc encUnary) (hW : ComputableInPolyTime W enc encUnary)
    (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun a ↦ emitIncW (base a) (W a) (pc0 a)) enc encBitInstrList := by
  refine pt_cons (computableInPolyTime_bitInstr_setConst (ComputableInPolyTime.const rCarry)
    (ComputableInPolyTime.const true) (pt_uAddC 1 hp)) (pt_rangeFlatMap hW ?_)
  have h1 := ComputableInPolyTime.fst enc encUnary
  have h2 := ComputableInPolyTime.snd enc encUnary
  exact pt_emitIncBit (pt_uAdd (hb.comp h1) h2)
    (pt_uAdd (pt_uAddC 1 (hp.comp h1)) (pt_cMulU 5 h2))

private lemma pt_emitEqBit {α : Type} {enc : α ↪ List Bool} {a b pc0 : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun x ↦ emitEqBit (a x) (b x) (pc0 x)) enc encBitInstrList := by
  have hc := ComputableInPolyTime.const (encIn := enc) (encOut := encUnary)
  exact pt_cons (computableInPolyTime_bitInstr_nand ha hb (hc rTmp0) (pt_uAddC 1 hp))
    (pt_cons (computableInPolyTime_bitInstr_nand ha (hc rTmp0) (hc rTmp1) (pt_uAddC 2 hp))
      (pt_cons (computableInPolyTime_bitInstr_nand hb (hc rTmp0) (hc rCarry) (pt_uAddC 3 hp))
        (pt_cons (computableInPolyTime_bitInstr_nand (hc rTmp1) (hc rCarry) (hc rTmp0)
            (pt_uAddC 4 hp))
          (pt_cons (computableInPolyTime_bitInstr_nand (hc rTmp0) (hc rTmp0) (hc rTmp1)
              (pt_uAddC 5 hp))
            (pt_cons (computableInPolyTime_bitInstr_nand (hc rEq) (hc rTmp1) (hc rTmp0)
                (pt_uAddC 6 hp))
              (pt_single (computableInPolyTime_bitInstr_nand (hc rTmp0) (hc rTmp0) (hc rEq)
                (pt_uAddC 7 hp))))))))

private lemma pt_emitEqW {α : Type} {enc : α ↪ List Bool} {a b W pc0 : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary) (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun x ↦ emitEqW (a x) (b x) (W x) (pc0 x)) enc encBitInstrList := by
  refine pt_cons (computableInPolyTime_bitInstr_setConst (ComputableInPolyTime.const rEq)
    (ComputableInPolyTime.const true) (pt_uAddC 1 hp)) (pt_rangeFlatMap hW ?_)
  have h1 := ComputableInPolyTime.fst enc encUnary
  have h2 := ComputableInPolyTime.snd enc encUnary
  exact pt_emitEqBit (pt_uAdd (ha.comp h1) h2) (pt_uAdd (hb.comp h1) h2)
    (pt_uAdd (pt_uAddC 1 (hp.comp h1)) (pt_cMulU 7 h2))

private lemma pt_emitIsZeroBit {α : Type} {enc : α ↪ List Bool} {a pc0 : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun x ↦ emitIsZeroBit (a x) (pc0 x)) enc encBitInstrList := by
  have hc := ComputableInPolyTime.const (encIn := enc) (encOut := encUnary)
  exact pt_cons (computableInPolyTime_bitInstr_nand ha ha (hc rTmp0) (pt_uAddC 1 hp))
    (pt_cons (computableInPolyTime_bitInstr_nand (hc rEq) (hc rTmp0) (hc rTmp1) (pt_uAddC 2 hp))
      (pt_single (computableInPolyTime_bitInstr_nand (hc rTmp1) (hc rTmp1) (hc rEq)
        (pt_uAddC 3 hp))))

private lemma pt_emitIsZeroW {α : Type} {enc : α ↪ List Bool} {a W pc0 : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hW : ComputableInPolyTime W enc encUnary)
    (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun x ↦ emitIsZeroW (a x) (W x) (pc0 x)) enc encBitInstrList := by
  refine pt_cons (computableInPolyTime_bitInstr_setConst (ComputableInPolyTime.const rEq)
    (ComputableInPolyTime.const true) (pt_uAddC 1 hp)) (pt_rangeFlatMap hW ?_)
  have h1 := ComputableInPolyTime.fst enc encUnary
  have h2 := ComputableInPolyTime.snd enc encUnary
  exact pt_emitIsZeroBit (pt_uAdd (ha.comp h1) h2)
    (pt_uAdd (pt_uAddC 1 (hp.comp h1)) (pt_cMulU 3 h2))

private lemma pt_emitMaskBit {α : Type} {enc : α ↪ List Bool} {bit pc0 : α → ℕ}
    (hb : ComputableInPolyTime bit enc encUnary) (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun x ↦ emitMaskBit (bit x) (pc0 x)) enc encBitInstrList := by
  have hc := ComputableInPolyTime.const (encIn := enc) (encOut := encUnary)
  exact pt_cons (computableInPolyTime_bitInstr_nand hb (hc rTmp1) (hc rTmp0) (pt_uAddC 1 hp))
    (pt_single (computableInPolyTime_bitInstr_nand (hc rTmp0) (hc rTmp0) hb (pt_uAddC 2 hp)))

private lemma pt_emitStepMod {α : Type} {enc : α ↪ List Bool} {rReg pReg W pc0 : α → ℕ}
    (hr : ComputableInPolyTime rReg enc encUnary) (hpr : ComputableInPolyTime pReg enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary) (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun x ↦ emitStepMod (rReg x) (pReg x) (W x) (pc0 x))
      enc encBitInstrList := by
  have hc := ComputableInPolyTime.const (encIn := enc) (encOut := encUnary)
  refine pt_app (pt_app (pt_app (pt_emitIncW hr hW hp)
    (pt_emitEqW hr hpr hW (pt_uAdd hp (pt_cAddU 1 (pt_cMulU 5 hW)))))
    (pt_single (computableInPolyTime_bitInstr_nand (hc rEq) (hc rEq) (hc rTmp1)
      (pt_uAddC 1 (pt_uAdd hp (pt_cAddU 2 (pt_cMulU 12 hW)))))))
    (pt_rangeFlatMap hW ?_)
  have h1 := ComputableInPolyTime.fst enc encUnary
  have h2 := ComputableInPolyTime.snd enc encUnary
  exact pt_emitMaskBit (pt_uAdd (hr.comp h1) h2)
    (pt_uAdd (pt_uAdd (hp.comp h1) (pt_cAddU 3 (pt_cMulU 12 (hW.comp h1)))) (pt_cMulU 2 h2))

private lemma pt_emitXor {α : Type} {enc : α ↪ List Bool} {a b dst pc0 : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hd : ComputableInPolyTime dst enc encUnary) (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun x ↦ emitXor (a x) (b x) (dst x) (pc0 x)) enc encBitInstrList := by
  have hc := ComputableInPolyTime.const (encIn := enc) (encOut := encUnary)
  exact pt_cons (computableInPolyTime_bitInstr_nand ha hb (hc rTmp0) (pt_uAddC 1 hp))
    (pt_cons (computableInPolyTime_bitInstr_nand ha (hc rTmp0) (hc rTmp1) (pt_uAddC 2 hp))
      (pt_cons (computableInPolyTime_bitInstr_nand hb (hc rTmp0) (hc rCarry) (pt_uAddC 3 hp))
        (pt_single (computableInPolyTime_bitInstr_nand (hc rTmp1) (hc rCarry) hd
          (pt_uAddC 4 hp)))))

private lemma pt_emitAnd {α : Type} {enc : α ↪ List Bool} {a b dst pc0 : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hd : ComputableInPolyTime dst enc encUnary) (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun x ↦ emitAnd (a x) (b x) (dst x) (pc0 x)) enc encBitInstrList := by
  have hc := ComputableInPolyTime.const (encIn := enc) (encOut := encUnary)
  exact pt_cons (computableInPolyTime_bitInstr_nand ha hb (hc rTmp0) (pt_uAddC 1 hp))
    (pt_single (computableInPolyTime_bitInstr_nand (hc rTmp0) (hc rTmp0) hd (pt_uAddC 2 hp)))

private lemma pt_regBase {α : Type} {enc : α ↪ List Bool} (k : ℕ) {W : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) :
    ComputableInPolyTime (fun a ↦ regBase k (W a)) enc encUnary :=
  pt_cAddU 10 (pt_cMulU k hW)

private lemma pt_emitComputeBadFlag {α : Type} {enc : α ↪ List Bool} {W pc0 : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun a ↦ emitComputeBadFlag (W a) (pc0 a)) enc encBitInstrList := by
  have hc := ComputableInPolyTime.const (encIn := enc) (encOut := encUnary)
  have hp1 := pt_uAdd hp (pt_cAddU 1 (pt_cMulU 3 hW))
  have hp2 := pt_uAddC 4 hp1
  have hp3 := pt_uAdd hp2 (pt_cAddU 1 (pt_cMulU 3 hW))
  have hp4 := pt_uAddC 4 hp3
  have hp5 := pt_uAddC 2 hp4
  have hp6 := pt_uAdd hp5 (pt_cAddU 1 (pt_cMulU 3 hW))
  have hp7 := pt_uAddC 4 hp6
  exact pt_app (pt_app (pt_app (pt_app (pt_app (pt_app (pt_app
    (pt_emitIsZeroW (pt_regBase 6 hW) hW hp)
    (pt_emitXor (hc rEq) (hc rSign0) (hc rFlag) hp1))
    (pt_emitIsZeroW (pt_regBase 7 hW) hW hp2))
    (pt_emitXor (hc rEq) (hc rSign1) (hc rEq) hp3))
    (pt_emitAnd (hc rFlag) (hc rEq) (hc rFlag) hp4))
    (pt_emitIsZeroW (pt_regBase 8 hW) hW hp5))
    (pt_emitXor (hc rEq) (hc rSign2) (hc rEq) hp6))
    (pt_emitAnd (hc rFlag) (hc rEq) (hc rFlag) hp7)

private lemma pt_safeWireReg {α : Type} {enc : α ↪ List Bool} {W bound w : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary)
    (hb : ComputableInPolyTime bound enc encUnary)
    (hw : ComputableInPolyTime w enc encNat) :
    ComputableInPolyTime (fun a ↦ safeWireReg (W a) (bound a) (w a)) enc encUnary := by
  have hm : ComputableInPolyTime (fun a ↦ min (bound a) (w a)) enc encUnary :=
    ComputableInPolyTime.binary_min_unary' hb hw
  have hcond : ComputableInPolyTime (fun a ↦ decide (min (bound a) (w a) < bound a)) enc encBool :=
    pt_uLt hm hb
  have hthen : ComputableInPolyTime (fun a ↦ wireBase (W a) + min (bound a) (w a)) enc encUnary :=
    pt_uAdd (pt_cAddU 10 (pt_cMulU 14 hW)) hm
  have hite := ComputableInPolyTime.ite hcond hthen (ComputableInPolyTime.const rZero)
  refine hite.of_enc_eq fun a ↦ congrArg encUnary ?_
  simp only [safeWireReg_def]
  by_cases h : w a < bound a
  · have hm_eq : min (bound a) (w a) = w a := min_eq_right (le_of_lt h)
    simp [h, hm_eq]
  · have hm_eq : min (bound a) (w a) = bound a := min_eq_left (Nat.le_of_not_lt h)
    simp [h, hm_eq]

private lemma pt_opToNat : ComputableInPolyTime Op.toNat encOp encUnary :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private lemma pt_emitEvalGate {α : Type} {enc : α ↪ List Bool}
    {W Q gIdx : α → ℕ} {g : α → Op × List ℕ} {pc0 : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) (hQ : ComputableInPolyTime Q enc encUnary)
    (hgIdx : ComputableInPolyTime gIdx enc encUnary)
    (hg : ComputableInPolyTime g enc encGate)
    (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun x ↦ emitEvalGate (W x) (Q x) (gIdx x) (g x) (pc0 x))
      enc encBitInstrList := by
  have hc := ComputableInPolyTime.const (encIn := enc) (encOut := encUnary)
  have hbound := pt_uAdd hQ hgIdx
  have hargs : ComputableInPolyTime (fun x ↦ (g x).2) enc (encList encNat) :=
    (ComputableInPolyTime.snd encOp (encList encNat)).comp hg
  have hboundBin : ComputableInPolyTime (fun x ↦ Q x + gIdx x) enc encNat :=
    pt_unaryToBinary.comp hbound
  -- `args.getD k bound` via `listGetDWithInput` with binary default `0` and length check.
  have getArg (k : ℕ) :
      ComputableInPolyTime (fun x ↦ (g x).2.getD k (Q x + gIdx x)) enc encNat := by
    have hlen : ComputableInPolyTime (fun x ↦ (g x).2.length) enc encUnary :=
      (ComputableInPolyTime.length encNat).comp hargs
    have hlt := pt_uLt (hc k) hlen
    have hraw : ComputableInPolyTime (fun x ↦ (g x).2.getD k 0) enc encNat :=
      ComputableInPolyTime.listGetDWithInput hargs (hc k) 0
    have hite := ComputableInPolyTime.ite hlt hraw hboundBin
    refine hite.of_enc_eq fun x ↦ congrArg encNat ?_
    by_cases hk : k < (g x).2.length
    · simp [hk, List.getD_eq_getElem?_getD]
    · simp [hk, List.getD_eq_getElem?_getD]
  have ha := pt_safeWireReg hW hbound (getArg 0)
  have hb := pt_safeWireReg hW hbound (getArg 1)
  have hdst := pt_uAdd (pt_cAddU 10 (pt_cMulU 14 hW)) hbound
  have hnop (d : ℕ) := computableInPolyTime_bitInstr_setConst (hc rZero)
    (ComputableInPolyTime.const false) (pt_uAddC d hp)
  have hb0 := pt_cons (computableInPolyTime_bitInstr_setConst hdst
      (ComputableInPolyTime.const false) (pt_uAddC 1 hp))
    (pt_cons (hnop 2) (pt_single (hnop 3)))
  have hb1 := pt_cons (computableInPolyTime_bitInstr_setConst hdst
      (ComputableInPolyTime.const true) (pt_uAddC 1 hp))
    (pt_cons (hnop 2) (pt_single (hnop 3)))
  have hb2 := pt_cons (computableInPolyTime_bitInstr_nand ha ha hdst (pt_uAddC 1 hp))
    (pt_cons (hnop 2) (pt_single (hnop 3)))
  have hb3 := pt_cons (computableInPolyTime_bitInstr_nand ha hb (hc rTmp0) (pt_uAddC 1 hp))
    (pt_cons (computableInPolyTime_bitInstr_nand (hc rTmp0) (hc rTmp0) hdst (pt_uAddC 2 hp))
      (pt_single (hnop 3)))
  have hb4 := pt_cons (computableInPolyTime_bitInstr_nand ha ha (hc rTmp0) (pt_uAddC 1 hp))
    (pt_cons (computableInPolyTime_bitInstr_nand hb hb (hc rTmp1) (pt_uAddC 2 hp))
      (pt_single (computableInPolyTime_bitInstr_nand (hc rTmp0) (hc rTmp1) hdst (pt_uAddC 3 hp))))
  have hopN : ComputableInPolyTime (fun x ↦ (g x).1.toNat) enc encUnary :=
    pt_opToNat.comp ((ComputableInPolyTime.fst encOp (encList encNat)).comp hg)
  have hite :=
    ComputableInPolyTime.ite (pt_uEq hopN (hc 0)) hb0
      (ComputableInPolyTime.ite (pt_uEq hopN (hc 1)) hb1
        (ComputableInPolyTime.ite (pt_uEq hopN (hc 2)) hb2
          (ComputableInPolyTime.ite (pt_uEq hopN (hc 3)) hb3 hb4)))
  refine hite.of_enc_eq fun x ↦ congrArg encBitInstrList ?_
  simp only [emitEvalGate_def]
  rcases g x with ⟨op, args⟩
  cases op with
  | const val => cases val <;> simp [Op.toNat]
  | not => simp [Op.toNat]
  | and => simp [Op.toNat]
  | or => simp [Op.toNat]

private lemma pt_emitEvalGates {α : Type} {enc : α ↪ List Bool}
    {W Q : α → ℕ} {gates : α → List (Op × List ℕ)} {pc0 : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) (hQ : ComputableInPolyTime Q enc encUnary)
    (hg : ComputableInPolyTime gates enc (encList encGate))
    (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun x ↦ emitEvalGates (W x) (Q x) (gates x) (pc0 x))
      enc encBitInstrList := by
  simp only [emitEvalGates_def]
  have hlen : ComputableInPolyTime (fun x ↦ (gates x).length) enc encUnary :=
    (ComputableInPolyTime.length encGate).comp hg
  refine pt_rangeFlatMap hlen ?_
  have h1 := ComputableInPolyTime.fst enc encUnary
  have h2 := ComputableInPolyTime.snd enc encUnary
  have hget := ComputableInPolyTime.listGetDWithInput (hg.comp h1) h2 (.const false, [])
  exact pt_emitEvalGate (hW.comp h1) (hQ.comp h1) h2 hget (pt_uAdd (hp.comp h1) (pt_cMulU 3 h2))

private lemma pt_outWireReg {α : Type} {enc : α ↪ List Bool}
    {outs : α → List ℕ} {W Q G k : α → ℕ}
    (ho : ComputableInPolyTime outs enc (encList encNat))
    (hW : ComputableInPolyTime W enc encUnary) (hQ : ComputableInPolyTime Q enc encUnary)
    (hG : ComputableInPolyTime G enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x ↦ outWireReg (outs x) (W x) (Q x) (G x) (k x)) enc encUnary := by
  simp only [outWireReg_def]
  have hbound := pt_uAdd hQ hG
  have hlen : ComputableInPolyTime (fun x ↦ (outs x).length) enc encUnary :=
    (ComputableInPolyTime.length encNat).comp ho
  have hlt := pt_uLt hk hlen
  have hraw : ComputableInPolyTime (fun x ↦ (outs x).getD (k x) 0) enc encNat :=
    ComputableInPolyTime.listGetDWithInput ho hk 0
  have hboundBin : ComputableInPolyTime (fun x ↦ Q x + G x) enc encNat :=
    pt_unaryToBinary.comp hbound
  have hget : ComputableInPolyTime (fun x ↦ (outs x).getD (k x) (Q x + G x)) enc encNat := by
    have hite := ComputableInPolyTime.ite hlt hraw hboundBin
    refine hite.of_enc_eq fun x ↦ congrArg encNat ?_
    by_cases h : k x < (outs x).length
    · simp [h]
    · simp [h]
  exact pt_safeWireReg hW hbound hget

private lemma pt_emitCopyLit {α : Type} {enc : α ↪ List Bool}
    {outs : α → List ℕ} {W Q G L pc0 : α → ℕ} (j : ℕ)
    (ho : ComputableInPolyTime outs enc (encList encNat))
    (hW : ComputableInPolyTime W enc encUnary) (hQ : ComputableInPolyTime Q enc encUnary)
    (hG : ComputableInPolyTime G enc encUnary) (hL : ComputableInPolyTime L enc encUnary)
    (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun x ↦ emitCopyLit (outs x) (W x) (Q x) (G x) (L x) j (pc0 x))
      enc encBitInstrList := by
  simp only [emitCopyLit_def]
  have h1 := ComputableInPolyTime.fst enc encUnary
  have h2 := ComputableInPolyTime.snd enc encUnary
  have hbits : ComputableInPolyTime
      (fun x ↦ (List.range (L x)).flatMap fun i ↦
        emitCopyBit (regBase j (W x) + i)
          (outWireReg (outs x) (W x) (Q x) (G x) (j * (L x + 1) + i)) (pc0 x + 2 * i))
      enc encBitInstrList := by
    refine pt_rangeFlatMap hL ?_
    exact pt_emitCopyBit (pt_uAdd (pt_regBase j (hW.comp h1)) h2)
      (pt_outWireReg (ho.comp h1) (hW.comp h1) (hQ.comp h1) (hG.comp h1)
        (pt_uAdd (pt_cMulU j (pt_uAddC 1 (hL.comp h1))) h2))
      (pt_uAdd (hp.comp h1) (pt_cMulU 2 h2))
  have hsign := pt_emitCopyBit (ComputableInPolyTime.const (7 + j))
    (pt_outWireReg ho hW hQ hG (pt_uAdd (pt_cMulU j (pt_uAddC 1 hL)) hL))
    (pt_uAdd hp (pt_cMulU 2 hL))
  exact pt_app hbits hsign

private lemma pt_emitCopyClause {α : Type} {enc : α ↪ List Bool}
    {outs : α → List ℕ} {W Q G L pc0 : α → ℕ}
    (ho : ComputableInPolyTime outs enc (encList encNat))
    (hW : ComputableInPolyTime W enc encUnary) (hQ : ComputableInPolyTime Q enc encUnary)
    (hG : ComputableInPolyTime G enc encUnary) (hL : ComputableInPolyTime L enc encUnary)
    (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun x ↦ emitCopyClause (outs x) (W x) (Q x) (G x) (L x) (pc0 x))
      enc encBitInstrList := by
  simp only [emitCopyClause_def]
  have hp1 := pt_uAdd hp hW
  have hp2 := pt_uAdd hp1 hW
  have hp3 := pt_uAdd hp2 hW
  have hp4 := pt_uAdd hp3 (pt_uAddC 2 (pt_cMulU 2 hL))
  have hp5 := pt_uAdd hp4 (pt_uAddC 2 (pt_cMulU 2 hL))
  exact pt_app (pt_app (pt_app (pt_app (pt_app
    (pt_emitZeroW (pt_regBase 0 hW) hW hp)
    (pt_emitZeroW (pt_regBase 1 hW) hW hp1))
    (pt_emitZeroW (pt_regBase 2 hW) hW hp2))
    (pt_emitCopyLit 0 ho hW hQ hG hL hp3))
    (pt_emitCopyLit 1 ho hW hQ hG hL hp4))
    (pt_emitCopyLit 2 ho hW hQ hG hL hp5)

private lemma pt_emitPrimeFinder {α : Type} {enc : α ↪ List Bool} {vBase pBase W pc0 : α → ℕ}
    (hv : ComputableInPolyTime vBase enc encUnary)
    (hpb : ComputableInPolyTime pBase enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary) (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun a ↦ emitPrimeFinder (vBase a) (pBase a) (W a) (pc0 a))
      enc encBitInstrList := by
  have hc := ComputableInPolyTime.const (encIn := enc) (encOut := encUnary)
  have hP1 : ComputableInPolyTime (fun a ↦ emitPFPart1 (W a) (pc0 a)) enc encBitInstrList := by
    simp only [emitPFPart1_def]
    exact pt_app (pt_app (pt_app (pt_app
      (pt_emitSetTwoW (pt_regBase 9 hW) hW hp)
      (pt_emitZeroW (pt_regBase 10 hW) hW (pt_uAdd hp hW)))
      (pt_emitSetTwoW (pt_regBase 11 hW) hW (pt_uAdd hp (pt_cMulU 2 hW))))
      (pt_emitEqW (pt_regBase 11 hW) (pt_regBase 9 hW) hW (pt_uAdd hp (pt_cMulU 3 hW))))
      (pt_single (computableInPolyTime_bitInstr_branch (hc rEq)
        (pt_uAdd hp (pt_cAddU 2 (pt_cMulU 10 hW)))
        (pt_uAdd hp (pt_cAddU 13 (pt_cMulU 46 hW)))))
  have hP2 : ComputableInPolyTime (fun a ↦ emitPFPart2 (W a) (pc0 a)) enc encBitInstrList := by
    simp only [emitPFPart2_def]
    exact pt_app (pt_app (pt_app (pt_app (pt_app (pt_app
      (pt_emitZeroW (pt_regBase 12 hW) hW (pt_uAdd hp (pt_cAddU 2 (pt_cMulU 10 hW))))
      (pt_emitZeroW (pt_regBase 13 hW) hW (pt_uAdd (pt_uAdd hp (pt_cAddU 2 (pt_cMulU 10 hW))) hW)))
      (pt_emitEqW (pt_regBase 12 hW) (pt_regBase 9 hW) hW
        (pt_uAdd hp (pt_cAddU 2 (pt_cMulU 12 hW)))))
      (pt_single (computableInPolyTime_bitInstr_branch (hc rEq)
        (pt_uAdd hp (pt_cAddU 4 (pt_cMulU 19 hW)))
        (pt_uAdd hp (pt_cAddU 9 (pt_cMulU 38 hW))))))
      (pt_emitIncW (pt_regBase 12 hW) hW (pt_uAdd hp (pt_cAddU 4 (pt_cMulU 19 hW)))))
      (pt_emitStepMod (pt_regBase 13 hW) (pt_regBase 11 hW) hW
        (pt_uAdd (pt_uAdd hp (pt_cAddU 4 (pt_cMulU 19 hW))) (pt_cAddU 1 (pt_cMulU 5 hW)))))
      (pt_single (computableInPolyTime_bitInstr_setConst (hc rZero)
        (ComputableInPolyTime.const false) (pt_uAdd hp (pt_cAddU 2 (pt_cMulU 12 hW)))))
  have hP3 : ComputableInPolyTime (fun a ↦ emitPFPart3 (W a) (pc0 a)) enc encBitInstrList := by
    simp only [emitPFPart3_def]
    exact pt_app (pt_app (pt_app
      (pt_emitIsZeroW (pt_regBase 13 hW) hW (pt_uAdd hp (pt_cAddU 9 (pt_cMulU 38 hW))))
      (pt_single (computableInPolyTime_bitInstr_branch (hc rEq)
        (pt_uAdd hp (pt_cAddU 11 (pt_cMulU 41 hW)))
        (pt_uAdd hp (pt_cAddU 16 (pt_cMulU 58 hW))))))
      (pt_emitIncW (pt_regBase 11 hW) hW (pt_uAdd hp (pt_cAddU 11 (pt_cMulU 41 hW)))))
      (pt_single (computableInPolyTime_bitInstr_setConst (hc rZero)
        (ComputableInPolyTime.const false) (pt_uAdd hp (pt_cMulU 3 hW))))
  have hP4 : ComputableInPolyTime (fun a ↦ emitPFPart4 (vBase a) (pBase a) (W a) (pc0 a))
      enc encBitInstrList := by
    simp only [emitPFPart4_def]
    exact pt_app (pt_app (pt_app (pt_app (pt_app
      (pt_emitEqW (pt_regBase 10 hW) hv hW (pt_uAdd hp (pt_cAddU 13 (pt_cMulU 46 hW))))
      (pt_single (computableInPolyTime_bitInstr_branch (hc rEq)
        (pt_uAdd hp (pt_cAddU 15 (pt_cMulU 53 hW)))
        (pt_uAdd hp (pt_cAddU 18 (pt_cMulU 63 hW))))))
      (pt_emitIncW (pt_regBase 10 hW) hW (pt_uAdd hp (pt_cAddU 15 (pt_cMulU 53 hW)))))
      (pt_emitIncW (pt_regBase 9 hW) hW (pt_uAdd hp (pt_cAddU 16 (pt_cMulU 58 hW)))))
      (pt_single (computableInPolyTime_bitInstr_setConst (hc rZero)
        (ComputableInPolyTime.const false) (pt_uAdd hp (pt_cMulU 2 hW)))))
      (pt_emitCopyW hpb (pt_regBase 9 hW) hW (pt_uAdd hp (pt_cAddU 18 (pt_cMulU 63 hW))))
  simp only [emitPrimeFinder_def]
  exact pt_app (pt_app (pt_app hP1 hP2) hP3) hP4

private lemma pt_emitPhaseB {α : Type} {enc : α ↪ List Bool} {W pc0 : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun a ↦ emitPhaseB (W a) (pc0 a)) enc encBitInstrList := by
  simp only [emitPhaseB_def]
  have hc := ComputableInPolyTime.const (encIn := enc) (encOut := encUnary)
  have hp3 := pt_uAddC 3 hp
  have hp4 := pt_uAdd hp3 (pt_cAddU 3 (pt_cMulU 14 hW))
  have hp5 := pt_uAdd hp4 (pt_cAddU 3 (pt_cMulU 14 hW))
  have hp6 := pt_uAdd hp5 (pt_cAddU 3 (pt_cMulU 14 hW))
  exact pt_app (pt_app (pt_app (pt_app (pt_app
    (pt_cons (computableInPolyTime_bitInstr_branch (hc rFlag) (pt_uAddC 1 hp) (pt_uAddC 2 hp))
      (pt_cons (computableInPolyTime_bitInstr_setConst (hc rZero)
          (ComputableInPolyTime.const false) hp3)
        (pt_single (computableInPolyTime_bitInstr_markBad hp3))))
    (pt_emitStepMod (pt_regBase 6 hW) (pt_regBase 3 hW) hW hp3))
    (pt_emitStepMod (pt_regBase 7 hW) (pt_regBase 4 hW) hW hp4))
    (pt_emitStepMod (pt_regBase 8 hW) (pt_regBase 5 hW) hW hp5))
    (pt_emitComputeBadFlag hW hp6))
    (pt_single (computableInPolyTime_bitInstr_setConst (hc rZero)
      (ComputableInPolyTime.const false) hp))

private lemma pt_emitMaskLoop {α : Type} {enc : α ↪ List Bool} {K pc0 : α → ℕ}
    (hK : ComputableInPolyTime K enc encUnary) (hp : ComputableInPolyTime pc0 enc encUnary) :
    ComputableInPolyTime (fun a ↦ emitMaskLoop (K a) (pc0 a)) enc encBitInstrList := by
  simp only [emitMaskLoop_def]
  refine pt_rangeMap hK ?_
  have h1 := ComputableInPolyTime.fst enc encUnary
  have h2 := ComputableInPolyTime.snd enc encUnary
  have hc := ComputableInPolyTime.const (encIn := encPair enc encUnary) (encOut := encUnary)
  have hnext := ComputableInPolyTime.ite (pt_uLt (pt_uAddC 1 h2) (hK.comp h1))
    (pt_uAddC 1 (pt_uAdd (hp.comp h1) h2)) (hp.comp h1)
  have hstep := ComputableInPolyTime.ite (pt_uEq h2 (hc 1))
    (computableInPolyTime_bitInstr_setConst (hc rZero) (ComputableInPolyTime.const false) hnext)
    (computableInPolyTime_bitInstr_markBad hnext)
  exact hstep.of_enc_eq fun p ↦ congrArg encBitInstr
    (by simp only [Function.comp_def, decide_eq_true_eq])

/-- Compiling a succinct 3-CNF decoder `(code, Q, L)` into a `BitProg` runs in polynomial time. -/
theorem computableInPolyTime_progOfDecoder :
    ComputableInPolyTime (fun p : CircuitCode × ℕ × ℕ ↦ progOfDecoder p.1 p.2.1 p.2.2)
      (encPair encCode (encPair encUnary encUnary)) encBitProg := by
  let encIn := encPair encCode (encPair encUnary encUnary)
  have hc := ComputableInPolyTime.const (encIn := encIn) (encOut := encUnary)
  have hcode : ComputableInPolyTime (fun p : CircuitCode × ℕ × ℕ ↦ p.1) encIn encCode :=
    ComputableInPolyTime.fst ..
  have hgates : ComputableInPolyTime (fun p : CircuitCode × ℕ × ℕ ↦ p.1.1) encIn
      (encList encGate) := (ComputableInPolyTime.fst (encList encGate) (encList encNat)).comp hcode
  have houts : ComputableInPolyTime (fun p : CircuitCode × ℕ × ℕ ↦ p.1.2) encIn (encList encNat) :=
    (ComputableInPolyTime.snd (encList encGate) (encList encNat)).comp hcode
  have hQ : ComputableInPolyTime (fun p : CircuitCode × ℕ × ℕ ↦ p.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.snd ..)
  have hL : ComputableInPolyTime (fun p : CircuitCode × ℕ × ℕ ↦ p.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.snd ..)
  have hW : ComputableInPolyTime (fun p : CircuitCode × ℕ × ℕ ↦ widthOf p.2.2) encIn encUnary :=
    pt_uMax (hc 10) (pt_uAddC 7 (pt_cMulU 2 hL))
  have hG : ComputableInPolyTime (fun p : CircuitCode × ℕ × ℕ ↦ p.1.1.length) encIn encUnary :=
    (ComputableInPolyTime.length encGate).comp hgates
  have hK : ComputableInPolyTime (fun p : CircuitCode × ℕ × ℕ ↦ phaseBPeriod (widthOf p.2.2))
      encIn encUnary := pt_cAddU 31 (pt_cMulU 51 hW)
  have hT0 : ComputableInPolyTime
      (fun p : CircuitCode × ℕ × ℕ ↦ barrierTick p.2.1 p.2.2 p.1.1.length) encIn encNat := by
    simp only [barrierTick_def]
    have hlinU := pt_uAddC 25 (pt_uAdd (pt_uAdd (pt_uAdd (pt_uAdd (pt_cAddU 2 hQ) (pt_cMulU 3 hG))
      (pt_cMulU 6 hW)) (pt_cMulU 6 hL)) (hc 0))
    have hlinB : ComputableInPolyTime
        (fun p : CircuitCode × ℕ × ℕ ↦
          2 + p.2.1 + 3 * p.1.1.length + 6 * widthOf p.2.2 + 6 * p.2.2 + 25) encIn encNat :=
      (pt_unaryToBinary.comp hlinU).of_enc_eq fun p ↦ congrArg encNat (by dsimp)
    have hpowB : ComputableInPolyTime (fun p : CircuitCode × ℕ × ℕ ↦ 2 ^ (4 * widthOf p.2.2 + 8))
        encIn encNat := ComputableInPolyTime.binary_two_pow.comp (pt_uAddC 8 (pt_cMulU 4 hW))
    exact ComputableInPolyTime.binary_add' hlinB hpowB
  have hmain := pt_cAddU 3 hK
  have hpcEval := pt_uAdd hmain hQ
  have hpcCopy := pt_uAdd hpcEval (pt_cMulU 3 hG)
  have hbase := pt_uAdd hpcCopy (pt_cMulU 6 hL)
  have hpcP0 := pt_uAdd hbase (pt_cAddU 6 (pt_cMulU 3 hW))
  have hpcP1 := pt_uAdd hbase (pt_cAddU 24 (pt_cMulU 68 hW))
  have hpcP2 := pt_uAdd hbase (pt_cAddU 42 (pt_cMulU 133 hW))
  have hpcZR0 := pt_uAdd hbase (pt_cAddU 60 (pt_cMulU 198 hW))
  have hpcZR1 := pt_uAdd hbase (pt_cAddU 60 (pt_cMulU 199 hW))
  have hpcZR2 := pt_uAdd hbase (pt_cAddU 60 (pt_cMulU 200 hW))
  have hpcFlag0 := pt_uAdd hbase (pt_cAddU 60 (pt_cMulU 201 hW))
  have hpcPhaseB := pt_uAdd hbase (pt_cAddU 80 (pt_cMulU 210 hW))
  have hnondet : ComputableInPolyTime
      (fun p : CircuitCode × ℕ × ℕ ↦
        (List.range p.2.1).map fun i ↦
          BitInstr.nondet (wireBase (widthOf p.2.2) + i) (3 + phaseBPeriod (widthOf p.2.2) + i + 1))
      encIn encBitInstrList := by
    refine pt_rangeMap hQ ?_
    have h1 := ComputableInPolyTime.fst encIn encUnary
    have h2 := ComputableInPolyTime.snd encIn encUnary
    exact computableInPolyTime_bitInstr_nondet
      (pt_uAdd (pt_cAddU 10 (pt_cMulU 14 (hW.comp h1))) h2)
      (pt_uAddC 1 (pt_uAdd (hmain.comp h1) h2))
  have hhead : ComputableInPolyTime
      (fun p : CircuitCode × ℕ × ℕ ↦
        ([BitInstr.nondet rBranch 1,
          BitInstr.branch rBranch 2 (3 + phaseBPeriod (widthOf p.2.2)),
          BitInstr.waitUntil (barrierTick p.2.1 p.2.2 p.1.1.length) 3] : List BitInstr))
      encIn encBitInstrList :=
    pt_cons (ComputableInPolyTime.const _)
      (pt_cons (computableInPolyTime_bitInstr_branch (hc rBranch) (hc 2) hmain)
        (pt_single (computableInPolyTime_bitInstr_waitUntil hT0 (hc 3))))
  have hnumRegs : ComputableInPolyTime
      (fun p : CircuitCode × ℕ × ℕ ↦ numRegsOf (widthOf p.2.2) p.2.1 p.1.1.length)
      encIn encUnary := pt_uAdd (pt_uAdd (pt_cAddU 10 (pt_cMulU 14 hW)) hQ) hG
  have hinstrs : ComputableInPolyTime
      (fun p : CircuitCode × ℕ × ℕ ↦ (progOfDecoder p.1 p.2.1 p.2.2).instrs)
      encIn encBitInstrList := by
    simp only [progOfDecoder_def]
    exact pt_app (pt_app (pt_app (pt_app (pt_app (pt_app (pt_app (pt_app (pt_app (pt_app (pt_app
      (pt_app (pt_app hhead (pt_emitMaskLoop hK (hc 3))) hnondet)
      (pt_emitEvalGates hW hQ hgates hpcEval))
      (pt_emitCopyClause houts hW hQ hG hL hpcCopy))
      (pt_emitPrimeFinder (pt_regBase 0 hW) (pt_regBase 3 hW) hW hpcP0))
      (pt_emitPrimeFinder (pt_regBase 1 hW) (pt_regBase 4 hW) hW hpcP1))
      (pt_emitPrimeFinder (pt_regBase 2 hW) (pt_regBase 5 hW) hW hpcP2))
      (pt_emitZeroW (pt_regBase 6 hW) hW hpcZR0))
      (pt_emitZeroW (pt_regBase 7 hW) hW hpcZR1))
      (pt_emitZeroW (pt_regBase 8 hW) hW hpcZR2))
      (pt_emitComputeBadFlag hW hpcFlag0))
      (pt_single (computableInPolyTime_bitInstr_waitUntil hT0 hpcPhaseB)))
      (pt_emitPhaseB hW hpcPhaseB)
  have hmin : ComputableInPolyTime
      (fun p : CircuitCode × ℕ × ℕ ↦ barrierTick p.2.1 p.2.2 p.1.1.length + 1) encIn encNat :=
    ComputableInPolyTime.binary_add' hT0 (ComputableInPolyTime.const 1)
  exact (computableInPolyTime_bitProg_mk hnumRegs hinstrs hmin).of_enc_eq fun _ ↦ rfl

/-! ### Part 2: `NEXP`-Hardness of `SyncProblem` and `coNEXP`-Completeness (Theorem 1) -/

/-- **Synchronization of timed automata is `NEXP`-hard** (self-contained proof of [QSW17, Thm. 3]):
every problem in `NEXP` reduces in polynomial time to `SyncProblem`. -/
theorem syncProblem_NEXPHard : NEXPHard encSyncInstance SyncProblem := by
  intro α enc A hA
  classical
  obtain ⟨k, State, hfin, hdecEq, tm, n, T, hn_pt, hT_pt, -, hmem⟩ :=
    Cslib.Complexity.MIP.exists_succinctCNF_of_mem_NEXP hA
  let Q : α → ℕ := fun a ↦ Tableau.clauseBits k State (T a)
  let L : α → ℕ := fun a ↦ Tableau.labelBits k State (T a)
  let code : α → CircuitCode := fun a ↦ Tableau.Decoder.decoderCode tm (frame (enc a), n a, T a)
  let red : α → SyncInstance := fun a ↦ compileBitProg (progOfDecoder (code a) (Q a) (L a))
  have hred_pt : ComputableInPolyTime red enc encSyncInstance := by
    have henc : ComputableInPolyTime enc enc encBits := ComputableInPolyTime.of_eq fun _ ↦ rfl
    have hframe : ComputableInPolyTime (fun a ↦ frame (enc a)) enc encBits := by fun_prop
    have harg : ComputableInPolyTime (fun a ↦ (frame (enc a), n a, T a)) enc
        (encPair encBits (encPair encNat encNat)) := hframe.prod (hn_pt.prod hT_pt)
    have hcode_pt : ComputableInPolyTime code enc encCode :=
      (@Cslib.Complexity.MIP.computableInPolyTime_decoderCode k State hfin hdecEq tm).comp harg
    have h2T : ComputableInPolyTime (fun a ↦ 2 * T a) enc encNat :=
      (ComputableInPolyTime.binary_add' hT_pt hT_pt).of_enc_eq fun a ↦
        congrArg encNat (by omega)
    have hcol : ComputableInPolyTime (fun a ↦ Tableau.colBits (T a)) enc encUnary :=
      ComputableInPolyTime.binary_size.comp h2T
    have htime : ComputableInPolyTime (fun a ↦ Tableau.timeBits (T a)) enc encUnary :=
      ComputableInPolyTime.binary_size.comp hT_pt
    have hslot : ComputableInPolyTime (fun _ : α ↦ Tableau.slotBits k State) enc encUnary :=
      ComputableInPolyTime.const _
    have hsum : ComputableInPolyTime
        (fun a ↦ Tableau.slotBits k State + Tableau.colBits (T a) + Tableau.timeBits (T a))
        enc encUnary := pt_uAdd (pt_uAdd hslot hcol) htime
    have hQ_pt : ComputableInPolyTime Q enc encUnary :=
      (pt_cAddU 4 hsum).of_enc_eq fun a ↦ congrArg encUnary (by simp only [Q, Tableau.clauseBits])
    have hL_pt : ComputableInPolyTime L enc encUnary :=
      (pt_cAddU 2 hsum).of_enc_eq fun a ↦ congrArg encUnary (by simp only [L, Tableau.labelBits])
    have hprog_pt := computableInPolyTime_progOfDecoder.comp (hcode_pt.prod (hQ_pt.prod hL_pt))
    exact (computableInPolyTime_compileBitProg.comp hprog_pt).of_enc_eq fun _ ↦ rfl
  refine ⟨red, hred_pt, fun a ↦ ?_⟩
  obtain ⟨hle, hlt, hsat⟩ := hmem a
  obtain ⟨c, hccode, -, hdec⟩ :=
    @Tableau.Decoder.exists_decoder k State hfin hdecEq tm (frame (enc a)) (n a) (T a) hlt hle
  have hwf := progOfDecoder_wellFormed (code a) (Q a) (L a)
  have hcomp := compileBitProg_mem_syncProblem_iff hwf
  have hlen3 : ∀ idx < 2 ^ Q a, (Tableau.clauseAt tm (frame (enc a)) (n a) (T a) idx).length = 3 :=
    fun idx hidx ↦ Tableau.length_of_mem_succinctCNF tm
      (List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩)
  have hvars : ∀ idx < 2 ^ Q a,
      ∀ l ∈ Tableau.clauseAt tm (frame (enc a)) (n a) (T a) idx, l.1 < 2 ^ L a :=
    fun idx hidx l hl ↦ Tableau.lt_two_pow_labelBits_of_mem_vars tm hlt hle
      (CNF.mem_vars.mpr ⟨_, List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩, l.2, hl⟩)
  have hgood := progOfDecoder_goodTick_iff c (Tableau.clauseAt tm (frame (enc a)) (n a) (T a))
    hlen3 hvars hdec
  rw [hccode] at hgood
  rw [hsat]
  change (Tableau.succinctCNF tm (frame (enc a)) (n a) (T a)).Satisfiable ↔
    compileBitProg (progOfDecoder (code a) (Q a) (L a)) ∈ SyncProblem
  rw [hcomp, hgood]
  refine exists_congr fun σ ↦ ?_
  simp only [CNF.eval, Tableau.succinctCNF, List.all_map, List.all_eq_true, List.mem_range,
    Function.comp_def]

/-- **Theorem 1 (weak)**: Weak execution-time opacity for timed automata is `coNEXP`-complete
(`ET-opacity.tex:1255-1484`). -/
theorem weakETOpacityTA_coNEXPComplete : coNEXPComplete encConcreteTA WeakETOpacityTA := by
  refine ⟨weakETOpacityTA_mem_coNEXP, ?_⟩
  exact coNEXPHard_of_compl_NEXPHard
    (PolyTimeHard.trans syncProblem_NEXPHard polyTimeReducible_sync_weakETOpacity_compl)

/-- **Theorem 1 (full)**: Full execution-time opacity for timed automata is `coNEXP`-complete
(`ET-opacity.tex:1255-1484`, via Proposition 1). -/
theorem fullETOpacityTA_coNEXPComplete : coNEXPComplete encConcreteTA FullETOpacityTA :=
  ⟨fullETOpacityTA_mem_coNEXP,
    coNEXPHard_trans weakETOpacityTA_coNEXPComplete.2 polyTimeReducible_weak_full⟩

end Papers.arxiv_2610_15478
