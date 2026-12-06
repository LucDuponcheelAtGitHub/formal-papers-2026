module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Cao, Peng Li, "Cluster Vertex
   Deletion on Chordal Graphs", arXiv:2604.20457, https://arxiv.org/abs/2604.20457. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2604_20457.ChordalDPAlg
public import Papers.arxiv_2604_20457.CliqueTreeAlg

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2604_20457.ChordalPEO
import Papers.arxiv_2604_20457.MaxFlowPolyTime

/-!
# Polynomial-Time Certification of the Clique-Tree Dynamic Program

This module proves `ComputableInPolyTime` for the executable bottom-up clique-tree dynamic program
`runCliqueTreeDP` defined and proved correct in `Papers.arxiv_2604_20457.ChordalDPAlg`.

## Main results

* `computableInPolyTime_runCliqueTreeDP`: polynomial-time computability of `runCliqueTreeDP`.
-/

public section

namespace Papers.arxiv_2604_20457

open Turing.MultiTapeTM

section PolyTimeCertification

private lemma decide_eq_true_polyTime {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x ↦ decide (f x = true)) enc encBool :=
  hf.of_enc_eq fun x ↦ congrArg encBool (Bool.decide_eq_true (b := f x)).symm

private theorem computableInPolyTime_walkUp :
    ComputableInPolyTime
      (fun p : (List (Option ℕ) × ℕ) × Option ℕ ↦ walkUp p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encOption encUnary)) encUnary) (encOption encUnary))
      (encOption encUnary) := by
  let EP := encList (encOption encUnary)
  let EIn := encPair (encPair EP encUnary) (encOption encUnary)
  have ho : ComputableInPolyTime
      (fun p : (List (Option ℕ) × ℕ) × Option ℕ ↦ p.2) EIn (encOption encUnary) :=
    ComputableInPolyTime.snd (encPair EP encUnary) (encOption encUnary)
  have hbody : ComputableInPolyTime
      (fun q : ((List (Option ℕ) × ℕ) × Option ℕ) × ℕ ↦
        if q.2 == q.1.1.2 then some q.1.1.2 else q.1.1.1.getD q.2 none)
      (encPair EIn encUnary) (encOption encUnary) := by
    let EQ := encPair EIn encUnary
    have hq1 := ComputableInPolyTime.fst EIn encUnary
    have hx := ComputableInPolyTime.snd EIn encUnary
    have hq11 := (ComputableInPolyTime.fst (encPair EP encUnary) (encOption encUnary)).comp hq1
    have hp := (ComputableInPolyTime.fst EP encUnary).comp hq11
    have hK := (ComputableInPolyTime.snd EP encUnary).comp hq11
    have hcond := decide_eq_true_polyTime (ComputableInPolyTime.unary_beq hx hK)
    have hthen := (ComputableInPolyTime.optionSome encUnary).comp hK
    have helse := ComputableInPolyTime.listGetDWithInput hp hx none
    have hres := ComputableInPolyTime.ite_decide hcond hthen helse
    exact hres
  have hres := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : (List (Option ℕ) × ℕ) × Option ℕ) (x : ℕ) ↦
      if x == p.1.2 then some p.1.2 else p.1.1.getD x none)
    ho (ComputableInPolyTime.const none) hbody
  exact hres.of_enc_eq fun _ ↦ congrArg (encOption encUnary) rfl

private theorem computableInPolyTime_isAnc :
    ComputableInPolyTime
      (fun p : (List (Option ℕ) × ℕ) × ℕ ↦ isAnc p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encOption encUnary)) encUnary) encUnary) encBool := by
  let EP := encList (encOption encUnary)
  let EIn := encPair (encPair EP encUnary) encUnary
  have hpK : ComputableInPolyTime (fun p : (List (Option ℕ) × ℕ) × ℕ ↦ p.1)
      EIn (encPair EP encUnary) := ComputableInPolyTime.fst (encPair EP encUnary) encUnary
  have hQ : ComputableInPolyTime (fun p : (List (Option ℕ) × ℕ) × ℕ ↦ p.2) EIn encUnary :=
    ComputableInPolyTime.snd (encPair EP encUnary) encUnary
  have hp : ComputableInPolyTime (fun p : (List (Option ℕ) × ℕ) × ℕ ↦ p.1.1) EIn EP :=
    (ComputableInPolyTime.fst EP encUnary).comp hpK
  have hcount : ComputableInPolyTime (fun p : (List (Option ℕ) × ℕ) × ℕ ↦ p.1.1.length)
      EIn encUnary := (ComputableInPolyTime.length_list (encOption encUnary)).comp hp
  have hinit : ComputableInPolyTime (fun p : (List (Option ℕ) × ℕ) × ℕ ↦ some p.2)
      EIn (encOption encUnary) := (ComputableInPolyTime.optionSome encUnary).comp hQ
  let inv (p : (List (Option ℕ) × ℕ) × ℕ) (_ : ℕ) (o : Option ℕ) : Prop :=
    (encOption encUnary o).length ≤ (EIn p).length + 1
  have hiter := (ComputableInPolyTime.iterateWith_spec (encState := encOption encUnary)
    (step := fun (pK : List (Option ℕ) × ℕ) ↦ walkUp pK.1 pK.2)
    hpK hcount hinit computableInPolyTime_walkUp inv
    (fun p ↦ by
      have hQ_le : (encUnary p.2).length ≤ (EIn p).length :=
        length_le_encPair_right (encPair EP encUnary) encUnary p
      change (encOption encUnary (some p.2)).length ≤ (EIn p).length + 1
      rw [encOption_some, List.length_cons]
      omega)
    (fun p _ o _ _ ↦ by
      rcases walkUp_cases p.1.1 p.1.2 o with hnone | hK | hmem
      · rw [hnone]
        change (encOption encUnary none).length ≤ (EIn p).length + 1
        enc_len
      · rw [hK]
        have hK_le : (encUnary p.1.2).length ≤ (EIn p).length :=
          (length_le_encPair_right EP encUnary p.1).trans
            (length_le_encPair_left (encPair EP encUnary) encUnary p)
        change (encOption encUnary (some p.1.2)).length ≤ (EIn p).length + 1
        rw [encOption_some, List.length_cons]
        omega
      · have hlen_mem : (encOption encUnary (walkUp p.1.1 p.1.2 o)).length ∈
            p.1.1.map (fun a ↦ (encOption encUnary a).length) :=
          List.mem_map.mpr ⟨walkUp p.1.1 p.1.2 o, hmem, rfl⟩
        have hle1 : (encOption encUnary (walkUp p.1.1 p.1.2 o)).length ≤ (EP p.1.1).length :=
          (List.le_sum_of_mem hlen_mem).trans
            (sum_length_le_length_encList (encOption encUnary) p.1.1)
        have hle2 : (EP p.1.1).length ≤ (EIn p).length :=
          (length_le_encPair_left EP encUnary p.1).trans
            (length_le_encPair_left (encPair EP encUnary) encUnary p)
        exact (hle1.trans hle2).trans (Nat.le_succ _))
    (PolyBounded.self.add (.const 1))
    (fun _ _ _ _ h ↦ h)).1
  have hres := ComputableInPolyTime.optionIsSome hiter
  exact hres.of_enc_eq fun _ ↦ congrArg encBool rfl

private theorem computableInPolyTime_parentBagBits :
    ComputableInPolyTime (fun p : CliqueTreeData × ℕ ↦ parentBagBits p.1 p.2)
      (encPair encCliqueTreeData encUnary) encBits := by
  let EIn := encPair encCliqueTreeData encUnary
  have hct : ComputableInPolyTime (fun p : CliqueTreeData × ℕ ↦ p.1) EIn encCliqueTreeData :=
    ComputableInPolyTime.fst encCliqueTreeData encUnary
  have hK : ComputableInPolyTime (fun p : CliqueTreeData × ℕ ↦ p.2) EIn encUnary :=
    ComputableInPolyTime.snd encCliqueTreeData encUnary
  have hpars := encCliqueTreeData_parents_polyTime hct
  have hopt := ComputableInPolyTime.listGetDWithInput hpars hK none
  have hbody : ComputableInPolyTime
      (fun q : (CliqueTreeData × ℕ) × ℕ ↦ q.1.1.bags.getD q.2 [])
      (encPair EIn encUnary) encBits := by
    have hbags := encCliqueTreeData_bags_polyTime (hct.comp (ComputableInPolyTime.fst EIn encUnary))
    exact ComputableInPolyTime.listGetDWithInput hbags (ComputableInPolyTime.snd EIn encUnary) []
  have hres := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : CliqueTreeData × ℕ) (idx : ℕ) ↦ p.1.bags.getD idx [])
    hopt (ComputableInPolyTime.const []) hbody
  exact hres.of_enc_eq fun _ ↦ congrArg encBits rfl

private theorem computableInPolyTime_isChildBool :
    ComputableInPolyTime
      (fun p : (List (Option ℕ) × ℕ) × ℕ ↦ isChildBool p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encOption encUnary)) encUnary) encUnary) encBool := by
  let EP := encList (encOption encUnary)
  let EIn := encPair (encPair EP encUnary) encUnary
  have h1 := ComputableInPolyTime.fst (encPair EP encUnary) encUnary
  have hZ := ComputableInPolyTime.snd (encPair EP encUnary) encUnary
  have hp := (ComputableInPolyTime.fst EP encUnary).comp h1
  have hM := (ComputableInPolyTime.snd EP encUnary).comp h1
  have hopt := ComputableInPolyTime.listGetDWithInput hp hZ none
  have hbody : ComputableInPolyTime
      (fun q : ((List (Option ℕ) × ℕ) × ℕ) × ℕ ↦ q.2 == q.1.1.2)
      (encPair EIn encUnary) encBool :=
    ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd EIn encUnary)
      (hM.comp (ComputableInPolyTime.fst EIn encUnary))
  have hres := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : (List (Option ℕ) × ℕ) × ℕ) (x : ℕ) ↦ x == p.1.2)
    hopt (ComputableInPolyTime.const false) hbody
  exact hres.of_enc_eq fun _ ↦ congrArg encBool rfl

private theorem computableInPolyTime_childrenSum :
    ComputableInPolyTime
      (fun p : (List (Option ℕ) × List ℕ) × ℕ ↦ childrenSum p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encOption encUnary)) (encList encNat)) encUnary) encNat := by
  let EP := encList (encOption encUnary)
  let EV := encList encNat
  let EIn := encPair (encPair EP EV) encUnary
  have h1 := ComputableInPolyTime.fst (encPair EP EV) encUnary
  have hp := (ComputableInPolyTime.fst EP EV).comp h1
  have hrange := ComputableInPolyTime.unary_range'
    ((ComputableInPolyTime.length_list (encOption encUnary)).comp hp)
  have hbody : ComputableInPolyTime
      (fun q : ((List (Option ℕ) × List ℕ) × ℕ) × ℕ ↦
        if isChildBool q.1.1.1 q.1.2 q.2 then q.1.1.2.getD q.2 0 else 0)
      (encPair EIn encUnary) encNat := by
    have hq1 := ComputableInPolyTime.fst EIn encUnary
    have hZ := ComputableInPolyTime.snd EIn encUnary
    have hq11 := (ComputableInPolyTime.fst (encPair EP EV) encUnary).comp hq1
    have hM := (ComputableInPolyTime.snd (encPair EP EV) encUnary).comp hq1
    have hp' := (ComputableInPolyTime.fst EP EV).comp hq11
    have hdp := (ComputableInPolyTime.snd EP EV).comp hq11
    have hch := computableInPolyTime_isChildBool.comp ((hp'.prod hM).prod hZ)
    have hcond := decide_eq_true_polyTime hch
    have hval := ComputableInPolyTime.listGetDWithInput hdp hZ 0
    have hres := ComputableInPolyTime.ite_decide hcond hval (ComputableInPolyTime.const 0)
    exact hres
  have hmap := ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hrange
  have hres := ComputableInPolyTime.binary_sum.comp hmap
  exact hres.of_enc_eq fun _ ↦ congrArg encNat rfl

private theorem computableInPolyTime_nodeSurplus :
    ComputableInPolyTime
      (fun p : (List (Option ℕ) × List ℕ) × ℕ ↦ nodeSurplus p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encOption encUnary)) (encList encNat)) encUnary) encNat := by
  let EP := encList (encOption encUnary)
  let EV := encList encNat
  let EIn := encPair (encPair EP EV) encUnary
  have h1 := ComputableInPolyTime.fst (encPair EP EV) encUnary
  have hM := ComputableInPolyTime.snd (encPair EP EV) encUnary
  have hdp := (ComputableInPolyTime.snd EP EV).comp h1
  have hval := ComputableInPolyTime.listGetDWithInput hdp hM 0
  have hres := ComputableInPolyTime.binary_sub' hval computableInPolyTime_childrenSum
  exact hres.of_enc_eq fun _ ↦ congrArg encNat rfl

private theorem computableInPolyTime_weightBound :
    ComputableInPolyTime weightBound (encList encIntBin) encNat := by
  have hmap : ComputableInPolyTime (fun l : List ℤ ↦ l.map Int.natAbs)
      (encList encIntBin) (encList encNat) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.intBin_natAbs.comp (ComputableInPolyTime.snd encBool encIntBin))
      (ComputableInPolyTime.const false) ComputableInPolyTime.id'
  have hres := ComputableInPolyTime.binary_sum.comp hmap
  exact hres.of_enc_eq fun _ ↦ congrArg encNat rfl

private theorem computableInPolyTime_closureUList :
    ComputableInPolyTime
      (fun p : (((CliqueTreeData × ℕ) × ℕ) × ℕ) × ℕ ↦
        closureUList p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encCliqueTreeData encUnary) encUnary) encUnary) encUnary)
      (encList encUnary) := by
  let EIn := encPair (encPair (encPair (encPair encCliqueTreeData encUnary) encUnary) encUnary)
    encUnary
  have hn : ComputableInPolyTime (fun p : (((CliqueTreeData × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.2)
      EIn encUnary := by polytime
  have hrange := ComputableInPolyTime.unary_range' hn
  have htest : ComputableInPolyTime
      (fun q : ((((CliqueTreeData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦
        (q.1.1.1.1.1.bags.getD q.1.1.2 []).getD q.2 false &&
          !(parentBagBits q.1.1.1.1.1 q.1.1.1.2).getD q.2 false && !(q.2 == q.1.2))
      (encPair EIn encUnary) encBool := by
    let EQ := encPair EIn encUnary
    have hct : ComputableInPolyTime
        (fun q : ((((CliqueTreeData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1.1)
        EQ encCliqueTreeData := by polytime
    have hK : ComputableInPolyTime
        (fun q : ((((CliqueTreeData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.2) EQ encUnary := by polytime
    have hQ : ComputableInPolyTime
        (fun q : ((((CliqueTreeData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.2) EQ encUnary := by polytime
    have hv : ComputableInPolyTime
        (fun q : ((((CliqueTreeData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.2) EQ encUnary := by polytime
    have hu : ComputableInPolyTime
        (fun q : ((((CliqueTreeData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.2) EQ encUnary := by polytime
    have hbagQ := ComputableInPolyTime.listGetDWithInput (encCliqueTreeData_bags_polyTime hct) hQ []
    have hpBag := computableInPolyTime_parentBagBits.comp (hct.prod hK)
    have h1 := ComputableInPolyTime.bitsGetDWithInput hbagQ hu false
    have h2 := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsGetDWithInput hpBag hu false)
    have h3 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hu hv)
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3
  have hres := ComputableInPolyTime.filterWithInput
    (test := fun (p : (((CliqueTreeData × ℕ) × ℕ) × ℕ) × ℕ) (u : ℕ) ↦
      (p.1.1.1.1.bags.getD p.1.2 []).getD u false &&
        !(parentBagBits p.1.1.1.1 p.1.1.2).getD u false && !(u == p.2))
    hrange htest
  exact hres.of_enc_eq fun _ ↦ congrArg (encList encUnary) rfl

private theorem computableInPolyTime_closureFList :
    ComputableInPolyTime
      (fun p : (CliqueTreeData × ℕ) × ℕ ↦ closureFList p.1.1 p.1.2 p.2)
      (encPair (encPair encCliqueTreeData encUnary) encUnary) (encList encUnary) := by
  let EIn := encPair (encPair encCliqueTreeData encUnary) encUnary
  have hct : ComputableInPolyTime (fun p : (CliqueTreeData × ℕ) × ℕ ↦ p.1.1)
      EIn encCliqueTreeData := by polytime
  have hrange := ComputableInPolyTime.unary_range'
    ((ComputableInPolyTime.length_list (encOption encUnary)).comp
      (encCliqueTreeData_parents_polyTime hct))
  have htest : ComputableInPolyTime
      (fun q : ((CliqueTreeData × ℕ) × ℕ) × ℕ ↦
        isAnc q.1.1.1.parents q.1.1.2 q.2 && !(q.2 == q.1.1.2) &&
          !(q.1.1.1.bags.getD q.2 []).getD q.1.2 false)
      (encPair EIn encUnary) encBool := by
    let EQ := encPair EIn encUnary
    have hct' : ComputableInPolyTime (fun q : ((CliqueTreeData × ℕ) × ℕ) × ℕ ↦ q.1.1.1)
        EQ encCliqueTreeData := by polytime
    have hK : ComputableInPolyTime (fun q : ((CliqueTreeData × ℕ) × ℕ) × ℕ ↦ q.1.1.2)
        EQ encUnary := by polytime
    have hv : ComputableInPolyTime (fun q : ((CliqueTreeData × ℕ) × ℕ) × ℕ ↦ q.1.2)
        EQ encUnary := by polytime
    have hM : ComputableInPolyTime (fun q : ((CliqueTreeData × ℕ) × ℕ) × ℕ ↦ q.2)
        EQ encUnary := by polytime
    have hanc := computableInPolyTime_isAnc.comp
      (((encCliqueTreeData_parents_polyTime hct').prod hK).prod hM)
    have hne := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hM hK)
    have hbagM := ComputableInPolyTime.listGetDWithInput
      (encCliqueTreeData_bags_polyTime hct') hM []
    have hnv := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsGetDWithInput hbagM hv false)
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hanc hne) hnv
  have hres := ComputableInPolyTime.filterWithInput
    (test := fun (p : (CliqueTreeData × ℕ) × ℕ) (M : ℕ) ↦
      isAnc p.1.1.parents p.1.2 M && !(M == p.1.2) && !(p.1.1.bags.getD M []).getD p.2 false)
    hrange htest
  exact hres.of_enc_eq fun _ ↦ congrArg (encList encUnary) rfl

private theorem computableInPolyTime_buildClosureCapTable :
    ComputableInPolyTime
      (fun p : ((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ ↦
        buildClosureCapTable p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encCliqueTreeData (encList encIntBin))
        (encList encNat)) encUnary) encUnary) encUnary)
      (encList (encList encNat)) := by
  let EIn := encPair (encPair (encPair (encPair (encPair encCliqueTreeData (encList encIntBin))
    (encList encNat)) encUnary) encUnary) encUnary
  have hct : ComputableInPolyTime
      (fun p : ((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.1.1)
      EIn encCliqueTreeData := by polytime
  have hw : ComputableInPolyTime
      (fun p : ((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.1.2)
      EIn (encList encIntBin) := by polytime
  have hK : ComputableInPolyTime
      (fun p : ((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.2)
      EIn encUnary := by polytime
  have hQ : ComputableInPolyTime
      (fun p : ((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.2)
      EIn encUnary := by polytime
  have hv : ComputableInPolyTime
      (fun p : ((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ ↦ p.2)
      EIn encUnary := by polytime
  have hn := (ComputableInPolyTime.length_list encIntBin).comp hw
  have huList := computableInPolyTime_closureUList.comp ((((hct.prod hn).prod hK).prod hQ).prod hv)
  have hfList := computableInPolyTime_closureFList.comp ((hct.prod hK).prod hv)
  have hbigCap : ComputableInPolyTime
      (fun p : ((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ ↦
        1 + ((closureUList p.1.1.1.1.1 p.1.1.1.1.2.length p.1.1.2 p.1.2 p.2).map
          fun u ↦ (p.1.1.1.1.2.getD u 0).toNat).sum) EIn encNat := by
    have hitem : ComputableInPolyTime
        (fun q : List ℤ × ℕ ↦ (q.1.getD q.2 0).toNat) (encPair (encList encIntBin) encUnary)
        encNat :=
      ComputableInPolyTime.intBin_toNat.comp
        (ComputableInPolyTime.listGetDWithInput
          (ComputableInPolyTime.fst (encList encIntBin) encUnary)
          (ComputableInPolyTime.snd (encList encIntBin) encUnary) 0)
    have hmap := ComputableInPolyTime.mapWith hitem hw huList
    have hsum := ComputableInPolyTime.binary_sum.comp hmap
    exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1) hsum
  -- Bundle `(p, ((uList, fList), bigCap))` as parameter for the 2D `mapWith`.
  let EPar := encPair EIn (encPair (encPair (encList encUnary) (encList encUnary)) encNat)
  have hpar := ComputableInPolyTime.id'.prod ((huList.prod hfList).prod hbigCap)
  have htot : ComputableInPolyTime
      (fun p : ((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ ↦
        2 + (closureUList p.1.1.1.1.1 p.1.1.1.1.2.length p.1.1.2 p.1.2 p.2).length +
          (closureFList p.1.1.1.1.1 p.1.1.2 p.2).length) EIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
        ((ComputableInPolyTime.length_list encUnary).comp huList))
      ((ComputableInPolyTime.length_list encUnary).comp hfList)
  have hrange_a := ComputableInPolyTime.unary_range' htot
  let EA := encPair EPar encUnary
  let EB := encPair EA encUnary
  have hcell : ComputableInPolyTime
      (fun q : (((((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ) ×
          ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ ↦
        let kU := q.1.1.2.1.1.length
        if q.1.2 == 0 && decide (2 ≤ q.2) && decide (q.2 < 2 + kU) then
          (q.1.1.1.1.1.1.1.2.getD (q.1.1.2.1.1.getD (q.2 - 2) 0) 0).toNat
        else if decide (2 ≤ q.1.2) && decide (q.1.2 < 2 + kU) && decide (2 + kU ≤ q.2) then
          if (q.1.1.1.1.1.1.1.1.bags.getD (q.1.1.2.1.2.getD (q.2 - (2 + kU)) 0) []).getD
              (q.1.1.2.1.1.getD (q.1.2 - 2) 0) false then
            q.1.1.2.2
          else 0
        else if decide (2 + kU ≤ q.1.2) && q.2 == 1 then
          nodeSurplus q.1.1.1.1.1.1.1.1.parents q.1.1.1.1.1.1.2
            (q.1.1.2.1.2.getD (q.1.2 - (2 + kU)) 0)
        else 0) EB encNat := by
    have hq_p : ComputableInPolyTime
        (fun q : (((((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ) ×
            ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ ↦ q.1.1.1) EB EIn := by polytime
    have hct_q := hct.comp hq_p
    have hw_q := hw.comp hq_p
    have hdp_q : ComputableInPolyTime
        (fun q : (((((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ) ×
            ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ ↦ q.1.1.1.1.1.1.2) EB (encList encNat) := by polytime
    have huL_q : ComputableInPolyTime
        (fun q : (((((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ) ×
            ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ ↦ q.1.1.2.1.1) EB (encList encUnary) := by polytime
    have hfL_q : ComputableInPolyTime
        (fun q : (((((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ) ×
            ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ ↦ q.1.1.2.1.2) EB (encList encUnary) := by polytime
    have hbig_q : ComputableInPolyTime
        (fun q : (((((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ) ×
            ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ ↦ q.1.1.2.2) EB encNat := by polytime
    have ha_q : ComputableInPolyTime
        (fun q : (((((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ) ×
            ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ ↦ q.1.2) EB encUnary := by polytime
    have hb_q : ComputableInPolyTime
        (fun q : (((((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ) ×
            ((List ℕ × List ℕ) × ℕ)) × ℕ) × ℕ ↦ q.2) EB encUnary := by polytime
    have hkU2 := ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
      ((ComputableInPolyTime.length_list encUnary).comp huL_q)
    have hc1_raw := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq ha_q (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 2).prod hb_q)))
      (ComputableInPolyTime.unary_lt.comp (hb_q.prod hkU2))
    have hc1 := decide_eq_true_polyTime hc1_raw
    have hc2_raw := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 2).prod ha_q))
        (ComputableInPolyTime.unary_lt.comp (ha_q.prod hkU2)))
      (ComputableInPolyTime.unary_le.comp (hkU2.prod hb_q))
    have hc2 := decide_eq_true_polyTime hc2_raw
    have hc3_raw := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_le.comp (hkU2.prod ha_q))
      (ComputableInPolyTime.unary_beq hb_q (ComputableInPolyTime.const 1))
    have hc3 := decide_eq_true_polyTime hc3_raw
    have hbr1 := ComputableInPolyTime.intBin_toNat.comp
      (ComputableInPolyTime.listGetDWithInput hw_q
        (ComputableInPolyTime.listGetDWithInput huL_q
          (ComputableInPolyTime.unary_sub' hb_q (ComputableInPolyTime.const 2)) 0) 0)
    have hhit_raw := ComputableInPolyTime.bitsGetDWithInput
      (ComputableInPolyTime.listGetDWithInput (encCliqueTreeData_bags_polyTime hct_q)
        (ComputableInPolyTime.listGetDWithInput hfL_q
          (ComputableInPolyTime.unary_sub' hb_q hkU2) 0) [])
      (ComputableInPolyTime.listGetDWithInput huL_q
        (ComputableInPolyTime.unary_sub' ha_q (ComputableInPolyTime.const 2)) 0) false
    have hhit := decide_eq_true_polyTime hhit_raw
    have hbr2 := ComputableInPolyTime.ite_decide hhit hbig_q (ComputableInPolyTime.const 0)
    have hbr3 := computableInPolyTime_nodeSurplus.comp
      (((encCliqueTreeData_parents_polyTime hct_q).prod hdp_q).prod
        (ComputableInPolyTime.listGetDWithInput hfL_q
          (ComputableInPolyTime.unary_sub' ha_q hkU2) 0))
    have hres := ComputableInPolyTime.ite_decide hc1 hbr1
      (ComputableInPolyTime.ite_decide hc2 hbr2
        (ComputableInPolyTime.ite_decide hc3 hbr3 (ComputableInPolyTime.const 0)))
    exact hres
  have hrange_b : ComputableInPolyTime
      (fun q : ((((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ) ×
          ((List ℕ × List ℕ) × ℕ)) × ℕ ↦
        List.range (2 + q.1.2.1.1.length + q.1.2.1.2.length)) EA (encList encUnary) := by
    have huL_a : ComputableInPolyTime
        (fun q : ((((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ) ×
            ((List ℕ × List ℕ) × ℕ)) × ℕ ↦ q.1.2.1.1) EA (encList encUnary) := by polytime
    have hfL_a : ComputableInPolyTime
        (fun q : ((((((CliqueTreeData × List ℤ) × List ℕ) × ℕ) × ℕ) × ℕ) ×
            ((List ℕ × List ℕ) × ℕ)) × ℕ ↦ q.1.2.1.2) EA (encList encUnary) := by polytime
    exact ComputableInPolyTime.unary_range'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
          ((ComputableInPolyTime.length_list encUnary).comp huL_a))
        ((ComputableInPolyTime.length_list encUnary).comp hfL_a))
  have hrow := ComputableInPolyTime.mapWith hcell ComputableInPolyTime.id' hrange_b
  have hres := ComputableInPolyTime.mapWith hrow hpar hrange_a
  exact hres.of_enc_eq fun _ ↦ congrArg (encList (encList encNat)) rfl

private theorem computableInPolyTime_dpCandidate :
    ComputableInPolyTime
      (fun p : (((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) × ℕ ↦
        dpCandidate p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encPair encCliqueTreeData (encList encIntBin))
        (encList encNat)) (encList encBits)) encUnary) encUnary) encUnary)
      (encPair encNat encBits) := by
  let EIn := encPair (encPair (encPair (encPair (encPair
    (encPair encCliqueTreeData (encList encIntBin))
    (encList encNat)) (encList encBits)) encUnary) encUnary) encUnary
  have hct : ComputableInPolyTime
      (fun p : (((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) × ℕ ↦
        p.1.1.1.1.1.1) EIn encCliqueTreeData := by polytime
  have hw : ComputableInPolyTime
      (fun p : (((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) × ℕ ↦
        p.1.1.1.1.1.2) EIn (encList encIntBin) := by polytime
  have hdpVal : ComputableInPolyTime
      (fun p : (((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) × ℕ ↦
        p.1.1.1.1.2) EIn (encList encNat) := by polytime
  have hdpSol : ComputableInPolyTime
      (fun p : (((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) × ℕ ↦
        p.1.1.1.2) EIn (encList encBits) := by polytime
  have hK : ComputableInPolyTime
      (fun p : (((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) × ℕ ↦
        p.1.1.2) EIn encUnary := by polytime
  have hQ : ComputableInPolyTime
      (fun p : (((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) × ℕ ↦
        p.1.2) EIn encUnary := by polytime
  have hv : ComputableInPolyTime
      (fun p : (((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) × ℕ ↦
        p.2) EIn encUnary := by polytime
  have hn := (ComputableInPolyTime.length_list encIntBin).comp hw
  have hm := (ComputableInPolyTime.length_list (encOption encUnary)).comp
    (encCliqueTreeData_parents_polyTime hct)
  have huList := computableInPolyTime_closureUList.comp ((((hct.prod hn).prod hK).prod hQ).prod hv)
  have hcap := computableInPolyTime_buildClosureCapTable.comp
    (((((hct.prod hw).prod hdpVal).prod hK).prod hQ).prod hv)
  have hcut := computableInPolyTime_edmondsKarpMinCut.comp hcap
  -- Build `cBits`.
  let ECPar := encPair (encPair (encList encIntBin) encUnary) (encPair (encList encUnary) encBits)
  have hcPar := (hw.prod hv).prod (huList.prod hcut)
  have hcBitItem : ComputableInPolyTime
      (fun q : ((List ℤ × ℕ) × (List ℕ × List Bool)) × ℕ ↦
        (q.2 == q.1.1.2) || (List.range q.1.2.1.length).any fun i ↦
          (q.1.2.1.getD i 0 == q.2) && decide (0 < q.1.1.1.getD q.2 0) &&
            q.1.2.2.getD (2 + i) false) (encPair ECPar encUnary) encBool := by
    let EQ := encPair ECPar encUnary
    have hq_w : ComputableInPolyTime (fun q : ((List ℤ × ℕ) × (List ℕ × List Bool)) × ℕ ↦ q.1.1.1)
        EQ (encList encIntBin) := by polytime
    have hq_v : ComputableInPolyTime (fun q : ((List ℤ × ℕ) × (List ℕ × List Bool)) × ℕ ↦ q.1.1.2)
        EQ encUnary := by polytime
    have hq_uL : ComputableInPolyTime (fun q : ((List ℤ × ℕ) × (List ℕ × List Bool)) × ℕ ↦ q.1.2.1)
        EQ (encList encUnary) := by polytime
    have hq_x : ComputableInPolyTime (fun q : ((List ℤ × ℕ) × (List ℕ × List Bool)) × ℕ ↦ q.2)
        EQ encUnary := by polytime
    have hrU := ComputableInPolyTime.unary_range'
      ((ComputableInPolyTime.length_list encUnary).comp hq_uL)
    have htest : ComputableInPolyTime
        (fun r : (((List ℤ × ℕ) × (List ℕ × List Bool)) × ℕ) × ℕ ↦
          (r.1.1.2.1.getD r.2 0 == r.1.2) && decide (0 < r.1.1.1.1.getD r.1.2 0) &&
            r.1.1.2.2.getD (2 + r.2) false) (encPair EQ encUnary) encBool := by
      let ER := encPair EQ encUnary
      have hr_w : ComputableInPolyTime
          (fun r : (((List ℤ × ℕ) × (List ℕ × List Bool)) × ℕ) × ℕ ↦ r.1.1.1.1)
          ER (encList encIntBin) := by polytime
      have hr_uL : ComputableInPolyTime
          (fun r : (((List ℤ × ℕ) × (List ℕ × List Bool)) × ℕ) × ℕ ↦ r.1.1.2.1)
          ER (encList encUnary) := by polytime
      have hr_cut : ComputableInPolyTime
          (fun r : (((List ℤ × ℕ) × (List ℕ × List Bool)) × ℕ) × ℕ ↦ r.1.1.2.2)
          ER encBits := by polytime
      have hr_x : ComputableInPolyTime
          (fun r : (((List ℤ × ℕ) × (List ℕ × List Bool)) × ℕ) × ℕ ↦ r.1.2)
          ER encUnary := by polytime
      have hr_i : ComputableInPolyTime
          (fun r : (((List ℤ × ℕ) × (List ℕ × List Bool)) × ℕ) × ℕ ↦ r.2)
          ER encUnary := by polytime
      have h1 := ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.listGetDWithInput hr_uL hr_i 0) hr_x
      have h2 := ComputableInPolyTime.intBin_lt' (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.listGetDWithInput hr_w hr_x 0)
      have h3 := ComputableInPolyTime.bitsGetDWithInput hr_cut
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) hr_i) false
      exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3
    have hany := ComputableInPolyTime.anyWithInput
      (test := fun (q : ((List ℤ × ℕ) × (List ℕ × List Bool)) × ℕ) (i : ℕ) ↦
        (q.1.2.1.getD i 0 == q.2) && decide (0 < q.1.1.1.getD q.2 0) &&
          q.1.2.2.getD (2 + i) false)
      hrU htest
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.unary_beq hq_x hq_v) hany
  have hcBits : ComputableInPolyTime
      (fun p : (((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) × ℕ ↦
        (List.range p.1.1.1.1.1.2.length).map fun x ↦
          (x == p.2) ||
            (List.range (closureUList p.1.1.1.1.1.1 p.1.1.1.1.1.2.length
              p.1.1.2 p.1.2 p.2).length).any fun i ↦
              ((closureUList p.1.1.1.1.1.1 p.1.1.1.1.1.2.length p.1.1.2 p.1.2 p.2).getD i 0 == x) &&
                decide (0 < p.1.1.1.1.1.2.getD x 0) &&
                (edmondsKarpMinCut (buildClosureCapTable p.1.1.1.1.1.1 p.1.1.1.1.1.2
                  p.1.1.1.1.2 p.1.1.2 p.1.2 p.2)).getD (2 + i) false) EIn encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWith hcBitItem hcPar (ComputableInPolyTime.unary_range' hn))
  -- Build `survList`.
  let ESPar := encPair (encPair (encPair encCliqueTreeData encUnary) encUnary) encBits
  have hsPar := ((hct.prod hn).prod hK).prod hcBits
  have hsurvTest : ComputableInPolyTime
      (fun q : (((CliqueTreeData × ℕ) × ℕ) × List Bool) × ℕ ↦
        isAnc q.1.1.1.1.parents q.1.1.2 q.2 && !(q.2 == q.1.1.2) &&
          !((List.range q.1.1.1.2).any fun x ↦
            (q.1.1.1.1.bags.getD q.2 []).getD x false && q.1.2.getD x false) &&
          ((List.range q.1.1.1.2).any fun x ↦
            (parentBagBits q.1.1.1.1 q.2).getD x false && q.1.2.getD x false))
      (encPair ESPar encUnary) encBool := by
    let EQ := encPair ESPar encUnary
    have hq_ct : ComputableInPolyTime (fun q : (((CliqueTreeData × ℕ) × ℕ) × List Bool) × ℕ ↦
        q.1.1.1.1) EQ encCliqueTreeData := by polytime
    have hq_n : ComputableInPolyTime (fun q : (((CliqueTreeData × ℕ) × ℕ) × List Bool) × ℕ ↦
        q.1.1.1.2) EQ encUnary := by polytime
    have hq_K : ComputableInPolyTime (fun q : (((CliqueTreeData × ℕ) × ℕ) × List Bool) × ℕ ↦
        q.1.1.2) EQ encUnary := by polytime
    have hq_c : ComputableInPolyTime (fun q : (((CliqueTreeData × ℕ) × ℕ) × List Bool) × ℕ ↦
        q.1.2) EQ encBits := by polytime
    have hq_Z : ComputableInPolyTime (fun q : (((CliqueTreeData × ℕ) × ℕ) × List Bool) × ℕ ↦
        q.2) EQ encUnary := by polytime
    have h1 := computableInPolyTime_isAnc.comp
      (((encCliqueTreeData_parents_polyTime hq_ct).prod hq_K).prod hq_Z)
    have h2 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hq_Z hq_K)
    have hrn := ComputableInPolyTime.unary_range' hq_n
    have hpairAny : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × ℕ ↦
          p.1.1.getD p.2 false && p.1.2.getD p.2 false)
        (encPair (encPair encBits encBits) encUnary) encBool :=
      ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput
          ((ComputableInPolyTime.fst encBits encBits).comp
            (ComputableInPolyTime.fst (encPair encBits encBits) encUnary))
          (ComputableInPolyTime.snd (encPair encBits encBits) encUnary) false)
        (ComputableInPolyTime.bitsGetDWithInput
          ((ComputableInPolyTime.snd encBits encBits).comp
            (ComputableInPolyTime.fst (encPair encBits encBits) encUnary))
          (ComputableInPolyTime.snd (encPair encBits encBits) encUnary) false)
    have hbagZ := ComputableInPolyTime.listGetDWithInput
      (encCliqueTreeData_bags_polyTime hq_ct) hq_Z []
    have hpBagZ := computableInPolyTime_parentBagBits.comp (hq_ct.prod hq_Z)
    have h3 := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.anyWith hpairAny (hbagZ.prod hq_c) hrn)
    have h4 := ComputableInPolyTime.anyWith hpairAny (hpBagZ.prod hq_c) hrn
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4
  have hsurvList := ComputableInPolyTime.filterWith hsurvTest hsPar
    (ComputableInPolyTime.unary_range' hm)
  -- Compute `cWeight`, `survWeight`, `candVal`, and `candSol`.
  have hcWtItem : ComputableInPolyTime
      (fun q : (List ℤ × List Bool) × ℕ ↦ if q.1.2.getD q.2 false then q.1.1.getD q.2 0 else 0)
      (encPair (encPair (encList encIntBin) encBits) encUnary) encIntBin := by
    let EQ := encPair (encPair (encList encIntBin) encBits) encUnary
    have hq1 := ComputableInPolyTime.fst (encPair (encList encIntBin) encBits) encUnary
    have hqx := ComputableInPolyTime.snd (encPair (encList encIntBin) encBits) encUnary
    have hqw := (ComputableInPolyTime.fst (encList encIntBin) encBits).comp hq1
    have hqc := (ComputableInPolyTime.snd (encList encIntBin) encBits).comp hq1
    have hcond := decide_eq_true_polyTime (ComputableInPolyTime.bitsGetDWithInput hqc hqx false)
    have hres := ComputableInPolyTime.ite_decide hcond
      (ComputableInPolyTime.listGetDWithInput hqw hqx 0) (ComputableInPolyTime.const 0)
    exact hres
  have hcWeight := ComputableInPolyTime.intBin_sum.comp
    (ComputableInPolyTime.mapWith hcWtItem (hw.prod hcBits)
      (ComputableInPolyTime.unary_range' hn))
  have hsurvItem : ComputableInPolyTime
      (fun q : List ℕ × ℕ ↦ q.1.getD q.2 0) (encPair (encList encNat) encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst (encList encNat) encUnary)
      (ComputableInPolyTime.snd (encList encNat) encUnary) 0
  have hsurvWeight := ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.mapWith hsurvItem hdpVal hsurvList)
  have hcandVal := computableInPolyTime_natMin.comp
    ((computableInPolyTime_weightBound.comp hw).prod
      (ComputableInPolyTime.intBin_toNat.comp
        (ComputableInPolyTime.intBin_add' hcWeight
          (ComputableInPolyTime.intBin_natCast.comp hsurvWeight))))
  have hsolItem : ComputableInPolyTime
      (fun q : ((List (List Bool) × List Bool) × List ℕ) × ℕ ↦
        q.1.1.2.getD q.2 false || q.1.2.any fun Z ↦ (q.1.1.1.getD Z []).getD q.2 false)
      (encPair (encPair (encPair (encList encBits) encBits) (encList encUnary)) encUnary)
      encBool := by
    let EQ := encPair (encPair (encPair (encList encBits) encBits) (encList encUnary)) encUnary
    have hq_sol : ComputableInPolyTime
        (fun q : ((List (List Bool) × List Bool) × List ℕ) × ℕ ↦ q.1.1.1)
        EQ (encList encBits) := by polytime
    have hq_c : ComputableInPolyTime
        (fun q : ((List (List Bool) × List Bool) × List ℕ) × ℕ ↦ q.1.1.2) EQ encBits := by polytime
    have hq_sL : ComputableInPolyTime
        (fun q : ((List (List Bool) × List Bool) × List ℕ) × ℕ ↦ q.1.2)
        EQ (encList encUnary) := by polytime
    have hq_x : ComputableInPolyTime
        (fun q : ((List (List Bool) × List Bool) × List ℕ) × ℕ ↦ q.2) EQ encUnary := by polytime
    have htest : ComputableInPolyTime
        (fun r : (List (List Bool) × ℕ) × ℕ ↦ (r.1.1.getD r.2 []).getD r.1.2 false)
        (encPair (encPair (encList encBits) encUnary) encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput
        (ComputableInPolyTime.listGetDWithInput
          ((ComputableInPolyTime.fst (encList encBits) encUnary).comp
            (ComputableInPolyTime.fst (encPair (encList encBits) encUnary) encUnary))
          (ComputableInPolyTime.snd (encPair (encList encBits) encUnary) encUnary) [])
        ((ComputableInPolyTime.snd (encList encBits) encUnary).comp
          (ComputableInPolyTime.fst (encPair (encList encBits) encUnary) encUnary)) false
    have hany := ComputableInPolyTime.anyWith htest (hq_sol.prod hq_x) hq_sL
    have hres := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bitsGetDWithInput hq_c hq_x false) hany
    exact hres
  have hcandSol := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWith hsolItem ((hdpSol.prod hcBits).prod hsurvList)
      (ComputableInPolyTime.unary_range' hn))
  have hres := hcandVal.prod hcandSol
  exact hres.of_enc_eq fun _ ↦ congrArg (encPair encNat encBits) rfl

private theorem computableInPolyTime_dpBestForQ :
    ComputableInPolyTime
      (fun p : (((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) ×
          (ℕ × List Bool) ↦
        dpBestForQ p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encPair encCliqueTreeData (encList encIntBin))
        (encList encNat)) (encList encBits)) encUnary) encUnary) (encPair encNat encBits))
      (encPair encNat encBits) := by
  let EPar := encPair (encPair (encPair (encPair
    (encPair encCliqueTreeData (encList encIntBin))
    (encList encNat)) (encList encBits)) encUnary) encUnary
  let EAcc := encPair encNat encBits
  let EIn := encPair EPar EAcc
  have hpar := ComputableInPolyTime.fst EPar EAcc
  have hinit := ComputableInPolyTime.snd EPar EAcc
  have hw : ComputableInPolyTime
      (fun p : (((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) ×
          (ℕ × List Bool) ↦ p.1.1.1.1.1.2) EIn (encList encIntBin) := by polytime
  have hrange := ComputableInPolyTime.unary_range'
    ((ComputableInPolyTime.length_list encIntBin).comp hw)
  have hstep : ComputableInPolyTime
      (fun q : (((((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) ×
          (ℕ × List Bool)) × ℕ) ↦
        if (q.1.1.1.1.1.1.1.bags.getD q.1.1.2 []).getD q.2 false &&
            (q.1.1.1.1.1.1.1.bags.getD q.1.1.1.2 []).getD q.2 false &&
            !(parentBagBits q.1.1.1.1.1.1.1 q.1.1.1.2).getD q.2 false then
          let cand := dpCandidate q.1.1.1.1.1.1.1 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.1.2
            q.1.1.1.2 q.1.1.2 q.2
          if q.1.2.1 < cand.1 then cand else q.1.2
        else q.1.2) (encPair (encPair EPar EAcc) encUnary) EAcc := by
    let EQ := encPair (encPair EPar EAcc) encUnary
    have hq_par : ComputableInPolyTime
        (fun q : (((((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) ×
            (ℕ × List Bool)) × ℕ) ↦ q.1.1) EQ EPar :=
      (ComputableInPolyTime.fst EPar EAcc).comp
        (ComputableInPolyTime.fst (encPair EPar EAcc) encUnary)
    have hq_acc : ComputableInPolyTime
        (fun q : (((((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) ×
            (ℕ × List Bool)) × ℕ) ↦ q.1.2) EQ EAcc :=
      (ComputableInPolyTime.snd EPar EAcc).comp
        (ComputableInPolyTime.fst (encPair EPar EAcc) encUnary)
    have hq_v := ComputableInPolyTime.snd (encPair EPar EAcc) encUnary
    have hq_ct : ComputableInPolyTime
        (fun q : (((((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) ×
            (ℕ × List Bool)) × ℕ) ↦ q.1.1.1.1.1.1.1) EQ encCliqueTreeData := by polytime
    have hq_K : ComputableInPolyTime
        (fun q : (((((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) ×
            (ℕ × List Bool)) × ℕ) ↦ q.1.1.1.2) EQ encUnary := by polytime
    have hq_Q : ComputableInPolyTime
        (fun q : (((((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) ×
            (ℕ × List Bool)) × ℕ) ↦ q.1.1.2) EQ encUnary := by polytime
    have hbags := encCliqueTreeData_bags_polyTime hq_ct
    have hcond_raw := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput
          (ComputableInPolyTime.listGetDWithInput hbags hq_Q []) hq_v false)
        (ComputableInPolyTime.bitsGetDWithInput
          (ComputableInPolyTime.listGetDWithInput hbags hq_K []) hq_v false))
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsGetDWithInput
          (computableInPolyTime_parentBagBits.comp (hq_ct.prod hq_K)) hq_v false))
    have hcond := decide_eq_true_polyTime hcond_raw
    have hcand := computableInPolyTime_dpCandidate.comp (hq_par.prod hq_v)
    have hlt := ComputableInPolyTime.binary_lt'
      ((ComputableInPolyTime.fst encNat encBits).comp hq_acc)
      ((ComputableInPolyTime.fst encNat encBits).comp hcand)
    have hpick := ComputableInPolyTime.ite_decide hlt hcand hq_acc
    have hres := ComputableInPolyTime.ite_decide hcond hpick hq_acc
    exact hres
  let inv (p : (((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) ×
      (ℕ × List Bool)) (_ : List ℕ) (acc : ℕ × List Bool) : Prop :=
    (encNat acc.1).length ≤ (encNat p.2.1).length + (encNat (weightBound p.1.1.1.1.1.2)).length ∧
    acc.2.length ≤ p.2.2.length + p.1.1.1.1.1.2.length
  let sz (p : (((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ) ×
      (ℕ × List Bool)) : ℕ :=
    2 * ((encNat p.2.1).length + (encNat (weightBound p.1.1.1.1.1.2)).length) + 1 +
      (p.2.2.length + p.1.1.1.1.1.2.length)
  have hsz_poly : PolyBounded (fun p ↦ (EIn p).length) sz := by
    have h1 : PolyBounded (fun p ↦ (EIn p).length) (fun p ↦ (encNat p.2.1).length) :=
      ((ComputableInPolyTime.fst encNat encBits).comp hinit).polyBounded_length
    have h2 : PolyBounded (fun p ↦ (EIn p).length)
        (fun p ↦ (encNat (weightBound p.1.1.1.1.1.2)).length) :=
      (computableInPolyTime_weightBound.comp hw).polyBounded_length
    have h3 : PolyBounded (fun p ↦ (EIn p).length) (fun p ↦ p.2.2.length) :=
      (ComputableInPolyTime.length_bits.comp
        ((ComputableInPolyTime.snd encNat encBits).comp hinit)).polyBounded
    have h4 : PolyBounded (fun p ↦ (EIn p).length) (fun p ↦ p.1.1.1.1.1.2.length) :=
      ((ComputableInPolyTime.length_list encIntBin).comp hw).polyBounded
    exact (((PolyBounded.const 2).mul (h1.add h2)).add (.const 1)).add (h3.add h4)
  have hres := (ComputableInPolyTime.foldlWith_spec (encB := EAcc)
    (step := fun (par : ((((CliqueTreeData × List ℤ) × List ℕ) × List (List Bool)) × ℕ) × ℕ)
        (acc : ℕ × List Bool) (v : ℕ) ↦
      if (par.1.1.1.1.1.bags.getD par.2 []).getD v false &&
          (par.1.1.1.1.1.bags.getD par.1.2 []).getD v false &&
          !(parentBagBits par.1.1.1.1.1 par.1.2).getD v false then
        let cand := dpCandidate par.1.1.1.1.1 par.1.1.1.1.2 par.1.1.1.2 par.1.1.2 par.1.2 par.2 v
        if acc.1 < cand.1 then cand else acc
      else acc)
    hpar hrange hinit hstep inv
    (fun _ ↦ ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩)
    (fun p _ acc v _ ⟨h1, h2⟩ ↦ by
      dsimp only
      split_ifs with hc hlt
      · obtain ⟨hb1, hb2⟩ := dpCandidate_bounds p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2
          p.1.1.1.2 p.1.1.2 p.1.2 v
        exact ⟨(length_encNat_mono hb1).trans (Nat.le_add_left _ _),
          by rw [hb2]; exact Nat.le_add_left _ _⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩)
    hsz_poly
    (fun p _ acc _ ⟨h1, h2⟩ ↦ by
      change (encPair encNat encBits acc).length ≤ sz p
      dsimp only [sz]
      enc_len)).1
  exact hres.of_enc_eq fun _ ↦ congrArg EAcc rfl

private theorem computableInPolyTime_dpNodeStep :
    ComputableInPolyTime
      (fun p : ((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ ↦
        dpNodeStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encCliqueTreeData (encList encIntBin))
        (encPair (encList encNat) (encList encBits))) encUnary)
      (encPair (encList encNat) (encList encBits)) := by
  let ESt := encPair (encList encNat) (encList encBits)
  let EIn := encPair (encPair (encPair encCliqueTreeData (encList encIntBin)) ESt) encUnary
  have hct : ComputableInPolyTime
      (fun p : ((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ ↦ p.1.1.1)
      EIn encCliqueTreeData := by polytime
  have hw : ComputableInPolyTime
      (fun p : ((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ ↦ p.1.1.2)
      EIn (encList encIntBin) := by polytime
  have hdpVal : ComputableInPolyTime
      (fun p : ((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ ↦ p.1.2.1)
      EIn (encList encNat) := by polytime
  have hdpSol : ComputableInPolyTime
      (fun p : ((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ ↦ p.1.2.2)
      EIn (encList encBits) := by polytime
  have hK : ComputableInPolyTime
      (fun p : ((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ ↦ p.2)
      EIn encUnary := by polytime
  have hn := (ComputableInPolyTime.length_list encIntBin).comp hw
  have hpars := encCliqueTreeData_parents_polyTime hct
  have hm := (ComputableInPolyTime.length_list (encOption encUnary)).comp hpars
  have hrm := ComputableInPolyTime.unary_range' hm
  have hchList := ComputableInPolyTime.filterWith computableInPolyTime_isChildBool
    (hpars.prod hK) hrm
  have hvalItem : ComputableInPolyTime
      (fun q : List ℕ × ℕ ↦ q.1.getD q.2 0) (encPair (encList encNat) encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst (encList encNat) encUnary)
      (ComputableInPolyTime.snd (encList encNat) encUnary) 0
  have hval0 := computableInPolyTime_natMin.comp
    ((computableInPolyTime_weightBound.comp hw).prod
      (ComputableInPolyTime.binary_sum.comp
        (ComputableInPolyTime.mapWith hvalItem hdpVal hchList)))
  have hsol0Item : ComputableInPolyTime
      (fun q : (List (List Bool) × List ℕ) × ℕ ↦
        q.1.2.any fun Z ↦ (q.1.1.getD Z []).getD q.2 false)
      (encPair (encPair (encList encBits) (encList encUnary)) encUnary) encBool := by
    let EQ := encPair (encPair (encList encBits) (encList encUnary)) encUnary
    have hq_s : ComputableInPolyTime (fun q : (List (List Bool) × List ℕ) × ℕ ↦ q.1.1)
        EQ (encList encBits) := by polytime
    have hq_c : ComputableInPolyTime (fun q : (List (List Bool) × List ℕ) × ℕ ↦ q.1.2)
        EQ (encList encUnary) := by polytime
    have hq_x : ComputableInPolyTime (fun q : (List (List Bool) × List ℕ) × ℕ ↦ q.2)
        EQ encUnary := by polytime
    have htest : ComputableInPolyTime
        (fun r : (List (List Bool) × ℕ) × ℕ ↦ (r.1.1.getD r.2 []).getD r.1.2 false)
        (encPair (encPair (encList encBits) encUnary) encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput
        (ComputableInPolyTime.listGetDWithInput
          ((ComputableInPolyTime.fst (encList encBits) encUnary).comp
            (ComputableInPolyTime.fst (encPair (encList encBits) encUnary) encUnary))
          (ComputableInPolyTime.snd (encPair (encList encBits) encUnary) encUnary) [])
        ((ComputableInPolyTime.snd (encList encBits) encUnary).comp
          (ComputableInPolyTime.fst (encPair (encList encBits) encUnary) encUnary)) false
    exact ComputableInPolyTime.anyWith htest (hq_s.prod hq_x) hq_c
  have hsol0 := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWith hsol0Item (hdpSol.prod hchList)
      (ComputableInPolyTime.unary_range' hn))
  let EAcc := encPair encNat encBits
  have hstepQ : ComputableInPolyTime
      (fun q : ((((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ) ×
          (ℕ × List Bool)) × ℕ ↦
        if isAnc q.1.1.1.1.1.parents q.1.1.2 q.2 then
          dpBestForQ q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2 q.2 q.1.2
        else q.1.2) (encPair (encPair EIn EAcc) encUnary) EAcc := by
    let EQ := encPair (encPair EIn EAcc) encUnary
    have hq_ct : ComputableInPolyTime
        (fun q : ((((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ) ×
            (ℕ × List Bool)) × ℕ ↦ q.1.1.1.1.1) EQ encCliqueTreeData := by polytime
    have hq_w : ComputableInPolyTime
        (fun q : ((((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ) ×
            (ℕ × List Bool)) × ℕ ↦ q.1.1.1.1.2) EQ (encList encIntBin) := by polytime
    have hq_dv : ComputableInPolyTime
        (fun q : ((((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ) ×
            (ℕ × List Bool)) × ℕ ↦ q.1.1.1.2.1) EQ (encList encNat) := by polytime
    have hq_ds : ComputableInPolyTime
        (fun q : ((((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ) ×
            (ℕ × List Bool)) × ℕ ↦ q.1.1.1.2.2) EQ (encList encBits) := by polytime
    have hq_K : ComputableInPolyTime
        (fun q : ((((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ) ×
            (ℕ × List Bool)) × ℕ ↦ q.1.1.2) EQ encUnary := by polytime
    have hq_acc : ComputableInPolyTime
        (fun q : ((((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ) ×
            (ℕ × List Bool)) × ℕ ↦ q.1.2) EQ EAcc := by polytime
    have hq_Q : ComputableInPolyTime
        (fun q : ((((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ) ×
            (ℕ × List Bool)) × ℕ ↦ q.2) EQ encUnary := by polytime
    have hcond := decide_eq_true_polyTime (computableInPolyTime_isAnc.comp
      (((encCliqueTreeData_parents_polyTime hq_ct).prod hq_K).prod hq_Q))
    have hthen := computableInPolyTime_dpBestForQ.comp
      ((((((hq_ct.prod hq_w).prod hq_dv).prod hq_ds).prod hq_K).prod hq_Q).prod hq_acc)
    have hres := ComputableInPolyTime.ite_decide hcond hthen hq_acc
    exact hres
  let inv (p : ((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ) (_ : List ℕ)
      (acc : ℕ × List Bool) : Prop :=
    acc.1 ≤ weightBound p.1.1.2 ∧ acc.2.length = p.1.1.2.length
  let sz (p : ((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ) : ℕ :=
    2 * (encNat (weightBound p.1.1.2)).length + 1 + p.1.1.2.length
  have hsz_poly : PolyBounded (fun p ↦ (EIn p).length) sz :=
    (((PolyBounded.const 2).mul (computableInPolyTime_weightBound.comp hw).polyBounded_length).add
      (.const 1)).add hn.polyBounded
  have hbest := (ComputableInPolyTime.foldlWith_spec (encB := EAcc)
    (step := fun (p : ((CliqueTreeData × List ℤ) × (List ℕ × List (List Bool))) × ℕ)
        (acc : ℕ × List Bool) (Q : ℕ) ↦
      if isAnc p.1.1.1.parents p.2 Q then
        dpBestForQ p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2 Q acc
      else acc)
    ComputableInPolyTime.id' hrm (hval0.prod hsol0) hstepQ inv
    (fun _ ↦ ⟨by dsimp only [Function.comp_apply]; rw [natMin_eq_min]; exact Nat.min_le_left _ _,
      by simp⟩)
    (fun p _ acc Q _ ⟨h1, h2⟩ ↦ by
      dsimp only [inv]
      split_ifs
      · exact dpBestForQ_bounds p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2 Q acc h1 h2
      · exact ⟨h1, h2⟩)
    hsz_poly
    (fun p _ acc _ ⟨h1, h2⟩ ↦ by
      change (encPair encNat encBits acc).length ≤ sz p
      have h1' := length_encNat_mono h1
      dsimp only [sz]
      enc_len)).1
  have hnewVal := (computableInPolyTime_listSet encNat).comp
    ((hdpVal.prod hK).prod ((ComputableInPolyTime.fst encNat encBits).comp hbest))
  have hnewSol := (computableInPolyTime_listSet encBits).comp
    ((hdpSol.prod hK).prod ((ComputableInPolyTime.snd encNat encBits).comp hbest))
  have hres := hnewVal.prod hnewSol
  exact hres.of_enc_eq fun _ ↦ congrArg ESt rfl

/-- **Polynomial-time computability of the bottom-up clique-tree DP** `runCliqueTreeDP`. -/
theorem computableInPolyTime_runCliqueTreeDP :
    ComputableInPolyTime (fun p : CliqueTreeData × List ℤ ↦ runCliqueTreeDP p.1 p.2)
      (encPair encCliqueTreeData (encList encIntBin))
      (encPair (encList encNat) (encList encBits)) := by
  let EIn := encPair encCliqueTreeData (encList encIntBin)
  let ESt := encPair (encList encNat) (encList encBits)
  have hct := ComputableInPolyTime.fst encCliqueTreeData (encList encIntBin)
  have hw := ComputableInPolyTime.snd encCliqueTreeData (encList encIntBin)
  have hn := (ComputableInPolyTime.length_list encIntBin).comp hw
  have hm := (ComputableInPolyTime.length_list (encOption encUnary)).comp
    (encCliqueTreeData_parents_polyTime hct)
  have hlist := (ComputableInPolyTime.listReverse encUnary).comp
    (ComputableInPolyTime.unary_range' hm)
  have hzeroRow := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.replicate hn (ComputableInPolyTime.const false))
  have hinit := (ComputableInPolyTime.replicate hm
      (ComputableInPolyTime.const (encOut := encNat) 0)).prod
    (ComputableInPolyTime.replicate hm hzeroRow)
  let inv (p : CliqueTreeData × List ℤ) (_ : List ℕ) (st : List ℕ × List (List Bool)) : Prop :=
    st.1.length = p.1.parents.length ∧
    st.2.length = p.1.parents.length ∧
    (∀ x ∈ st.1, x ≤ weightBound p.2) ∧
    (∀ b ∈ st.2, b.length = p.2.length)
  let sz (p : CliqueTreeData × List ℤ) : ℕ :=
    2 * (p.1.parents.length * (2 * (encNat (weightBound p.2)).length + 1)) + 1 +
      p.1.parents.length * (2 * p.2.length + 1)
  have hsz_poly : PolyBounded (fun p ↦ (EIn p).length) sz := by
    have hM := hm.polyBounded
    have hN := hn.polyBounded
    have hW := (computableInPolyTime_weightBound.comp hw).polyBounded_length
    exact (((PolyBounded.const 2).mul
      (hM.mul (((PolyBounded.const 2).mul hW).add (.const 1)))).add (.const 1)).add
      (hM.mul (((PolyBounded.const 2).mul hN).add (.const 1)))
  have hres := (ComputableInPolyTime.foldlWith_spec (encB := ESt)
    (step := fun (p : CliqueTreeData × List ℤ) ↦ dpNodeStep p.1 p.2)
    ComputableInPolyTime.id' hlist hinit computableInPolyTime_dpNodeStep inv
    (fun p ↦ ⟨by simp, by simp, fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; exact Nat.zero_le _,
      fun b hb ↦ by rw [List.eq_of_mem_replicate hb]; simp⟩)
    (fun p _ st K _ ⟨h1, h2, h3, h4⟩ ↦ dpNodeStep_bounds p.1 p.2 st K h1 h2 h3 h4)
    hsz_poly
    (fun p _ st _ ⟨h1, h2, h3, h4⟩ ↦ by
      have hv_len : (encList encNat st.1).length ≤
          p.1.parents.length * (2 * (encNat (weightBound p.2)).length + 1) := by
        rw [length_encList]
        have hs := List.sum_le_length_nsmul (st.1.map fun x ↦ 2 * (encNat x).length + 1)
          (2 * (encNat (weightBound p.2)).length + 1) (by
            intro y hy
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            have := length_encNat_mono (h3 x hx); omega)
        have hc : (st.1.map fun x ↦ 2 * (encNat x).length + 1).length = p.1.parents.length := by
          simp [h1]
        rw [hc] at hs
        simpa [Nat.mul_comm] using hs
      have hs_len : (encList encBits st.2).length ≤
          p.1.parents.length * (2 * p.2.length + 1) := by
        rw [length_encList]
        have hs := List.sum_le_length_nsmul (st.2.map fun b ↦ 2 * (encBits b).length + 1)
          (2 * p.2.length + 1) (by
            intro y hy
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
            have := h4 b hb; enc_len)
        have hc : (st.2.map fun b ↦ 2 * (encBits b).length + 1).length = p.1.parents.length := by
          simp [h2]
        rw [hc] at hs
        simpa [Nat.mul_comm] using hs
      change (encPair (encList encNat) (encList encBits) st).length ≤ sz p
      dsimp only [sz]
      enc_len)).1
  exact hres.of_enc_eq fun _ ↦ congrArg ESt rfl

end PolyTimeCertification

end Papers.arxiv_2604_20457
