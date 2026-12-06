module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.TractabilityCwSep

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certificates for `GF(4)` Matroid-Intersection Separator (`arXiv:2604.15274`)

This module proves polynomial-time computability (`ComputableInPolyTime`) for `gf4Entry` and
`gf4SepCut` defined and verified in `TractabilityCwSep`.

## Main results

* `Papers.«arxiv-2604.15274».computableInPolyTime_gf4Entry`: polynomial-time `GF(4)` matrix entry.
* `Papers.«arxiv-2604.15274».computableInPolyTime_gf4SepCut`: polynomial-time 2-approximate
  `(A, B)`-separating `GF(4)` cut-rank routine.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

private abbrev encMatElem : MatElem ↪ List Bool := encPair encBool encNat
private abbrev encBFSRow : (MatElem × List MatElem) ↪ List Bool :=
  encPair encMatElem (encList encMatElem)
private abbrev encBFSState : BFSState ↪ List Bool :=
  encPair (encOption (encList encMatElem)) (encList encBFSRow)
private abbrev encSepPar : SepPar ↪ List Bool :=
  encPair (encPair (encPair encMixedGraphInstance (encList encNat))
    (encPair (encList encMatElem) (encList encMatElem)))
    (encPair (encList encMatElem) (encPair encUnary encUnary))
private abbrev encSepState : SepState ↪ List Bool :=
  encPair (encOption (encList encMatElem)) (encList encMatElem)

theorem computableInPolyTime_gf4Entry :
    ComputableInPolyTime (fun p : (MixedGraphInstance × ℕ) × ℕ ↦ gf4Entry p.1.1 p.1.2 p.2)
      (encPair (encPair encMixedGraphInstance encNat) encNat) encGF4 := by
  let encIn := encPair (encPair encMixedGraphInstance encNat) encNat
  have he := computableInPolyTime_mndEdgeBool
  have ha := computableInPolyTime_mndArcBool
  have hb : ComputableInPolyTime
      (fun p : (MixedGraphInstance × ℕ) × ℕ ↦ mndArcBool p.1.1 p.2 p.1.2) encIn encBool :=
    computableInPolyTime_mndArcBool.comp
      ((((ComputableInPolyTime.fst encMixedGraphInstance encNat).comp
        (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)).prod
        ((ComputableInPolyTime.snd encMixedGraphInstance encNat).comp
          (ComputableInPolyTime.fst _ _)))
  exact (ComputableInPolyTime.ite' he (ComputableInPolyTime.const GF4.one)
    (ComputableInPolyTime.ite' ha (ComputableInPolyTime.const GF4.omega)
      (ComputableInPolyTime.ite' hb (ComputableInPolyTime.const GF4.omega2)
        (ComputableInPolyTime.const GF4.zero)))).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_gf4ColRank :
    ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × List MatElem ↦ gf4ColRank p.1.1 p.1.2 p.2)
      (encPair (encPair encMixedGraphInstance (encList encNat)) (encList encMatElem))
      encUnary := by
  let encGV := encPair encMixedGraphInstance (encList encNat)
  let encIn := encPair encGV (encList encMatElem)
  let encQ := encPair encIn encMatElem
  let encR := encPair encQ encNat
  have hQ_p : ComputableInPolyTime
      (fun q : ((MixedGraphInstance × List ℕ) × List MatElem) × MatElem ↦ q.1) encQ encIn :=
    ComputableInPolyTime.fst encIn encMatElem
  have hQ_e : ComputableInPolyTime
      (fun q : ((MixedGraphInstance × List ℕ) × List MatElem) × MatElem ↦ q.2) encQ encMatElem :=
    ComputableInPolyTime.snd encIn encMatElem
  have hQ_GV : ComputableInPolyTime
      (fun q : ((MixedGraphInstance × List ℕ) × List MatElem) × MatElem ↦ q.1.1) encQ encGV :=
    ((ComputableInPolyTime.fst encGV (encList encMatElem)).comp hQ_p).of_enc_eq fun _ ↦ rfl
  have hQ_G : ComputableInPolyTime
      (fun q : ((MixedGraphInstance × List ℕ) × List MatElem) × MatElem ↦ q.1.1.1)
      encQ encMixedGraphInstance :=
    ((ComputableInPolyTime.fst encMixedGraphInstance (encList encNat)).comp hQ_GV).of_enc_eq
      fun _ ↦ rfl
  have hQ_V : ComputableInPolyTime
      (fun q : ((MixedGraphInstance × List ℕ) × List MatElem) × MatElem ↦ q.1.1.2)
      encQ (encList encNat) :=
    ((ComputableInPolyTime.snd encMixedGraphInstance (encList encNat)).comp hQ_GV).of_enc_eq
      fun _ ↦ rfl
  have hQ_e1 : ComputableInPolyTime
      (fun q : ((MixedGraphInstance × List ℕ) × List MatElem) × MatElem ↦ q.2.1) encQ encBool :=
    ((ComputableInPolyTime.fst encBool encNat).comp hQ_e).of_enc_eq fun _ ↦ rfl
  have hQ_e2 : ComputableInPolyTime
      (fun q : ((MixedGraphInstance × List ℕ) × List MatElem) × MatElem ↦ q.2.2) encQ encNat :=
    ((ComputableInPolyTime.snd encBool encNat).comp hQ_e).of_enc_eq fun _ ↦ rfl
  have hcol : ComputableInPolyTime
      (fun q : ((MixedGraphInstance × List ℕ) × List MatElem) × MatElem ↦
        gf4MatCol q.1.1.1 q.1.1.2 q.2) encQ (encList encGF4) := by
    have hR_q : ComputableInPolyTime
        (fun r : (((MixedGraphInstance × List ℕ) × List MatElem) × MatElem) × ℕ ↦ r.1)
        encR encQ := ComputableInPolyTime.fst encQ encNat
    have hR_u : ComputableInPolyTime
        (fun r : (((MixedGraphInstance × List ℕ) × List MatElem) × MatElem) × ℕ ↦ r.2)
        encR encNat := ComputableInPolyTime.snd encQ encNat
    have hR_G : ComputableInPolyTime
        (fun r : (((MixedGraphInstance × List ℕ) × List MatElem) × MatElem) × ℕ ↦ r.1.1.1.1)
        encR encMixedGraphInstance := (hQ_G.comp hR_q).of_enc_eq fun _ ↦ rfl
    have hR_e2 : ComputableInPolyTime
        (fun r : (((MixedGraphInstance × List ℕ) × List MatElem) × MatElem) × ℕ ↦ r.1.2.2)
        encR encNat := (hQ_e2.comp hR_q).of_enc_eq fun _ ↦ rfl
    have hbody1 : ComputableInPolyTime
        (fun r : (((MixedGraphInstance × List ℕ) × List MatElem) × MatElem) × ℕ ↦
          gf4Entry r.1.1.1.1 r.2 r.1.2.2) encR encGF4 :=
      (computableInPolyTime_gf4Entry.comp ((hR_G.prod hR_u).prod hR_e2)).of_enc_eq fun _ ↦ rfl
    have hbody2 : ComputableInPolyTime
        (fun r : (((MixedGraphInstance × List ℕ) × List MatElem) × MatElem) × ℕ ↦
          if r.2 == r.1.2.2 then GF4.one else GF4.zero) encR encGF4 :=
      ComputableInPolyTime.ite' (ComputableInPolyTime.beq hR_u hR_e2)
        (ComputableInPolyTime.const GF4.one) (ComputableInPolyTime.const GF4.zero)
    have htrue : ComputableInPolyTime
        (fun q : ((MixedGraphInstance × List ℕ) × List MatElem) × MatElem ↦
          q.1.1.2.map fun u ↦ gf4Entry q.1.1.1 u q.2.2) encQ (encList encGF4) :=
      ComputableInPolyTime.mapWithInput hQ_V hbody1
    have hfalse : ComputableInPolyTime
        (fun q : ((MixedGraphInstance × List ℕ) × List MatElem) × MatElem ↦
          q.1.1.2.map fun u ↦ if u == q.2.2 then GF4.one else GF4.zero) encQ (encList encGF4) :=
      ComputableInPolyTime.mapWithInput hQ_V hbody2
    exact (ComputableInPolyTime.ite' hQ_e1 htrue hfalse).of_enc_eq fun _ ↦ rfl
  have hmat : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × List MatElem ↦ p.2.map (gf4MatCol p.1.1 p.1.2))
      encIn (encList (encList encGF4)) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd encGV (encList encMatElem)) hcol
  have hlen : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × List MatElem ↦ p.1.2.length) encIn encUnary :=
    ((ComputableInPolyTime.length_list encNat).comp
      ((ComputableInPolyTime.snd encMixedGraphInstance (encList encNat)).comp
        (ComputableInPolyTime.fst encGV (encList encMatElem)))).of_enc_eq fun _ ↦ rfl
  exact (computableInPolyTime_gf4Rank.comp (hlen.prod hmat)).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_bfsNewPoly :
    ComputableInPolyTime
      (fun p : (List MatElem × List (MatElem × MatElem)) × List (MatElem × List MatElem) ↦
        bfsNewPoly p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encMatElem) (encList (encPair encMatElem encMatElem)))
        (encList encBFSRow))
      (encList encBFSRow) := by
  let encA := encList (encPair encMatElem encMatElem)
  let encVA := encPair (encList encMatElem) encA
  let encIn := encPair encVA (encList encBFSRow)
  let encQ := encPair encIn encMatElem
  let encR := encPair encQ encBFSRow
  let TIn := (List MatElem × List (MatElem × MatElem)) × List (MatElem × List MatElem)
  have hP_VA : ComputableInPolyTime (fun p : TIn ↦ p.1) encIn encVA :=
    ComputableInPolyTime.fst encVA (encList encBFSRow)
  have hP_V : ComputableInPolyTime (fun p : TIn ↦ p.1.1) encIn (encList encMatElem) :=
    (ComputableInPolyTime.fst (encList encMatElem) encA).comp hP_VA
  have hP_arcs : ComputableInPolyTime (fun p : TIn ↦ p.1.2) encIn encA :=
    (ComputableInPolyTime.snd (encList encMatElem) encA).comp hP_VA
  have hP_found : ComputableInPolyTime (fun p : TIn ↦ p.2) encIn (encList encBFSRow) :=
    ComputableInPolyTime.snd encVA (encList encBFSRow)
  have hQ_p : ComputableInPolyTime (fun q : TIn × MatElem ↦ q.1) encQ encIn :=
    ComputableInPolyTime.fst encIn encMatElem
  have hQ_v : ComputableInPolyTime (fun q : TIn × MatElem ↦ q.2) encQ encMatElem :=
    ComputableInPolyTime.snd encIn encMatElem
  have hQ_found : ComputableInPolyTime (fun q : TIn × MatElem ↦ q.1.2)
      encQ (encList encBFSRow) := hP_found.comp hQ_p
  have hQ_arcs : ComputableInPolyTime (fun q : TIn × MatElem ↦ q.1.1.2) encQ encA :=
    hP_arcs.comp hQ_p
  have hR_q : ComputableInPolyTime (fun r : (TIn × MatElem) × (MatElem × List MatElem) ↦ r.1)
      encR encQ := ComputableInPolyTime.fst encQ encBFSRow
  have hR_e : ComputableInPolyTime (fun r : (TIn × MatElem) × (MatElem × List MatElem) ↦ r.2)
      encR encBFSRow := ComputableInPolyTime.snd encQ encBFSRow
  have hR_e1 : ComputableInPolyTime (fun r : (TIn × MatElem) × (MatElem × List MatElem) ↦ r.2.1)
      encR encMatElem := (ComputableInPolyTime.fst encMatElem (encList encMatElem)).comp hR_e
  have hR_v : ComputableInPolyTime (fun r : (TIn × MatElem) × (MatElem × List MatElem) ↦ r.1.2)
      encR encMatElem := hQ_v.comp hR_q
  have hR_arcs : ComputableInPolyTime
      (fun r : (TIn × MatElem) × (MatElem × List MatElem) ↦ r.1.1.1.2) encR encA :=
    hQ_arcs.comp hR_q
  have hpred1 : ComputableInPolyTime
      (fun r : (TIn × MatElem) × (MatElem × List MatElem) ↦ r.2.1 == r.1.2) encR encBool :=
    ComputableInPolyTime.beq hR_e1 hR_v
  have hpred2 : ComputableInPolyTime
      (fun r : (TIn × MatElem) × (MatElem × List MatElem) ↦
        decide ((r.2.1, r.1.2) ∈ r.1.1.1.2)) encR encBool :=
    ComputableInPolyTime.decide_mem hR_arcs (hR_e1.prod hR_v)
  have hfilt : ComputableInPolyTime
      (fun p : TIn ↦ p.1.1.filter fun v ↦
        !(p.2.any fun e ↦ e.1 == v) && p.2.any fun e ↦ decide ((e.1, v) ∈ p.1.2))
      encIn (encList encMatElem) := by
    have hcond : ComputableInPolyTime
        (fun q : TIn × MatElem ↦
          !(q.1.2.any fun e ↦ e.1 == q.2) && q.1.2.any fun e ↦ decide ((e.1, q.2) ∈ q.1.1.2))
        encQ encBool :=
      ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWithInput hQ_found hpred1))
        (ComputableInPolyTime.anyWithInput hQ_found hpred2)
    exact ComputableInPolyTime.filterWithInput hP_V hcond
  have hmapBody : ComputableInPolyTime
      (fun q : TIn × MatElem ↦
        let e := (q.1.2.find? fun e ↦ decide ((e.1, q.2) ∈ q.1.1.2)).getD (q.2, [])
        (q.2, e.2 ++ [q.2])) encQ encBFSRow := by
    have hfind : ComputableInPolyTime
        (fun q : TIn × MatElem ↦ q.1.2.find? fun e ↦ decide ((e.1, q.2) ∈ q.1.1.2))
        encQ (encOption encBFSRow) :=
      ComputableInPolyTime.findWithInput hQ_found hpred2
    have he : ComputableInPolyTime
        (fun q : TIn × MatElem ↦
          (q.1.2.find? fun e ↦ decide ((e.1, q.2) ∈ q.1.1.2)).getD (q.2, [])) encQ encBFSRow :=
      ComputableInPolyTime.optionGetDWithInput hfind (hQ_v.prod (ComputableInPolyTime.const []))
    have hw : ComputableInPolyTime
        (fun q : TIn × MatElem ↦
          ((q.1.2.find? fun e ↦ decide ((e.1, q.2) ∈ q.1.1.2)).getD (q.2, [])).2 ++ [q.2])
        encQ (encList encMatElem) :=
      ComputableInPolyTime.listAppend'
        ((ComputableInPolyTime.snd encMatElem (encList encMatElem)).comp he)
        (hQ_v.cons' (ComputableInPolyTime.const []))
    exact hQ_v.prod hw
  exact (ComputableInPolyTime.mapWithInput hfilt hmapBody).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_gf4FindWalk :
    ComputableInPolyTime
      (fun p : ((List MatElem × List MatElem) × List MatElem) × List (MatElem × MatElem) ↦
        gf4FindWalk p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encMatElem) (encList encMatElem)) (encList encMatElem))
        (encList (encPair encMatElem encMatElem)))
      (encPair encBool (encList encMatElem)) := by
  let encL := encList encMatElem
  let encA := encList (encPair encMatElem encMatElem)
  let encIn := encPair (encPair (encPair encL encL) encL) encA
  let encVA := encPair encL encA
  let encPar := encPair encVA encL
  let TIn := ((List MatElem × List MatElem) × List MatElem) × List (MatElem × MatElem)
  let TPar := (List MatElem × List (MatElem × MatElem)) × List MatElem
  have hIn_1 : ComputableInPolyTime (fun p : TIn ↦ p.1)
      encIn (encPair (encPair encL encL) encL) :=
    ComputableInPolyTime.fst (encPair (encPair encL encL) encL) encA
  have hIn_arcs : ComputableInPolyTime (fun p : TIn ↦ p.2) encIn encA :=
    ComputableInPolyTime.snd (encPair (encPair encL encL) encL) encA
  have hIn_11 : ComputableInPolyTime (fun p : TIn ↦ p.1.1) encIn (encPair encL encL) :=
    (ComputableInPolyTime.fst (encPair encL encL) encL).comp hIn_1
  have hIn_tgts : ComputableInPolyTime (fun p : TIn ↦ p.1.2) encIn encL :=
    (ComputableInPolyTime.snd (encPair encL encL) encL).comp hIn_1
  have hIn_V : ComputableInPolyTime (fun p : TIn ↦ p.1.1.1) encIn encL :=
    (ComputableInPolyTime.fst encL encL).comp hIn_11
  have hIn_srcs : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2) encIn encL :=
    (ComputableInPolyTime.snd encL encL).comp hIn_11
  have hstep : ComputableInPolyTime
      (fun q : TPar × BFSState ↦ bfsIterStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair encPar encBFSState) encBFSState := by
    let encQ := encPair encPar encBFSState
    let encR := encPair encQ encBFSRow
    have hQ_par : ComputableInPolyTime (fun q : TPar × BFSState ↦ q.1) encQ encPar :=
      ComputableInPolyTime.fst encPar encBFSState
    have hQ_st : ComputableInPolyTime (fun q : TPar × BFSState ↦ q.2) encQ encBFSState :=
      ComputableInPolyTime.snd encPar encBFSState
    have hQ_VA : ComputableInPolyTime (fun q : TPar × BFSState ↦ q.1.1) encQ encVA :=
      (ComputableInPolyTime.fst encVA encL).comp hQ_par
    have hQ_tgts : ComputableInPolyTime (fun q : TPar × BFSState ↦ q.1.2) encQ encL :=
      (ComputableInPolyTime.snd encVA encL).comp hQ_par
    have hQ_res : ComputableInPolyTime (fun q : TPar × BFSState ↦ q.2.1) encQ (encOption encL) :=
      (ComputableInPolyTime.fst (encOption encL) (encList encBFSRow)).comp hQ_st
    have hQ_found : ComputableInPolyTime (fun q : TPar × BFSState ↦ q.2.2)
        encQ (encList encBFSRow) :=
      (ComputableInPolyTime.snd (encOption encL) (encList encBFSRow)).comp hQ_st
    have hpred : ComputableInPolyTime
        (fun r : (TPar × BFSState) × (MatElem × List MatElem) ↦ decide (r.2.1 ∈ r.1.1.2))
        encR encBool :=
      ComputableInPolyTime.decide_mem (hQ_tgts.comp (ComputableInPolyTime.fst encQ encBFSRow))
        ((ComputableInPolyTime.fst encMatElem encL).comp
          (ComputableInPolyTime.snd encQ encBFSRow))
    have hfind : ComputableInPolyTime
        (fun q : TPar × BFSState ↦ q.2.2.find? fun e ↦ decide (e.1 ∈ q.1.2))
        encQ (encOption encBFSRow) :=
      ComputableInPolyTime.findWithInput hQ_found hpred
    have hnw : ComputableInPolyTime
        (fun q : TPar × BFSState ↦ bfsNewPoly q.1.1.1 q.1.1.2 q.2.2)
        encQ (encList encBFSRow) :=
      computableInPolyTime_bfsNewPoly.comp (hQ_VA.prod hQ_found)
    have hnone_branch : ComputableInPolyTime
        (fun q : TPar × BFSState ↦
          (q.2.2.find? fun e ↦ decide (e.1 ∈ q.1.2)).elim
            (let nw := bfsNewPoly q.1.1.1 q.1.1.2 q.2.2
             if nw.isEmpty then (none, q.2.2) else (none, q.2.2 ++ nw))
            (fun e ↦ (some e.2, q.2.2))) encQ encBFSState := by
      refine ComputableInPolyTime.optionElimWithInput hfind ?_ ?_
      · exact ComputableInPolyTime.ite'
          ((ComputableInPolyTime.listIsEmpty' encBFSRow).comp hnw)
          ((ComputableInPolyTime.const none).prod hQ_found)
          ((ComputableInPolyTime.const none).prod (ComputableInPolyTime.listAppend' hQ_found hnw))
      · exact ((ComputableInPolyTime.optionSome encL).comp
          ((ComputableInPolyTime.snd encMatElem encL).comp
            (ComputableInPolyTime.snd encQ encBFSRow))).prod
          (hQ_found.comp (ComputableInPolyTime.fst encQ encBFSRow))
    have hsome_branch : ComputableInPolyTime
        (fun r : (TPar × BFSState) × List MatElem ↦ (some r.2, r.1.2.2))
        (encPair encQ encL) encBFSState :=
      ((ComputableInPolyTime.optionSome encL).comp (ComputableInPolyTime.snd encQ encL)).prod
        (hQ_found.comp (ComputableInPolyTime.fst encQ encL))
    exact (ComputableInPolyTime.optionElimWithInput hQ_res hnone_branch hsome_branch).of_enc_eq
      fun _ ↦ rfl
  have hinit : ComputableInPolyTime
      (fun p : TIn ↦
        ((none : Option (List MatElem)),
          (p.1.1.1.filter fun u ↦ decide (u ∈ p.1.1.2)).map fun v ↦ (v, [v])))
      encIn encBFSState := by
    refine (ComputableInPolyTime.const none).prod ?_
    have hpred : ComputableInPolyTime (fun r : TIn × MatElem ↦ decide (r.2 ∈ r.1.1.1.2))
        (encPair encIn encMatElem) encBool :=
      ComputableInPolyTime.decide_mem
        (hIn_srcs.comp (ComputableInPolyTime.fst encIn encMatElem))
        (ComputableInPolyTime.snd encIn encMatElem)
    have hfilt : ComputableInPolyTime
        (fun p : TIn ↦ p.1.1.1.filter fun u ↦ decide (u ∈ p.1.1.2)) encIn encL :=
      ComputableInPolyTime.filterWithInput hIn_V hpred
    have hmk : ComputableInPolyTime (fun r : TIn × MatElem ↦ (r.2, [r.2]))
        (encPair encIn encMatElem) encBFSRow :=
      (ComputableInPolyTime.snd encIn encMatElem).prod
        ((ComputableInPolyTime.snd encIn encMatElem).cons' (ComputableInPolyTime.const []))
    exact ComputableInPolyTime.mapWithInput hfilt hmk
  have hiter : ComputableInPolyTime
      (fun p : TIn ↦
        (bfsIterStep p.1.1.1 p.2 p.1.2)^[p.1.1.1.length]
          (none, (p.1.1.1.filter fun u ↦ decide (u ∈ p.1.1.2)).map fun v ↦ (v, [v])))
      encIn encBFSState := by
    refine ComputableInPolyTime.iterateWith
      (par := fun p : TIn ↦ ((p.1.1.1, p.2), p.1.2))
      (count := fun p ↦ p.1.1.1.length)
      (init := fun p ↦ (none, (p.1.1.1.filter fun u ↦ decide (u ∈ p.1.1.2)).map fun v ↦ (v, [v])))
      (step := fun par st ↦ bfsIterStep par.1.1 par.1.2 par.2 st)
      ((hIn_V.prod hIn_arcs).prod hIn_tgts)
      ((ComputableInPolyTime.length_list encMatElem).comp hIn_V)
      hinit hstep
      (bound := fun p ↦ 128 * ((encIn p).length + 1) ^ 4)
      (PolyBounded.of_forall_le 128 4 fun _ ↦ le_rfl)
      (fun p i hi ↦ ?_)
    set V := p.1.1.1
    set L := (encIn p).length
    have hV_enc : (encList encMatElem V).length ≤ L := by
      simp only [L, V, encIn, encL, encA, length_encPair]; omega
    have hV_len : V.length ≤ L := (length_le_length_encList encMatElem V).trans hV_enc
    have hV_elem : ∀ z ∈ V, (encMatElem z).length ≤ L := fun z hz ↦
      (mnd_encList_mem_le encMatElem hz).trans hV_enc
    have hinv := bfsIterStep_iter_bounds V p.1.1.2 p.1.2 p.2
    set st := (bfsIterStep V p.2 p.1.2)^[i]
      (none, (V.filter fun u ↦ decide (u ∈ p.1.1.2)).map fun v ↦ (v, [v]))
    obtain ⟨h1, h2, h3⟩ := hinv i
    have hiL : i ≤ L := hi.trans hV_len
    have hrow_len_bound : ∀ w : List MatElem, (∀ z ∈ w, z ∈ V) → w.length ≤ L + 1 →
        (encList encMatElem w).length ≤ (L + 1) * (2 * L + 2) := fun w hwV hwl ↦
      (mnd_encList_le_of_mem_le encMatElem L w fun z hz ↦ hV_elem z (hwV z hz)).trans
        (Nat.mul_le_mul_right _ hwl)
    have hopt_enc : (encOption (encList encMatElem) st.1).length ≤ (L + 1) * (2 * L + 2) + 1 := by
      cases hst : st.1 with
      | none => simp [encOption_none]
      | some w =>
        obtain ⟨hwV, hwl⟩ := h3 w hst
        have hw_enc := hrow_len_bound w hwV (hwl.trans (by omega))
        simp only [encOption_some, List.length_cons]; omega
    have hfound_len : st.2.length ≤ (L + 1) * L := h1.trans (Nat.mul_le_mul (by omega) hV_len)
    have hfound_enc : (encList encBFSRow st.2).length ≤
        ((L + 1) * L) * (2 * (2 * L + 1 + (L + 1) * (2 * L + 2)) + 2) := by
      refine (mnd_encList_le_of_mem_le encBFSRow (2 * L + 1 + (L + 1) * (2 * L + 2)) st.2
        fun e he ↦ ?_).trans (Nat.mul_le_mul_right _ hfound_len)
      obtain ⟨he1, he2V, he2l⟩ := h2 e he
      have h_e1 := hV_elem e.1 he1
      have h_e2 := hrow_len_bound e.2 he2V (he2l.trans (by omega))
      rw [encBFSRow, length_encPair]; omega
    change (encBFSState st).length ≤ 128 * (L + 1) ^ 4
    rw [encBFSState, length_encPair]
    nlinarith
  have hfin : ComputableInPolyTime
      (fun q : List MatElem × BFSState ↦ bfsFinalize q.1 q.2)
      (encPair encL encBFSState) (encPair encBool encL) := by
    let encQ := encPair encL encBFSState
    have hQ_tgts : ComputableInPolyTime (fun q : List MatElem × BFSState ↦ q.1) encQ encL :=
      ComputableInPolyTime.fst encL encBFSState
    have hQ_st : ComputableInPolyTime (fun q : List MatElem × BFSState ↦ q.2) encQ encBFSState :=
      ComputableInPolyTime.snd encL encBFSState
    have hQ_res : ComputableInPolyTime (fun q : List MatElem × BFSState ↦ q.2.1)
        encQ (encOption encL) :=
      (ComputableInPolyTime.fst (encOption encL) (encList encBFSRow)).comp hQ_st
    have hQ_found : ComputableInPolyTime (fun q : List MatElem × BFSState ↦ q.2.2)
        encQ (encList encBFSRow) :=
      (ComputableInPolyTime.snd (encOption encL) (encList encBFSRow)).comp hQ_st
    have hpred : ComputableInPolyTime
        (fun r : (List MatElem × BFSState) × (MatElem × List MatElem) ↦ decide (r.2.1 ∈ r.1.1))
        (encPair encQ encBFSRow) encBool :=
      ComputableInPolyTime.decide_mem (hQ_tgts.comp (ComputableInPolyTime.fst encQ encBFSRow))
        ((ComputableInPolyTime.fst encMatElem encL).comp
          (ComputableInPolyTime.snd encQ encBFSRow))
    have hfind : ComputableInPolyTime
        (fun q : List MatElem × BFSState ↦ q.2.2.find? fun e ↦ decide (e.1 ∈ q.1))
        encQ (encOption encBFSRow) :=
      ComputableInPolyTime.findWithInput hQ_found hpred
    have hnone_b : ComputableInPolyTime
        (fun q : List MatElem × BFSState ↦
          (q.2.2.find? fun e ↦ decide (e.1 ∈ q.1)).elim
            (false, q.2.2.map Prod.fst) (fun e ↦ (true, e.2))) encQ (encPair encBool encL) :=
      ComputableInPolyTime.optionElimWithInput hfind
        ((ComputableInPolyTime.const false).prod
          ((ComputableInPolyTime.map (ComputableInPolyTime.fst encMatElem encL)).comp hQ_found))
        ((ComputableInPolyTime.const true).prod
          ((ComputableInPolyTime.snd encMatElem encL).comp
            (ComputableInPolyTime.snd encQ encBFSRow)))
    have hsome_b : ComputableInPolyTime
        (fun r : (List MatElem × BFSState) × List MatElem ↦ (true, r.2))
        (encPair encQ encL) (encPair encBool encL) :=
      (ComputableInPolyTime.const true).prod (ComputableInPolyTime.snd encQ encL)
    exact (ComputableInPolyTime.optionElimWithInput hQ_res hnone_b hsome_b).of_enc_eq fun _ ↦ rfl
  exact (hfin.comp (hIn_tgts.prod hiter)).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_gf4MatInterStep :
    ComputableInPolyTime (fun q : SepPar × SepState ↦ gf4MatInterStep q.1 q.2)
      (encPair encSepPar encSepState) encSepState := by
  let encL := encList encMatElem
  let encGV := encPair encMixedGraphInstance (encList encNat)
  let encQ := encPair encSepPar encSepState
  let encR := encPair encQ encMatElem
  let encV := encPair encR encMatElem
  let TQ := SepPar × SepState
  have hQ_par : ComputableInPolyTime (fun q : TQ ↦ q.1) encQ encSepPar :=
    ComputableInPolyTime.fst encSepPar encSepState
  have hQ_st : ComputableInPolyTime (fun q : TQ ↦ q.2) encQ encSepState :=
    ComputableInPolyTime.snd encSepPar encSepState
  have hQ_par1 : ComputableInPolyTime (fun q : TQ ↦ q.1.1) encQ
      (encPair encGV (encPair encL encL)) :=
    (ComputableInPolyTime.fst (encPair encGV (encPair encL encL))
      (encPair encL (encPair encUnary encUnary))).comp hQ_par
  have hQ_par2 : ComputableInPolyTime (fun q : TQ ↦ q.1.2) encQ
      (encPair encL (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.snd (encPair encGV (encPair encL encL))
      (encPair encL (encPair encUnary encUnary))).comp hQ_par
  have hQ_GV : ComputableInPolyTime (fun q : TQ ↦ q.1.1.1) encQ encGV :=
    (ComputableInPolyTime.fst encGV (encPair encL encL)).comp hQ_par1
  have hQ_CACB : ComputableInPolyTime (fun q : TQ ↦ q.1.1.2) encQ (encPair encL encL) :=
    (ComputableInPolyTime.snd encGV (encPair encL encL)).comp hQ_par1
  have hQ_CA : ComputableInPolyTime (fun q : TQ ↦ q.1.1.2.1) encQ encL :=
    (ComputableInPolyTime.fst encL encL).comp hQ_CACB
  have hQ_CB : ComputableInPolyTime (fun q : TQ ↦ q.1.1.2.2) encQ encL :=
    (ComputableInPolyTime.snd encL encL).comp hQ_CACB
  have hQ_E' : ComputableInPolyTime (fun q : TQ ↦ q.1.2.1) encQ encL :=
    (ComputableInPolyTime.fst encL (encPair encUnary encUnary)).comp hQ_par2
  have hQ_rAB : ComputableInPolyTime (fun q : TQ ↦ q.1.2.2) encQ (encPair encUnary encUnary) :=
    (ComputableInPolyTime.snd encL (encPair encUnary encUnary)).comp hQ_par2
  have hQ_rA : ComputableInPolyTime (fun q : TQ ↦ q.1.2.2.1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hQ_rAB
  have hQ_rB : ComputableInPolyTime (fun q : TQ ↦ q.1.2.2.2) encQ encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp hQ_rAB
  have hQ_opt : ComputableInPolyTime (fun q : TQ ↦ q.2.1) encQ (encOption encL) :=
    (ComputableInPolyTime.fst (encOption encL) encL).comp hQ_st
  have hQ_I : ComputableInPolyTime (fun q : TQ ↦ q.2.2) encQ encL :=
    (ComputableInPolyTime.snd (encOption encL) encL).comp hQ_st
  have hR_q : ComputableInPolyTime (fun r : TQ × MatElem ↦ r.1) encR encQ :=
    ComputableInPolyTime.fst encQ encMatElem
  have hR_y : ComputableInPolyTime (fun r : TQ × MatElem ↦ r.2) encR encMatElem :=
    ComputableInPolyTime.snd encQ encMatElem
  have hR_I : ComputableInPolyTime (fun r : TQ × MatElem ↦ r.1.2.2) encR encL := hQ_I.comp hR_q
  have hR_GV : ComputableInPolyTime (fun r : TQ × MatElem ↦ r.1.1.1.1) encR encGV := hQ_GV.comp hR_q
  have hR_CA : ComputableInPolyTime (fun r : TQ × MatElem ↦ r.1.1.1.2.1) encR encL :=
    hQ_CA.comp hR_q
  have hR_CB : ComputableInPolyTime (fun r : TQ × MatElem ↦ r.1.1.1.2.2) encR encL :=
    hQ_CB.comp hR_q
  have hR_E' : ComputableInPolyTime (fun r : TQ × MatElem ↦ r.1.1.2.1) encR encL := hQ_E'.comp hR_q
  have hR_rA : ComputableInPolyTime (fun r : TQ × MatElem ↦ r.1.1.2.2.1) encR encUnary :=
    hQ_rA.comp hR_q
  have hR_rB : ComputableInPolyTime (fun r : TQ × MatElem ↦ r.1.1.2.2.2) encR encUnary :=
    hQ_rB.comp hR_q
  have hsrcs : ComputableInPolyTime
      (fun q : TQ ↦ q.1.2.1.filter fun y ↦ !(decide (y ∈ q.2.2)) &&
        decide (gf4ColRank q.1.1.1.1 q.1.1.1.2 (q.1.1.2.1 ++ (y :: q.2.2)) =
          q.1.2.2.1 + (y :: q.2.2).length)) encQ encL := by
    have hpred : ComputableInPolyTime
        (fun r : TQ × MatElem ↦ !(decide (r.2 ∈ r.1.2.2)) &&
          decide (gf4ColRank r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2.1 ++ (r.2 :: r.1.2.2)) =
            r.1.1.2.2.1 + (r.2 :: r.1.2.2).length)) encR encBool := by
      have hnot := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem hR_I hR_y)
      have hyI := hR_y.cons' hR_I
      have hrk := computableInPolyTime_gf4ColRank.comp
        (hR_GV.prod (ComputableInPolyTime.listAppend' hR_CA hyI))
      have hrhs := ComputableInPolyTime.unary_add' hR_rA
        ((ComputableInPolyTime.length_list encMatElem).comp hyI)
      exact (ComputableInPolyTime.bool_and' hnot
        (ComputableInPolyTime.decide_eq' hrk hrhs)).of_enc_eq fun _ ↦ rfl
    exact ComputableInPolyTime.filterWithInput hQ_E' hpred
  have htgts : ComputableInPolyTime
      (fun q : TQ ↦ q.1.2.1.filter fun y ↦ !(decide (y ∈ q.2.2)) &&
        decide (gf4ColRank q.1.1.1.1 q.1.1.1.2 (q.1.1.2.2 ++ (y :: q.2.2)) =
          q.1.2.2.2 + (y :: q.2.2).length)) encQ encL := by
    have hpred : ComputableInPolyTime
        (fun r : TQ × MatElem ↦ !(decide (r.2 ∈ r.1.2.2)) &&
          decide (gf4ColRank r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2.2 ++ (r.2 :: r.1.2.2)) =
            r.1.1.2.2.2 + (r.2 :: r.1.2.2).length)) encR encBool := by
      have hnot := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem hR_I hR_y)
      have hyI := hR_y.cons' hR_I
      have hrk := computableInPolyTime_gf4ColRank.comp
        (hR_GV.prod (ComputableInPolyTime.listAppend' hR_CB hyI))
      have hrhs := ComputableInPolyTime.unary_add' hR_rB
        ((ComputableInPolyTime.length_list encMatElem).comp hyI)
      exact (ComputableInPolyTime.bool_and' hnot
        (ComputableInPolyTime.decide_eq' hrk hrhs)).of_enc_eq fun _ ↦ rfl
    exact ComputableInPolyTime.filterWithInput hQ_E' hpred
  have harcs : ComputableInPolyTime
      (fun q : TQ ↦ q.1.2.1.flatMap fun u ↦
        (q.1.2.1.filter fun v ↦
          (decide (u ∈ q.2.2) && !(decide (v ∈ q.2.2)) &&
            decide (gf4ColRank q.1.1.1.1 q.1.1.1.2
              (q.1.1.2.1 ++ (v :: q.2.2.filter fun z ↦ decide (z ≠ u))) =
              q.1.2.2.1 + (v :: q.2.2.filter fun z ↦ decide (z ≠ u)).length)) ||
          (!(decide (u ∈ q.2.2)) && decide (v ∈ q.2.2) &&
            decide (gf4ColRank q.1.1.1.1 q.1.1.1.2
              (q.1.1.2.2 ++ (u :: q.2.2.filter fun z ↦ decide (z ≠ v))) =
              q.1.2.2.2 + (u :: q.2.2.filter fun z ↦ decide (z ≠ v)).length))).map
            fun v ↦ (u, v))
      encQ (encList (encPair encMatElem encMatElem)) := by
    let TV := (TQ × MatElem) × MatElem
    have hV_r : ComputableInPolyTime (fun x : TV ↦ x.1) encV encR :=
      ComputableInPolyTime.fst encR encMatElem
    have hV_v : ComputableInPolyTime (fun x : TV ↦ x.2) encV encMatElem :=
      ComputableInPolyTime.snd encR encMatElem
    have hV_u : ComputableInPolyTime (fun x : TV ↦ x.1.2) encV encMatElem := hR_y.comp hV_r
    have hV_I : ComputableInPolyTime (fun x : TV ↦ x.1.1.2.2) encV encL := hR_I.comp hV_r
    have hV_GV : ComputableInPolyTime (fun x : TV ↦ x.1.1.1.1.1) encV encGV := hR_GV.comp hV_r
    have hV_CA : ComputableInPolyTime (fun x : TV ↦ x.1.1.1.1.2.1) encV encL := hR_CA.comp hV_r
    have hV_CB : ComputableInPolyTime (fun x : TV ↦ x.1.1.1.1.2.2) encV encL := hR_CB.comp hV_r
    have hV_rA : ComputableInPolyTime (fun x : TV ↦ x.1.1.1.2.2.1) encV encUnary :=
      hR_rA.comp hV_r
    have hV_rB : ComputableInPolyTime (fun x : TV ↦ x.1.1.1.2.2.2) encV encUnary :=
      hR_rB.comp hV_r
    have hne_u : ComputableInPolyTime (fun y : TV × MatElem ↦ decide (y.2 ≠ y.1.1.2))
        (encPair encV encMatElem) encBool :=
      ComputableInPolyTime.decide_ne (ComputableInPolyTime.snd encV encMatElem)
        (hV_u.comp (ComputableInPolyTime.fst encV encMatElem))
    have hne_v : ComputableInPolyTime (fun y : TV × MatElem ↦ decide (y.2 ≠ y.1.2))
        (encPair encV encMatElem) encBool :=
      ComputableInPolyTime.decide_ne (ComputableInPolyTime.snd encV encMatElem)
        (hV_v.comp (ComputableInPolyTime.fst encV encMatElem))
    have hpredV : ComputableInPolyTime
        (fun x : TV ↦
          (decide (x.1.2 ∈ x.1.1.2.2) && !(decide (x.2 ∈ x.1.1.2.2)) &&
            decide (gf4ColRank x.1.1.1.1.1.1 x.1.1.1.1.1.2
              (x.1.1.1.1.2.1 ++ (x.2 :: x.1.1.2.2.filter fun z ↦ decide (z ≠ x.1.2))) =
              x.1.1.1.2.2.1 + (x.2 :: x.1.1.2.2.filter fun z ↦ decide (z ≠ x.1.2)).length)) ||
          (!(decide (x.1.2 ∈ x.1.1.2.2)) && decide (x.2 ∈ x.1.1.2.2) &&
            decide (gf4ColRank x.1.1.1.1.1.1 x.1.1.1.1.1.2
              (x.1.1.1.1.2.2 ++ (x.1.2 :: x.1.1.2.2.filter fun z ↦ decide (z ≠ x.2))) =
              x.1.1.1.2.2.2 + (x.1.2 :: x.1.1.2.2.filter fun z ↦ decide (z ≠ x.2)).length)))
        encV encBool := by
      have huI := ComputableInPolyTime.decide_mem hV_I hV_u
      have hvI := ComputableInPolyTime.decide_mem hV_I hV_v
      have hIu := hV_v.cons'
        (ComputableInPolyTime.filterWithInput (test := fun x z ↦ decide (z ≠ x.1.2)) hV_I hne_u)
      have hIv := hV_u.cons'
        (ComputableInPolyTime.filterWithInput (test := fun x z ↦ decide (z ≠ x.2)) hV_I hne_v)
      have hrk1 := computableInPolyTime_gf4ColRank.comp
        (hV_GV.prod (ComputableInPolyTime.listAppend' hV_CA hIu))
      have hrhs1 := ComputableInPolyTime.unary_add' hV_rA
        ((ComputableInPolyTime.length_list encMatElem).comp hIu)
      have hrk2 := computableInPolyTime_gf4ColRank.comp
        (hV_GV.prod (ComputableInPolyTime.listAppend' hV_CB hIv))
      have hrhs2 := ComputableInPolyTime.unary_add' hV_rB
        ((ComputableInPolyTime.length_list encMatElem).comp hIv)
      exact (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' huI (ComputableInPolyTime.bool_not.comp hvI))
          (ComputableInPolyTime.decide_eq' hrk1 hrhs1))
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp huI) hvI)
          (ComputableInPolyTime.decide_eq' hrk2 hrhs2))).of_enc_eq fun _ ↦ rfl
    have hinner : ComputableInPolyTime
        (fun r : TQ × MatElem ↦
          (r.1.1.2.1.filter fun v ↦
            (decide (r.2 ∈ r.1.2.2) && !(decide (v ∈ r.1.2.2)) &&
              decide (gf4ColRank r.1.1.1.1.1 r.1.1.1.1.2
                (r.1.1.1.2.1 ++ (v :: r.1.2.2.filter fun z ↦ decide (z ≠ r.2))) =
                r.1.1.2.2.1 + (v :: r.1.2.2.filter fun z ↦ decide (z ≠ r.2)).length)) ||
            (!(decide (r.2 ∈ r.1.2.2)) && decide (v ∈ r.1.2.2) &&
              decide (gf4ColRank r.1.1.1.1.1 r.1.1.1.1.2
                (r.1.1.1.2.2 ++ (r.2 :: r.1.2.2.filter fun z ↦ decide (z ≠ v))) =
                r.1.1.2.2.2 + (r.2 :: r.1.2.2.filter fun z ↦ decide (z ≠ v)).length))).map
              fun v ↦ (r.2, v))
        encR (encList (encPair encMatElem encMatElem)) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.filterWithInput hR_E' hpredV)
        (hV_u.prod hV_v)
    exact ComputableInPolyTime.flatMapWithInput hQ_E' hinner
  let resFn : TQ → Bool × List MatElem := fun q ↦
    let I := q.2.2
    let ind1 (J : List MatElem) : Bool :=
      decide (gf4ColRank q.1.1.1.1 q.1.1.1.2 (q.1.1.2.1 ++ J) = q.1.2.2.1 + J.length)
    let ind2 (J : List MatElem) : Bool :=
      decide (gf4ColRank q.1.1.1.1 q.1.1.1.2 (q.1.1.2.2 ++ J) = q.1.2.2.2 + J.length)
    let srcs := q.1.2.1.filter fun y ↦ !(decide (y ∈ I)) && ind1 (y :: I)
    let tgts := q.1.2.1.filter fun y ↦ !(decide (y ∈ I)) && ind2 (y :: I)
    let arcs := q.1.2.1.flatMap fun u ↦
      (q.1.2.1.filter fun v ↦
        (decide (u ∈ I) && !(decide (v ∈ I)) && ind1 (v :: I.filter fun z ↦ decide (z ≠ u))) ||
        (!(decide (u ∈ I)) && decide (v ∈ I) && ind2 (u :: I.filter fun z ↦ decide (z ≠ v)))).map
          fun v ↦ (u, v)
    gf4FindWalk q.1.2.1 srcs tgts arcs
  have hres : ComputableInPolyTime resFn encQ (encPair encBool encL) :=
    (computableInPolyTime_gf4FindWalk.comp
      (((hQ_E'.prod hsrcs).prod htgts).prod harcs)).of_enc_eq fun _ ↦ rfl
  have hres1 : ComputableInPolyTime (fun q : TQ ↦ (resFn q).1) encQ encBool :=
    ((ComputableInPolyTime.fst encBool encL).comp hres).of_enc_eq fun _ ↦ rfl
  have hres2 : ComputableInPolyTime (fun q : TQ ↦ (resFn q).2) encQ encL :=
    ((ComputableInPolyTime.snd encBool encL).comp hres).of_enc_eq fun _ ↦ rfl
  have hR_res2 : ComputableInPolyTime (fun r : TQ × MatElem ↦ (resFn r.1).2) encR encL :=
    (hres2.comp hR_q).of_enc_eq fun _ ↦ rfl
  have haug : ComputableInPolyTime
      (fun q : TQ ↦ q.1.2.1.filter fun e ↦ decide (e ∈ q.2.2) != decide (e ∈ (resFn q).2))
      encQ encL := by
    have hpred : ComputableInPolyTime
        (fun r : TQ × MatElem ↦ decide (r.2 ∈ r.1.2.2) != decide (r.2 ∈ (resFn r.1).2))
        encR encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.beq
          (ComputableInPolyTime.decide_mem hR_I hR_y)
          (ComputableInPolyTime.decide_mem hR_res2 hR_y))
    exact ComputableInPolyTime.filterWithInput hQ_E' hpred
  have hsep : ComputableInPolyTime
      (fun q : TQ ↦ q.1.2.1.filter fun e ↦ !(decide (e ∈ (resFn q).2))) encQ encL := by
    have hpred : ComputableInPolyTime
        (fun r : TQ × MatElem ↦ !(decide (r.2 ∈ (resFn r.1).2))) encR encBool :=
      ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem hR_res2 hR_y)
    exact ComputableInPolyTime.filterWithInput hQ_E' hpred
  have hnone_b : ComputableInPolyTime
      (fun q : TQ ↦
        if (resFn q).1 then
          (none, q.1.2.1.filter fun e ↦ decide (e ∈ q.2.2) != decide (e ∈ (resFn q).2))
        else
          (some (q.1.2.1.filter fun e ↦ !(decide (e ∈ (resFn q).2))), q.2.2))
      encQ encSepState :=
    ComputableInPolyTime.ite' hres1
      ((ComputableInPolyTime.const none).prod haug)
      (((ComputableInPolyTime.optionSome encL).comp hsep).prod hQ_I)
  have hsome_b : ComputableInPolyTime
      (fun r : TQ × List MatElem ↦ (some r.2, r.1.2.2)) (encPair encQ encL) encSepState :=
    ((ComputableInPolyTime.optionSome encL).comp (ComputableInPolyTime.snd encQ encL)).prod
      (hQ_I.comp (ComputableInPolyTime.fst encQ encL))
  exact (ComputableInPolyTime.optionElimWithInput hQ_opt hnone_b hsome_b).of_enc_eq fun _ ↦ rfl

/-- Polynomial-time computability of `gf4SepCut`. -/
theorem computableInPolyTime_gf4SepCut :
    ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List ℕ) × List ℕ) × List ℕ ↦
        gf4SepCut p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encMixedGraphInstance (encList encNat)) (encList encNat))
        (encList encNat))
      (encList encNat) := by
  let encGV := encPair encMixedGraphInstance (encList encNat)
  let encGVA := encPair encGV (encList encNat)
  let encIn := encPair encGVA (encList encNat)
  let TIn := ((MixedGraphInstance × List ℕ) × List ℕ) × List ℕ
  have hIn_GVA : ComputableInPolyTime (fun p : TIn ↦ p.1) encIn encGVA :=
    ComputableInPolyTime.fst encGVA (encList encNat)
  have hIn_B : ComputableInPolyTime (fun p : TIn ↦ p.2) encIn (encList encNat) :=
    ComputableInPolyTime.snd encGVA (encList encNat)
  have hIn_GV : ComputableInPolyTime (fun p : TIn ↦ p.1.1) encIn encGV :=
    (ComputableInPolyTime.fst encGV (encList encNat)).comp hIn_GVA
  have hIn_A : ComputableInPolyTime (fun p : TIn ↦ p.1.2) encIn (encList encNat) :=
    (ComputableInPolyTime.snd encGV (encList encNat)).comp hIn_GVA
  have hIn_V : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2) encIn (encList encNat) :=
    (ComputableInPolyTime.snd encMixedGraphInstance (encList encNat)).comp hIn_GV
  have hR_p : ComputableInPolyTime (fun r : TIn × ℕ ↦ r.1) (encPair encIn encNat) encIn :=
    ComputableInPolyTime.fst encIn encNat
  have hR_v : ComputableInPolyTime (fun r : TIn × ℕ ↦ r.2) (encPair encIn encNat) encNat :=
    ComputableInPolyTime.snd encIn encNat
  have hmemA : ComputableInPolyTime (fun r : TIn × ℕ ↦ decide (r.2 ∈ r.1.1.2))
      (encPair encIn encNat) encBool :=
    ComputableInPolyTime.decide_mem (hIn_A.comp hR_p) hR_v
  have hmemB : ComputableInPolyTime (fun r : TIn × ℕ ↦ decide (r.2 ∈ r.1.2))
      (encPair encIn encNat) encBool :=
    ComputableInPolyTime.decide_mem (hIn_B.comp hR_p) hR_v
  have hVA : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2.filter fun v ↦ decide (v ∈ p.1.2))
      encIn (encList encNat) :=
    ComputableInPolyTime.filterWithInput hIn_V hmemA
  have hVB : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2.filter fun v ↦ decide (v ∈ p.2))
      encIn (encList encNat) :=
    ComputableInPolyTime.filterWithInput hIn_V hmemB
  have hV' : ComputableInPolyTime
      (fun p : TIn ↦ p.1.1.2.filter fun v ↦ !(decide (v ∈ p.1.2)) && !(decide (v ∈ p.2)))
      encIn (encList encNat) :=
    ComputableInPolyTime.filterWithInput hIn_V
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_not.comp hmemA)
        (ComputableInPolyTime.bool_not.comp hmemB))
  have hC {f : TIn → List ℕ}
      (hf : ComputableInPolyTime f encIn (encList encNat)) :
      ComputableInPolyTime (fun p ↦ (f p).map (false, ·) ++ (f p).map (true, ·))
        encIn (encList encMatElem) :=
    ComputableInPolyTime.listAppend'
      ((ComputableInPolyTime.map
        ((ComputableInPolyTime.const false).prod ComputableInPolyTime.id')).comp hf)
      ((ComputableInPolyTime.map
        ((ComputableInPolyTime.const true).prod ComputableInPolyTime.id')).comp hf)
  have hCA := hC hVA
  have hCB := hC hVB
  have hE' := hC hV'
  have hrA := computableInPolyTime_gf4ColRank.comp (hIn_GV.prod hCA)
  have hrB := computableInPolyTime_gf4ColRank.comp (hIn_GV.prod hCB)
  let mkPar : TIn → SepPar := fun p ↦
    let V_A := p.1.1.2.filter fun v ↦ decide (v ∈ p.1.2)
    let V_B := p.1.1.2.filter fun v ↦ decide (v ∈ p.2)
    let V' := p.1.1.2.filter fun v ↦ !(decide (v ∈ p.1.2)) && !(decide (v ∈ p.2))
    let CA := V_A.map (false, ·) ++ V_A.map (true, ·)
    let CB := V_B.map (false, ·) ++ V_B.map (true, ·)
    let E' := V'.map (false, ·) ++ V'.map (true, ·)
    (((p.1.1.1, p.1.1.2), (CA, CB)),
      (E', (gf4ColRank p.1.1.1 p.1.1.2 CA, gf4ColRank p.1.1.1 p.1.1.2 CB)))
  have hpar : ComputableInPolyTime mkPar encIn encSepPar :=
    (hIn_GV.prod (hCA.prod hCB)).prod (hE'.prod (hrA.prod hrB))
  have hcnt : ComputableInPolyTime (fun p ↦ (mkPar p).2.1.length + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length_list encMatElem).comp hE') (ComputableInPolyTime.const 1)
  have hiter : ComputableInPolyTime
      (fun p ↦ (gf4MatInterStep (mkPar p))^[(mkPar p).2.1.length + 1] (none, []))
      encIn encSepState := by
    refine ComputableInPolyTime.iterateWith hpar hcnt
      (ComputableInPolyTime.const (none, [])) computableInPolyTime_gf4MatInterStep
      (bound := fun p ↦ 64 * ((encIn p).length + 1) ^ 2)
      (PolyBounded.of_forall_le 64 2 fun _ ↦ le_rfl)
      (fun p i _ ↦ ?_)
    set E' := (mkPar p).2.1
    set st := (gf4MatInterStep (mkPar p))^[i] (none, [])
    obtain ⟨hsubI, hsubZ⟩ := gf4MatInterStep_iter_sublist (mkPar p) i
    set L := (encIn p).length
    have hV_enc : (encList encNat p.1.1.2).length ≤ L := by
      simp only [L, encIn, encGVA, encGV, length_encPair]; omega
    have hV_len : p.1.1.2.length ≤ L := (length_le_length_encList encNat p.1.1.2).trans hV_enc
    have hE'_len : E'.length ≤ 2 * L := by
      dsimp only [E', mkPar]
      rw [List.length_append, List.length_map, List.length_map]
      have := List.length_filter_le (fun v ↦ !(decide (v ∈ p.1.2)) && !(decide (v ∈ p.2))) p.1.1.2
      omega
    have hE'_elem : ∀ e ∈ E', (encMatElem e).length ≤ L + 3 := by
      intro e he
      have hvV : e.2 ∈ p.1.1.2 := by
        dsimp only [E', mkPar] at he
        rcases List.mem_append.mp he with h | h <;>
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
          exact (List.mem_filter.mp hv).1
      have hv_enc := (mnd_encList_mem_le encNat hvV).trans hV_enc
      simp only [encMatElem, length_encPair, encBool_apply, List.length_singleton]
      omega
    have hE'_enc : (encList encMatElem E').length ≤ (2 * L) * (2 * (L + 3) + 2) :=
      (mnd_encList_le_of_mem_le encMatElem (L + 3) E' hE'_elem).trans
        (Nat.mul_le_mul_right _ hE'_len)
    have hI_enc : (encList encMatElem st.2).length ≤ (encList encMatElem E').length :=
      mnd_encList_sublist_le encMatElem hsubI
    have hZ_enc : (encOption (encList encMatElem) st.1).length ≤
        (encList encMatElem E').length + 1 := by
      cases hs1 : st.1 with
      | none => simp [encOption_none]
      | some Z =>
        simp only [encOption_some, List.length_cons]
        have : (encList encMatElem Z).length ≤ (encList encMatElem E').length :=
          mnd_encList_sublist_le encMatElem (hsubZ Z hs1)
        omega
    change (encSepState st).length ≤ 64 * (L + 1) ^ 2
    rw [encSepState, length_encPair]
    nlinarith
  have hZ : ComputableInPolyTime
      (fun p : TIn ↦ ((gf4MatInterStep (mkPar p))^[(mkPar p).2.1.length + 1] (none, [])).1.getD [])
      encIn (encList encMatElem) :=
    ComputableInPolyTime.optionGetDWithInput
      ((ComputableInPolyTime.fst (encOption (encList encMatElem)) (encList encMatElem)).comp hiter)
      (ComputableInPolyTime.const [])
  have hU : ComputableInPolyTime
      (fun p : TIn ↦
        (p.1.1.2.filter fun v ↦ decide (v ∈ p.1.2)).map (false, ·) ++
          (p.1.1.2.filter fun v ↦ decide (v ∈ p.1.2)).map (true, ·) ++
          ((gf4MatInterStep (mkPar p))^[(mkPar p).2.1.length + 1] (none, [])).1.getD [])
      encIn (encList encMatElem) :=
    ComputableInPolyTime.listAppend' hCA hZ
  have hR_U : ComputableInPolyTime
      (fun r : TIn × ℕ ↦
        (r.1.1.1.2.filter fun v ↦ decide (v ∈ r.1.1.2)).map (false, ·) ++
          (r.1.1.1.2.filter fun v ↦ decide (v ∈ r.1.1.2)).map (true, ·) ++
          ((gf4MatInterStep (mkPar r.1))^[(mkPar r.1).2.1.length + 1] (none, [])).1.getD [])
      (encPair encIn encNat) (encList encMatElem) := hU.comp hR_p
  have hpred : ComputableInPolyTime
      (fun r : TIn × ℕ ↦
        let U := (r.1.1.1.2.filter fun v ↦ decide (v ∈ r.1.1.2)).map (false, ·) ++
          (r.1.1.1.2.filter fun v ↦ decide (v ∈ r.1.1.2)).map (true, ·) ++
          ((gf4MatInterStep (mkPar r.1))^[(mkPar r.1).2.1.length + 1] (none, [])).1.getD []
        decide ((false, r.2) ∈ U) && decide ((true, r.2) ∈ U))
      (encPair encIn encNat) encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.decide_mem hR_U ((ComputableInPolyTime.const false).prod hR_v))
      (ComputableInPolyTime.decide_mem hR_U ((ComputableInPolyTime.const true).prod hR_v))
  exact (ComputableInPolyTime.filterWithInput hIn_V hpred).of_enc_eq fun _ ↦ rfl

end Papers.arxiv_2604_15274
