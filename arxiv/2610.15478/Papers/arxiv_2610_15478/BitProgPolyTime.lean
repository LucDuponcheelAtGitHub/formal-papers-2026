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

public import Papers.arxiv_2610_15478.BitProg
import Papers.arxiv_2610_15478.FullToWeak
import Papers.arxiv_2610_15478.UpperBoundsPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-Time Computability of `compileBitProg`

This file defines the canonical encodings `encBitInstr` and `encBitProg` (unary register and
instruction indices, binary `waitUntil` tick targets) and proves that `compileBitProg` is
computable in polynomial time (`computableInPolyTime_compileBitProg`).
-/

public section

namespace Papers.arxiv_2610_15478

open Turing.MultiTapeTM

/-- Tuple representation of `BitInstr`: `(tag, a, b, c, d, tBin, val)` where `tag, a, b, c, d`
are unary indices, `tBin` is the binary `waitUntil` target tick, and `val` is the `setConst` bit.
-/
@[expose] def bitInstrToTuple : BitInstr → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool
  | .setConst dst val next => (0, dst, next, 0, 0, 0, val)
  | .nondet dst next => (1, dst, next, 0, 0, 0, false)
  | .nand a b dst next => (2, a, b, dst, next, 0, false)
  | .branch r nF nT => (3, r, nF, nT, 0, 0, false)
  | .waitUntil T next => (4, next, 0, 0, 0, T, false)
  | .markBad next => (5, next, 0, 0, 0, 0, false)
  | .halt => (6, 0, 0, 0, 0, 0, false)

/-- `bitInstrToTuple` is injective. -/
lemma bitInstrToTuple_injective : Function.Injective bitInstrToTuple := by
  intro x y h
  cases x <;> cases y <;> simp [bitInstrToTuple] at h <;> simp_all

/-- Canonical bitstring encoding of `BitInstr` (5 unary slots, 1 binary tick slot, 1 bool slot). -/
def encBitInstr : BitInstr ↪ List Bool :=
  ⟨fun ins ↦
    encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encUnary (encPair encNat encBool))))) (bitInstrToTuple ins),
    (encPair _ _).injective.comp bitInstrToTuple_injective⟩

/-- Canonical bitstring encoding of `List BitInstr`. -/
abbrev encBitInstrList : List BitInstr ↪ List Bool := encList encBitInstr

/-- Canonical bitstring encoding of `BitProg`. -/
enc_structure encBitProg : BitProg where
  numRegs : encUnary,
  instrs : encBitInstrList,
  minGoodTick : encNat

private abbrev encBitInstrTuple :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
    (encPair encUnary (encPair encNat encBool)))))

private lemma pt_uAdd {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a ↦ f a + g a) enc encUnary :=
  ComputableInPolyTime.unary_add.comp (hf.prod hg)

private lemma pt_uMul {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a ↦ f a * g a) enc encUnary :=
  ComputableInPolyTime.unary_mul.comp (hf.prod hg)

private lemma pt_atom_mk {α : Type} {enc : α ↪ List Bool}
    {clk : α → ℕ} {op : CompOp} {bound : α → ℕ}
    (hclk : ComputableInPolyTime clk enc encUnary)
    (hbound : ComputableInPolyTime bound enc encNat) :
    ComputableInPolyTime (fun a ↦ ConcreteAtom.mk (clk a) op (bound a))
      enc encConcreteAtom := by
  have hop : ComputableInPolyTime (fun _ : α ↦ op) enc encCompOp := ComputableInPolyTime.const op
  fun_prop

private lemma pt_atom_const {α : Type} {enc : α ↪ List Bool}
    {clk : α → ℕ} (op : CompOp) (b : ℕ)
    (hclk : ComputableInPolyTime clk enc encUnary) :
    ComputableInPolyTime (fun a ↦ ConcreteAtom.mk (clk a) op b) enc encConcreteAtom :=
  pt_atom_mk hclk (ComputableInPolyTime.const b)

private lemma pt_singleton {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encA encB) :
    ComputableInPolyTime (fun a ↦ [f a]) encA (encList encB) :=
  computableInPolyTime_cons_comp hf (ComputableInPolyTime.const [])

private lemma pt_pairList {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB)
    (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun a ↦ [f a, g a]) encA (encList encB) :=
  computableInPolyTime_cons_comp hf (pt_singleton hg)

private lemma pt_tripleList {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g h : α → β} (hf : ComputableInPolyTime f encA encB)
    (hg : ComputableInPolyTime g encA encB) (hh : ComputableInPolyTime h encA encB) :
    ComputableInPolyTime (fun a ↦ [f a, g a, h a]) encA (encList encB) :=
  computableInPolyTime_cons_comp hf (pt_pairList hg hh)

private lemma pt_edge_none {α : Type} {enc : α ↪ List Bool}
    {src dst : α → ℕ} {grd : α → List ConcreteAtom} {rst : α → List ℕ}
    (hsrc : ComputableInPolyTime src enc encUnary)
    (hgrd : ComputableInPolyTime grd enc encConcreteAtomList)
    (hrst : ComputableInPolyTime rst enc encUnaryList)
    (hdst : ComputableInPolyTime dst enc encUnary) :
    ComputableInPolyTime (fun a ↦ ConcreteEdge.mk (src a) (grd a) none (rst a) (dst a))
      enc encConcreteEdge :=
  computableInPolyTime_concreteEdge_mk hsrc hgrd (ComputableInPolyTime.const none) hrst hdst

private lemma pt_bpBlockLen {α : Type} {enc : α ↪ List Bool} {fR : α → ℕ}
    (hR : ComputableInPolyTime fR enc encUnary) :
    ComputableInPolyTime (fun a ↦ bpBlockLen (fR a)) enc encUnary := by
  simp only [bpBlockLen_def]
  exact pt_uAdd (pt_uMul (ComputableInPolyTime.const 4) fR_h) (ComputableInPolyTime.const 5)
where
  fR_h := hR

private lemma pt_bpPcLoc {α : Type} {enc : α ↪ List Bool} {fR fM fpc : α → ℕ}
    (hR : ComputableInPolyTime fR enc encUnary)
    (hM : ComputableInPolyTime fM enc encUnary)
    (hpc : ComputableInPolyTime fpc enc encUnary) :
    ComputableInPolyTime (fun a ↦ bpPcLoc (fR a) (fM a) (fpc a)) enc encUnary := by
  simp only [bpPcLoc_def]
  refine (ComputableInPolyTime.ite
    (ComputableInPolyTime.unary_lt.comp (hpc.prod hM))
    (pt_uAdd (ComputableInPolyTime.const 6) (pt_uMul hpc (pt_bpBlockLen hR)))
    (ComputableInPolyTime.const 5)).of_enc_eq fun a ↦ congrArg encUnary (by simp)

private lemma pt_bpP1Loc {α : Type} {enc : α ↪ List Bool} {fR fpc ftr fi : α → ℕ}
    (hR : ComputableInPolyTime fR enc encUnary)
    (hpc : ComputableInPolyTime fpc enc encUnary)
    (htr : ComputableInPolyTime ftr enc encUnary)
    (hi : ComputableInPolyTime fi enc encUnary) :
    ComputableInPolyTime (fun a ↦ bpP1Loc (fR a) (fpc a) (ftr a) (fi a)) enc encUnary := by
  simp only [bpP1Loc_def]
  exact pt_uAdd
    (pt_uAdd (pt_uAdd (pt_uAdd (ComputableInPolyTime.const 6) (pt_uMul hpc (pt_bpBlockLen hR)))
      (ComputableInPolyTime.const 1))
      (pt_uMul htr (pt_uAdd (pt_uMul (ComputableInPolyTime.const 2) hR)
        (ComputableInPolyTime.const 2))))
    hi

private lemma pt_bpP2Loc {α : Type} {enc : α ↪ List Bool} {fR fpc ftr fi : α → ℕ}
    (hR : ComputableInPolyTime fR enc encUnary)
    (hpc : ComputableInPolyTime fpc enc encUnary)
    (htr : ComputableInPolyTime ftr enc encUnary)
    (hi : ComputableInPolyTime fi enc encUnary) :
    ComputableInPolyTime (fun a ↦ bpP2Loc (fR a) (fpc a) (ftr a) (fi a)) enc encUnary := by
  simp only [bpP2Loc_def]
  exact pt_uAdd
    (pt_uAdd (pt_uAdd (pt_uAdd (pt_uAdd (ComputableInPolyTime.const 6)
      (pt_uMul hpc (pt_bpBlockLen hR))) (ComputableInPolyTime.const 1))
      (pt_uMul htr (pt_uAdd (pt_uMul (ComputableInPolyTime.const 2) hR)
        (ComputableInPolyTime.const 2))))
      (pt_uAdd hR (ComputableInPolyTime.const 1)))
    hi

private lemma computableInPolyTime_bpBlockInvs :
    ComputableInPolyTime bpBlockInvs encUnary encConcreteInvList := by
  change ComputableInPolyTime (fun R ↦ bpBlockInvs R) encUnary encConcreteInvList
  simp only [bpBlockInvs_def]
  have hid : ComputableInPolyTime (fun R : ℕ ↦ R) encUnary encUnary := ComputableInPolyTime.id'
  have h0 : ComputableInPolyTime (fun R : ℕ ↦ ([⟨R, CompOp.le, 0⟩] : List ConcreteAtom))
      encUnary encConcreteAtomList := pt_singleton (pt_atom_const .le 0 hid)
  have h1 : ComputableInPolyTime (fun R : ℕ ↦ ([⟨R, CompOp.le, 1⟩] : List ConcreteAtom))
      encUnary encConcreteAtomList := pt_singleton (pt_atom_const .le 1 hid)
  have h2 : ComputableInPolyTime (fun R : ℕ ↦ ([⟨R, CompOp.le, 2⟩] : List ConcreteAtom))
      encUnary encConcreteAtomList := pt_singleton (pt_atom_const .le 2 hid)
  have hR1 : ComputableInPolyTime (fun R : ℕ ↦ R + 1) encUnary encUnary :=
    pt_uAdd hid (ComputableInPolyTime.const 1)
  have hr1 : ComputableInPolyTime
      (fun R : ℕ ↦ List.replicate (R + 1) ([⟨R, CompOp.le, 1⟩] : List ConcreteAtom))
      encUnary encConcreteInvList := ComputableInPolyTime.replicate hR1 h1
  have hr2 : ComputableInPolyTime
      (fun R : ℕ ↦ List.replicate (R + 1) ([⟨R, CompOp.le, 2⟩] : List ConcreteAtom))
      encUnary encConcreteInvList := ComputableInPolyTime.replicate hR1 h2
  have ht := computableInPolyTime_append_comp hr1 hr2
  have hs0 := pt_singleton h0
  exact computableInPolyTime_append_comp (computableInPolyTime_append_comp hs0 ht) ht

private lemma pt_bpTrackEdges {α : Type} {enc : α ↪ List Bool}
    {fR fM fpc ftr fnxt : α → ℕ} {fov : α → Option (ℕ × Bool)}
    (hR : ComputableInPolyTime fR enc encUnary)
    (hM : ComputableInPolyTime fM enc encUnary)
    (hpc : ComputableInPolyTime fpc enc encUnary)
    (htr : ComputableInPolyTime ftr enc encUnary)
    (hov : ComputableInPolyTime fov enc (encOption (encPair encUnary encBool)))
    (hnxt : ComputableInPolyTime fnxt enc encUnary) :
    ComputableInPolyTime
      (fun a ↦ bpTrackEdges (fR a) (fM a) (fpc a) (ftr a) (fov a) (fnxt a))
      enc encConcreteEdgeList := by
  simp only [bpTrackEdges_def]
  have hrangeR : ComputableInPolyTime (fun a ↦ List.range (fR a)) enc encUnaryList :=
    ComputableInPolyTime.range.comp hR
  let encP := encPair enc encUnary
  have hp1 := ComputableInPolyTime.fst enc encUnary
  have hpi := ComputableInPolyTime.snd enc encUnary
  have hpR := hR.comp hp1
  have hppc := hpc.comp hp1
  have hptr := htr.comp hp1
  have hpov := hov.comp hp1
  have hpi1 := pt_uAdd hpi (ComputableInPolyTime.const 1)
  have hr0P : ComputableInPolyTime (fun _ : α × ℕ ↦ ([] : List ℕ)) encP encUnaryList :=
    ComputableInPolyTime.const []
  have hflat1 : ComputableInPolyTime
      (fun a ↦ (List.range (fR a)).flatMap fun i ↦
        let src := bpP1Loc (fR a) (fpc a) (ftr a) i
        let dst := bpP1Loc (fR a) (fpc a) (ftr a) (i + 1)
        match fov a with
        | some (d, val) =>
            if d = i then
              if val then [⟨src, [⟨fR a, .eq, 1⟩], none, [i], dst⟩]
              else [⟨src, [⟨fR a, .eq, 1⟩], none, [], dst⟩]
            else
              [⟨src, [⟨fR a, .eq, 1⟩, ⟨i, .eq, 2⟩], none, [i], dst⟩,
               ⟨src, [⟨fR a, .eq, 1⟩, ⟨i, .eq, 1⟩], none, [], dst⟩]
        | none =>
            [⟨src, [⟨fR a, .eq, 1⟩, ⟨i, .eq, 2⟩], none, [i], dst⟩,
             ⟨src, [⟨fR a, .eq, 1⟩, ⟨i, .eq, 1⟩], none, [], dst⟩])
      enc encConcreteEdgeList := by
    refine ComputableInPolyTime.flatMapWithInput hrangeR ?_
    have hsrc := pt_bpP1Loc hpR hppc hptr hpi
    have hdst := pt_bpP1Loc hpR hppc hptr hpi1
    have haR1 := pt_atom_const .eq 1 hpR
    have hai2 := pt_atom_const .eq 2 hpi
    have hai1 := pt_atom_const .eq 1 hpi
    have hdef := pt_pairList
      (pt_edge_none hsrc (pt_pairList haR1 hai2) (pt_singleton hpi) hdst)
      (pt_edge_none hsrc (pt_pairList haR1 hai1) hr0P hdst)
    have hT := pt_singleton (pt_edge_none hsrc (pt_singleton haR1) (pt_singleton hpi) hdst)
    have hF := pt_singleton (pt_edge_none hsrc (pt_singleton haR1) hr0P hdst)
    have hisSome : ComputableInPolyTime (fun p : α × ℕ ↦ (fov p.1).isSome) encP encBool :=
      (by fun_prop : ComputableInPolyTime Option.isSome
        (encOption (encPair encUnary encBool)) encBool).comp hpov
    have hgetD : ComputableInPolyTime (fun p : α × ℕ ↦ (fov p.1).getD (0, false))
        encP (encPair encUnary encBool) :=
      (by fun_prop : ComputableInPolyTime (fun o : Option (ℕ × Bool) ↦ o.getD (0, false))
        (encOption (encPair encUnary encBool)) (encPair encUnary encBool)).comp hpov
    have hd_val := (ComputableInPolyTime.fst encUnary encBool).comp hgetD
    have hb_val := (ComputableInPolyTime.snd encUnary encBool).comp hgetD
    have hdeq : ComputableInPolyTime
        (fun p : α × ℕ ↦ decide (((fov p.1).getD (0, false)).1 = p.2)) encP encBool :=
      (by fun_prop : ComputableInPolyTime (fun q : ℕ × ℕ ↦ decide (q.1 = q.2))
        (encPair encUnary encUnary) encBool).comp (hd_val.prod hpi)
    have hstep := ComputableInPolyTime.ite' (pt_and hisSome hdeq)
      (ComputableInPolyTime.ite' hb_val hT hF) hdef
    refine hstep.of_enc_eq fun p ↦ congrArg encConcreteEdgeList ?_
    cases h : fov p.1 with
    | none => simp
    | some dv => rcases dv with ⟨d, val⟩; simp [h]
  have hflat2 : ComputableInPolyTime
      (fun a ↦ (List.range (fR a)).flatMap fun i ↦
        let src := bpP2Loc (fR a) (fpc a) (ftr a) i
        let dst := bpP2Loc (fR a) (fpc a) (ftr a) (i + 1)
        [⟨src, [⟨fR a, .eq, 2⟩, ⟨i, .eq, 1⟩], none, [], dst⟩,
         ⟨src, [⟨fR a, .eq, 2⟩, ⟨i, .ge, 2⟩], none, [i], dst⟩])
      enc encConcreteEdgeList := by
    refine ComputableInPolyTime.flatMapWithInput hrangeR ?_
    have hsrc := pt_bpP2Loc hpR hppc hptr hpi
    have hdst := pt_bpP2Loc hpR hppc hptr hpi1
    have haR2 := pt_atom_const .eq 2 hpR
    exact pt_pairList
      (pt_edge_none hsrc (pt_pairList haR2 (pt_atom_const .eq 1 hpi)) hr0P hdst)
      (pt_edge_none hsrc (pt_pairList haR2 (pt_atom_const .ge 2 hpi)) (pt_singleton hpi) hdst)
  have hr0 : ComputableInPolyTime (fun _ : α ↦ ([] : List ℕ)) enc encUnaryList :=
    ComputableInPolyTime.const []
  have hd1 := pt_singleton (pt_edge_none
    (pt_bpP1Loc hR hpc htr hR)
    (pt_singleton (pt_atom_const .eq 1 hR)) hr0
    (pt_bpP2Loc hR hpc htr (ComputableInPolyTime.const 0)))
  have hd2 := pt_singleton (pt_edge_none
    (pt_bpP2Loc hR hpc htr hR)
    (pt_singleton (pt_atom_const .eq 2 hR)) (pt_singleton hR)
    (pt_bpPcLoc hR hM hnxt))
  exact computableInPolyTime_append_comp
    (computableInPolyTime_append_comp (computableInPolyTime_append_comp hflat1 hd1) hflat2) hd2

private lemma pt_bpInstrEdges {α : Type} {enc : α ↪ List Bool}
    {fR fM fpc : α → ℕ} {fins : α → BitInstr}
    (hR : ComputableInPolyTime fR enc encUnary)
    (hM : ComputableInPolyTime fM enc encUnary)
    (hpc : ComputableInPolyTime fpc enc encUnary)
    (hins : ComputableInPolyTime fins enc encBitInstr) :
    ComputableInPolyTime
      (fun a ↦ bpInstrEdges (fR a) (fM a) (fpc a) (fins a))
      enc encConcreteEdgeList := by
  have htuple : ComputableInPolyTime (fun a ↦ bitInstrToTuple (fins a)) enc encBitInstrTuple :=
    (ComputableInPolyTime.of_eq (encIn := encBitInstr) (encOut := encBitInstrTuple)
      fun _ ↦ rfl).comp hins
  have htag := (ComputableInPolyTime.fst encUnary _).comp htuple
  have htail1 := (ComputableInPolyTime.snd encUnary _).comp htuple
  have ha := (ComputableInPolyTime.fst encUnary _).comp htail1
  have htail2 := (ComputableInPolyTime.snd encUnary _).comp htail1
  have hb := (ComputableInPolyTime.fst encUnary _).comp htail2
  have htail3 := (ComputableInPolyTime.snd encUnary _).comp htail2
  have hc := (ComputableInPolyTime.fst encUnary _).comp htail3
  have htail4 := (ComputableInPolyTime.snd encUnary _).comp htail3
  have hd := (ComputableInPolyTime.fst encUnary _).comp htail4
  have htail5 := (ComputableInPolyTime.snd encUnary _).comp htail4
  have hT := (ComputableInPolyTime.fst encNat encBool).comp htail5
  have hval := (ComputableInPolyTime.snd encNat encBool).comp htail5
  have hentry := pt_uAdd (ComputableInPolyTime.const 6) (pt_uMul hpc (pt_bpBlockLen hR))
  have ht0 := pt_bpP1Loc hR hpc (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
  have ht1 := pt_bpP1Loc hR hpc (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
  have hr0 : ComputableInPolyTime (fun _ : α ↦ ([] : List ℕ)) enc encUnaryList :=
    ComputableInPolyTime.const []
  have haR0 := pt_atom_const .eq 0 hR
  have hgR0 := pt_singleton haR0
  have hsome : ComputableInPolyTime (Option.some : ℕ × Bool → Option (ℕ × Bool))
      (encPair encUnary encBool) (encOption (encPair encUnary encBool)) := by fun_prop
  have hnone : ComputableInPolyTime (fun _ : α ↦ (none : Option (ℕ × Bool))) enc
      (encOption (encPair encUnary encBool)) := ComputableInPolyTime.const none
  have hbr0 := computableInPolyTime_append_comp
    (pt_singleton (pt_edge_none hentry hgR0 hr0 ht0))
    (pt_bpTrackEdges hR hM hpc (ComputableInPolyTime.const 0) (hsome.comp (ha.prod hval)) hb)
  have hbr1 := computableInPolyTime_append_comp
    (computableInPolyTime_append_comp
      (pt_pairList (pt_edge_none hentry hgR0 hr0 ht0) (pt_edge_none hentry hgR0 hr0 ht1))
      (pt_bpTrackEdges hR hM hpc (ComputableInPolyTime.const 0)
        (hsome.comp (ha.prod (ComputableInPolyTime.const false))) hb))
    (pt_bpTrackEdges hR hM hpc (ComputableInPolyTime.const 1)
      (hsome.comp (ha.prod (ComputableInPolyTime.const true))) hb)
  have hbr2 := computableInPolyTime_append_comp
    (computableInPolyTime_append_comp
      (pt_tripleList
        (pt_edge_none hentry
          (pt_tripleList haR0 (pt_atom_const .eq 1 ha) (pt_atom_const .eq 1 hb)) hr0 ht0)
        (pt_edge_none hentry (pt_pairList haR0 (pt_atom_const .eq 0 ha)) hr0 ht1)
        (pt_edge_none hentry (pt_pairList haR0 (pt_atom_const .eq 0 hb)) hr0 ht1))
      (pt_bpTrackEdges hR hM hpc (ComputableInPolyTime.const 0)
        (hsome.comp (hc.prod (ComputableInPolyTime.const false))) hd))
    (pt_bpTrackEdges hR hM hpc (ComputableInPolyTime.const 1)
      (hsome.comp (hc.prod (ComputableInPolyTime.const true))) hd)
  have hbr3 := computableInPolyTime_append_comp
    (computableInPolyTime_append_comp
      (pt_pairList
        (pt_edge_none hentry (pt_pairList haR0 (pt_atom_const .eq 0 ha)) hr0 ht0)
        (pt_edge_none hentry (pt_pairList haR0 (pt_atom_const .eq 1 ha)) hr0 ht1))
      (pt_bpTrackEdges hR hM hpc (ComputableInPolyTime.const 0) hnone hb))
    (pt_bpTrackEdges hR hM hpc (ComputableInPolyTime.const 1) hnone hc)
  have hR1 := pt_uAdd hR (ComputableInPolyTime.const 1)
  have h2T : ComputableInPolyTime (fun a ↦ 2 * (bitInstrToTuple (fins a)).2.2.2.2.2.1)
      enc encNat := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hT
  have hbr4 := computableInPolyTime_append_comp
    (computableInPolyTime_append_comp
      (pt_pairList
        (pt_edge_none hentry (pt_pairList haR0 (pt_atom_mk hR1 (op := .lt) h2T)) hr0 ht0)
        (pt_edge_none hentry (pt_pairList haR0 (pt_atom_mk hR1 (op := .eq) h2T)) hr0 ht1))
      (pt_bpTrackEdges hR hM hpc (ComputableInPolyTime.const 0) hnone hpc))
    (pt_bpTrackEdges hR hM hpc (ComputableInPolyTime.const 1) hnone ha)
  have hbr5 := computableInPolyTime_append_comp
    (pt_pairList
      (pt_edge_none hentry hgR0 hr0 (ComputableInPolyTime.const 4))
      (pt_edge_none hentry hgR0 hr0 ht0))
    (pt_bpTrackEdges hR hM hpc (ComputableInPolyTime.const 0) hnone ha)
  have hbr6 := pt_singleton (pt_edge_none hentry hgR0 hr0 (ComputableInPolyTime.const 5))
  have hcond : ∀ k : ℕ,
      ComputableInPolyTime (fun a ↦ decide ((bitInstrToTuple (fins a)).1 = k)) enc encBool :=
    fun k ↦ (by fun_prop : ComputableInPolyTime (fun q : ℕ × ℕ ↦ decide (q.1 = q.2))
      (encPair encUnary encUnary) encBool).comp (htag.prod (ComputableInPolyTime.const k))
  have hall := ComputableInPolyTime.ite' (hcond 0) hbr0
    (ComputableInPolyTime.ite' (hcond 1) hbr1
      (ComputableInPolyTime.ite' (hcond 2) hbr2
        (ComputableInPolyTime.ite' (hcond 3) hbr3
          (ComputableInPolyTime.ite' (hcond 4) hbr4
            (ComputableInPolyTime.ite' (hcond 5) hbr5 hbr6)))))
  refine hall.of_enc_eq fun a ↦ congrArg encConcreteEdgeList ?_
  cases h : fins a <;> simp [h, bpInstrEdges_def, bitInstrToTuple]

/-- `compileBitProg` is computable in polynomial time. -/
theorem computableInPolyTime_compileBitProg :
    ComputableInPolyTime compileBitProg encBitProg encSyncInstance := by
  have hR : ComputableInPolyTime (fun P : BitProg ↦ P.numRegs) encBitProg encUnary := by fun_prop
  have hins : ComputableInPolyTime (fun P : BitProg ↦ P.instrs) encBitProg
      encBitInstrList := by fun_prop
  have hM : ComputableInPolyTime (fun P : BitProg ↦ P.instrs.length) encBitProg encUnary :=
    (ComputableInPolyTime.length_list encBitInstr).comp hins
  have hbl := pt_bpBlockLen hR
  have hprod := pt_uMul hM hbl
  have hnumLocs := pt_uAdd (ComputableInPolyTime.const 6) hprod
  have hRangeM : ComputableInPolyTime (fun P : BitProg ↦ List.range P.instrs.length)
      encBitProg encUnaryList := ComputableInPolyTime.range.comp hM
  have hbaseInvs : ComputableInPolyTime
      (fun P : BitProg ↦
        ([[⟨P.numRegs, .le, 0⟩], [], [⟨P.numRegs, .le, 2⟩], [⟨P.numRegs, .lt, 2⟩],
          [⟨P.numRegs, .le, 0⟩], []] : List (List ConcreteAtom)))
      encBitProg encConcreteInvList := by
    have h0 := pt_singleton (pt_atom_const .le 0 hR)
    have he : ComputableInPolyTime (fun _ : BitProg ↦ ([] : List ConcreteAtom))
        encBitProg encConcreteAtomList := ComputableInPolyTime.const []
    have h2 := pt_singleton (pt_atom_const .le 2 hR)
    have hlt2 := pt_singleton (pt_atom_const .lt 2 hR)
    exact computableInPolyTime_cons_comp h0
      (computableInPolyTime_cons_comp he
        (computableInPolyTime_cons_comp h2
          (computableInPolyTime_cons_comp hlt2
            (computableInPolyTime_cons_comp h0
              (computableInPolyTime_cons_comp he (ComputableInPolyTime.const []))))))
  have hinstrInvs : ComputableInPolyTime
      (fun P : BitProg ↦ (List.range P.instrs.length).flatMap fun _ ↦ bpBlockInvs P.numRegs)
      encBitProg encConcreteInvList :=
    ComputableInPolyTime.flatMapWithInput hRangeM
      (computableInPolyTime_bpBlockInvs.comp (hR.comp (ComputableInPolyTime.fst _ _)))
  have hinvs := computableInPolyTime_append_comp hbaseInvs hinstrInvs
  have hpc0 := pt_bpPcLoc hR hM (ComputableInPolyTime.const 0)
  have hmin : ComputableInPolyTime (fun P : BitProg ↦ P.minGoodTick) encBitProg encNat := by
    fun_prop
  have hbaseEdges : ComputableInPolyTime
      (fun P : BitProg ↦
        ([⟨0, [⟨P.numRegs, .eq, 0⟩], none, [], 1⟩,
          ⟨0, [⟨P.numRegs, .eq, 0⟩], none, [], 2⟩,
          ⟨0, [⟨P.numRegs, .eq, 0⟩], none, [], bpPcLoc P.numRegs P.instrs.length 0⟩,
          ⟨2, [⟨P.numRegs, .eq, 2⟩], none, [P.numRegs], 2⟩,
          ⟨2, [⟨P.numRegs, .gt, 0⟩, ⟨P.numRegs, .lt, 2⟩], none, [], 3⟩,
          ⟨2, [⟨P.numRegs, .eq, 0⟩, ⟨P.numRegs + 1, .lt, 2 * P.minGoodTick⟩], none, [], 4⟩] :
          List ConcreteEdge))
      encBitProg encConcreteEdgeList := by
    have h0 := ComputableInPolyTime.const (encIn := encBitProg) (encOut := encUnary) 0
    have h1 := ComputableInPolyTime.const (encIn := encBitProg) (encOut := encUnary) 1
    have h2 := ComputableInPolyTime.const (encIn := encBitProg) (encOut := encUnary) 2
    have h3 := ComputableInPolyTime.const (encIn := encBitProg) (encOut := encUnary) 3
    have h4 := ComputableInPolyTime.const (encIn := encBitProg) (encOut := encUnary) 4
    have hr0 : ComputableInPolyTime (fun _ : BitProg ↦ ([] : List ℕ))
        encBitProg encUnaryList := ComputableInPolyTime.const []
    have hg0 := pt_singleton (pt_atom_const .eq 0 hR)
    have hg2 := pt_singleton (pt_atom_const .eq 2 hR)
    have hg02 := pt_pairList (pt_atom_const .gt 0 hR) (pt_atom_const .lt 2 hR)
    have h2min : ComputableInPolyTime (fun P : BitProg ↦ 2 * P.minGoodTick) encBitProg encNat :=
      ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hmin)
    have htg := pt_uAdd hR (ComputableInPolyTime.const 1)
    have hgmin := pt_pairList (pt_atom_const .eq 0 hR) (pt_atom_mk (op := .lt) htg h2min)
    exact computableInPolyTime_cons_comp (pt_edge_none h0 hg0 hr0 h1)
      (computableInPolyTime_cons_comp (pt_edge_none h0 hg0 hr0 h2)
        (computableInPolyTime_cons_comp (pt_edge_none h0 hg0 hr0 hpc0)
          (computableInPolyTime_cons_comp (pt_edge_none h2 hg2 (pt_singleton hR) h2)
            (computableInPolyTime_cons_comp (pt_edge_none h2 hg02 hr0 h3)
              (pt_singleton (pt_edge_none h2 hgmin hr0 h4))))))
  have hinstrEdges : ComputableInPolyTime
      (fun P : BitProg ↦
        (List.range P.instrs.length).flatMap fun pc ↦
          bpInstrEdges P.numRegs P.instrs.length pc (P.instrs.getD pc .halt))
      encBitProg encConcreteEdgeList := by
    refine ComputableInPolyTime.flatMapWithInput hRangeM ?_
    have hp1 := ComputableInPolyTime.fst encBitProg encUnary
    have hp2 := ComputableInPolyTime.snd encBitProg encUnary
    have hget := ComputableInPolyTime.listGetDWithInput (hins.comp hp1) hp2 .halt
    exact pt_bpInstrEdges (hR.comp hp1) (hM.comp hp1) hp2 hget
  have hedges := computableInPolyTime_append_comp hbaseEdges hinstrEdges
  have htarget : ComputableInPolyTime (fun P : BitProg ↦ (compileBitProg P).target)
      encBitProg encUnaryList := by
    have hRangeP := ComputableInPolyTime.range.comp hprod
    have hstep := pt_uAdd (ComputableInPolyTime.snd encUnit encUnary) (ComputableInPolyTime.const 6)
    have hmap := ComputableInPolyTime.mapWith (encIn := encBitProg) (encP := encUnit)
      (encA := encUnary) (encB := encUnary) hstep (ComputableInPolyTime.const ()) hRangeP
    exact computableInPolyTime_append_comp (ComputableInPolyTime.const [0, 1, 2, 5]) hmap
  have hta : ComputableInPolyTime (fun P : BitProg ↦ (compileBitProg P).ta)
      encBitProg encConcreteTA :=
    computableInPolyTime_concreteTA_mk
      (ComputableInPolyTime.const 0) hnumLocs
      (pt_uAdd hR (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const []) (ComputableInPolyTime.const [])
      hinvs hedges
  have hmk : ComputableInPolyTime
      (fun P : BitProg ↦ SyncInstance.mk (compileBitProg P).ta (compileBitProg P).target)
      encBitProg encSyncInstance := by fun_prop
  exact hmk.of_enc_eq fun _ ↦ rfl

private lemma pt_bitInstr_of_tuple {α : Type} {enc : α ↪ List Bool}
    {f : α → BitInstr}
    (h : ComputableInPolyTime (fun a ↦ bitInstrToTuple (f a)) enc encBitInstrTuple) :
    ComputableInPolyTime f enc encBitInstr :=
  h.of_enc_eq fun _ ↦ rfl

/-- `BitInstr.setConst` is polynomial-time computable. -/
theorem computableInPolyTime_bitInstr_setConst {α : Type} {enc : α ↪ List Bool}
    {dst next : α → ℕ} {val : α → Bool}
    (hdst : ComputableInPolyTime dst enc encUnary)
    (hval : ComputableInPolyTime val enc encBool)
    (hnext : ComputableInPolyTime next enc encUnary) :
    ComputableInPolyTime (fun a ↦ BitInstr.setConst (dst a) (val a) (next a)) enc encBitInstr :=
  pt_bitInstr_of_tuple <|
    (ComputableInPolyTime.const 0).prod (hdst.prod (hnext.prod ((ComputableInPolyTime.const 0).prod
      ((ComputableInPolyTime.const 0).prod ((ComputableInPolyTime.const 0).prod hval)))))

/-- `BitInstr.nondet` is polynomial-time computable. -/
theorem computableInPolyTime_bitInstr_nondet {α : Type} {enc : α ↪ List Bool}
    {dst next : α → ℕ}
    (hdst : ComputableInPolyTime dst enc encUnary)
    (hnext : ComputableInPolyTime next enc encUnary) :
    ComputableInPolyTime (fun a ↦ BitInstr.nondet (dst a) (next a)) enc encBitInstr :=
  pt_bitInstr_of_tuple <|
    (ComputableInPolyTime.const 1).prod (hdst.prod (hnext.prod ((ComputableInPolyTime.const 0).prod
      ((ComputableInPolyTime.const 0).prod
        ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const false))))))

/-- `BitInstr.nand` is polynomial-time computable. -/
theorem computableInPolyTime_bitInstr_nand {α : Type} {enc : α ↪ List Bool}
    {a b dst next : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hdst : ComputableInPolyTime dst enc encUnary)
    (hnext : ComputableInPolyTime next enc encUnary) :
    ComputableInPolyTime (fun x ↦ BitInstr.nand (a x) (b x) (dst x) (next x)) enc encBitInstr :=
  pt_bitInstr_of_tuple <|
    (ComputableInPolyTime.const 2).prod (ha.prod (hb.prod (hdst.prod (hnext.prod
      ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const false))))))

/-- `BitInstr.branch` is polynomial-time computable. -/
theorem computableInPolyTime_bitInstr_branch {α : Type} {enc : α ↪ List Bool}
    {r nF nT : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary)
    (hnF : ComputableInPolyTime nF enc encUnary)
    (hnT : ComputableInPolyTime nT enc encUnary) :
    ComputableInPolyTime (fun x ↦ BitInstr.branch (r x) (nF x) (nT x)) enc encBitInstr :=
  pt_bitInstr_of_tuple <|
    (ComputableInPolyTime.const 3).prod (hr.prod (hnF.prod (hnT.prod
      ((ComputableInPolyTime.const 0).prod
        ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const false))))))

/-- `BitInstr.waitUntil` is polynomial-time computable. -/
theorem computableInPolyTime_bitInstr_waitUntil {α : Type} {enc : α ↪ List Bool}
    {T next : α → ℕ}
    (hT : ComputableInPolyTime T enc encNat)
    (hnext : ComputableInPolyTime next enc encUnary) :
    ComputableInPolyTime (fun x ↦ BitInstr.waitUntil (T x) (next x)) enc encBitInstr :=
  pt_bitInstr_of_tuple <|
    (ComputableInPolyTime.const 4).prod (hnext.prod ((ComputableInPolyTime.const 0).prod
      ((ComputableInPolyTime.const 0).prod ((ComputableInPolyTime.const 0).prod
        (hT.prod (ComputableInPolyTime.const false))))))

/-- `BitInstr.markBad` is polynomial-time computable. -/
theorem computableInPolyTime_bitInstr_markBad {α : Type} {enc : α ↪ List Bool}
    {next : α → ℕ} (hnext : ComputableInPolyTime next enc encUnary) :
    ComputableInPolyTime (fun x ↦ BitInstr.markBad (next x)) enc encBitInstr :=
  pt_bitInstr_of_tuple <|
    (ComputableInPolyTime.const 5).prod (hnext.prod ((ComputableInPolyTime.const 0).prod
      ((ComputableInPolyTime.const 0).prod ((ComputableInPolyTime.const 0).prod
        ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const false))))))

/-- `BitProg.mk` is polynomial-time computable. -/
theorem computableInPolyTime_bitProg_mk {α : Type} {enc : α ↪ List Bool}
    {numRegs : α → ℕ} {instrs : α → List BitInstr} {minGoodTick : α → ℕ}
    (hR : ComputableInPolyTime numRegs enc encUnary)
    (hins : ComputableInPolyTime instrs enc encBitInstrList)
    (hmin : ComputableInPolyTime minGoodTick enc encNat) :
    ComputableInPolyTime (fun a ↦ BitProg.mk (numRegs a) (instrs a) (minGoodTick a))
      enc encBitProg := by
  fun_prop

end Papers.arxiv_2610_15478
