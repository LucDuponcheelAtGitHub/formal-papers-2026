module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky and Armin Weiß, "The
   Complexity of Finding Coset-Generating Polymorphisms and the Promise Metaproblem",
   lipics-icalp-2026-169, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.169. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2026_169.PromiseCSP
public import Papers.lipics_icalp_2026_169.ZModLinearCorrectness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Prod
import Mathlib.GroupTheory.OrderOfElement

/-!
# Polynomial-Time Uniform CSP for Abelian Heaps and Corollary 19

This module formalizes Section 8 of the paper:
- **Section 8 algorithm** (`solveAbelianHeapCSP`, `uniformCSP_sigmaAbHeap_in_P`): the uniform
  CSP `UniformCSP sigmaAbHeap` is in `P`, reduced in polynomial time to linear systems over
  `ZMod |B|` via coset decomposition (Lemma 9) and finite abelian group structure;
- **Corollary 19** (`corollary19_pcmeta_sigmaAbHeap_sigmaMaltsev_in_P`,
  `corollary19_pmeta_sigmaAbHeap_sigmaMaltsev_in_P`): both `PCMeta(sigmaAbHeap, sigmaMaltsev)`
  and `PMeta(sigmaAbHeap, sigmaMaltsev)` are in `P`.
-/

@[expose] public section

namespace Papers.lipics_icalp_2026_169

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encoding, Reduction to Linear Systems over `ZMod |B|`, and Polytime Bound -/

/-- Guard checking that every nonempty relation of `A` corresponds to a nonempty relation of `B`. -/
def emptyGuard (A B : RelStructure) : Bool :=
  (A.rels.zip B.rels).all fun p => (p.1.2.length == 0) || !(p.2.2.length == 0)

/-- Encoding for variable keys `(tag, (a, (b, c)))`. -/
def encKey : (ℕ × (ℕ × (ℕ × ℕ))) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary encUnary))

/-- Tagged linear-system variable keys:
`(0, (v, (c, 0)))` for `v < A.card`, `c < B.card` ($\mu_{v,c}$), and
`(1, (j, (ti, si)))` for relation index `j`, source tuple `ti`, target tuple `si`
($\lambda_{j,ti,si}$). -/
def varKeys (A B : RelStructure) : List (ℕ × (ℕ × (ℕ × ℕ))) :=
  ((List.range A.card).flatMap fun v =>
    (List.range B.card).map fun c => (0, (v, (c, 0)))) ++
  ((A.rels.zip B.rels).zipIdx.flatMap fun p =>
    (List.range p.1.1.2.length).flatMap fun ti =>
      (List.range p.1.2.2.length).map fun si => (1, (p.2, (ti, si))))

/-- Partition rows `∑ c, μ_{v,c} = 1` for each vertex `v < A.card`. -/
def eqsType0 (A _B : RelStructure) (keys : List (ℕ × (ℕ × (ℕ × ℕ)))) : List (List ℕ × ℕ) :=
  (List.range A.card).map fun v =>
    (keys.map fun u => if u.1 == 0 && u.2.1 == v then 1 else 0, 1)

/-- Partition rows `∑ si, λ_{j,ti,si} = 1` for each source tuple `(j, ti)`. -/
def eqsType1 (A B : RelStructure) (keys : List (ℕ × (ℕ × (ℕ × ℕ)))) : List (List ℕ × ℕ) :=
  (A.rels.zip B.rels).zipIdx.flatMap fun p =>
    (List.range p.1.1.2.length).map fun ti =>
      (keys.map fun u => if u.1 == 1 && u.2.1 == p.2 && u.2.2.1 == ti then 1 else 0, 1)

/-- Coefficient in marginal consistency row `(j, ti, pos, c)` for variable key `u`. -/
def eqsType2Cell (d j ti pos v c : ℕ) (sTuples : List (List ℕ))
    (u : ℕ × (ℕ × (ℕ × ℕ))) : ℕ :=
  if u == (0, (v, (c, 0))) then 1
  else if u.1 == 1 && u.2.1 == j && u.2.2.1 == ti &&
      (sTuples.getD u.2.2.2 []).getD pos 0 == c then d - 1
  else 0

/-- Single marginal consistency equation `(row, 0)` for fixed `(d, j, ti, pos, v, c)`. -/
def eqsType2Row (d j ti pos v c : ℕ) (sTuples : List (List ℕ))
    (keys : List (ℕ × (ℕ × (ℕ × ℕ)))) : List ℕ × ℕ :=
  (keys.map (eqsType2Cell d j ti pos v c sTuples), 0)

/-- Marginal consistency rows `μ_{t[pos], c} - ∑_{si : s[pos] = c} λ_{j,ti,si} = 0 (mod |B|)`. -/
def eqsType2 (A B : RelStructure) (keys : List (ℕ × (ℕ × (ℕ × ℕ)))) : List (List ℕ × ℕ) :=
  (A.rels.zip B.rels).zipIdx.flatMap fun p =>
    p.1.1.2.zipIdx.flatMap fun tPair =>
      (List.range p.1.1.1).flatMap fun pos =>
        let v := tPair.1.getD pos 0
        (List.range B.card).map fun c =>
          eqsType2Row B.card p.2 tPair.2 pos v c p.1.2.2 keys

/-- Combined list of all linear equations `(row, rhs)` for `solveAbelianHeapCSP`. -/
def abHeapEqs (A B : RelStructure) : List (List ℕ × ℕ) :=
  let keys := varKeys A B
  eqsType0 A B keys ++ eqsType1 A B keys ++ eqsType2 A B keys

/-- Full linear system `(M, b)` modulo `B.card` for `UniformCSP sigmaAbHeap`. -/
def abHeapMat (A B : RelStructure) : List (List ℕ) × List ℕ :=
  let eqs := abHeapEqs A B
  (eqs.map Prod.fst, eqs.map Prod.snd)

/-- Polynomial-time solver for `UniformCSP sigmaAbHeap`. -/
def solveAbelianHeapCSP (p : RelStructure × RelStructure) : Bool :=
  let A := p.1
  let B := p.2
  if !emptyGuard A B then false
  else if B.card == 1 then true
  else
    let keys := varKeys A B
    let sys := abHeapMat A B
    solveLinearMod B.card keys.length sys.1 sys.2

@[fun_prop]
theorem computableInPolyTime_emptyGuard :
    ComputableInPolyTime (fun p : RelStructure × RelStructure => emptyGuard p.1 p.2)
      (encPair encRelStructure encRelStructure) encBool := by
  unfold emptyGuard
  let encRel := encPair encUnary (encList (encList encUnary))
  let encIn := encPair encRelStructure encRelStructure
  let encItem := encPair encRel encRel
  let encStep := encPair encIn encItem
  have hz : ComputableInPolyTime
      (fun p : RelStructure × RelStructure => p.1.rels.zip p.2.rels) encIn (encList encItem) :=
    (zip encRel encRel).comp
      ((encRelStructure_rels_polyTime (fst _ _)).prod
        (encRelStructure_rels_polyTime (snd _ _)))
  refine allWithInput hz ?_
  have hc1 : ComputableInPolyTime
      (fun w : (RelStructure × RelStructure) × ((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) =>
        w.2.1.2.length == 0) encStep encBool := by fun_prop
  have hc2 : ComputableInPolyTime
      (fun w : (RelStructure × RelStructure) × ((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) =>
        !(w.2.2.2.length == 0)) encStep encBool := by fun_prop
  exact bool_or' hc1 hc2

@[fun_prop]
theorem computableInPolyTime_varKeys :
    ComputableInPolyTime (fun p : RelStructure × RelStructure => varKeys p.1 p.2)
      (encPair encRelStructure encRelStructure) (encList encKey) := by
  unfold varKeys encKey
  let encIn := encPair encRelStructure encRelStructure
  let encRel := encPair encUnary (encList (encList encUnary))
  let encP := encPair (encPair encRel encRel) encUnary
  let encK := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
  have hp0 : ComputableInPolyTime
      (fun p : RelStructure × RelStructure =>
        (List.range p.1.card).flatMap fun v =>
          (List.range p.2.card).map fun c => (0, (v, (c, 0))))
      encIn (encList encK) := by
    refine flatMapWithInput
      (ComputableInPolyTime.range.comp (encRelStructure_card_polyTime (fst _ _))) ?_
    refine mapWithInput
      (ComputableInPolyTime.range.comp (encRelStructure_card_polyTime
        ((snd _ _).comp (fst _ _)))) ?_
    fun_prop
  have hp1 : ComputableInPolyTime
      (fun p : RelStructure × RelStructure =>
        ((p.1.rels.zip p.2.rels).zipIdx.flatMap fun q =>
          (List.range q.1.1.2.length).flatMap fun ti =>
            (List.range q.1.2.2.length).map fun si => (1, (q.2, (ti, si)))))
      encIn (encList encK) := by
    have hz : ComputableInPolyTime
        (fun p : RelStructure × RelStructure => (p.1.rels.zip p.2.rels).zipIdx)
        encIn (encList encP) :=
      (zipIdx (encPair encRel encRel)).comp
        ((zip encRel encRel).comp
          ((encRelStructure_rels_polyTime (fst _ _)).prod
            (encRelStructure_rels_polyTime (snd _ _))))
    refine flatMapWithInput hz ?_
    have hr1 : ComputableInPolyTime
        (fun w : (RelStructure × RelStructure) ×
            (((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ) =>
          List.range w.2.1.1.2.length)
        (encPair encIn encP) (encList encUnary) := by fun_prop
    refine flatMapWithInput hr1 ?_
    have hr2 : ComputableInPolyTime
        (fun w : ((RelStructure × RelStructure) ×
              (((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ)) × ℕ =>
          List.range w.1.2.1.2.2.length)
        (encPair (encPair encIn encP) encUnary) (encList encUnary) := by fun_prop
    refine mapWithInput hr2 ?_
    fun_prop
  exact (listAppend encK).comp (hp0.prod hp1)

@[fun_prop]
private theorem computableInPolyTime_eqsType0 :
    ComputableInPolyTime
      (fun w : (RelStructure × RelStructure) × List (ℕ × (ℕ × (ℕ × ℕ))) =>
        eqsType0 w.1.1 w.1.2 w.2)
      (encPair (encPair encRelStructure encRelStructure) (encList encKey))
      (encList (encPair (encList encUnary) encUnary)) := by
  unfold eqsType0 encKey
  let encK := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
  let encIn := encPair (encPair encRelStructure encRelStructure) (encList encK)
  have hrc : ComputableInPolyTime
      (fun w : (RelStructure × RelStructure) × List (ℕ × (ℕ × (ℕ × ℕ))) => List.range w.1.1.card)
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (encRelStructure_card_polyTime (fst _ _ |>.comp (fst _ _)))
  refine mapWithInput hrc ?_
  have hrow : ComputableInPolyTime
      (fun p : ((RelStructure × RelStructure) × List (ℕ × (ℕ × (ℕ × ℕ)))) × ℕ =>
        p.1.2.map fun u => if u.1 == 0 && u.2.1 == p.2 then 1 else 0)
      (encPair encIn encUnary) (encList encUnary) := by
    refine mapWithInput (snd _ _ |>.comp (fst _ _)) ?_
    have hc : ComputableInPolyTime
        (fun q : (((RelStructure × RelStructure) × List (ℕ × (ℕ × (ℕ × ℕ)))) × ℕ) ×
            (ℕ × (ℕ × (ℕ × ℕ))) =>
          q.2.1 == 0 && q.2.2.1 == q.1.2)
        (encPair (encPair encIn encUnary) encK) encBool := by fun_prop
    exact ite' hc (const 1) (const 0)
  exact hrow.prod (const 1)

@[fun_prop]
private theorem computableInPolyTime_eqsType1 :
    ComputableInPolyTime
      (fun w : (RelStructure × RelStructure) × List (ℕ × (ℕ × (ℕ × ℕ))) =>
        eqsType1 w.1.1 w.1.2 w.2)
      (encPair (encPair encRelStructure encRelStructure) (encList encKey))
      (encList (encPair (encList encUnary) encUnary)) := by
  unfold eqsType1 encKey
  let encK := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
  let encIn := encPair (encPair encRelStructure encRelStructure) (encList encK)
  let encRel := encPair encUnary (encList (encList encUnary))
  let encP := encPair (encPair encRel encRel) encUnary
  have hz : ComputableInPolyTime
      (fun w : (RelStructure × RelStructure) × List (ℕ × (ℕ × (ℕ × ℕ))) =>
        (w.1.1.rels.zip w.1.2.rels).zipIdx)
      encIn (encList encP) :=
    (zipIdx (encPair encRel encRel)).comp
      ((zip encRel encRel).comp
        ((encRelStructure_rels_polyTime (fst _ _ |>.comp (fst _ _))).prod
          (encRelStructure_rels_polyTime (snd _ _ |>.comp (fst _ _)))))
  refine flatMapWithInput hz ?_
  have hr : ComputableInPolyTime
      (fun p : ((RelStructure × RelStructure) × List (ℕ × (ℕ × (ℕ × ℕ)))) ×
          (((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ) =>
        List.range p.2.1.1.2.length)
      (encPair encIn encP) (encList encUnary) := by fun_prop
  refine mapWithInput hr ?_
  have hrow : ComputableInPolyTime
      (fun q : (((RelStructure × RelStructure) × List (ℕ × (ℕ × (ℕ × ℕ)))) ×
            (((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ)) × ℕ =>
        q.1.1.2.map fun u => if u.1 == 1 && u.2.1 == q.1.2.2 && u.2.2.1 == q.2 then 1 else 0)
      (encPair (encPair encIn encP) encUnary) (encList encUnary) := by
    refine mapWithInput (snd _ _ |>.comp (fst _ _ |>.comp (fst _ _))) ?_
    have hc : ComputableInPolyTime
        (fun r : ((((RelStructure × RelStructure) × List (ℕ × (ℕ × (ℕ × ℕ)))) ×
              (((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ)) × ℕ) ×
            (ℕ × (ℕ × (ℕ × ℕ))) =>
          r.2.1 == 1 && r.2.2.1 == r.1.1.2.2 && r.2.2.2.1 == r.1.2)
        (encPair (encPair (encPair encIn encP) encUnary) encK) encBool := by fun_prop
    exact ite' hc (const 1) (const 0)
  exact hrow.prod (const 1)

@[fun_prop]
private theorem computableInPolyTime_eqsType2Cell :
    ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List (List ℕ) × (ℕ × (ℕ × (ℕ × ℕ)))) =>
        eqsType2Cell r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2 r.1.2.1 r.1.2.2 r.2.1 r.2.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
          (encPair encUnary encUnary))
        (encPair (encList (encList encUnary)) encKey))
      encUnary := by
  unfold eqsType2Cell encKey
  let encK := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
  let encIn := encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair encUnary encUnary)) (encPair (encList (encList encUnary)) encK)
  have hc1 : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List (List ℕ) × (ℕ × (ℕ × (ℕ × ℕ)))) =>
        r.2.2 == (0, (r.1.2.1, (r.1.2.2, 0)))) encIn encBool := by fun_prop
  have hcell : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List (List ℕ) × (ℕ × (ℕ × (ℕ × ℕ)))) =>
        (r.2.1.getD r.2.2.2.2.2 []).getD r.1.1.2.2 0)
      encIn encUnary :=
    listGetDWithInput (listGetDWithInput (by fun_prop) (by fun_prop) []) (by fun_prop) 0
  have hbeq : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List (List ℕ) × (ℕ × (ℕ × (ℕ × ℕ)))) =>
        (r.2.1.getD r.2.2.2.2.2 []).getD r.1.1.2.2 0 == r.1.2.2)
      encIn encBool :=
    unary_beq hcell (by fun_prop)
  have hc2p : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List (List ℕ) × (ℕ × (ℕ × (ℕ × ℕ)))) =>
        r.2.2.1 == 1 && r.2.2.2.1 == r.1.1.1.2 && r.2.2.2.2.1 == r.1.1.2.1)
      encIn encBool := by fun_prop
  have hc2 := bool_and' hc2p hbeq
  have hd1 : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List (List ℕ) × (ℕ × (ℕ × (ℕ × ℕ)))) =>
        r.1.1.1.1 - 1) encIn encUnary := by fun_prop
  exact ite' hc1 (const 1) (ite' hc2 hd1 (const 0))

@[fun_prop]
private theorem computableInPolyTime_eqsType2Row :
    ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List (List ℕ) × List (ℕ × (ℕ × (ℕ × ℕ)))) =>
        eqsType2Row r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2 r.1.2.1 r.1.2.2 r.2.1 r.2.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
          (encPair encUnary encUnary))
        (encPair (encList (encList encUnary)) (encList encKey)))
      (encPair (encList encUnary) encUnary) := by
  unfold eqsType2Row encKey
  let encK := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
  let encIn := encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair encUnary encUnary)) (encPair (encList (encList encUnary)) (encList encK))
  have hkeys : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List (List ℕ) × List (ℕ × (ℕ × (ℕ × ℕ)))) =>
        r.2.2) encIn (encList encK) := by fun_prop
  have hmap : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (List (List ℕ) × List (ℕ × (ℕ × (ℕ × ℕ)))) =>
        r.2.2.map (eqsType2Cell r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2 r.1.2.1 r.1.2.2 r.2.1))
      encIn (encList encUnary) := by
    refine mapWithInput hkeys ?_
    have harg : ComputableInPolyTime
        (fun w : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) ×
              (List (List ℕ) × List (ℕ × (ℕ × (ℕ × ℕ))))) × (ℕ × (ℕ × (ℕ × ℕ))) =>
          (w.1.1, (w.1.2.1, w.2)))
        (encPair encIn encK)
        (encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
            (encPair encUnary encUnary))
          (encPair (encList (encList encUnary)) encK)) := by fun_prop
    exact (computableInPolyTime_eqsType2Cell.comp harg).of_enc_eq fun _ => by
      dsimp only [Function.comp_apply]
  exact hmap.prod (const 0)

private def eqsType2Pos (d j ti : ℕ) (t : List ℕ) (sTuples : List (List ℕ))
    (keys : List (ℕ × (ℕ × (ℕ × ℕ)))) (pos : ℕ) : List (List ℕ × ℕ) :=
  (List.range d).map fun c => eqsType2Row d j ti pos (t.getD pos 0) c sTuples keys

@[fun_prop]
private theorem computableInPolyTime_eqsType2Pos :
    ComputableInPolyTime
      (fun w : ((ℕ × (ℕ × ℕ)) × (List ℕ × (List (List ℕ) × List (ℕ × (ℕ × (ℕ × ℕ)))))) × ℕ =>
        eqsType2Pos w.1.1.1 w.1.1.2.1 w.1.1.2.2 w.1.2.1 w.1.2.2.1 w.1.2.2.2 w.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encUnary))
          (encPair (encList encUnary) (encPair (encList (encList encUnary)) (encList encKey))))
        encUnary)
      (encList (encPair (encList encUnary) encUnary)) := by
  unfold eqsType2Pos encKey
  let encK := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
  let encIn := encPair (encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encList encUnary) (encPair (encList (encList encUnary)) (encList encK)))) encUnary
  refine mapWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
  have hv : ComputableInPolyTime
      (fun q : (((ℕ × (ℕ × ℕ)) × (List ℕ × (List (List ℕ) × List (ℕ × (ℕ × (ℕ × ℕ)))))) × ℕ) ×
          ℕ =>
        q.1.1.2.1.getD q.1.2 0)
      (encPair encIn encUnary) encUnary :=
    listGetDWithInput (by fun_prop) (by fun_prop) 0
  have harg : ComputableInPolyTime
      (fun q : (((ℕ × (ℕ × ℕ)) × (List ℕ × (List (List ℕ) × List (ℕ × (ℕ × (ℕ × ℕ)))))) × ℕ) ×
          ℕ =>
        ((((q.1.1.1.1, q.1.1.1.2.1), (q.1.1.1.2.2, q.1.2)), (q.1.1.2.1.getD q.1.2 0, q.2)),
          (q.1.1.2.2.1, q.1.1.2.2.2)))
      (encPair encIn encUnary)
      (encPair (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
          (encPair encUnary encUnary))
        (encPair (encList (encList encUnary)) (encList encK))) := by
    have h1 : ComputableInPolyTime
        (fun q : (((ℕ × (ℕ × ℕ)) × (List ℕ × (List (List ℕ) × List (ℕ × (ℕ × (ℕ × ℕ)))))) × ℕ) ×
            ℕ =>
          ((q.1.1.1.1, q.1.1.1.2.1), (q.1.1.1.2.2, q.1.2)))
        (encPair encIn encUnary)
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) := by fun_prop
    have h2 : ComputableInPolyTime
        (fun q : (((ℕ × (ℕ × ℕ)) × (List ℕ × (List (List ℕ) × List (ℕ × (ℕ × (ℕ × ℕ)))))) × ℕ) ×
            ℕ =>
          q.2) (encPair encIn encUnary) encUnary := by fun_prop
    have h3 : ComputableInPolyTime
        (fun q : (((ℕ × (ℕ × ℕ)) × (List ℕ × (List (List ℕ) × List (ℕ × (ℕ × (ℕ × ℕ)))))) × ℕ) ×
            ℕ =>
          (q.1.1.2.2.1, q.1.1.2.2.2))
        (encPair encIn encUnary)
        (encPair (encList (encList encUnary)) (encList encK)) := by fun_prop
    exact (h1.prod (hv.prod h2)).prod h3
  exact (computableInPolyTime_eqsType2Row.comp harg).of_enc_eq fun _ => by
    dsimp only [Function.comp_apply]

private def eqsType2Rel (d : ℕ) (keys : List (ℕ × (ℕ × (ℕ × ℕ))))
    (p : ((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ) : List (List ℕ × ℕ) :=
  p.1.1.2.zipIdx.flatMap fun tPair =>
    (List.range p.1.1.1).flatMap fun pos =>
      eqsType2Pos d p.2 tPair.2 tPair.1 p.1.2.2 keys pos

@[fun_prop]
private theorem computableInPolyTime_eqsType2Rel :
    ComputableInPolyTime
      (fun w : (ℕ × List (ℕ × (ℕ × (ℕ × ℕ)))) ×
          (((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ) =>
        eqsType2Rel w.1.1 w.1.2 w.2)
      (encPair (encPair encUnary (encList encKey))
        (encPair (encPair (encPair encUnary (encList (encList encUnary)))
          (encPair encUnary (encList (encList encUnary)))) encUnary))
      (encList (encPair (encList encUnary) encUnary)) := by
  unfold eqsType2Rel encKey
  let encK := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
  let encRel := encPair encUnary (encList (encList encUnary))
  let encP := encPair (encPair encRel encRel) encUnary
  let encIn := encPair (encPair encUnary (encList encK)) encP
  let encT := encPair (encList encUnary) encUnary
  refine flatMapWithInput (by fun_prop) ?_
  refine flatMapWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
  have harg : ComputableInPolyTime
      (fun q : (((ℕ × List (ℕ × (ℕ × (ℕ × ℕ)))) ×
            (((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ)) × (List ℕ × ℕ)) × ℕ =>
        ((q.1.1.1.1, (q.1.1.2.2, q.1.2.2)), (q.1.2.1, (q.1.1.2.1.2.2, q.1.1.1.2))))
      (encPair (encPair encIn encT) encUnary)
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair (encList encUnary) (encPair (encList (encList encUnary)) (encList encK)))) := by
    fun_prop
  exact (computableInPolyTime_eqsType2Pos.comp (harg.prod (snd _ _))).of_enc_eq fun _ => by
    dsimp only [Function.comp_apply]

@[fun_prop]
private theorem computableInPolyTime_eqsType2 :
    ComputableInPolyTime
      (fun w : (RelStructure × RelStructure) × List (ℕ × (ℕ × (ℕ × ℕ))) =>
        eqsType2 w.1.1 w.1.2 w.2)
      (encPair (encPair encRelStructure encRelStructure) (encList encKey))
      (encList (encPair (encList encUnary) encUnary)) := by
  have heq : eqsType2 =
    fun A B keys => (A.rels.zip B.rels).zipIdx.flatMap (eqsType2Rel B.card keys) :=
    rfl
  rw [heq]
  unfold encKey
  let encK := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
  let encIn := encPair (encPair encRelStructure encRelStructure) (encList encK)
  let encRel := encPair encUnary (encList (encList encUnary))
  let encP := encPair (encPair encRel encRel) encUnary
  have hz : ComputableInPolyTime
      (fun w : (RelStructure × RelStructure) × List (ℕ × (ℕ × (ℕ × ℕ))) =>
        (w.1.1.rels.zip w.1.2.rels).zipIdx)
      encIn (encList encP) :=
    (zipIdx (encPair encRel encRel)).comp
      ((zip encRel encRel).comp
        ((encRelStructure_rels_polyTime (fst _ _ |>.comp (fst _ _))).prod
          (encRelStructure_rels_polyTime (snd _ _ |>.comp (fst _ _)))))
  refine flatMapWithInput hz ?_
  have hd : ComputableInPolyTime
      (fun q : ((RelStructure × RelStructure) × List (ℕ × (ℕ × (ℕ × ℕ)))) ×
          (((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ) =>
        ((q.1.1.2.card, q.1.2), q.2))
      (encPair encIn encP) (encPair (encPair encUnary (encList encK)) encP) :=
    ((encRelStructure_card_polyTime ((snd _ _).comp ((fst _ _).comp (fst _ _)))).prod
      ((snd _ _).comp (fst _ _))).prod (snd _ _)
  exact (computableInPolyTime_eqsType2Rel.comp hd).of_enc_eq fun _ => by
    dsimp only [Function.comp_apply]

@[fun_prop]
theorem computableInPolyTime_solveAbelianHeapCSP :
    ComputableInPolyTime solveAbelianHeapCSP (encPair encRelStructure encRelStructure) encBool := by
  unfold solveAbelianHeapCSP abHeapMat abHeapEqs
  let encIn := encPair encRelStructure encRelStructure
  let encEq := encPair (encList encUnary) encUnary
  have hkeys : ComputableInPolyTime (fun p : RelStructure × RelStructure => varKeys p.1 p.2)
      encIn (encList encKey) := computableInPolyTime_varKeys
  have heqs0 := computableInPolyTime_eqsType0.comp (id'.prod hkeys)
  have heqs1 := computableInPolyTime_eqsType1.comp (id'.prod hkeys)
  have heqs2 := computableInPolyTime_eqsType2.comp (id'.prod hkeys)
  have heqs : ComputableInPolyTime
      (fun p : RelStructure × RelStructure =>
        eqsType0 p.1 p.2 (varKeys p.1 p.2) ++ eqsType1 p.1 p.2 (varKeys p.1 p.2) ++
          eqsType2 p.1 p.2 (varKeys p.1 p.2))
      encIn (encList encEq) :=
    (listAppend encEq).comp (((listAppend encEq).comp (heqs0.prod heqs1)).prod heqs2)
  have hM : ComputableInPolyTime
      (fun p : RelStructure × RelStructure =>
        (eqsType0 p.1 p.2 (varKeys p.1 p.2) ++ eqsType1 p.1 p.2 (varKeys p.1 p.2) ++
          eqsType2 p.1 p.2 (varKeys p.1 p.2)).map Prod.fst)
      encIn (encList (encList encUnary)) :=
    mapWithInput heqs ((fst _ _).comp (snd _ _))
  have hb : ComputableInPolyTime
      (fun p : RelStructure × RelStructure =>
        (eqsType0 p.1 p.2 (varKeys p.1 p.2) ++ eqsType1 p.1 p.2 (varKeys p.1 p.2) ++
          eqsType2 p.1 p.2 (varKeys p.1 p.2)).map Prod.snd)
      encIn (encList encUnary) :=
    mapWithInput heqs ((snd _ _).comp (snd _ _))
  have hd : ComputableInPolyTime (fun p : RelStructure × RelStructure => p.2.card)
      encIn encUnary := encRelStructure_card_polyTime (snd _ _)
  have hn : ComputableInPolyTime (fun p : RelStructure × RelStructure => (varKeys p.1 p.2).length)
      encIn encUnary := (ComputableInPolyTime.length encKey).comp hkeys
  have hlin : ComputableInPolyTime
      (fun p : RelStructure × RelStructure =>
        solveLinearMod p.2.card (varKeys p.1 p.2).length
          ((eqsType0 p.1 p.2 (varKeys p.1 p.2) ++ eqsType1 p.1 p.2 (varKeys p.1 p.2) ++
            eqsType2 p.1 p.2 (varKeys p.1 p.2)).map Prod.fst)
          ((eqsType0 p.1 p.2 (varKeys p.1 p.2) ++ eqsType1 p.1 p.2 (varKeys p.1 p.2) ++
            eqsType2 p.1 p.2 (varKeys p.1 p.2)).map Prod.snd))
      encIn encBool :=
    (computableInPolyTime_solveLinearMod.comp ((hd.prod hn).prod (hM.prod hb))).of_enc_eq
      fun _ => by dsimp only [Function.comp_apply]
  have hguard : ComputableInPolyTime
      (fun p : RelStructure × RelStructure => !emptyGuard p.1 p.2) encIn encBool :=
    bool_not.comp computableInPolyTime_emptyGuard
  have hone : ComputableInPolyTime (fun p : RelStructure × RelStructure => p.2.card == 1)
      encIn encBool := unary_beq hd (const 1)
  exact ite' hguard (const false) (ite' hone (const true) hlin)

/-! ### Nodup and Index Helpers -/

private theorem nodup_zipIdx {α : Type*} (l : List α) : l.zipIdx.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  have h2 := congrArg Prod.snd heq
  simp only [List.getElem_zipIdx, Nat.zero_add] at h2
  omega

private theorem getElem?_zip_of_lt {α β : Type*} {l₁ : List α} {l₂ : List β} {i : ℕ}
    (h1 : i < l₁.length) (h2 : i < l₂.length) :
    (l₁.zip l₂)[i]? = some (l₁[i], l₂[i]) := by
  rw [List.getElem?_eq_getElem (by simp [List.length_zip]; omega), List.getElem_zip]

private theorem varKeys_nodup (A B : RelStructure) : (varKeys A B).Nodup := by
  unfold varKeys
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun v _ => (List.nodup_range).map ?_,
      (List.nodup_range).pairwise_of_forall_ne fun v1 _ v2 _ hne u hu1 hu2 => ?_⟩
    · intro c1 c2 heq; cases heq; rfl
    · simp only [List.mem_map, List.mem_range] at hu1 hu2
      obtain ⟨_, _, rfl⟩ := hu1
      obtain ⟨_, _, heq⟩ := hu2
      cases heq; exact hne rfl
  · refine List.nodup_flatMap.2 ⟨?_, ?_⟩
    · intro p _
      refine List.nodup_flatMap.2 ⟨fun ti _ => (List.nodup_range).map ?_,
        (List.nodup_range).pairwise_of_forall_ne fun t1 _ t2 _ hne u hu1 hu2 => ?_⟩
      · intro s1 s2 heq; cases heq; rfl
      · simp only [List.mem_map, List.mem_range] at hu1 hu2
        obtain ⟨_, _, rfl⟩ := hu1
        obtain ⟨_, _, heq⟩ := hu2
        cases heq; exact hne rfl
    · refine (nodup_zipIdx (A.rels.zip B.rels)).pairwise_of_forall_ne ?_
      intro p1 hp1 p2 hp2 hne u hu1 hu2
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hu1 hu2
      obtain ⟨_, _, _, _, rfl⟩ := hu1
      obtain ⟨_, _, _, _, heq⟩ := hu2
      injection heq with _ heq1
      injection heq1 with hp2eq
      have h1 := List.mem_zipIdx_iff_getElem?.1 hp1
      have h2 := List.mem_zipIdx_iff_getElem?.1 hp2
      have hp1eq : p1.1 = p2.1 := Option.some.inj (by rw [← h1, ← h2, hp2eq])
      exact hne (Prod.ext hp1eq hp2eq.symm)
  · intro u hu1 v2 hu2 hne
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hu1 hu2
    obtain ⟨v, _, c, _, rfl⟩ := hu1
    obtain ⟨p, _, ti, _, si, _, rfl⟩ := hu2
    exact absurd hne (by simp)

private theorem mem_zipIdx_zip {A B : RelStructure} (hlen : A.rels.length = B.rels.length)
    {p : ((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ}
    (hp : p ∈ (A.rels.zip B.rels).zipIdx) :
    ∃ hj : p.2 < A.rels.length, p.1 = (A.rels[p.2]'hj, B.rels[p.2]'(hlen ▸ hj)) := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hp)
  have hj : p.2 < A.rels.length := by rw [List.length_zip] at hlt; omega
  refine ⟨hj, ?_⟩
  rw [← hget, List.getElem_zip]

private theorem mem_zipIdx_relTuples {tups : List (List ℕ)} {tp : List ℕ × ℕ}
    (htp : tp ∈ tups.zipIdx) :
    ∃ hti : tp.2 < tups.length, tp.1 = tups[tp.2]'hti := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 htp)
  exact ⟨hlt, hget.symm⟩

private theorem mem_varKeys_var {A B : RelStructure} (v : Fin A.card) (c : Fin B.card) :
    (0, (v.1, (c.1, 0))) ∈ varKeys A B := by
  simp only [varKeys, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  left; exact ⟨v.1, v.isLt, c.1, c.isLt, rfl⟩

private theorem mem_varKeys_lam {A B : RelStructure} (hlen : A.rels.length = B.rels.length)
    (j : Fin A.rels.length) (ti : Fin A.rels[j.1].2.length)
    (si : Fin (B.rels[j.1]'(hlen ▸ j.isLt)).2.length) :
    (1, (j.1, (ti.1, si.1))) ∈ varKeys A B := by
  simp only [varKeys, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  right
  refine ⟨((A.rels[j.1], B.rels[j.1]'(hlen ▸ j.isLt)), j.1),
    List.mem_zipIdx_iff_getElem?.2 (getElem?_zip_of_lt j.isLt (hlen ▸ j.isLt)),
    ti.1, ti.isLt, si.1, si.isLt, rfl⟩

private def idxVar (A B : RelStructure) (v : Fin A.card) (c : Fin B.card) :
    Fin (varKeys A B).length :=
  ⟨(varKeys A B).idxOf (0, (v.1, (c.1, 0))), List.idxOf_lt_length_iff.2 (mem_varKeys_var v c)⟩

private def idxLam {A B : RelStructure} (hlen : A.rels.length = B.rels.length)
    (j : Fin A.rels.length) (ti : Fin A.rels[j.1].2.length)
    (si : Fin (B.rels[j.1]'(hlen ▸ j.isLt)).2.length) : Fin (varKeys A B).length :=
  ⟨(varKeys A B).idxOf (1, (j.1, (ti.1, si.1))),
    List.idxOf_lt_length_iff.2 (mem_varKeys_lam hlen j ti si)⟩

private theorem rowEval_map_nodup {α : Type*} [DecidableEq α] {d : ℕ}
    {keys : List α} (hnd : keys.Nodup) (f : α → ℕ) (x : Fin keys.length → ZMod d)
    {m : ℕ} (g : Fin m → α) (hg_inj : Function.Injective g) (hg_mem : ∀ a, g a ∈ keys)
    (hg_supp : ∀ u ∈ keys, (f u : ZMod d) ≠ 0 → ∃ a, g a = u) :
    RowEvalMod d keys.length (keys.map f) x =
      ∑ a : Fin m,
        (f (g a) : ZMod d) * x ⟨keys.idxOf (g a), List.idxOf_lt_length_iff.2 (hg_mem a)⟩ := by
  let idxFn : Fin m → Fin keys.length := fun a =>
    ⟨keys.idxOf (g a), List.idxOf_lt_length_iff.2 (hg_mem a)⟩
  have hidx_inj : Function.Injective idxFn := by
    intro a₁ a₂ heq
    have h1 : keys.idxOf (g a₁) = keys.idxOf (g a₂) := congrArg Fin.val heq
    exact hg_inj ((List.idxOf_inj (hg_mem a₁)).1 h1)
  let S : Finset (Fin keys.length) := Finset.univ.image idxFn
  have hrow_eq : RowEvalMod d keys.length (keys.map f) x =
      ∑ i : Fin keys.length, (f keys[i.1] : ZMod d) * x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [hrow_eq]
  have hsub : ∑ i : Fin keys.length, (f keys[i.1] : ZMod d) * x i =
      ∑ i ∈ S, (f keys[i.1] : ZMod d) * x i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS => ?_
    by_contra hne0
    have hfz : (f keys[i.1] : ZMod d) ≠ 0 := fun h0 => hne0 (by simp [h0])
    obtain ⟨a, ha⟩ := hg_supp keys[i.1] (List.getElem_mem i.isLt) hfz
    apply hiS
    refine Finset.mem_image.2 ⟨a, Finset.mem_univ a, Fin.ext ?_⟩
    dsimp only [idxFn]
    rw [ha]
    exact hnd.idxOf_getElem i.1 i.isLt
  rw [hsub, Finset.sum_image (fun a₁ _ a₂ _ h => hidx_inj h)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hget : keys[(idxFn a).1] = g a := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (hg_mem a))
  rw [hget]

private theorem rowEval_type0 {A B : RelStructure} (x : Fin (varKeys A B).length → ZMod B.card)
    (v : Fin A.card) :
    RowEvalMod B.card (varKeys A B).length
        ((varKeys A B).map fun u => if u.1 == 0 && u.2.1 == v.1 then 1 else 0) x =
      ∑ c : Fin B.card, x (idxVar A B v c) := by
  have heval := rowEval_map_nodup (varKeys_nodup A B)
    (fun u => if u.1 == 0 && u.2.1 == v.1 then 1 else 0) x
    (fun c : Fin B.card => (0, (v.1, (c.1, 0))))
    (fun c₁ c₂ h => by
      injection h with _ h1; injection h1 with _ h2; injection h2 with h3; exact Fin.ext h3)
    (fun c => mem_varKeys_var v c)
    (fun u hu hnz => by
      by_cases hcond : (u.1 == 0 && u.2.1 == v.1) = true
      · simp only [varKeys, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_range] at hu
        rcases hu with ⟨v', _, c', hc', rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
        · simp only [Bool.and_eq_true, beq_iff_eq, true_and] at hcond
          exact ⟨⟨c', hc'⟩, by simp [hcond]⟩
        · simp at hcond
      · rw [ite_eq_right hcond, Nat.cast_zero] at hnz; exact absurd rfl hnz)
  rw [heval]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [idxVar]

private theorem rowEval_type1 {A B : RelStructure} (hlen : A.rels.length = B.rels.length)
    (x : Fin (varKeys A B).length → ZMod B.card) (j : Fin A.rels.length)
    (ti : Fin A.rels[j.1].2.length) :
    RowEvalMod B.card (varKeys A B).length
        ((varKeys A B).map fun u =>
          if u.1 == 1 && u.2.1 == j.1 && u.2.2.1 == ti.1 then 1 else 0) x =
      ∑ si : Fin (B.rels[j.1]'(hlen ▸ j.isLt)).2.length, x (idxLam hlen j ti si) := by
  have heval := rowEval_map_nodup (varKeys_nodup A B)
    (fun u => if u.1 == 1 && u.2.1 == j.1 && u.2.2.1 == ti.1 then 1 else 0) x
    (fun si : Fin (B.rels[j.1]'(hlen ▸ j.isLt)).2.length => (1, (j.1, (ti.1, si.1))))
    (fun s₁ s₂ h => by
      injection h with _ h1; injection h1 with _ h2; injection h2 with _ h3; exact Fin.ext h3)
    (fun si => mem_varKeys_lam hlen j ti si)
    (fun u hu hnz => by
      by_cases hcond : (u.1 == 1 && u.2.1 == j.1 && u.2.2.1 == ti.1) = true
      · simp only [varKeys, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_range] at hu
        rcases hu with ⟨_, _, _, _, rfl⟩ | ⟨p, hp, ti', _, si', hsi', rfl⟩
        · simp at hcond
        · obtain ⟨hp_lt, hp_eq⟩ := mem_zipIdx_zip hlen hp
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hp2 : p.2 = j.1 := hcond.1.2
          have hp1 : p.1.2 = B.rels[j.1]'(hlen ▸ j.isLt) := by
            rw [congrArg Prod.snd hp_eq]; simp [hp2]
          rw [hp1] at hsi'
          exact ⟨⟨si', hsi'⟩, by simp [hp2, hcond.2]⟩
      · rw [ite_eq_right hcond, Nat.cast_zero] at hnz; exact absurd rfl hnz)
  rw [heval]
  refine Finset.sum_congr rfl fun si _ => ?_
  simp [idxLam]

private theorem rowEval_type2 {A B : RelStructure} (hBpos : 0 < B.card)
    (hlen : A.rels.length = B.rels.length) (x : Fin (varKeys A B).length → ZMod B.card)
    (j : Fin A.rels.length) (ti : Fin A.rels[j.1].2.length)
    {v : ℕ} (hv : v < A.card) (pos : ℕ) (c : Fin B.card) :
    RowEvalMod B.card (varKeys A B).length
        ((varKeys A B).map (eqsType2Cell B.card j.1 ti.1 pos v c.1
          (B.rels[j.1]'(hlen ▸ j.isLt)).2)) x =
      x (idxVar A B ⟨v, hv⟩ c) -
        ∑ si : Fin (B.rels[j.1]'(hlen ▸ j.isLt)).2.length,
          if (B.rels[j.1]'(hlen ▸ j.isLt)).2[si.1].getD pos 0 = c.1 then
            x (idxLam hlen j ti si) else 0 := by
  let N := (B.rels[j.1]'(hlen ▸ j.isLt)).2.length
  let g : Fin (N + 1) → ℕ × (ℕ × (ℕ × ℕ)) :=
    Fin.cases (0, (v, (c.1, 0))) (fun si => (1, (j.1, (ti.1, si.1))))
  have heval := rowEval_map_nodup (varKeys_nodup A B)
    (eqsType2Cell B.card j.1 ti.1 pos v c.1 (B.rels[j.1]'(hlen ▸ j.isLt)).2) x g
    (fun a₁ a₂ h => by
      induction a₁ using Fin.cases with
      | zero =>
        induction a₂ using Fin.cases with
        | zero => rfl
        | succ _ => simp [g] at h
      | succ s₁ =>
        induction a₂ using Fin.cases with
        | zero => simp [g] at h
        | succ s₂ =>
          simp only [g, Fin.cases_succ, Prod.mk.injEq, true_and] at h
          exact congrArg Fin.succ (Fin.ext h))
    (Fin.cases (mem_varKeys_var ⟨v, hv⟩ c) (fun si => mem_varKeys_lam hlen j ti si))
    (fun u hu hnz => by
      dsimp only [eqsType2Cell] at hnz
      split_ifs at hnz with h0 h1
      · exact ⟨0, by simp [g, beq_iff_eq.1 h0]⟩
      · simp only [varKeys, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_range] at hu
        rcases hu with ⟨_, _, _, _, rfl⟩ | ⟨p, hp, ti', _, si', hsi', rfl⟩
        · simp at h1
        · obtain ⟨hp_lt, hp_eq⟩ := mem_zipIdx_zip hlen hp
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          have hp2 : p.2 = j.1 := h1.1.1.2
          have hp1 : p.1.2 = B.rels[j.1]'(hlen ▸ j.isLt) := by
            rw [congrArg Prod.snd hp_eq]; simp [hp2]
          rw [hp1] at hsi'
          exact ⟨Fin.succ ⟨si', hsi'⟩, by simp [g, hp2, h1.1.2]⟩
      · rw [Nat.cast_zero] at hnz; exact absurd rfl hnz)
  rw [heval, Fin.sum_univ_succ]
  have h0c : ((eqsType2Cell B.card j.1 ti.1 pos v c.1
      (B.rels[j.1]'(hlen ▸ j.isLt)).2 (g 0) : ℕ) : ZMod B.card) = 1 := by
    simp [g, eqsType2Cell]
  have hdm1 : ((B.card - 1 : ℕ) : ZMod B.card) = (-1 : ZMod B.card) := by
    have : NeZero B.card := ⟨hBpos.ne'⟩
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (by rw [Nat.sub_add_cancel hBpos, ZMod.natCast_self] :
      ((B.card - 1 + 1 : ℕ) : ZMod B.card) = 0)
  have hsum_si :
      (∑ si : Fin N,
        ((eqsType2Cell B.card j.1 ti.1 pos v c.1
          (B.rels[j.1]'(hlen ▸ j.isLt)).2 (g si.succ) : ℕ) : ZMod B.card) *
          x ⟨(varKeys A B).idxOf (g si.succ),
            List.idxOf_lt_length_iff.2 (mem_varKeys_lam hlen j ti si)⟩) =
        - ∑ si : Fin N, if (B.rels[j.1]'(hlen ▸ j.isLt)).2[si.1].getD pos 0 = c.1 then
            x (idxLam hlen j ti si) else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun si _ => ?_
    have hcell : eqsType2Cell B.card j.1 ti.1 pos v c.1
        (B.rels[j.1]'(hlen ▸ j.isLt)).2 (g si.succ) =
        if (B.rels[j.1]'(hlen ▸ j.isLt)).2[si.1].getD pos 0 = c.1 then B.card - 1 else 0 := by
      dsimp only [eqsType2Cell, g, Fin.cases_succ]
      have hnot0 : ((1, (j.1, (ti.1, si.1))) == (0, (v, (c.1, 0)))) = false := rfl
      have hget : ((B.rels[j.1]'(hlen ▸ j.isLt)).2.getD si.1 []) =
          (B.rels[j.1]'(hlen ▸ j.isLt)).2[si.1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem si.isLt, Option.getD_some]
      rw [hget]
      simp [hnot0]
    rw [hcell]
    split_ifs with hc
    · rw [hdm1, neg_one_mul]; rfl
    · simp
  rw [h0c, one_mul, hsum_si, ← sub_eq_add_neg]
  congr 2

/-! ### Finite Abelian Group Exponent Lemmas -/

private theorem pow_mod_d {G : Type*} [Group G] [Fintype G] {d : ℕ} (hcard : Fintype.card G = d)
    (a : G) (n : ℕ) : a ^ (n % d) = a ^ n := by
  have had : a ^ d = 1 := hcard ▸ pow_card_eq_one
  conv_rhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, had, one_pow, one_mul]

private theorem pow_zmod_sum {G : Type*} [CommGroup G] [Fintype G] {d : ℕ} (hd : 0 < d)
    (hcard : Fintype.card G = d) {ι : Type*} (s : Finset ι) (a : G) (z : ι → ZMod d) :
    a ^ (∑ i ∈ s, z i).val = ∏ i ∈ s, a ^ (z i).val := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Finset.prod_insert his, ZMod.val_add, pow_mod_d hcard, pow_add, ih]

/-! ### Modular Linear System Equivalence -/

theorem emptyGuard_eq_true_iff {A B : RelStructure} (hlen : A.rels.length = B.rels.length) :
    emptyGuard A B = true ↔
      ∀ j : Fin A.rels.length, (A.rels[j.1]).2 ≠ [] →
        (B.rels[j.1]'(hlen ▸ j.isLt)).2 ≠ [] := by
  simp only [emptyGuard, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    List.length_eq_zero_iff]
  constructor
  · intro h j hj
    have hjB : j.1 < B.rels.length := hlen ▸ j.isLt
    have hmem : (A.rels[j.1], B.rels[j.1]'hjB) ∈ A.rels.zip B.rels :=
      List.mem_iff_getElem.2
        ⟨j.1, by rw [List.length_zip]; exact lt_min j.isLt hjB, List.getElem_zip⟩
    rcases h _ hmem with hE | hNE
    · exact absurd hE hj
    · intro hB0; simp [hB0] at hNE
  · intro h p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
    have hjA : j < A.rels.length := by rw [List.length_zip] at hj; omega
    rw [List.getElem_zip]
    by_cases hE : (A.rels[j]).2 = []
    · left; exact hE
    · right; simp [h ⟨j, hjA⟩ hE]

private theorem abHeapMat_lengths (A B : RelStructure) :
    (abHeapMat A B).2.length = (abHeapMat A B).1.length ∧
      ∀ row ∈ (abHeapMat A B).1, row.length = (varKeys A B).length := by
  refine ⟨by simp [abHeapMat], fun row hrow => ?_⟩
  simp only [abHeapMat, abHeapEqs, List.mem_map, List.mem_append] at hrow
  obtain ⟨_, (h0 | h1) | h2, rfl⟩ := hrow
  · simp only [eqsType0, List.mem_map] at h0
    obtain ⟨_, _, rfl⟩ := h0; simp
  · simp only [eqsType1, List.mem_flatMap, List.mem_map] at h1
    obtain ⟨_, _, _, _, rfl⟩ := h1; simp
  · simp only [eqsType2, List.mem_flatMap, List.mem_map] at h2
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h2; simp [eqsType2Row]

private theorem abHeap_hsys_iff {A B : RelStructure} (hAwf : A.WellFormed) (hBpos : 0 < B.card)
    (hlen : A.rels.length = B.rels.length) (x : Fin (varKeys A B).length → ZMod B.card) :
    ModSysSol B.card (varKeys A B).length (abHeapMat A B).1 (abHeapMat A B).2 x ↔
      (∀ v : Fin A.card, ∑ c : Fin B.card, x (idxVar A B v c) = 1) ∧
      (∀ (j : Fin A.rels.length) (ti : Fin A.rels[j.1].2.length),
        ∑ si : Fin (B.rels[j.1]'(hlen ▸ j.isLt)).2.length, x (idxLam hlen j ti si) = 1) ∧
      (∀ (j : Fin A.rels.length) (ti : Fin A.rels[j.1].2.length)
         (pos : Fin A.rels[j.1].1) (c : Fin B.card),
        have hv : A.rels[j.1].2[ti.1].getD pos.1 0 < A.card := by
          obtain ⟨hl, hb⟩ := hAwf _ (List.getElem_mem j.isLt) _ (List.getElem_mem ti.isLt)
          simpa [List.getD_eq_getElem?_getD, hl, pos.isLt] using
            hb _ (List.getElem_mem (hl.symm ▸ pos.isLt))
        x (idxVar A B ⟨A.rels[j.1].2[ti.1].getD pos.1 0, hv⟩ c) =
          ∑ si : Fin (B.rels[j.1]'(hlen ▸ j.isLt)).2.length,
            if (B.rels[j.1]'(hlen ▸ j.isLt)).2[si.1].getD pos.1 0 = c.1 then
              x (idxLam hlen j ti si) else 0) := by
  constructor
  · intro hsol
    have hmem_row (row : List ℕ) (rhs : ℕ) (hmem : (row, rhs) ∈ abHeapEqs A B) :
        RowEvalMod B.card (varKeys A B).length row x = (rhs : ZMod B.card) := by
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hmem
      have hiM : i < (abHeapMat A B).1.length := by simp only [abHeapMat, List.length_map]; exact hi
      have h1 := hsol ⟨i, hiM⟩
      have hrow_i : (abHeapMat A B).1[i]'hiM = row := by
        simp only [abHeapMat, List.getElem_map]; exact congrArg Prod.fst heq
      have hb_i : (abHeapMat A B).2.getD i 0 = rhs := by
        simp only [abHeapMat, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
        exact congrArg Prod.snd heq
      rwa [hrow_i, hb_i] at h1
    refine ⟨fun v => ?_, fun j ti => ?_, fun j ti pos c => ?_⟩
    · have hr := hmem_row _ 1 (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨v.1, List.mem_range.2 v.isLt, rfl⟩)))
      rw [rowEval_type0 x v, Nat.cast_one] at hr
      exact hr
    · have hr := hmem_row _ 1 (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨((A.rels[j.1], B.rels[j.1]'(hlen ▸ j.isLt)), j.1),
          List.mem_zipIdx_iff_getElem?.2 (getElem?_zip_of_lt j.isLt (hlen ▸ j.isLt)),
          List.mem_map.2 ⟨ti.1, List.mem_range.2 ti.isLt, rfl⟩⟩)))
      rw [rowEval_type1 hlen x j ti, Nat.cast_one] at hr
      exact hr
    · intro hv
      have hr := hmem_row _ 0 (List.mem_append_right _
        (List.mem_flatMap.2 ⟨((A.rels[j.1], B.rels[j.1]'(hlen ▸ j.isLt)), j.1),
          List.mem_zipIdx_iff_getElem?.2 (getElem?_zip_of_lt j.isLt (hlen ▸ j.isLt)),
          List.mem_flatMap.2 ⟨(A.rels[j.1].2[ti.1], ti.1),
            List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_eq_getElem ti.isLt]),
            List.mem_flatMap.2 ⟨pos.1, List.mem_range.2 pos.isLt,
              List.mem_map.2 ⟨c.1, List.mem_range.2 c.isLt, rfl⟩⟩⟩⟩))
      dsimp only [eqsType2Row] at hr
      rw [rowEval_type2 hBpos hlen x j ti hv pos.1 c, Nat.cast_zero, sub_eq_zero] at hr
      exact hr
  · rintro ⟨h0, h1, h2⟩ i
    have hi_eqs : i.1 < (abHeapEqs A B).length := by
      simpa only [abHeapMat, List.length_map] using i.isLt
    have hmem : (abHeapEqs A B)[i.1] ∈ abHeapEqs A B := List.getElem_mem hi_eqs
    have hLHS : RowEvalMod B.card (varKeys A B).length (abHeapMat A B).1[i.1] x =
        RowEvalMod B.card (varKeys A B).length (abHeapEqs A B)[i.1].1 x := by
      simp only [abHeapMat, List.getElem_map]
    have hRHS : ((abHeapMat A B).2.getD i.1 0 : ZMod B.card) =
        ((abHeapEqs A B)[i.1].2 : ZMod B.card) := by
      simp only [abHeapMat, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi_eqs, Option.map_some, Option.getD_some]
    rw [hLHS, hRHS]
    rcases List.mem_append.1 hmem with h01 | h2m
    · rcases List.mem_append.1 h01 with h0m | h1m
      · simp only [eqsType0, List.mem_map, List.mem_range] at h0m
        obtain ⟨v, hv, heqv⟩ := h0m
        rw [← heqv]
        rw [rowEval_type0 x ⟨v, hv⟩, Nat.cast_one]
        exact h0 ⟨v, hv⟩
      · simp only [eqsType1, List.mem_flatMap, List.mem_map, List.mem_range] at h1m
        obtain ⟨p, hp, ti, hti, heqti⟩ := h1m
        obtain ⟨hjA, hp1⟩ := mem_zipIdx_zip hlen hp
        have htiA : ti < A.rels[p.2].2.length := (congrArg (fun z => z.1.2.length) hp1) ▸ hti
        rw [← heqti, rowEval_type1 hlen x ⟨p.2, hjA⟩ ⟨ti, htiA⟩, Nat.cast_one]
        exact h1 ⟨p.2, hjA⟩ ⟨ti, htiA⟩
    · simp only [eqsType2, List.mem_flatMap, List.mem_map, List.mem_range] at h2m
      obtain ⟨p, hp, tPair, htP, pos, hpos, c, hc, heqc⟩ := h2m
      obtain ⟨hjA, hp1⟩ := mem_zipIdx_zip hlen hp
      have htP' : tPair ∈ A.rels[p.2].2.zipIdx := (congrArg (fun z => z.1.2) hp1) ▸ htP
      obtain ⟨htiA, ht1⟩ := mem_zipIdx_relTuples htP'
      have hposA : pos < A.rels[p.2].1 := (congrArg (fun z => z.1.1) hp1) ▸ hpos
      have hv : tPair.1.getD pos 0 < A.card := by
        rw [ht1]
        obtain ⟨hl, hb⟩ := hAwf _ (List.getElem_mem hjA) _ (List.getElem_mem htiA)
        simpa [List.getD_eq_getElem?_getD, hl, hposA] using
          hb _ (List.getElem_mem (hl.symm ▸ hposA))
      rw [← heqc]
      have hpB : p.1.2.2 = (B.rels[p.2]'(hlen ▸ hjA)).2 := congrArg (fun z => z.2.2) hp1
      dsimp only [eqsType2Row]
      rw [hpB, rowEval_type2 hBpos hlen x ⟨p.2, hjA⟩ ⟨tPair.2, htiA⟩ hv pos ⟨c, hc⟩, Nat.cast_zero,
        sub_eq_zero]
      have heq2 := h2 ⟨p.2, hjA⟩ ⟨tPair.2, htiA⟩ ⟨pos, hposA⟩ ⟨c, hc⟩
      simpa [ht1] using heq2

/-! ### Soundness and Completeness of Linear Encoding -/

private theorem abHeap_sound_aux {A B : RelStructure}
    (hAwf : A.WellFormed) (hBwf : B.WellFormed) (hBpos : 0 < B.card) (hd1 : B.card ≠ 1)
    (hlen : A.rels.length = B.rels.length)
    (har : ∀ j : Fin A.rels.length, A.rels[j.1].1 = (B.rels[j.1]'(hlen ▸ j.isLt)).1)
    (hBne : ∀ j : Fin A.rels.length, A.rels[j.1].2 ≠ [] → (B.rels[j.1]'(hlen ▸ j.isLt)).2 ≠ [])
    (x : Fin (varKeys A B).length → ZMod B.card)
    (h1 : ∀ (j : Fin A.rels.length) (ti : Fin A.rels[j.1].2.length),
      ∑ si : Fin (B.rels[j.1]'(hlen ▸ j.isLt)).2.length, x (idxLam hlen j ti si) = 1)
    (h2 : ∀ (j : Fin A.rels.length) (ti : Fin A.rels[j.1].2.length)
       (pos : Fin A.rels[j.1].1) (c : Fin B.card),
      have hv : A.rels[j.1].2[ti.1].getD pos.1 0 < A.card := by
        obtain ⟨hl, hb⟩ := hAwf _ (List.getElem_mem j.isLt) _ (List.getElem_mem ti.isLt)
        simpa [List.getD_eq_getElem?_getD, hl, pos.isLt] using
          hb _ (List.getElem_mem (hl.symm ▸ pos.isLt))
      x (idxVar A B ⟨A.rels[j.1].2[ti.1].getD pos.1 0, hv⟩ c) =
        ∑ si : Fin (B.rels[j.1]'(hlen ▸ j.isLt)).2.length,
          if (B.rels[j.1]'(hlen ▸ j.isLt)).2[si.1].getD pos.1 0 = c.1 then
            x (idxLam hlen j ti si) else 0)
    {G : Type} [CommGroup G] (e : Fin B.card ≃ G)
    (m : (Fin 3 → Fin B.card) → Fin B.card) (hmB : B.IsPoly m)
    (hcos : ∀ u v w : Fin B.card, m ![u, v, w] = e.symm (e u * (e v)⁻¹ * e w)) :
    A.HasHomomorphism B := by
  have : Finite G := Finite.of_equiv _ e
  let _ : Fintype G := Fintype.ofFinite G
  have hd2 : 1 < B.card := by omega
  have hFcard : Fintype.card G = B.card := by rw [Fintype.card_congr e.symm, Fintype.card_fin]
  let hG : Fin A.card → G := fun v => ∏ c : Fin B.card, (e c) ^ (x (idxVar A B v c)).val
  let h : Fin A.card → Fin B.card := fun v => e.symm (hG v)
  refine ⟨h, hlen, fun j hjA hjB => ⟨har ⟨j, hjA⟩, fun a ha => ?_⟩⟩
  obtain ⟨ti, hti, hteq⟩ := List.mem_iff_getElem.1 ha
  let R : Set (Fin (B.rels[j]'hjB).1 → G) :=
    {y | (fun pos => e.symm (y pos)) ∈ B.relSet ⟨j, hjB⟩}
  have hneR : R.Nonempty := by
    obtain ⟨s0, hs0⟩ := List.exists_mem_of_ne_nil _ (hBne ⟨j, hjA⟩ (List.ne_nil_of_mem ha))
    obtain ⟨hs0_len, hs0_bd⟩ := hBwf _ (List.getElem_mem hjB) s0 hs0
    refine ⟨fun pos => e ⟨s0.getD pos.1 0, by
      simpa [List.getD_eq_getElem?_getD, hs0_len, pos.isLt] using
        hs0_bd _ (List.getElem_mem (hs0_len.symm ▸ pos.isLt))⟩, ?_⟩
    change (List.ofFn fun pos : Fin (B.rels[j]'hjB).1 =>
      (e.symm (e ⟨s0.getD pos.1 0, _⟩) : ℕ)) ∈ (B.rels[j]'hjB).2
    simp only [Equiv.symm_apply_apply]
    rwa [show (List.ofFn fun pos : Fin (B.rels[j]'hjB).1 => s0.getD pos.1 0) = s0 by
      apply List.ext_getElem (by simp [hs0_len])
      intro k hk1 hk2; simp [List.getD_eq_getElem?_getD, hk2]]
  have hpolyR : Cslib.Logic.IsPolymorphism (fun tup : Fin 3 →
    G => tup 0 * (tup 1)⁻¹ * tup 2) R := by
    intro tup htup
    have hm_j := hmB ⟨j, hjB⟩ (fun q pos => e.symm (tup q pos)) (fun q => htup q)
    change (fun pos => e.symm ((tup 0 pos) * (tup 1 pos)⁻¹ * (tup 2 pos))) ∈ B.relSet ⟨j, hjB⟩
    convert hm_j using 1
    ext pos
    rw [show (fun j : Fin 3 => e.symm (tup j pos)) =
        ![e.symm (tup 0 pos), e.symm (tup 1 pos), e.symm (tup 2 pos)] by
      ext idx; fin_cases idx <;> rfl]
    rw [hcos (e.symm (tup 0 pos)) (e.symm (tup 1 pos)) (e.symm (tup 2 pos))]
    simp only [Equiv.apply_symm_apply]
  obtain ⟨g, H, hcosEq⟩ := (lemma9_coset_iff hneR).1 hpolyR
  let N := (B.rels[j]'hjB).2.length
  let sFin : Fin N → Fin (B.rels[j]'hjB).1 → Fin B.card := fun si pos =>
    ⟨((B.rels[j]'hjB).2[si.1]).getD pos.1 0, by
      obtain ⟨hsl, hsb⟩ := hBwf _ (List.getElem_mem hjB) _ (List.getElem_mem si.isLt)
      simpa [List.getD_eq_getElem?_getD, hsl, pos.isLt] using
        hsb _ (List.getElem_mem (hsl.symm ▸ pos.isLt))⟩
  let sG : Fin N → Fin (B.rels[j]'hjB).1 → G := fun si pos => e (sFin si pos)
  have hs_mem (si : Fin N) : sG si ∈ R := by
    change (List.ofFn fun pos : Fin (B.rels[j]'hjB).1 => (e.symm (sG si pos) : ℕ)) ∈
      (B.rels[j]'hjB).2
    simp only [sG, Equiv.symm_apply_apply]
    obtain ⟨hsl, _⟩ := hBwf _ (List.getElem_mem hjB) _ (List.getElem_mem si.isLt)
    rw [show (List.ofFn fun pos : Fin (B.rels[j]'hjB).1 => (sFin si pos).1) =
        (B.rels[j]'hjB).2[si.1] by
      apply List.ext_getElem (by simp [hsl])
      intro k hk1 hk2; simp [sFin, List.getD_eq_getElem?_getD, hk2]]
    exact List.getElem_mem si.isLt
  have hu_ex (si : Fin N) : ∃ u ∈ H, sG si = g * u := by
    have := hs_mem si
    rwa [hcosEq] at this
  choose u huH hsu using hu_ex
  let w : Fin N → ZMod B.card := fun si => x (idxLam hlen ⟨j, hjA⟩ ⟨ti, hti⟩ si)
  let Y : Fin (B.rels[j]'hjB).1 → G := ∏ si : Fin N, (sG si) ^ (w si).val
  have hY_mem : Y ∈ R := by
    have hY_eq : Y = (∏ si : Fin N, g ^ (w si).val) * ∏ si : Fin N, (u si) ^ (w si).val := by
      calc Y = ∏ si : Fin N, (g * u si) ^ (w si).val :=
            Finset.prod_congr rfl fun si _ => by rw [hsu si]
        _ = ∏ si : Fin N, (g ^ (w si).val * (u si) ^ (w si).val) :=
            Finset.prod_congr rfl fun si _ => mul_pow g (u si) (w si).val
        _ = _ := Finset.prod_mul_distrib
    have hU_mem : (∏ si : Fin N, (u si) ^ (w si).val) ∈ H :=
      H.prod_mem fun si _ => H.pow_mem (huH si) _
    have hg_eq : (∏ si : Fin N, g ^ (w si).val) = g := by
      ext pos
      simp only [Finset.prod_apply, Pi.pow_apply]
      have : Fact (1 < B.card) := ⟨hd2⟩
      rw [← pow_zmod_sum hBpos hFcard Finset.univ (g pos) w, h1 ⟨j, hjA⟩ ⟨ti, hti⟩, ZMod.val_one,
        pow_one]
    rw [hcosEq]
    exact ⟨_, hU_mem, by rw [hY_eq, hg_eq]⟩
  have hY_val : List.ofFn (fun p => (e.symm (Y p) : ℕ)) = List.ofFn (fun p => (h (a p) : ℕ)) := by
    refine List.ext_getElem (by simp [har ⟨j, hjA⟩]) fun p hp1 hp2 => ?_
    have hpB : p < (B.rels[j]'hjB).1 := by simpa using hp1
    have hpA : p < (A.rels[j]).1 := (har ⟨j, hjA⟩).symm ▸ hpB
    simp only [List.getElem_ofFn, h]
    congr 2
    have hYp : Y ⟨p, hpB⟩ = ∏ si : Fin N, (sG si ⟨p, hpB⟩) ^ (w si).val := by simp [Y]
    rw [hYp, ← Finset.prod_fiberwise Finset.univ (fun si : Fin N => sFin si ⟨p, hpB⟩)]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hconst : (∏ si ∈ Finset.univ.filter (fun si : Fin N => sFin si ⟨p, hpB⟩ = c),
        (sG si ⟨p, hpB⟩) ^ (w si).val) =
        ∏ si ∈ Finset.univ.filter (fun si : Fin N => sFin si ⟨p, hpB⟩ = c),
          (e c) ^ (w si).val := by
      refine Finset.prod_congr rfl fun si hsi => ?_
      simp only [sG, (Finset.mem_filter.1 hsi).2]
    rw [hconst, ← pow_zmod_sum hBpos hFcard _ (e c) w]
    have ha_eq : (a ⟨p, hpA⟩).1 = A.rels[j].2[ti].getD p 0 := by
      have := congrArg (·.getD p 0) hteq
      simpa [List.getD_eq_getElem?_getD, hpA] using this.symm
    have heq2 := h2 ⟨j, hjA⟩ ⟨ti, hti⟩ ⟨p, hpA⟩ c
    have hsum_eq : (∑ si ∈ Finset.univ.filter (fun si : Fin N => sFin si ⟨p, hpB⟩ = c), w si) =
        ∑ si : Fin N, if (B.rels[j]'hjB).2[si.1].getD p 0 = c.1 then w si else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun si _ => ?_
      simp [sFin, Fin.ext_iff]
    have hv_lt : A.rels[j].2[ti].getD p 0 < A.card := by
      obtain ⟨hl, hb⟩ := hAwf _ (List.getElem_mem hjA) _ (List.getElem_mem hti)
      simpa [List.getD_eq_getElem?_getD, hl, hpA] using
        hb _ (List.getElem_mem (hl.symm ▸ hpA))
    have hidx_eq : (⟨A.rels[j].2[ti].getD p 0, hv_lt⟩ : Fin A.card) = a ⟨p, hpA⟩ :=
      Fin.ext ha_eq.symm
    rw [hsum_eq, ← heq2, hidx_eq]
  change (List.ofFn fun p => (e.symm (Y p) : ℕ)) ∈ (B.rels[j]'hjB).2 at hY_mem
  rwa [hY_val] at hY_mem

private theorem abHeap_complete {A B : RelStructure} (hAwf : A.WellFormed)
    (hlen : A.rels.length = B.rels.length)
    (_har : ∀ j : Fin A.rels.length, A.rels[j.1].1 = (B.rels[j.1]'(hlen ▸ j.isLt)).1)
    (h : Fin A.card → Fin B.card)
    (hrel : ∀ j (hjA : j < A.rels.length) (hjB : j < B.rels.length),
      (A.rels[j]'hjA).1 = (B.rels[j]'hjB).1 ∧
        ∀ a : Fin (A.rels[j]'hjA).1 → Fin A.card,
          (List.ofFn fun p => (a p : ℕ)) ∈ (A.rels[j]'hjA).2 →
            (List.ofFn fun p => (h (a p) : ℕ)) ∈ (B.rels[j]'hjB).2) :
    ∃ x : Fin (varKeys A B).length → ZMod B.card,
      (∀ v : Fin A.card, ∑ c : Fin B.card, x (idxVar A B v c) = 1) ∧
      (∀ (j : Fin A.rels.length) (ti : Fin A.rels[j.1].2.length),
        ∑ si : Fin (B.rels[j.1]'(hlen ▸ j.isLt)).2.length, x (idxLam hlen j ti si) = 1) ∧
      (∀ (j : Fin A.rels.length) (ti : Fin A.rels[j.1].2.length)
         (pos : Fin A.rels[j.1].1) (c : Fin B.card),
        have hv : A.rels[j.1].2[ti.1].getD pos.1 0 < A.card := by
          obtain ⟨hl, hb⟩ := hAwf _ (List.getElem_mem j.isLt) _ (List.getElem_mem ti.isLt)
          simpa [List.getD_eq_getElem?_getD, hl, pos.isLt] using
            hb _ (List.getElem_mem (hl.symm ▸ pos.isLt))
        x (idxVar A B ⟨A.rels[j.1].2[ti.1].getD pos.1 0, hv⟩ c) =
          ∑ si : Fin (B.rels[j.1]'(hlen ▸ j.isLt)).2.length,
            if (B.rels[j.1]'(hlen ▸ j.isLt)).2[si.1].getD pos.1 0 = c.1 then
              x (idxLam hlen j ti si) else 0) := by
  let aOf (j : Fin A.rels.length) (ti : Fin A.rels[j.1].2.length) :
      Fin A.rels[j.1].1 → Fin A.card := fun pos =>
    ⟨A.rels[j.1].2[ti.1].getD pos.1 0, by
      obtain ⟨hl, hb⟩ := hAwf _ (List.getElem_mem j.isLt) _ (List.getElem_mem ti.isLt)
      simpa [List.getD_eq_getElem?_getD, hl, pos.isLt] using
        hb _ (List.getElem_mem (hl.symm ▸ pos.isLt))⟩
  let sImg (j : Fin A.rels.length) (ti : Fin A.rels[j.1].2.length) : List ℕ :=
    List.ofFn fun pos : Fin A.rels[j.1].1 => (h (aOf j ti pos)).1
  have hsImg_mem (j : Fin A.rels.length) (ti : Fin A.rels[j.1].2.length) :
      sImg j ti ∈ (B.rels[j.1]'(hlen ▸ j.isLt)).2 := by
    have htlen := (hAwf _ (List.getElem_mem j.isLt) _ (List.getElem_mem ti.isLt)).1
    have ha_mem : List.ofFn (fun pos : Fin A.rels[j.1].1 => (aOf j ti pos).1) ∈ A.rels[j.1].2 := by
      rw [show (List.ofFn fun pos : Fin A.rels[j.1].1 => (aOf j ti pos).1) = A.rels[j.1].2[ti.1] by
        apply List.ext_getElem (by simp [htlen])
        intro m hm1 hm2; simp [aOf, List.getD_eq_getElem?_getD, hm2]]
      exact List.getElem_mem ti.isLt
    exact (hrel j.1 j.isLt (hlen ▸ j.isLt)).2 (aOf j ti) ha_mem
  let sIdx (j : Fin A.rels.length) (ti : Fin A.rels[j.1].2.length) :
      Fin (B.rels[j.1]'(hlen ▸ j.isLt)).2.length :=
    ⟨(B.rels[j.1]'(hlen ▸ j.isLt)).2.idxOf (sImg j ti),
      List.idxOf_lt_length_iff.2 (hsImg_mem j ti)⟩
  let x : Fin (varKeys A B).length → ZMod B.card := fun idx =>
    let u := (varKeys A B)[idx.1]
    if u.1 = 0 then
      if hv : u.2.1 < A.card then
        if hc : u.2.2.1 < B.card then
          if h ⟨u.2.1, hv⟩ = ⟨u.2.2.1, hc⟩ then 1 else 0
        else 0
      else 0
    else if u.1 = 1 then
      if hj : u.2.1 < A.rels.length then
        if hti : u.2.2.1 < A.rels[u.2.1].2.length then
          if u.2.2.2 = (sIdx ⟨u.2.1, hj⟩ ⟨u.2.2.1, hti⟩).1 then 1 else 0
        else 0
      else 0
    else 0
  have hxVar (v : Fin A.card) (c : Fin B.card) : x (idxVar A B v c) = if h v = c then 1 else 0 := by
    have hget : (varKeys A B)[(idxVar A B v c).1] = (0, (v.1, (c.1, 0))) :=
      List.getElem_idxOf (List.idxOf_lt_length_iff.2 (mem_varKeys_var v c))
    dsimp only [x]
    rw [hget]
    simp [v.isLt, c.isLt]
  have hxLam (j : Fin A.rels.length) (ti : Fin A.rels[j.1].2.length)
      (si : Fin (B.rels[j.1]'(hlen ▸ j.isLt)).2.length) :
      x (idxLam hlen j ti si) = if si = sIdx j ti then 1 else 0 := by
    have hget : (varKeys A B)[(idxLam hlen j ti si).1] = (1, (j.1, (ti.1, si.1))) :=
      List.getElem_idxOf (List.idxOf_lt_length_iff.2 (mem_varKeys_lam hlen j ti si))
    dsimp only [x]
    rw [hget]
    simp [j.isLt, ti.isLt, Fin.ext_iff]
  refine ⟨x, fun v => by simp [hxVar], fun j ti => by simp [hxLam], fun j ti pos c => ?_⟩
  intro hv
  simp only [hxVar, hxLam]
  have hs_eq : (B.rels[j.1]'(hlen ▸ j.isLt)).2[(sIdx j ti).1] = sImg j ti :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.2 (hsImg_mem j ti))
  have hget_s : (B.rels[j.1]'(hlen ▸ j.isLt)).2[(sIdx j ti).1].getD pos.1 0 =
      (h (aOf j ti pos)).1 := by
    rw [hs_eq]
    simp [sImg, List.getD_eq_getElem?_getD, pos.isLt]
  have ha_eq : (⟨A.rels[j.1].2[ti.1].getD pos.1 0, hv⟩ : Fin A.card) = aOf j ti pos :=
    Fin.ext rfl
  rw [ha_eq]
  have hsum_si : (∑ si : Fin (B.rels[j.1]'(hlen ▸ j.isLt)).2.length,
      if (B.rels[j.1]'(hlen ▸ j.isLt)).2[si.1].getD pos.1 0 = c.1 then
        (if si = sIdx j ti then (1 : ZMod B.card) else 0) else 0) =
      if (B.rels[j.1]'(hlen ▸ j.isLt)).2[(sIdx j ti).1].getD pos.1 0 = c.1 then 1 else 0 := by
    rw [Finset.sum_eq_single (sIdx j ti)]
    · simp
    · intro si _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ (sIdx j ti)) hmem
  rw [hsum_si, hget_s]
  by_cases hcv : h (aOf j ti pos) = c
  · simp [hcv]
  · have hne : (h (aOf j ti pos)).1 ≠ c.1 := fun heq => hcv (Fin.ext heq)
    simp [hcv, hne]

/-! ### Main Correctness Theorem -/

theorem solveAbelianHeapCSP_eq_true_iff {A B : RelStructure}
    (hAwf : A.WellFormed) (hBwf : B.WellFormed) (hBpos : 0 < B.card)
    (hsig : A.SameSignature B) (hBS : B.SatisfiesIds sigmaAbHeap) :
    solveAbelianHeapCSP (A, B) = true ↔ A.HasHomomorphism B := by
  have hlen : A.rels.length = B.rels.length := by
    have := congrArg List.length hsig; simpa [RelStructure.signature_eq_map] using this
  have har (j : Fin A.rels.length) : (A.rels[j.1]).1 = (B.rels[j.1]'(hlen ▸ j.isLt)).1 := by
    have := congrArg (·[j.1]?) hsig
    simp only [RelStructure.signature_eq_map, List.getElem?_map] at this
    rw [List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem (hlen ▸ j.isLt)] at this
    exact Option.some.inj (by simpa using this)
  by_cases hguard : emptyGuard A B = true
  · have hBne := (emptyGuard_eq_true_iff hlen).1 hguard
    by_cases hd1 : B.card = 1
    · have hres : solveAbelianHeapCSP (A, B) = true := by
        simp [solveAbelianHeapCSP, hguard, hd1]
      rw [hres]
      refine iff_of_true rfl ⟨fun _ => ⟨0, hBpos⟩, hlen, fun j hjA hjB => ⟨har ⟨j, hjA⟩,
        fun a ha => ?_⟩⟩
      have hAne : (A.rels[j]).2 ≠ [] := List.ne_nil_of_mem ha
      obtain ⟨s0, hs0⟩ := List.exists_mem_of_ne_nil _ (hBne ⟨j, hjA⟩ hAne)
      obtain ⟨hs0_len, hs0_bd⟩ := hBwf _ (List.getElem_mem hjB) s0 hs0
      convert hs0 using 1
      refine List.ext_getElem (by simp [hs0_len, har ⟨j, hjA⟩]) fun p hp1 hp2 => ?_
      have hlt1 : s0[p] < B.card := hs0_bd _ (List.getElem_mem hp2)
      simp only [List.getElem_ofFn, hd1] at hlt1 ⊢
      omega
    · have hsol_eq : solveAbelianHeapCSP (A, B) =
          solveLinearMod B.card (varKeys A B).length (abHeapMat A B).1 (abHeapMat A B).2 := by
        simp [solveAbelianHeapCSP, hguard, hd1]
      obtain ⟨hblen, hrowlen⟩ := abHeapMat_lengths A B
      rw [hsol_eq, solveLinearMod_eq_true_iff hBpos hblen hrowlen]
      simp only [abHeap_hsys_iff hAwf hBpos hlen]
      constructor
      · rintro ⟨x, _, h1, h2⟩
        obtain ⟨m, hmB, grp, hcos⟩ :=
          (RelStructure.isAbelianCosetStructure_iff_satisfies_sigmaAbHeap hBpos).2 hBS
        exact abHeap_sound_aux hAwf hBwf hBpos hd1 hlen har hBne x h1 h2
          (Equiv.refl (Fin B.card)) m hmB hcos
      · rintro ⟨h, _, hrel⟩
        exact abHeap_complete hAwf hlen har h hrel
  · have hres : solveAbelianHeapCSP (A, B) = false := by simp [solveAbelianHeapCSP, hguard]
    rw [hres, Bool.false_eq_true, false_iff]
    rintro ⟨h, _, hrel⟩
    apply hguard
    rw [emptyGuard_eq_true_iff hlen]
    intro j hAne
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hAne
    obtain ⟨htlen, htbd⟩ := hAwf _ (List.getElem_mem j.isLt) t ht
    let a : Fin A.rels[j.1].1 → Fin A.card := fun pos =>
      ⟨t[pos.1]'(htlen.symm ▸ pos.isLt), htbd _ (List.getElem_mem _)⟩
    have ha_mem : List.ofFn (fun pos => (a pos).1) ∈ A.rels[j.1].2 := by
      rwa [show (List.ofFn fun pos : Fin A.rels[j.1].1 => (a pos).1) = t by
        apply List.ext_getElem (by simp [htlen])
        intro m hm1 hm2; simp [a]]
    exact List.ne_nil_of_mem ((hrel j.1 j.isLt (hlen ▸ j.isLt)).2 a ha_mem)

/-! ### Uniform CSP Tractability and Corollary 19 -/

/-- Decidable equality instance on `(singleSymSig 3).Sym`. -/
local instance instDecidableEqSingleSymSig3AbHeap : DecidableEq (singleSymSig 3).Sym :=
  inferInstanceAs (DecidableEq Unit)

/-- Explicit finite list of Maltsev identities defining `sigmaMaltsev`. -/
def sigmaMaltsevIds : List (Identity (singleSymSig 3)) :=
  [(Term.app () ![.var 0, .var 0, .var 1], .var 1),
   (Term.app () ![.var 1, .var 0, .var 0], .var 1)]

theorem sigmaMaltsevIds_eq :
    sigmaMaltsevIds =
      [(Term.app () ![.var 0, .var 0, .var 1], .var 1),
       (Term.app () ![.var 1, .var 0, .var 0], .var 1)] := rfl

theorem uniformCSP_sigmaAbHeap_in_P : UniformCSPInP sigmaAbHeap := by
  refine mem_PromiseP_iff.2 ⟨solveAbelianHeapCSP, computableInPolyTime_solveAbelianHeapCSP,
    ⟨fun p hp => (solveAbelianHeapCSP_eq_true_iff hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1).2
      hp.2.2.2.2.2,
     fun p hp => Bool.eq_false_iff.2 fun ht => hp.2.2.2.2.2
      ((solveAbelianHeapCSP_eq_true_iff hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1).1 ht)⟩⟩

theorem sigmaAbHeap_isIdempotent : sigmaAbHeap.IsIdempotent := by
  intro f D _ C I hIC hI α
  cases f
  have h1 := hI _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_insert _ _)))
    (fun _ => α 0)
  change I () (fun i : Fin 3 =>
    Term.eval I (fun _ => α 0) (![Term.var 0, Term.var 0, Term.var 1] i)) = α 0 at h1
  have harg : (fun _ : Fin 3 => α 0) =
      fun i : Fin 3 => Term.eval I (fun _ => α 0) (![Term.var 0, Term.var 0, Term.var 1] i) := by
    funext i; fin_cases i <;> rfl
  change I () (fun _ => α 0) = α 0
  exact (congrArg (I ()) harg).trans h1

theorem entails_sigmaAbHeap_sigmaMaltsev : Entails sigmaAbHeap sigmaMaltsev := by
  intro D _ C h
  obtain ⟨m, hmC, ⟨hh, _⟩⟩ := (satisfies_sigmaAbHeap_iff C).1 h
  exact (satisfies_sigmaMaltsev_iff C).2 ⟨m, hmC, hh.1⟩

/-- **Corollary 19 (`PCMeta`)**: `PCMeta(sigmaAbHeap, sigmaMaltsev)` is in `P`. -/
theorem corollary19_pcmeta_sigmaAbHeap_sigmaMaltsev_in_P :
    PCMetaInP sigmaAbHeap sigmaMaltsev ([()] : List (singleSymSig 3).Sym) :=
  proposition7_pcmeta_in_P entails_sigmaAbHeap_sigmaMaltsev sigmaAbHeap_isIdempotent
    sigmaMaltsev_isLinear (fun f => by cases f; exact List.mem_cons_self)
    (List.nodup_singleton ()) (ids := sigmaMaltsevIds)
    (fun e => by simp [mem_sigmaMaltsev_iff, sigmaMaltsevIds]) uniformCSP_sigmaAbHeap_in_P

/-- **Corollary 19 (`PMeta`)**: `PMeta(sigmaAbHeap, sigmaMaltsev)` is in `PromiseP`. -/
theorem corollary19_pmeta_sigmaAbHeap_sigmaMaltsev_in_P :
    PMeta entails_sigmaAbHeap_sigmaMaltsev ∈ PromiseP encRelStructure :=
  proposition7_pmeta_in_P entails_sigmaAbHeap_sigmaMaltsev sigmaAbHeap_isIdempotent
    sigmaMaltsev_isLinear (fun f => by cases f; exact List.mem_cons_self)
    (List.nodup_singleton ()) (ids := sigmaMaltsevIds)
    (fun e => by simp [mem_sigmaMaltsev_iff, sigmaMaltsevIds]) uniformCSP_sigmaAbHeap_in_P

end Papers.lipics_icalp_2026_169
