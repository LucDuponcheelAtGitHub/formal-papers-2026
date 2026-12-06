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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Finset.Prod

/-!
# Multi-Sorted Binary Reduction and Maltsev Coordinate Operations

This module defines the multi-sorted binary-reduction data structures (`posConstraints`,
`BDParams`, `binConstraints`), base and auxiliary Maltsev operations (`mBase`, `mTuple`,
`mCoord`, `mVec`), vector validity (`ValidVec`, `validVecBool`), initial representation `initR`,
triple enumeration `allTriples`, and generic pigeonhole/prefix helpers.
-/

@[expose] public section

namespace Papers.lipics_icalp_2026_169

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Reduction Data Structures & Binary Constraints -/

/-- Deduplicate a list of tuples using decidable equality. -/
def dedupTuples (l : List (List ℕ)) : List (List ℕ) :=
  l.eraseDupsBy fun a b => decide (a = b)

theorem nodup_dedupTuples (l : List (List ℕ)) : (dedupTuples l).Nodup :=
  List.nodup_eraseDupsBy_eq l

theorem mem_dedupTuples {l : List (List ℕ)} {t : List ℕ} :
    t ∈ dedupTuples l ↔ t ∈ l :=
  List.mem_eraseDupsBy_eq

@[fun_prop]
theorem computableInPolyTime_dedupTuples :
    ComputableInPolyTime dedupTuples (encList (encList encUnary)) (encList (encList encUnary)) :=
  eraseDupsByWithInput id' (decide_eq' (fst _ _).snd' (snd _ _))

/-- Positive-arity constraint list `(vars, Q)` where `vars` is a tuple of `A` and `Q` is the
deduplicated list of allowed tuples from the corresponding relation of `B`. -/
def posConstraints (A B : RelStructure) : List (List ℕ × List (List ℕ)) :=
  (A.rels.zip B.rels).flatMap fun q =>
    if 0 < q.1.1 then
      let Q := dedupTuples q.2.2
      q.1.2.map fun t => (t, Q)
    else []

@[fun_prop]
theorem computableInPolyTime_posConstraints :
    ComputableInPolyTime (fun p : RelStructure × RelStructure => posConstraints p.1 p.2)
      (encPair encRelStructure encRelStructure)
      (encList (encPair (encList encUnary) (encList (encList encUnary)))) := by
  unfold posConstraints
  let encRel := encPair encUnary (encList (encList encUnary))
  let encIn := encPair encRelStructure encRelStructure
  let encQ := encPair encRel encRel
  have hz : ComputableInPolyTime (fun p : RelStructure × RelStructure => p.1.rels.zip p.2.rels)
      encIn (encList encQ) :=
    (zip encRel encRel).comp
      ((encRelStructure_rels_polyTime (fst _ _)).prod
        (encRelStructure_rels_polyTime (snd _ _)))
  refine flatMapWithInput hz ?_
  have hcond : ComputableInPolyTime
      (fun w : (RelStructure × RelStructure) × ((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) =>
        decide (0 < w.2.1.1))
      (encPair encIn encQ) encBool := by fun_prop
  have hthen : ComputableInPolyTime
      (fun w : (RelStructure × RelStructure) × ((ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) =>
        w.2.1.2.map fun t => (t, dedupTuples w.2.2.2))
      (encPair encIn encQ)
      (encList (encPair (encList encUnary) (encList (encList encUnary)))) := by
    refine mapWithInput (by fun_prop) ?_
    have hded : ComputableInPolyTime
        (fun u : ((RelStructure × RelStructure) ×
              ((ℕ × List (List ℕ)) × (ℕ × List (List ℕ)))) × List ℕ =>
          dedupTuples u.1.2.2.2)
        (encPair (encPair encIn encQ) (encList encUnary))
        (encList (encList encUnary)) :=
      computableInPolyTime_dedupTuples.comp (by fun_prop)
    exact (snd _ _).prod hded
  exact (ite' hcond hthen (const [])).of_enc_eq fun _ => by simp

/-- Multi-sorted Maltsev context `(d, (tbl, (nA, Qs)))`. -/
abbrev BDParams := ℕ × (List ℕ × (ℕ × List (List (List ℕ))))

/-- Binary tape encoding for `BDParams`. -/
abbrev encBD : BDParams ↪ List Bool :=
  encPair encUnary
    (encPair (encList encUnary) (encPair encUnary (encList (encList (encList encUnary)))))

/-- Binary tape encoding for a binary constraint `(w0, (w1, E))`. -/
abbrev encBin : (ℕ × (ℕ × List (ℕ × ℕ))) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList (encPair encUnary encUnary)))

/-- Base domain size `d` of `par`. -/
def bdD (par : BDParams) : ℕ := par.1

/-- Base operation table `tbl` of `par`. -/
def bdTbl (par : BDParams) : List ℕ := par.2.1

/-- Original variable count `nA` of `par`. -/
def bdNA (par : BDParams) : ℕ := par.2.2.1

/-- Constraint relation list `Qs` of `par`. -/
def bdQs (par : BDParams) : List (List (List ℕ)) := par.2.2.2

/-- Total coordinate count `N = nA + Qs.length`. -/
def bdN (par : BDParams) : ℕ := par.2.2.1 + par.2.2.2.length

@[fun_prop] theorem computableInPolyTime_bdD :
    ComputableInPolyTime bdD encBD encUnary := by unfold bdD; fun_prop

@[fun_prop] theorem computableInPolyTime_bdTbl :
    ComputableInPolyTime bdTbl encBD (encList encUnary) := by unfold bdTbl; fun_prop

@[fun_prop] theorem computableInPolyTime_bdNA :
    ComputableInPolyTime bdNA encBD encUnary := by unfold bdNA; fun_prop

@[fun_prop] theorem computableInPolyTime_bdQs :
    ComputableInPolyTime bdQs encBD (encList (encList (encList encUnary))) := by
  unfold bdQs; fun_prop

@[fun_prop] theorem computableInPolyTime_bdN :
    ComputableInPolyTime bdN encBD encUnary := by unfold bdN; fun_prop

/-- Domain cardinality at coordinate `k` (`d` for `k < nA`, else `Qs[k - nA].length`). -/
def domSize (par : BDParams) (k : ℕ) : ℕ :=
  if k < par.2.2.1 then par.1 else (par.2.2.2.getD (k - par.2.2.1) []).length

/-- Safe positive domain bound at coordinate `k`: `max (domSize par k) 1`. -/
def domBound (par : BDParams) (k : ℕ) : ℕ :=
  max (domSize par k) 1

/-- Explicit list of domain sizes across all `N` coordinates. -/
def domSizes (par : BDParams) : List ℕ :=
  List.replicate par.2.2.1 par.1 ++ par.2.2.2.map List.length

theorem domSizes_length (par : BDParams) : (domSizes par).length = bdN par := by
  simp [domSizes, bdN]

theorem domSizes_getD (par : BDParams) {k : ℕ} (hk : k < bdN par) :
    (domSizes par).getD k 0 = domSize par k := by
  simp only [domSizes, domSize, bdN] at hk ⊢
  by_cases hkn : k < par.2.2.1
  · simp [hkn, List.getD_eq_getElem?_getD, List.getElem?_append_left]
  · have hk1 : k - par.2.2.1 < par.2.2.2.length := by omega
    have hge : (List.replicate par.2.2.1 par.1).length ≤ k := by simpa using hkn
    simp [hkn, List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hk1]

@[fun_prop]
theorem computableInPolyTime_domSize :
    ComputableInPolyTime (fun p : BDParams × ℕ => domSize p.1 p.2)
      (encPair encBD encUnary) encUnary := by
  unfold domSize
  have hc : ComputableInPolyTime (fun p : BDParams × ℕ => decide (p.2 < p.1.2.2.1))
      (encPair encBD encUnary) encBool := by fun_prop
  have ht : ComputableInPolyTime (fun p : BDParams × ℕ => p.1.1)
      (encPair encBD encUnary) encUnary := by fun_prop
  have hQ : ComputableInPolyTime
      (fun p : BDParams × ℕ => p.1.2.2.2.getD (p.2 - p.1.2.2.1) [])
      (encPair encBD encUnary) (encList (encList encUnary)) :=
    listGetDWithInput (computableInPolyTime_bdQs.comp (fst _ _)) (by fun_prop) []
  exact (ite' hc ht ((length_list (encList encUnary)).comp hQ)).of_enc_eq fun _ => by simp

@[fun_prop]
theorem computableInPolyTime_domBound :
    ComputableInPolyTime (fun p : BDParams × ℕ => domBound p.1 p.2)
      (encPair encBD encUnary) encUnary := by
  unfold domBound
  exact unary_max.comp (computableInPolyTime_domSize.prod (const 1))

@[fun_prop]
theorem computableInPolyTime_domSizes :
    ComputableInPolyTime domSizes encBD (encList encUnary) := by
  unfold domSizes
  fun_prop

/-- Check that `BDParams` has `0 < d` and every `Q ∈ Qs` is nonempty. -/
def validBD (par : BDParams) : Bool :=
  decide (0 < par.1) && par.2.2.2.all fun Q => !Q.isEmpty

@[fun_prop]
theorem computableInPolyTime_validBD :
    ComputableInPolyTime validBD encBD encBool := by
  unfold validBD
  have h1 : ComputableInPolyTime (fun par : BDParams => decide (0 < par.1))
      encBD encBool := by fun_prop
  have h2 : ComputableInPolyTime (fun par : BDParams => par.2.2.2.all fun Q => !Q.isEmpty)
      encBD encBool :=
    allWithInput (computableInPolyTime_bdQs.comp id') (by fun_prop)
  exact bool_and' h1 h2

theorem validBD_domSize_pos {par : BDParams} (hv : validBD par = true)
    {k : ℕ} (hk : k < bdN par) : 0 < domSize par k := by
  simp only [validBD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at hv
  simp only [domSize, bdN] at hk ⊢
  by_cases hkn : k < par.2.2.1
  · simp [hkn, hv.1]
  · have hkm : k - par.2.2.1 < par.2.2.2.length := by omega
    simp only [hkn, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkm,
      Option.getD_some]
    exact List.length_pos_of_ne_nil (hv.2 _ (List.getElem_mem hkm))

/-- Binary constraints generated from `A, B`. -/
def binConstraints (A B : RelStructure) : List (ℕ × (ℕ × List (ℕ × ℕ))) :=
  (posConstraints A B).zipIdx.flatMap fun cq =>
    cq.1.1.zipIdx.map fun vp =>
      (A.card + cq.2, (vp.1, cq.1.2.zipIdx.map fun qidx => (qidx.2, qidx.1.getD vp.2 0)))

@[fun_prop]
theorem computableInPolyTime_binConstraints :
    ComputableInPolyTime (fun p : RelStructure × RelStructure => binConstraints p.1 p.2)
      (encPair encRelStructure encRelStructure) (encList encBin) := by
  unfold binConstraints
  let encIn := encPair encRelStructure encRelStructure
  let encC := encPair (encList encUnary) (encList (encList encUnary))
  let encCQ := encPair encC encUnary
  let encVP := encPair encUnary encUnary
  have hcs : ComputableInPolyTime
      (fun p : RelStructure × RelStructure => (posConstraints p.1 p.2).zipIdx)
      encIn (encList encCQ) :=
    (zipIdx encC).comp computableInPolyTime_posConstraints
  refine flatMapWithInput hcs ?_
  have hvars : ComputableInPolyTime
      (fun q : (RelStructure × RelStructure) × ((List ℕ × List (List ℕ)) × ℕ) =>
        q.2.1.1.zipIdx)
      (encPair encIn encCQ) (encList encVP) := by fun_prop
  refine mapWithInput hvars ?_
  have hE : ComputableInPolyTime
      (fun w : ((RelStructure × RelStructure) × ((List ℕ × List (List ℕ)) × ℕ)) × (ℕ × ℕ) =>
        w.1.2.1.2.zipIdx.map fun qidx => (qidx.2, qidx.1.getD w.2.2 0))
      (encPair (encPair encIn encCQ) encVP) (encList (encPair encUnary encUnary)) := by
    refine mapWithInput (by fun_prop) ?_
    exact (snd _ _ |>.snd').prod (listGetDWithInput (snd _ _ |>.fst') (by fun_prop) 0)
  have hw0 : ComputableInPolyTime
      (fun w : ((RelStructure × RelStructure) × ((List ℕ × List (List ℕ)) × ℕ)) × (ℕ × ℕ) =>
        w.1.1.1.card + w.1.2.2)
      (encPair (encPair encIn encCQ) encVP) encUnary :=
    unary_add' (encRelStructure_card_polyTime (by fun_prop)) (by fun_prop)
  have hw1 : ComputableInPolyTime
      (fun w : ((RelStructure × RelStructure) × ((List ℕ × List (List ℕ)) × ℕ)) × (ℕ × ℕ) =>
        w.2.1)
      (encPair (encPair encIn encCQ) encVP) encUnary := by fun_prop
  exact hw0.prod (hw1.prod hE)

/-! ### Base and Auxiliary Maltsev Operations -/

/-- Base ternary Maltsev operation decoded from table `tbl` modulo `d`. -/
def mBase (d : ℕ) (tbl : List ℕ) (a b c : ℕ) : ℕ :=
  (tbl.getD (a + d * (b + d * c)) 0) % d

@[fun_prop]
theorem computableInPolyTime_mBase :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × (ℕ × (ℕ × ℕ)) => mBase p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary (encList encUnary))
        (encPair encUnary (encPair encUnary encUnary))) encUnary := by
  unfold mBase
  have hidx : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × (ℕ × (ℕ × ℕ)) =>
        p.2.1 + p.1.1 * (p.2.2.1 + p.1.1 * p.2.2.2))
      (encPair (encPair encUnary (encList encUnary))
        (encPair encUnary (encPair encUnary encUnary))) encUnary := by fun_prop
  exact (listGetDWithInput (by fun_prop) hidx 0).unary_mod' (by fun_prop)

/-- Apply `mBase` coordinatewise to three tuples of equal length. -/
def mTuple (d : ℕ) (tbl : List ℕ) (t1 t2 t3 : List ℕ) : List ℕ :=
  ((t1.zip t2).zip t3).map fun x => mBase d tbl x.1.1 x.1.2 x.2

@[fun_prop]
theorem computableInPolyTime_mTuple :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × (List ℕ × (List ℕ × List ℕ)) =>
        mTuple p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary (encList encUnary))
        (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary))))
      (encList encUnary) := by
  unfold mTuple
  have hz : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × (List ℕ × (List ℕ × List ℕ)) => (p.2.1.zip p.2.2.1).zip p.2.2.2)
      (encPair (encPair encUnary (encList encUnary))
        (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary))))
      (encList (encPair (encPair encUnary encUnary) encUnary)) := by fun_prop
  refine mapWithInput hz ?_
  have harg : ComputableInPolyTime
      (fun w : ((ℕ × List ℕ) × (List ℕ × (List ℕ × List ℕ))) × ((ℕ × ℕ) × ℕ) =>
        (w.1.1, (w.2.1.1, (w.2.1.2, w.2.2))))
      (encPair (encPair (encPair encUnary (encList encUnary))
        (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary))))
        (encPair (encPair encUnary encUnary) encUnary))
      (encPair (encPair encUnary (encList encUnary))
        (encPair encUnary (encPair encUnary encUnary))) := by fun_prop
  exact computableInPolyTime_mBase.comp harg

theorem mTuple_length {d : ℕ} {tbl t1 t2 t3 : List ℕ} {r : ℕ}
    (h1 : t1.length = r) (h2 : t2.length = r) (h3 : t3.length = r) :
    (mTuple d tbl t1 t2 t3).length = r := by
  simp [mTuple, h1, h2, h3]

theorem mTuple_getElem {d : ℕ} {tbl t1 t2 t3 : List ℕ} {r p : ℕ}
    (h1 : t1.length = r) (h2 : t2.length = r) (h3 : t3.length = r) (hp : p < r) :
    (mTuple d tbl t1 t2 t3)[p]'(by rw [mTuple_length h1 h2 h3]; exact hp) =
      mBase d tbl (t1[p]'(h1 ▸ hp)) (t2[p]'(h2 ▸ hp)) (t3[p]'(h3 ▸ hp)) := by
  simp [mTuple]

private theorem list_idxOf_instBEq (a : List ℕ) (l : List (List ℕ)) :
    @List.idxOf (List ℕ) List.instBEq a l =
      @List.idxOf (List ℕ) instBEqOfDecidableEq a l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.idxOf_cons]
    have hbeq : (@BEq.beq (List ℕ) List.instBEq b a) =
        (@BEq.beq (List ℕ) instBEqOfDecidableEq b a) := by
      rw [Bool.eq_iff_iff]; simp
    rw [hbeq, ih]

/-- Coordinatewise Maltsev operation on coordinate `k`, clamped safely to `< domSize par k`. -/
def mCoord (par : BDParams) (k a b c : ℕ) : ℕ :=
  if k < par.2.2.1 then mBase par.1 par.2.1 a b c
  else
    let Q := par.2.2.2.getD (k - par.2.2.1) []
    let idx := Q.idxOf (mTuple par.1 par.2.1 (Q.getD a []) (Q.getD b []) (Q.getD c []))
    if idx < Q.length then idx else 0

@[fun_prop]
theorem computableInPolyTime_mCoord :
    ComputableInPolyTime
      (fun p : BDParams × (ℕ × (ℕ × (ℕ × ℕ))) => mCoord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encBD (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
      encUnary := by
  unfold mCoord
  let encA := encPair encBD (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
  have hcond : ComputableInPolyTime
      (fun p : BDParams × (ℕ × (ℕ × (ℕ × ℕ))) => decide (p.2.1 < p.1.2.2.1))
      encA encBool := by fun_prop
  have hbase : ComputableInPolyTime
      (fun p : BDParams × (ℕ × (ℕ × (ℕ × ℕ))) =>
        mBase p.1.1 p.1.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encA encUnary := by
    have harg : ComputableInPolyTime
        (fun p : BDParams × (ℕ × (ℕ × (ℕ × ℕ))) =>
          ((p.1.1, p.1.2.1), (p.2.2.1, (p.2.2.2.1, p.2.2.2.2))))
        encA (encPair (encPair encUnary (encList encUnary))
          (encPair encUnary (encPair encUnary encUnary))) := by fun_prop
    exact computableInPolyTime_mBase.comp harg
  have hQ : ComputableInPolyTime
      (fun p : BDParams × (ℕ × (ℕ × (ℕ × ℕ))) => p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) [])
      encA (encList (encList encUnary)) :=
    listGetDWithInput (by fun_prop) (by fun_prop) []
  have hQa : ComputableInPolyTime
      (fun p : BDParams × (ℕ × (ℕ × (ℕ × ℕ))) =>
        (p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).getD p.2.2.1 [])
      encA (encList encUnary) := listGetDWithInput hQ (by fun_prop) []
  have hQb : ComputableInPolyTime
      (fun p : BDParams × (ℕ × (ℕ × (ℕ × ℕ))) =>
        (p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).getD p.2.2.2.1 [])
      encA (encList encUnary) := listGetDWithInput hQ (by fun_prop) []
  have hQc : ComputableInPolyTime
      (fun p : BDParams × (ℕ × (ℕ × (ℕ × ℕ))) =>
        (p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).getD p.2.2.2.2 [])
      encA (encList encUnary) := listGetDWithInput hQ (by fun_prop) []
  have hmt : ComputableInPolyTime
      (fun p : BDParams × (ℕ × (ℕ × (ℕ × ℕ))) =>
        mTuple p.1.1 p.1.2.1
          ((p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).getD p.2.2.1 [])
          ((p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).getD p.2.2.2.1 [])
          ((p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).getD p.2.2.2.2 []))
      encA (encList encUnary) := by
    have harg : ComputableInPolyTime
        (fun p : BDParams × (ℕ × (ℕ × (ℕ × ℕ))) =>
          ((p.1.1, p.1.2.1),
            ((p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).getD p.2.2.1 [],
              ((p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).getD p.2.2.2.1 [],
                (p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).getD p.2.2.2.2 []))))
        encA (encPair (encPair encUnary (encList encUnary))
          (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary)))) :=
      ((by fun_prop : ComputableInPolyTime (fun p : BDParams × _ => (p.1.1, p.1.2.1))
        encA _)).prod (hQa.prod (hQb.prod hQc))
    exact computableInPolyTime_mTuple.comp harg
  have hidx : ComputableInPolyTime
      (fun p : BDParams × (ℕ × (ℕ × (ℕ × ℕ))) =>
        (p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).idxOf
          (mTuple p.1.1 p.1.2.1
            ((p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).getD p.2.2.1 [])
            ((p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).getD p.2.2.2.1 [])
            ((p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).getD p.2.2.2.2 [])))
      encA encUnary :=
    (idxOfWithInput hQ hmt).of_enc_eq fun p => by simp only [list_idxOf_instBEq]
  have hlt : ComputableInPolyTime
      (fun p : BDParams × (ℕ × (ℕ × (ℕ × ℕ))) =>
        decide ((p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).idxOf
            (mTuple p.1.1 p.1.2.1
              ((p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).getD p.2.2.1 [])
              ((p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).getD p.2.2.2.1 [])
              ((p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).getD p.2.2.2.2 [])) <
          (p.1.2.2.2.getD (p.2.1 - p.1.2.2.1) []).length))
      encA encBool := unary_lt' hidx ((length_list (encList encUnary)).comp hQ)
  exact (ite' hcond hbase (ite' hlt hidx (const 0))).of_enc_eq fun _ => by simp

theorem mCoord_lt_domSize {par : BDParams} (hv : validBD par = true)
    {k : ℕ} (hk : k < bdN par) (a b c : ℕ) :
    mCoord par k a b c < domSize par k := by
  have hpos := validBD_domSize_pos hv hk
  by_cases hkn : k < par.2.2.1
  · simp only [domSize, hkn, ↓reduceIte] at hpos ⊢
    simp only [mCoord, hkn, ↓reduceIte]
    exact Nat.mod_lt _ hpos
  · simp only [domSize, hkn, ↓reduceIte] at hpos ⊢
    simp only [mCoord, hkn, ↓reduceIte]
    split_ifs with hlt
    · exact hlt
    · exact hpos

/-- Componentwise Maltsev operation on length-`N` vectors. -/
def mVec (par : BDParams) (u v w : List ℕ) : List ℕ :=
  ((u.zip v).zip w).zipIdx.map fun x => mCoord par x.2 x.1.1.1 x.1.1.2 x.1.2

@[fun_prop]
theorem computableInPolyTime_mVec :
    ComputableInPolyTime
      (fun p : BDParams × (List ℕ × (List ℕ × List ℕ)) => mVec p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encBD
        (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary))))
      (encList encUnary) := by
  unfold mVec
  let encA := encPair encBD
    (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary)))
  let encZ := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hz : ComputableInPolyTime
      (fun p : BDParams × (List ℕ × (List ℕ × List ℕ)) =>
        ((p.2.1.zip p.2.2.1).zip p.2.2.2).zipIdx)
      encA (encList encZ) := by fun_prop
  refine mapWithInput hz ?_
  have harg : ComputableInPolyTime
      (fun w : (BDParams × (List ℕ × (List ℕ × List ℕ))) × (((ℕ × ℕ) × ℕ) × ℕ) =>
        (w.1.1, (w.2.2, (w.2.1.1.1, (w.2.1.1.2, w.2.1.2)))))
      (encPair encA encZ)
      (encPair encBD (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))) := by
    fun_prop
  exact computableInPolyTime_mCoord.comp harg

/-- Vector validity: length `N` and every coordinate `< domSize par k`. -/
def ValidVec (par : BDParams) (u : List ℕ) : Prop :=
  u.length = bdN par ∧ ∀ k (hk : k < u.length), u[k] < domSize par k

/-- Executable check for `ValidVec`. -/
def validVecBool (par : BDParams) (u : List ℕ) : Bool :=
  (u.length == bdN par) && u.zipIdx.all fun x => decide (x.1 < domSize par x.2)

theorem validVecBool_eq_true_iff (par : BDParams) (u : List ℕ) :
    validVecBool par u = true ↔ ValidVec par u := by
  simp only [validVecBool, ValidVec, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun k hk => ?_⟩
    have hm : (u[k], k) ∈ u.zipIdx := List.mem_zipIdx_iff_getElem?.2 (by
      rw [List.getElem?_eq_getElem hk])
    exact hall (u[k], k) hm
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun ⟨v, k⟩ hm => ?_⟩
    obtain ⟨hk, hv⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hm)
    rw [← hv]; exact hall k hk

@[fun_prop]
theorem computableInPolyTime_validVecBool :
    ComputableInPolyTime (fun p : BDParams × List ℕ => validVecBool p.1 p.2)
      (encPair encBD (encList encUnary)) encBool := by
  unfold validVecBool
  have h1 : ComputableInPolyTime (fun p : BDParams × List ℕ => p.2.length == bdN p.1)
      (encPair encBD (encList encUnary)) encBool :=
    unary_beq ((length_list encUnary).comp (snd _ _)) (computableInPolyTime_bdN.comp (fst _ _))
  have hz : ComputableInPolyTime (fun p : BDParams × List ℕ => p.2.zipIdx)
      (encPair encBD (encList encUnary)) (encList (encPair encUnary encUnary)) := by fun_prop
  have h2 : ComputableInPolyTime
      (fun p : BDParams × List ℕ => p.2.zipIdx.all fun x => decide (x.1 < domSize p.1 x.2))
      (encPair encBD (encList encUnary)) encBool := by
    refine allWithInput hz ?_
    have harg : ComputableInPolyTime
        (fun q : (BDParams × List ℕ) × (ℕ × ℕ) => (q.1.1, q.2.2))
        (encPair (encPair encBD (encList encUnary)) (encPair encUnary encUnary))
        (encPair encBD encUnary) :=
      ((fst _ _).comp (fst _ _)).prod ((snd _ _).comp (snd _ _))
    exact unary_lt' (by fun_prop) (computableInPolyTime_domSize.comp harg)
  exact bool_and' h1 h2

theorem ValidVec.getD_lt {par : BDParams} {u : List ℕ} (hu : ValidVec par u) (k : ℕ) :
    u.getD k 0 < domBound par k := by
  by_cases hk : k < u.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact lt_of_lt_of_le (hu.2 k hk) (le_max_left _ _)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)

theorem validVec_mVec {par : BDParams} (hv : validBD par = true) {u v w : List ℕ}
    (hu : ValidVec par u) (hv1 : ValidVec par v) (hw : ValidVec par w) :
    ValidVec par (mVec par u v w) := by
  have hlen : (mVec par u v w).length = bdN par := by
    simp [mVec, hu.1, hv1.1, hw.1]
  refine ⟨hlen, fun k hk => ?_⟩
  have hkN : k < bdN par := hlen ▸ hk
  simp only [mVec, List.getElem_map, List.getElem_zipIdx, List.getElem_zip, Nat.zero_add]
  exact mCoord_lt_domSize hv hkN _ _ _

theorem mVec_getElem {par : BDParams} {u v w : List ℕ}
    (hu : u.length = bdN par) (hv : v.length = bdN par) (hw : w.length = bdN par)
    {k : ℕ} (hk : k < bdN par) :
    (mVec par u v w)[k]'(by simp [mVec, hu, hv, hw, hk]) =
      mCoord par k (u[k]'(hu ▸ hk)) (v[k]'(hv ▸ hk)) (w[k]'(hw ▸ hk)) := by
  simp [mVec]

/-! ### Initial Representation `initR` -/

/-- Build the unit-basis-like initial generating list for the full product `∏_k Fin (domSize k)`. -/
def initR (par : BDParams) : List (List ℕ) :=
  let N := bdN par
  let zeros := List.replicate N 0
  zeros :: (domSizes par).zipIdx.flatMap fun p =>
    (List.range p.1).tail.map fun a =>
      (List.range N).map fun k => if k == p.2 then a else 0

@[fun_prop]
theorem computableInPolyTime_initR :
    ComputableInPolyTime initR encBD (encList (encList encUnary)) := by
  unfold initR
  have hzeros : ComputableInPolyTime (fun par : BDParams => List.replicate (bdN par) 0)
      encBD (encList encUnary) := by fun_prop
  have hz : ComputableInPolyTime (fun par : BDParams => (domSizes par).zipIdx)
      encBD (encList (encPair encUnary encUnary)) := by fun_prop
  have hflat : ComputableInPolyTime
      (fun par : BDParams => (domSizes par).zipIdx.flatMap fun p =>
        (List.range p.1).tail.map fun a =>
          (List.range (bdN par)).map fun k => if k == p.2 then a else 0)
      encBD (encList (encList encUnary)) := by
    refine flatMapWithInput hz ?_
    have hr : ComputableInPolyTime
        (fun w : BDParams × (ℕ × ℕ) => (List.range w.2.1).tail)
        (encPair encBD (encPair encUnary encUnary)) (encList encUnary) := by fun_prop
    refine mapWithInput hr ?_
    refine mapWithInput (ComputableInPolyTime.range.comp (computableInPolyTime_bdN.comp
      (by fun_prop))) ?_
    have hc : ComputableInPolyTime
        (fun q : ((BDParams × (ℕ × ℕ)) × ℕ) × ℕ => q.2 == q.1.1.2.2)
        (encPair (encPair (encPair encBD (encPair encUnary encUnary)) encUnary) encUnary)
        encBool := by fun_prop
    exact ite' hc (by fun_prop) (const 0)
  exact (cons (encList encUnary)).comp (hzeros.prod hflat)

theorem initR_ne_nil (par : BDParams) : initR par ≠ [] := by
  simp [initR]

theorem initR_valid {par : BDParams} (hv : validBD par = true) :
    ∀ u ∈ initR par, ValidVec par u := by
  intro u hu
  simp only [initR, List.mem_cons, List.mem_flatMap, List.mem_zipIdx_iff_getElem?,
    List.mem_map] at hu
  rcases hu with rfl | ⟨⟨sz, i⟩, hget, a, ha, rfl⟩
  · refine ⟨by simp, fun k hk => ?_⟩
    simp only [List.length_replicate] at hk
    simpa using validBD_domSize_pos hv hk
  · have hi : i < (domSizes par).length := by
      cases hq : (domSizes par)[i]? with
      | none => rw [hq] at hget; cases hget
      | some v => exact (List.getElem?_eq_some_iff.1 hq).1
    have hsz : sz = domSize par i := by
      have hiN : i < bdN par := (domSizes_length par) ▸ hi
      rw [List.getElem?_eq_getElem hi] at hget
      have h1 := Option.some.inj hget
      have h2 := domSizes_getD par hiN
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h2
      omega
    have ha_lt : a < sz := by
      cases hs : sz with
      | zero => rw [hs] at ha; simp at ha
      | succ s =>
        rw [hs, List.range_succ_eq_map, List.tail_cons, List.mem_map] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        rw [List.mem_range] at hx
        omega
    refine ⟨by simp, fun k hk => ?_⟩
    simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_map, List.getElem_range]
    split_ifs with heq
    · have hki : k = i := beq_iff_eq.1 heq
      subst hki; exact hsz ▸ ha_lt
    · exact validBD_domSize_pos hv hk

/-! ### Generic Size-Bounded Encoding Helpers & Triple Product -/

/-- Upper bound parameter `(encBD par).length` for bounding all coordinates and sizes. -/
def bdSize (par : BDParams) : ℕ := (encBD par).length

theorem bdN_le_bdSize (par : BDParams) : bdN par ≤ bdSize par := by
  have h1 : par.2.2.1 ≤ (encUnary par.2.2.1).length := by simp
  have h2 : par.2.2.2.length ≤ (encList (encList (encList encUnary)) par.2.2.2).length :=
    length_le_length_encList _ _
  simp only [bdN, bdSize, length_encPair, encUnary_apply, List.length_replicate] at h2 ⊢
  omega

theorem domSize_le_bdSize (par : BDParams) (k : ℕ) : domSize par k ≤ bdSize par := by
  simp only [domSize, bdSize]
  split_ifs with hk
  · simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  · by_cases hlt : k - par.2.2.1 < par.2.2.2.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      have hel : (encList (encList encUnary) par.2.2.2[k - par.2.2.1]).length ≤
          (encList (encList (encList encUnary)) par.2.2.2).length :=
        SizedListEncoding.length_elem_le _ _ (List.getElem_mem hlt)
      have hlen : par.2.2.2[k - par.2.2.1].length ≤
          (encList (encList encUnary) par.2.2.2[k - par.2.2.1]).length :=
        length_le_length_encList _ _
      simp only [length_encPair] at *
      omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp

theorem domBound_le_bdSize (par : BDParams) (k : ℕ) : domBound par k ≤ bdSize par + 1 := by
  have := domSize_le_bdSize par k
  simp only [domBound]
  omega

theorem validVec_enc_length_le {par : BDParams} {u : List ℕ} (hu : ValidVec par u) :
    (encList encUnary u).length ≤ bdSize par * (2 * bdSize par + 1) := by
  have h1 : ∀ a ∈ u, (encUnary a).length ≤ bdSize par := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ha
    have hlt := (hu.2 k hk).trans_le (domSize_le_bdSize par k)
    simpa using hlt.le
  calc (encList encUnary u).length
      ≤ u.length * (2 * bdSize par + 1) := length_encList_le encUnary u h1
    _ ≤ bdSize par * (2 * bdSize par + 1) := by
      rw [hu.1]; exact Nat.mul_le_mul_right _ (bdN_le_bdSize par)

/-- Enumerate all ordered triples `(a, (b, c))` drawn from `l`. -/
def allTriples {α : Type*} (l : List α) : List (α × (α × α)) :=
  l.flatMap fun a => l.flatMap fun b => l.map fun c => (a, (b, c))

theorem mem_allTriples {α : Type*} {l : List α} {t : α × (α × α)} :
    t ∈ allTriples l ↔ t.1 ∈ l ∧ t.2.1 ∈ l ∧ t.2.2 ∈ l := by
  simp only [allTriples, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩; exact ⟨ha, hb, hc⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨t.1, h1, t.2.1, h2, t.2.2, h3, rfl⟩

@[fun_prop]
theorem computableInPolyTime_allTriples {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (allTriples (α := α)) (encList enc)
      (encList (encPair enc (encPair enc enc))) := by
  unfold allTriples
  refine flatMapWithInput id' ?_
  refine flatMapWithInput (fst _ _) ?_
  refine mapWithInput ((fst _ _).comp (fst _ _)) ?_
  fun_prop

private theorem foldl_prefix_trans {α β : Type*} {f : List α → β → List α}
    (hpre : ∀ acc b, acc <+: f acc b) :
    ∀ (ts : List β) (acc : List α), acc <+: ts.foldl f acc
  | [], _ => List.prefix_rfl
  | a :: as, acc => (hpre acc a).trans (foldl_prefix_trans hpre as (f acc a))

theorem foldl_prefix_eq_self {α β : Type*} {f : List α → β → List α}
    (hpre : ∀ acc b, acc <+: f acc b) :
    ∀ (ts : List β) (st : List α), (ts.foldl f st).length = st.length →
      ∀ t ∈ ts, f st t = st
  | [], _, _, _, ht => by cases ht
  | a :: as, st, hlen, t, ht => by
    simp only [List.foldl_cons] at hlen
    have hp1 : st <+: f st a := hpre st a
    have hp2 : f st a <+: as.foldl f (f st a) := foldl_prefix_trans hpre as (f st a)
    have hle1 : st.length ≤ (f st a).length := hp1.length_le
    have hle2 : (f st a).length ≤ (as.foldl f (f st a)).length := hp2.length_le
    have ha_len : st.length = (f st a).length := by omega
    have ha_eq : f st a = st := (hp1.eq_of_length ha_len).symm
    rw [ha_eq] at hlen
    rcases List.mem_cons.1 ht with rfl | hmem
    · exact ha_eq
    · exact foldl_prefix_eq_self hpre as st hlen t hmem

theorem iterate_prefix_fixed {α : Type*} {f : List α → List α}
    (hpre : ∀ l, l <+: f l) (B : ℕ) (st0 : List α)
    (hbd : ∀ i ≤ B + 1, (f^[i] st0).length ≤ B) :
    (f (f^[B] st0)).length = (f^[B] st0).length := by
  by_contra hne
  have hstep_lt : ∀ i, i ≤ B → (f (f^[i] st0)).length ≠ (f^[i] st0).length →
      (f^[i] st0).length < (f^[i + 1] st0).length := by
    intro i _ hnei
    have hle : (f^[i] st0).length ≤ (f^[i + 1] st0).length := by
      simpa only [Function.iterate_succ_apply'] using (hpre (f^[i] st0)).length_le
    rw [Function.iterate_succ_apply'] at hle ⊢
    omega
  have hmono : ∀ i, (f (f^[i] st0)).length = (f^[i] st0).length →
      ∀ j ≥ i, (f^[j] st0).length = (f^[i] st0).length ∧ f^[j] st0 = f^[i] st0 := by
    intro i hi j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ k hk ih =>
      rw [Function.iterate_succ_apply', ih.2]
      have hfix : f (f^[i] st0) = f^[i] st0 := ((hpre (f^[i] st0)).eq_of_length hi.symm).symm
      rw [hfix]
      exact ⟨rfl, rfl⟩
  have hall_strict : ∀ i ≤ B, (f^[i] st0).length < (f^[i + 1] st0).length := by
    intro i hi
    apply hstep_lt i hi
    intro heq
    obtain ⟨h1, h2⟩ := hmono i heq B hi
    have h3 := (hmono i heq (B + 1) (Nat.le_succ_of_le hi)).1
    rw [Function.iterate_succ_apply', ← h2] at h3
    exact hne h3
  have hgrow : ∀ i ≤ B + 1, i ≤ (f^[i] st0).length := by
    intro i hi
    induction i with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have := hall_strict j (by omega)
      have := ih (by omega)
      omega
  have hcontra := hgrow (B + 1) le_rfl
  have hB := hbd (B + 1) le_rfl
  omega

theorem length_le_prod_of_nodup_key2 {α : Type*} (key : α → ℕ × ℕ) (b1 b2 : ℕ) (l : List α)
    (hnd : (l.map key).Nodup) (hbd : ∀ x ∈ l, (key x).1 < b1 ∧ (key x).2 < b2) :
    l.length ≤ b1 * b2 := by
  let f : Fin l.length → Fin b1 × Fin b2 := fun i =>
    have h := hbd l[i.1] (List.getElem_mem i.isLt)
    (⟨(key l[i.1]).1, h.1⟩, ⟨(key l[i.1]).2, h.2⟩)
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 : (key l[i.1]).1 = (key l[j.1]).1 := congrArg (fun p => p.1.1) hij
    have h2 : (key l[i.1]).2 = (key l[j.1]).2 := congrArg (fun p => p.2.1) hij
    have hk : key l[i.1] = key l[j.1] := Prod.ext h1 h2
    have hm : (l.map key)[i.1]'(by simp) = (l.map key)[j.1]'(by simp) := by
      simpa using hk
    have hidx := (List.nodup_iff_injective_getElem.1 hnd)
      (a₁ := ⟨i.1, by simp⟩) (a₂ := ⟨j.1, by simp⟩) hm
    exact Fin.ext (Fin.mk.inj hidx)
  simpa using Fintype.card_le_of_injective f hinj

theorem length_le_prod_of_nodup_key6 {α : Type*}
    (key : α → (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (bi bw0 bw1 : ℕ) (l : List α)
    (hnd : (l.map key).Nodup)
    (hbd : ∀ x ∈ l, (key x).1.1 < bi ∧ (key x).1.2 < bi ∧
      (key x).2.1.1 < bw0 ∧ (key x).2.1.2 < bw1 ∧
      (key x).2.2.1 < bw0 ∧ (key x).2.2.2 < bw1) :
    l.length ≤ (bi * bi) * ((bw0 * bw1) * (bw0 * bw1)) := by
  let T := (Fin bi × Fin bi) × ((Fin bw0 × Fin bw1) × (Fin bw0 × Fin bw1))
  let f : Fin l.length → T := fun idx =>
    have h := hbd l[idx.1] (List.getElem_mem idx.isLt)
    ((⟨(key l[idx.1]).1.1, h.1⟩, ⟨(key l[idx.1]).1.2, h.2.1⟩),
     ((⟨(key l[idx.1]).2.1.1, h.2.2.1⟩, ⟨(key l[idx.1]).2.1.2, h.2.2.2.1⟩),
      (⟨(key l[idx.1]).2.2.1, h.2.2.2.2.1⟩, ⟨(key l[idx.1]).2.2.2, h.2.2.2.2.2⟩)))
  have hinj : Function.Injective f := by
    intro i j hij
    have hk : key l[i.1] = key l[j.1] := by
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
      · exact congrArg (fun t => t.1.1.1) hij
      · exact congrArg (fun t => t.1.2.1) hij
      · exact congrArg (fun t => t.2.1.1.1) hij
      · exact congrArg (fun t => t.2.1.2.1) hij
      · exact congrArg (fun t => t.2.2.1.1) hij
      · exact congrArg (fun t => t.2.2.2.1) hij
    have hm : (l.map key)[i.1]'(by simp) = (l.map key)[j.1]'(by simp) := by
      simpa using hk
    have hidx := (List.nodup_iff_injective_getElem.1 hnd)
      (a₁ := ⟨i.1, by simp⟩) (a₂ := ⟨j.1, by simp⟩) hm
    exact Fin.ext (Fin.mk.inj hidx)
  simpa [T, Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hinj

theorem posConstraints_eq (A B : RelStructure) :
    posConstraints A B =
      (A.rels.zip B.rels).flatMap fun q =>
        if 0 < q.1.1 then
          let Q := dedupTuples q.2.2
          q.1.2.map fun t => (t, Q)
        else [] := rfl

theorem bdN_eq (par : BDParams) : bdN par = par.2.2.1 + par.2.2.2.length := rfl

theorem domSize_eq (par : BDParams) (k : ℕ) :
    domSize par k =
      if k < par.2.2.1 then par.1 else (par.2.2.2.getD (k - par.2.2.1) []).length := rfl

theorem validBD_eq (par : BDParams) :
    validBD par = (decide (0 < par.1) && par.2.2.2.all fun Q => !Q.isEmpty) := rfl

theorem binConstraints_eq (A B : RelStructure) :
    binConstraints A B =
      (posConstraints A B).zipIdx.flatMap fun cq =>
        cq.1.1.zipIdx.map fun vp =>
          (A.card + cq.2,
            (vp.1, cq.1.2.zipIdx.map fun qidx => (qidx.2, qidx.1.getD vp.2 0))) := rfl

theorem mBase_eq (d : ℕ) (tbl : List ℕ) (a b c : ℕ) :
    mBase d tbl a b c = (tbl.getD (a + d * (b + d * c)) 0) % d := rfl

theorem mTuple_eq (d : ℕ) (tbl t1 t2 t3 : List ℕ) :
    mTuple d tbl t1 t2 t3 = ((t1.zip t2).zip t3).map fun x => mBase d tbl x.1.1 x.1.2 x.2 := rfl

theorem mCoord_eq (par : BDParams) (k a b c : ℕ) :
    mCoord par k a b c =
      if k < par.2.2.1 then mBase par.1 par.2.1 a b c
      else
        let Q := par.2.2.2.getD (k - par.2.2.1) []
        let idx := Q.idxOf (mTuple par.1 par.2.1 (Q.getD a []) (Q.getD b []) (Q.getD c []))
        if idx < Q.length then idx else 0 := rfl

theorem mVec_eq (par : BDParams) (u v w : List ℕ) :
    mVec par u v w =
      ((u.zip v).zip w).zipIdx.map fun x => mCoord par x.2 x.1.1.1 x.1.1.2 x.1.2 := rfl

theorem initR_eq (par : BDParams) :
    initR par =
      let N := bdN par
      let zeros := List.replicate N 0
      zeros :: (domSizes par).zipIdx.flatMap fun p =>
        (List.range p.1).tail.map fun a =>
          (List.range N).map fun k => if k == p.2 then a else 0 := rfl

theorem bdSize_eq (par : BDParams) : bdSize par = (encBD par).length := rfl

theorem allTriples_eq {α : Type*} (l : List α) :
    allTriples l = l.flatMap fun a => l.flatMap fun b => l.map fun c => (a, (b, c)) := rfl

end Papers.lipics_icalp_2026_169
