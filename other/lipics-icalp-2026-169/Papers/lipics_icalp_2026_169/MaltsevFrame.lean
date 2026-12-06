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

public import Papers.lipics_icalp_2026_169.MaltsevOps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Tactic.EncLen

/-!
# Projected Closure Subroutines and Core Solver Loop for Maltsev CSP

This module builds on `MaltsevOps` to define the Bulatov–Dalmau projected closure subroutines:
- `findOne`: 2-coordinate closure on `(w0, w1)` to witness constraint satisfiability;
- `findForkAt`: 6-coordinate pair closure on `buildGi i R` to witness compact-representation
  fork pairs at coordinate `i`;
- `nextStep`, `initRSafe`, `solveMaltsevCore`: the main polynomial-time compact-representation loop;
- Algebraic closure & subalgebra coverage specifications for `close2`, `close6`, `findOne`,
  and `findForkAt`.
-/

@[expose] public section

namespace Papers.lipics_icalp_2026_169

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Subalgebra Closure Predicates -/

/-- Vectors generated from `G` under componentwise `mVec par`. -/
inductive InSubalg (par : BDParams) (G : List (List ℕ)) : List ℕ → Prop
  | base {u} : u ∈ G → InSubalg par G u
  | step {a b c} : InSubalg par G a → InSubalg par G b → InSubalg par G c →
      InSubalg par G (mVec par a b c)

/-- Pairs of vectors generated from `G` under componentwise `mVec par`. -/
inductive InSubalgPair (par : BDParams) (G : List (List ℕ × List ℕ)) : List ℕ × List ℕ → Prop
  | base {uv} : uv ∈ G → InSubalgPair par G uv
  | step {a b c} : InSubalgPair par G a → InSubalgPair par G b → InSubalgPair par G c →
      InSubalgPair par G (mVec par a.1 b.1 c.1, mVec par a.2 b.2 c.2)

private theorem mVec_getD {par : BDParams} (hv : validBD par = true) {u v w : List ℕ}
    (hu : ValidVec par u) (hv1 : ValidVec par v) (hw : ValidVec par w) (k : ℕ) :
    (mVec par u v w).getD k 0 = mCoord par k (u.getD k 0) (v.getD k 0) (w.getD k 0) := by
  have hmLen : (mVec par u v w).length = bdN par := (validVec_mVec hv hu hv1 hw).1
  by_cases hk : k < bdN par
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmLen ▸ hk), Option.getD_some,
      mVec_getElem hu.1 hv1.1 hw.1 hk,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hu.1 ▸ hk), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hv1.1 ▸ hk), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hw.1 ▸ hk), Option.getD_some]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    have hkn : ¬ k < par.2.2.1 := fun hc => hk (lt_of_lt_of_le hc (by simp [bdN_eq]))
    have hnone : par.2.2.2[k - par.2.2.1]? = none :=
      List.getElem?_eq_none (by simp [bdN_eq] at hk; omega)
    rw [mCoord_eq]
    simp [hkn, List.getD_eq_getElem?_getD, hnone]

private theorem mCoord_bd_le {par : BDParams} (a b c k : ℕ) :
    mCoord par k a b c ≤ max (par.2.1.getD (a + par.1 * (b + par.1 * c)) 0)
      (par.2.2.2.getD (k - par.2.2.1) []).length := by
  simp only [mCoord_eq]
  split_ifs with hk hidx
  · exact le_max_of_le_left (Nat.mod_le _ _)
  · exact le_max_of_le_right hidx.le
  · exact Nat.zero_le _

private theorem mCoord_enc_le {par : BDParams} (k a b c : ℕ) :
    mCoord par k a b c ≤ bdSize par := by
  have h1 : par.2.1.getD (a + par.1 * (b + par.1 * c)) 0 ≤ bdSize par := by
    by_cases hlt : a + par.1 * (b + par.1 * c) < par.2.1.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      have he1 := SizedListEncoding.length_elem_le
        (encA := encUnary) (encL := encList encUnary) par.2.1 _ (List.getElem_mem hlt)
      simp only [encUnary_apply, List.length_replicate] at he1
      simp only [bdSize_eq, length_encPair] at *
      omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  have h2 : (par.2.2.2.getD (k - par.2.2.1) []).length ≤ bdSize par := by
    by_cases hlt : k - par.2.2.1 < par.2.2.2.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      have he1 := length_le_length_encList (encList encUnary) par.2.2.2[k - par.2.2.1]
      have he2 := SizedListEncoding.length_elem_le
        (encA := encList (encList encUnary))
        (encL := encList (encList (encList encUnary)))
        par.2.2.2 _ (List.getElem_mem hlt)
      simp only [bdSize_eq, length_encPair] at *
      omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  exact (mCoord_bd_le a b c k).trans (max_le h1 h2)

/-! ### Subroutine 1: `findOne` (2-coordinate projection closure) -/

/-- 2-coordinate projection key `(r[w0], r[w1])`. -/
def key2 (w0 w1 : ℕ) (r : List ℕ) : ℕ × ℕ :=
  (r.getD w0 0, r.getD w1 0)

/-- Deduplicate `R` onto `(w0, w1)`. -/
def init2 (w0 w1 : ℕ) (R : List (List ℕ)) : List (List ℕ) :=
  R.eraseDupsBy fun a b => decide (key2 w0 w1 a = key2 w0 w1 b)

@[fun_prop]
theorem computableInPolyTime_init2 :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => init2 p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encList encUnary)))
      (encList (encList encUnary)) := by
  unfold init2 key2
  let encI := encPair (encPair encUnary encUnary) (encList (encList encUnary))
  let encCmp := encPair (encPair encI (encList encUnary)) (encList encUnary)
  refine eraseDupsByWithInput (snd _ _) ?_
  have ha0 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × List ℕ => p.1.2.getD p.1.1.1.1 0)
      encCmp encUnary := listGetDWithInput (by fun_prop) (by fun_prop) 0
  have ha1 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × List ℕ => p.1.2.getD p.1.1.1.2 0)
      encCmp encUnary := listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hb0 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × List ℕ => p.2.getD p.1.1.1.1 0)
      encCmp encUnary := listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hb1 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × List ℕ => p.2.getD p.1.1.1.2 0)
      encCmp encUnary := listGetDWithInput (by fun_prop) (by fun_prop) 0
  exact decide_eq' (ha0.prod ha1) (hb0.prod hb1)

/-- Single triple-addition step for 2-coordinate closure. -/
def close2Add (par : BDParams) (w0 w1 : ℕ) (acc : List (List ℕ))
    (t : List ℕ × (List ℕ × List ℕ)) : List (List ℕ) :=
  let a := t.1; let b := t.2.1; let c := t.2.2
  let nw0 := mCoord par w0 (a.getD w0 0) (b.getD w0 0) (c.getD w0 0)
  let nw1 := mCoord par w1 (a.getD w1 0) (b.getD w1 0) (c.getD w1 0)
  if acc.any (fun x => (x.getD w0 0 == nw0) && (x.getD w1 0 == nw1)) then acc
  else acc ++ [mVec par a b c]

/-- Input type alias for `computableInPolyTime_close2Add`. -/
abbrev Close2In := ((BDParams × (ℕ × ℕ)) × List (List ℕ)) × (List ℕ × (List ℕ × List ℕ))

/-- Encoding for `Close2In`. -/
abbrev encClose2In : Close2In ↪ List Bool :=
  encPair (encPair (encPair encBD (encPair encUnary encUnary)) (encList (encList encUnary)))
    (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary)))

@[fun_prop]
theorem computableInPolyTime_close2Add :
    ComputableInPolyTime
      (fun p : Close2In => close2Add p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      encClose2In (encList (encList encUnary)) := by
  unfold close2Add
  have hpar : ComputableInPolyTime (fun p : Close2In => p.1.1.1) encClose2In encBD := by fun_prop
  have hw0 : ComputableInPolyTime (fun p : Close2In => p.1.1.2.1) encClose2In encUnary := by
    fun_prop
  have hw1 : ComputableInPolyTime (fun p : Close2In => p.1.1.2.2) encClose2In encUnary := by
    fun_prop
  have haL : ComputableInPolyTime (fun p : Close2In => p.2.1) encClose2In (encList encUnary) := by
    fun_prop
  have hbL : ComputableInPolyTime (fun p : Close2In => p.2.2.1) encClose2In (encList encUnary) := by
    fun_prop
  have hcL : ComputableInPolyTime (fun p : Close2In => p.2.2.2) encClose2In (encList encUnary) := by
    fun_prop
  have hacc : ComputableInPolyTime (fun p : Close2In => p.1.2)
      encClose2In (encList (encList encUnary)) := by fun_prop
  have hnw0 : ComputableInPolyTime
      (fun p : Close2In => mCoord p.1.1.1 p.1.1.2.1
          (p.2.1.getD p.1.1.2.1 0) (p.2.2.1.getD p.1.1.2.1 0) (p.2.2.2.getD p.1.1.2.1 0))
      encClose2In encUnary :=
    computableInPolyTime_mCoord.comp (hpar.prod (hw0.prod
      ((listGetDWithInput haL hw0 0).prod
        ((listGetDWithInput hbL hw0 0).prod (listGetDWithInput hcL hw0 0)))))
  have hnw1 : ComputableInPolyTime
      (fun p : Close2In => mCoord p.1.1.1 p.1.1.2.2
          (p.2.1.getD p.1.1.2.2 0) (p.2.2.1.getD p.1.1.2.2 0) (p.2.2.2.getD p.1.1.2.2 0))
      encClose2In encUnary :=
    computableInPolyTime_mCoord.comp (hpar.prod (hw1.prod
      ((listGetDWithInput haL hw1 0).prod
        ((listGetDWithInput hbL hw1 0).prod (listGetDWithInput hcL hw1 0)))))
  have hcond : ComputableInPolyTime
      (fun p : Close2In =>
        p.1.2.any fun x =>
          (x.getD p.1.1.2.1 0 == mCoord p.1.1.1 p.1.1.2.1
            (p.2.1.getD p.1.1.2.1 0) (p.2.2.1.getD p.1.1.2.1 0) (p.2.2.2.getD p.1.1.2.1 0)) &&
          (x.getD p.1.1.2.2 0 == mCoord p.1.1.1 p.1.1.2.2
            (p.2.1.getD p.1.1.2.2 0) (p.2.2.1.getD p.1.1.2.2 0) (p.2.2.2.getD p.1.1.2.2 0)))
      encClose2In encBool := by
    refine anyWithInput hacc ?_
    have hx : ComputableInPolyTime
        (fun w : Close2In × List ℕ => w.2)
        (encPair encClose2In (encList encUnary)) (encList encUnary) := by fun_prop
    have hx0 := listGetDWithInput hx (hw0.comp (fst _ _)) 0
    have hx1 := listGetDWithInput hx (hw1.comp (fst _ _)) 0
    exact bool_and' (unary_beq hx0 (hnw0.comp (fst _ _)))
      (unary_beq hx1 (hnw1.comp (fst _ _)))
  have ht : ComputableInPolyTime
      (fun p : Close2In => (p.2.1, (p.2.2.1, p.2.2.2)))
      encClose2In (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary))) := by
    fun_prop
  have hmv : ComputableInPolyTime
      (fun p : Close2In => mVec p.1.1.1 p.2.1 p.2.2.1 p.2.2.2)
      encClose2In (encList encUnary) :=
    computableInPolyTime_mVec.comp (hpar.prod ht)
  have happ : ComputableInPolyTime
      (fun p : Close2In => p.1.2 ++ [mVec p.1.1.1 p.2.1 p.2.2.1 p.2.2.2])
      encClose2In (encList (encList encUnary)) :=
    (listAppend (encList encUnary)).comp
      (hacc.prod ((cons (encList encUnary)).comp (hmv.prod (const []))))
  exact ite' hcond hacc happ

/-- One closure pass over `allTriples st`. -/
def close2Step (par : BDParams) (w0 w1 : ℕ) (st : List (List ℕ)) : List (List ℕ) :=
  (allTriples st).foldl (close2Add par w0 w1) st

/-- Bounded iteration count `domBound par w0 * domBound par w1`. -/
def k2Count (par : BDParams) (w0 w1 : ℕ) : ℕ :=
  domBound par w0 * domBound par w1

/-- Closed 2-projection table for `(w0, w1)` starting from `R`. -/
def close2 (par : BDParams) (w0 w1 : ℕ) (R : List (List ℕ)) : List (List ℕ) :=
  let Rf := if validBD par then R.filter (validVecBool par) else []
  (close2Step par w0 w1)^[k2Count par w0 w1] (init2 w0 w1 Rf)

/-- Close `R` on `(w0, w1)` and return an element satisfying `E` if one exists. -/
def findOne (par : BDParams) (w0 w1 : ℕ) (E : List (ℕ × ℕ)) (R : List (List ℕ)) :
    Option (List ℕ) :=
  (close2 par w0 w1 R).find? fun r => E.contains (r.getD w0 0, r.getD w1 0)

theorem close2Add_prefix (par : BDParams) (w0 w1 : ℕ) (acc t) :
    acc <+: close2Add par w0 w1 acc t := by
  dsimp only [close2Add]
  split_ifs
  · exact List.prefix_rfl
  · exact List.prefix_append _ _

theorem close2Step_prefix (par : BDParams) (w0 w1 : ℕ) (st : List (List ℕ)) :
    st <+: close2Step par w0 w1 st := by
  unfold close2Step
  have hpre : ∀ (ts : List (List ℕ × (List ℕ × List ℕ))) (acc : List (List ℕ)),
      acc <+: ts.foldl (close2Add par w0 w1) acc := by
    intro ts acc
    induction ts generalizing acc with
    | nil => exact List.prefix_rfl
    | cons t ts ih => exact (close2Add_prefix par w0 w1 acc t).trans (ih _)
  exact hpre _ _

private theorem close2Add_inv {par : BDParams} (hv : validBD par = true) (w0 w1 : ℕ)
    {G : List (List ℕ)} {acc : List (List ℕ)} {t : List ℕ × (List ℕ × List ℕ)}
    (haccV : ∀ x ∈ acc, ValidVec par x ∧ InSubalg par G x)
    (haccNd : (acc.map (key2 w0 w1)).Nodup)
    (htV : (ValidVec par t.1 ∧ InSubalg par G t.1) ∧
      (ValidVec par t.2.1 ∧ InSubalg par G t.2.1) ∧
      (ValidVec par t.2.2 ∧ InSubalg par G t.2.2)) :
    (∀ x ∈ close2Add par w0 w1 acc t, ValidVec par x ∧ InSubalg par G x) ∧
      ((close2Add par w0 w1 acc t).map (key2 w0 w1)).Nodup := by
  dsimp only [close2Add]
  split_ifs with hcond
  · exact ⟨haccV, haccNd⟩
  · refine ⟨fun x hx => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact haccV x hx
      · exact ⟨validVec_mVec hv htV.1.1 htV.2.1.1 htV.2.2.1,
          InSubalg.step htV.1.2 htV.2.1.2 htV.2.2.2⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨haccNd, List.nodup_singleton _, fun k hk b hmem => ?_⟩
      simp only [List.mem_map] at hk
      simp only [List.mem_singleton] at hmem
      obtain ⟨x, hx, hxk⟩ := hk
      subst hmem
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
      intro heq
      apply hcond
      refine ⟨x, hx, ?_⟩
      have hkx : x.getD w0 0 = (mVec par t.1 t.2.1 t.2.2).getD w0 0 ∧
          x.getD w1 0 = (mVec par t.1 t.2.1 t.2.2).getD w1 0 :=
        Prod.ext_iff.1 (hxk.trans heq)
      exact ⟨hkx.1.trans (mVec_getD hv htV.1.1 htV.2.1.1 htV.2.2.1 w0),
        hkx.2.trans (mVec_getD hv htV.1.1 htV.2.1.1 htV.2.2.1 w1)⟩

private theorem close2Step_inv {par : BDParams} (hv : validBD par = true) (w0 w1 : ℕ)
    {G : List (List ℕ)} {st : List (List ℕ)}
    (hstV : ∀ x ∈ st, ValidVec par x ∧ InSubalg par G x)
    (hstNd : (st.map (key2 w0 w1)).Nodup) :
    (∀ x ∈ close2Step par w0 w1 st, ValidVec par x ∧ InSubalg par G x) ∧
      ((close2Step par w0 w1 st).map (key2 w0 w1)).Nodup ∧
      (close2Step par w0 w1 st).length ≤ k2Count par w0 w1 := by
  have hfold : ∀ (ts : List (List ℕ × (List ℕ × List ℕ))) (acc : List (List ℕ)),
      (∀ t ∈ ts, (ValidVec par t.1 ∧ InSubalg par G t.1) ∧
        (ValidVec par t.2.1 ∧ InSubalg par G t.2.1) ∧
        (ValidVec par t.2.2 ∧ InSubalg par G t.2.2)) →
      (∀ x ∈ acc, ValidVec par x ∧ InSubalg par G x) →
      (acc.map (key2 w0 w1)).Nodup →
      (∀ x ∈ ts.foldl (close2Add par w0 w1) acc, ValidVec par x ∧ InSubalg par G x) ∧
        ((ts.foldl (close2Add par w0 w1) acc).map (key2 w0 w1)).Nodup := by
    intro ts acc hts haccV haccNd
    induction ts generalizing acc with
    | nil => exact ⟨haccV, haccNd⟩
    | cons t ts ih =>
      obtain ⟨h1, h2⟩ := close2Add_inv hv w0 w1 haccV haccNd (hts t List.mem_cons_self)
      exact ih _ (fun u hu => hts u (List.mem_cons_of_mem _ hu)) h1 h2
  have hts : ∀ t ∈ allTriples st, (ValidVec par t.1 ∧ InSubalg par G t.1) ∧
      (ValidVec par t.2.1 ∧ InSubalg par G t.2.1) ∧
      (ValidVec par t.2.2 ∧ InSubalg par G t.2.2) := by
    intro t ht
    rw [mem_allTriples] at ht
    exact ⟨hstV _ ht.1, hstV _ ht.2.1, hstV _ ht.2.2⟩
  obtain ⟨hV, hNd⟩ := hfold (allTriples st) st hts hstV hstNd
  refine ⟨hV, hNd, ?_⟩
  exact length_le_prod_of_nodup_key2 (key2 w0 w1) (domBound par w0) (domBound par w1)
    (close2Step par w0 w1 st) hNd
    (fun x hx => ⟨(hV x hx).1.getD_lt w0, (hV x hx).1.getD_lt w1⟩)

@[fun_prop]
theorem computableInPolyTime_close2Step :
    ComputableInPolyTime
      (fun p : (BDParams × (ℕ × ℕ)) × List (List ℕ) => close2Step p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encBD (encPair encUnary encUnary)) (encList (encList encUnary)))
      (encList (encList encUnary)) := by
  unfold close2Step
  let encP := encPair encBD (encPair encUnary encUnary)
  let encS := encList (encList encUnary)
  let encIn := encPair encP encS
  have hlist : ComputableInPolyTime
      (fun p : (BDParams × (ℕ × ℕ)) × List (List ℕ) => allTriples p.2)
      encIn
      (encList (encPair (encList encUnary)
        (encPair (encList encUnary) (encList encUnary)))) :=
    (computableInPolyTime_allTriples (encList encUnary)).comp (snd _ _)
  refine foldlWith_of_bounded_growth (par := Prod.fst) (list := fun p => allTriples p.2)
    (init := Prod.snd) (step := fun q acc t => close2Add q.1 q.2.1 q.2.2 acc t)
    (fst _ _) hlist (snd _ _) computableInPolyTime_close2Add
    (growth := fun p => 2 * ((encList (encList encUnary) p.2).length * (2 * bdSize p.1.1 + 1)) + 10)
    ?_ ?_
  · have hpar : ComputableInPolyTime (fun p : (BDParams × (ℕ × ℕ)) × List (List ℕ) => p.1.1)
        encIn encBD := by fun_prop
    have hszP : PolyBounded (encIn · |>.length)
        (fun p : (BDParams × (ℕ × ℕ)) × List (List ℕ) => bdSize p.1.1) := by
      have hsz : ComputableInPolyTime (fun p : (BDParams × (ℕ × ℕ)) × List (List ℕ) => bdSize p.1.1)
          encIn encUnary := by
        simp only [bdSize_eq]; exact (encoding_length encBD).comp hpar
      simpa only [encUnary_apply, List.length_replicate] using hsz.polyBounded_length
    have hslP : PolyBounded (encIn · |>.length)
        (fun p : (BDParams × (ℕ × ℕ)) × List (List ℕ) =>
          (encList (encList encUnary) p.2).length) := by
      have hsl : ComputableInPolyTime
          (fun p : (BDParams × (ℕ × ℕ)) × List (List ℕ) => (encList (encList encUnary) p.2).length)
          encIn encUnary :=
        (encoding_length encS).comp (snd _ _)
      simpa only [encUnary_apply, List.length_replicate] using hsl.polyBounded_length
    exact (PolyBounded.const 2 |>.mul
      (hslP.mul ((PolyBounded.const 2 |>.mul hszP).add (PolyBounded.const 1)))).add
      (PolyBounded.const 10)
  · intro p acc t ht
    dsimp only [close2Add]
    split_ifs
    · exact Nat.le_add_right _ _
    · dsimp only [encS]
      rw [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
        length_frame]
      rw [mem_allTriples] at ht
      have hlen_a : (encList encUnary t.1).length ≤ (encList (encList encUnary) p.2).length :=
        SizedListEncoding.length_elem_le _ _ ht.1
      have hmv_len : (mVec p.1.1 t.1 t.2.1 t.2.2).length ≤ t.1.length := by simp [mVec_eq]
      have ht1_len : t.1.length ≤ (encList encUnary t.1).length := length_le_length_encList _ _
      have hcoord : ∀ x ∈ mVec p.1.1 t.1 t.2.1 t.2.2, (encUnary x).length ≤ bdSize p.1.1 := by
        intro x hx
        simp only [mVec_eq, List.mem_map, List.mem_zipIdx_iff_getElem?] at hx
        obtain ⟨⟨⟨⟨a, b⟩, c⟩, k⟩, _, rfl⟩ := hx
        simpa using mCoord_enc_le k a b c
      have henc_mv : (encList encUnary (mVec p.1.1 t.1 t.2.1 t.2.2)).length ≤
          (mVec p.1.1 t.1 t.2.1 t.2.2).length * (2 * bdSize p.1.1 + 1) :=
        length_encList_le encUnary _ hcoord
      have hmul_le : (mVec p.1.1 t.1 t.2.1 t.2.2).length * (2 * bdSize p.1.1 + 1) ≤
          (encList (encList encUnary) p.2).length * (2 * bdSize p.1.1 + 1) :=
        Nat.mul_le_mul_right _ (hmv_len.trans (ht1_len.trans hlen_a))
      omega

@[fun_prop]
theorem computableInPolyTime_findOne :
    ComputableInPolyTime
      (fun p : BDParams × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        findOne p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2)
      (encPair encBD (encPair encBin (encList (encList encUnary))))
      (encOption (encList encUnary)) := by
  unfold findOne close2
  have hpar : ComputableInPolyTime
      (fun p : BDParams × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) => p.1)
      (encPair encBD (encPair encBin (encList (encList encUnary)))) encBD := by fun_prop
  have hw0 : ComputableInPolyTime
      (fun p : BDParams × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) => p.2.1.1)
      (encPair encBD (encPair encBin (encList (encList encUnary)))) encUnary := by fun_prop
  have hw1 : ComputableInPolyTime
      (fun p : BDParams × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) => p.2.1.2.1)
      (encPair encBD (encPair encBin (encList (encList encUnary)))) encUnary := by fun_prop
  have hR : ComputableInPolyTime
      (fun p : BDParams × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) => p.2.2)
      (encPair encBD (encPair encBin (encList (encList encUnary))))
      (encList (encList encUnary)) := by fun_prop
  have hRf : ComputableInPolyTime
      (fun p : BDParams × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        if validBD p.1 then p.2.2.filter (validVecBool p.1) else [])
      (encPair encBD (encPair encBin (encList (encList encUnary))))
      (encList (encList encUnary)) := by
    refine ite' (computableInPolyTime_validBD.comp hpar) ?_ (const [])
    refine filterWithInput hR ?_
    exact computableInPolyTime_validVecBool.comp ((hpar.comp (fst _ _)).prod (snd _ _))
  have hk2 : ComputableInPolyTime
      (fun p : BDParams × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        k2Count p.1 p.2.1.1 p.2.1.2.1)
      (encPair encBD (encPair encBin (encList (encList encUnary)))) encUnary := by
    unfold k2Count
    exact unary_mul' (computableInPolyTime_domBound.comp (hpar.prod hw0))
      (computableInPolyTime_domBound.comp (hpar.prod hw1))
  have hszP : PolyBounded
      (fun x : BDParams × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        (encPair encBD (encPair encBin (encList (encList encUnary))) x).length)
      (fun x => bdSize x.1) := by
    have hsz : ComputableInPolyTime
        (fun x : BDParams × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) => bdSize x.1)
        (encPair encBD (encPair encBin (encList (encList encUnary)))) encUnary := by
      simp only [bdSize_eq]; exact (encoding_length encBD).comp hpar
    simpa only [encUnary_apply, List.length_replicate] using hsz.polyBounded_length
  have hpar3 : ComputableInPolyTime
      (fun p : BDParams × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        (p.1, (p.2.1.1, p.2.1.2.1)))
      (encPair encBD (encPair encBin (encList (encList encUnary))))
      (encPair encBD (encPair encUnary encUnary)) :=
    hpar.prod (hw0.prod hw1)
  have hinit2 : ComputableInPolyTime
      (fun p : BDParams × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        init2 p.2.1.1 p.2.1.2.1
          (if validBD p.1 then p.2.2.filter (validVecBool p.1) else []))
      (encPair encBD (encPair encBin (encList (encList encUnary))))
      (encList (encList encUnary)) :=
    computableInPolyTime_init2.comp ((hw0.prod hw1).prod hRf)
  have hst : ComputableInPolyTime
      (fun p : BDParams × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        (close2Step p.1 p.2.1.1 p.2.1.2.1)^[k2Count p.1 p.2.1.1 p.2.1.2.1]
          (init2 p.2.1.1 p.2.1.2.1 (if validBD p.1 then p.2.2.filter (validVecBool p.1) else [])))
      (encPair encBD (encPair encBin (encList (encList encUnary))))
      (encList (encList encUnary)) := by
    refine (iterateWith_spec
      (encIn := encPair encBD (encPair encBin (encList (encList encUnary))))
      (encState := encList (encList encUnary))
      (encPar := encPair encBD (encPair encUnary encUnary))
      (par := fun p => (p.1, (p.2.1.1, p.2.1.2.1)))
      (count := fun p => k2Count p.1 p.2.1.1 p.2.1.2.1)
      (init := fun p => init2 p.2.1.1 p.2.1.2.1
        (if validBD p.1 then p.2.2.filter (validVecBool p.1) else []))
      (step := fun q st => close2Step q.1 q.2.1 q.2.2 st)
      hpar3 hk2 hinit2
      (by simpa only using computableInPolyTime_close2Step)
      (invariant := fun x _ st =>
        (validBD x.1 = false → st = []) ∧
        (validBD x.1 = true → (∀ r ∈ st, ValidVec x.1 r) ∧
          (st.map (key2 x.2.1.1 x.2.1.2.1)).Nodup ∧
          st.length ≤ domBound x.1 x.2.1.1 * domBound x.1 x.2.1.2.1))
      (hbase := fun x => by
        by_cases hv : validBD x.1 = true
        · refine ⟨fun h => absurd (hv ▸ h) (by decide), fun _ => ?_⟩
          have hsub : (init2 x.2.1.1 x.2.1.2.1 (x.2.2.filter (validVecBool x.1))).Sublist
              (x.2.2.filter (validVecBool x.1)) := List.eraseDupsBy_sublist _
          have hV : ∀ r ∈ init2 x.2.1.1 x.2.1.2.1 (x.2.2.filter (validVecBool x.1)),
              ValidVec x.1 r := fun r hr =>
            (validVecBool_eq_true_iff x.1 r).1 (List.mem_filter.1 (hsub.subset hr)).2
          have hNd : ((init2 x.2.1.1 x.2.1.2.1 (x.2.2.filter (validVecBool x.1))).map
              (key2 x.2.1.1 x.2.1.2.1)).Nodup :=
            List.nodup_map_eraseDupsBy (key2 x.2.1.1 x.2.1.2.1) _
          have hlen := length_le_prod_of_nodup_key2 (key2 x.2.1.1 x.2.1.2.1)
            (domBound x.1 x.2.1.1) (domBound x.1 x.2.1.2.1) _ hNd
            (fun r hr => ⟨(hV r hr).getD_lt _, (hV r hr).getD_lt _⟩)
          simpa [hv, init2] using ⟨hV, hNd, hlen⟩
        · have hfv : validBD x.1 = false := Bool.eq_false_iff.2 hv
          simp [hfv, init2])
      (hpreserve := fun x _ st _ hinv => by
        by_cases hv : validBD x.1 = true
        · refine ⟨fun h => absurd (hv ▸ h) (by decide), fun _ => ?_⟩
          obtain ⟨hV, hNd, _⟩ := hinv.2 hv
          have hV' : ∀ r ∈ st, ValidVec x.1 r ∧ InSubalg x.1 st r := fun r hr =>
            ⟨hV r hr, InSubalg.base hr⟩
          obtain ⟨hV1, hNd1, hlen1⟩ := close2Step_inv hv x.2.1.1 x.2.1.2.1 hV' hNd
          exact ⟨fun r hr => (hV1 r hr).1, hNd1, hlen1⟩
        · have hfv : validBD x.1 = false := Bool.eq_false_iff.2 hv
          rw [hinv.1 hfv]
          simp [hfv, close2Step, allTriples_eq])
      (size := fun x => (bdSize x.1 + 1) * (bdSize x.1 + 1) *
        (2 * (bdSize x.1 * (2 * bdSize x.1 + 1)) + 1) + 2)
      (hsize := by
        have h1 := hszP.add (PolyBounded.const 1)
        have h2 := h1.mul h1
        have hv := (PolyBounded.const 2 |>.mul
          (hszP.mul ((PolyBounded.const 2 |>.mul hszP).add (PolyBounded.const 1)))).add
          (PolyBounded.const 1)
        exact (h2.mul hv).add (PolyBounded.const 2))
      (hbound := fun x _ st _ hinv => by
        by_cases hv : validBD x.1 = true
        · obtain ⟨hV, _, hlen⟩ := hinv.2 hv
          have hb1 := domBound_le_bdSize x.1 x.2.1.1
          have hb2 := domBound_le_bdSize x.1 x.2.1.2.1
          have hsl : st.length ≤ (bdSize x.1 + 1) * (bdSize x.1 + 1) :=
            hlen.trans (Nat.mul_le_mul hb1 hb2)
          have henc := length_encList_le (encList encUnary) st (fun r hr =>
            validVec_enc_length_le (hV r hr))
          exact henc.trans (Nat.le_trans (Nat.mul_le_mul_right _ hsl) (Nat.le_add_right _ _))
        · have hfv : validBD x.1 = false := Bool.eq_false_iff.2 hv
          rw [hinv.1 hfv]
          simp)).1
  refine findWithInput hst ?_
  have hE : ComputableInPolyTime
      (fun w : (BDParams × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ))) × List ℕ =>
        w.1.2.1.2.2)
      (encPair (encPair encBD (encPair encBin (encList (encList encUnary)))) (encList encUnary))
      (encList (encPair encUnary encUnary)) := by fun_prop
  refine contains hE ?_
  have hvec := snd (encPair encBD (encPair encBin (encList (encList encUnary))))
    (encList encUnary)
  exact (listGetDWithInput hvec (hw0.comp (fst _ _)) 0).prod
    (listGetDWithInput hvec (hw1.comp (fst _ _)) 0)

theorem close2_spec {par : BDParams} (hv : validBD par = true) (w0 w1 : ℕ)
    {R : List (List ℕ)} (hRV : ∀ r ∈ R, ValidVec par r) :
    (∀ y ∈ close2 par w0 w1 R, ValidVec par y ∧ InSubalg par R y) ∧
    (∀ x, InSubalg par R x → ∃ y ∈ close2 par w0 w1 R, key2 w0 w1 y = key2 w0 w1 x) := by
  have hRf : (if validBD par then R.filter (validVecBool par) else []) = R := by
    simp only [hv, ↓reduceIte, List.filter_eq_self]
    exact fun r hr => (validVecBool_eq_true_iff par r).2 (hRV r hr)
  let st0 := init2 w0 w1 R
  have hsub0 : st0.Sublist R := List.eraseDupsBy_sublist R
  have h0 : (∀ y ∈ st0, ValidVec par y ∧ InSubalg par R y) ∧ (st0.map (key2 w0 w1)).Nodup :=
    ⟨fun y hy => ⟨hRV y (hsub0.subset hy), InSubalg.base (hsub0.subset hy)⟩,
     List.nodup_map_eraseDupsBy (key2 w0 w1) R⟩
  have htrace : ∀ i,
      (∀ y ∈ (close2Step par w0 w1)^[i] st0, ValidVec par y ∧ InSubalg par R y) ∧
      (((close2Step par w0 w1)^[i] st0).map (key2 w0 w1)).Nodup ∧
      ((close2Step par w0 w1)^[i] st0).length ≤ k2Count par w0 w1 := by
    intro i
    induction i with
    | zero =>
      refine ⟨h0.1, h0.2, ?_⟩
      exact length_le_prod_of_nodup_key2 (key2 w0 w1) (domBound par w0) (domBound par w1) st0
        h0.2 (fun x hx => ⟨(h0.1 x hx).1.getD_lt _, (h0.1 x hx).1.getD_lt _⟩)
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact close2Step_inv hv w0 w1 ih.1 ih.2.1
  have hc2 : close2 par w0 w1 R = (close2Step par w0 w1)^[k2Count par w0 w1] st0 := by
    simp [close2, hRf, st0]
  rw [hc2]
  have hfix : (close2Step par w0 w1 ((close2Step par w0 w1)^[k2Count par w0 w1] st0)).length =
      ((close2Step par w0 w1)^[k2Count par w0 w1] st0).length :=
    iterate_prefix_fixed (close2Step_prefix par w0 w1) (k2Count par w0 w1) st0
      (fun i _ => (htrace i).2.2)
  refine ⟨(htrace (k2Count par w0 w1)).1, fun x hx => ?_⟩
  let stF := (close2Step par w0 w1)^[k2Count par w0 w1] st0
  have hall_closed : ∀ a b c, a ∈ stF → b ∈ stF → c ∈ stF →
      ∃ y ∈ stF, key2 w0 w1 y = key2 w0 w1 (mVec par a b c) := by
    intro a b c ha hb hc
    have hstep := foldl_prefix_eq_self (close2Add_prefix par w0 w1) (allTriples stF) stF hfix
      (a, (b, c)) (mem_allTriples.2 ⟨ha, hb, hc⟩)
    dsimp only [close2Add] at hstep
    by_cases hcond : (stF.any fun x =>
        (x.getD w0 0 == mCoord par w0 (a.getD w0 0) (b.getD w0 0) (c.getD w0 0)) &&
        (x.getD w1 0 == mCoord par w1 (a.getD w1 0) (b.getD w1 0) (c.getD w1 0))) = true
    · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨y, hy, h0y, h1y⟩ := hcond
      have haV := ((htrace (k2Count par w0 w1)).1 a ha).1
      have hbV := ((htrace (k2Count par w0 w1)).1 b hb).1
      have hcV := ((htrace (k2Count par w0 w1)).1 c hc).1
      refine ⟨y, hy, Prod.ext ?_ ?_⟩
      · exact h0y.trans (mVec_getD hv haV hbV hcV w0).symm
      · exact h1y.trans (mVec_getD hv haV hbV hcV w1).symm
    · have hcondF : (stF.any fun x =>
          (x.getD w0 0 == mCoord par w0 (a.getD w0 0) (b.getD w0 0) (c.getD w0 0)) &&
          (x.getD w1 0 == mCoord par w1 (a.getD w1 0) (b.getD w1 0) (c.getD w1 0))) = false :=
        Bool.eq_false_iff.2 hcond
      have hlen := congrArg List.length hstep
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons,
        List.length_nil] at hlen
      omega
  have hbase_mem : ∀ u ∈ R, ∃ y ∈ stF, key2 w0 w1 y = key2 w0 w1 u := by
    intro u hu
    obtain ⟨y, hy, heq⟩ := List.exists_mem_eraseDupsBy (l := R)
      (r := fun a b => decide (key2 w0 w1 a = key2 w0 w1 b)) hu
    have hpre : st0 <+: stF := by
      have hiter : ∀ k, st0 <+: (close2Step par w0 w1)^[k] st0 := by
        intro k
        induction k with
        | zero => exact List.prefix_rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans (close2Step_prefix par w0 w1 _)
      exact hiter (k2Count par w0 w1)
    rcases heq with heq0 | heq'
    · rw [heq0]; exact ⟨y, hpre.subset hy, rfl⟩
    · simp only [decide_eq_true_eq] at heq'
      exact ⟨y, hpre.subset hy, heq'.symm⟩
  have hvalid_sub : ∀ {x}, InSubalg par R x → ValidVec par x := by
    intro x hx
    induction hx with
    | base hu => exact hRV _ hu
    | step _ _ _ iha ihb ihc => exact validVec_mVec hv iha ihb ihc
  induction hx with
  | base hu => exact hbase_mem _ hu
  | @step a b c ha hb hc iha ihb ihc =>
    obtain ⟨ya, hya, hka⟩ := iha
    obtain ⟨yb, hyb, hkb⟩ := ihb
    obtain ⟨yc, hyc, hkc⟩ := ihc
    obtain ⟨y, hy, hky⟩ := hall_closed ya yb yc hya hyb hyc
    have hyaV := ((htrace (k2Count par w0 w1)).1 ya hya).1
    have hybV := ((htrace (k2Count par w0 w1)).1 yb hyb).1
    have hycV := ((htrace (k2Count par w0 w1)).1 yc hyc).1
    have haV := hvalid_sub ha
    have hbV := hvalid_sub hb
    have hcV := hvalid_sub hc
    dsimp only [key2] at hka hkb hkc
    simp only [Prod.mk.injEq] at hka hkb hkc
    refine ⟨y, hy, hky.trans (Prod.ext ?_ ?_)⟩
    · dsimp only [key2]
      rw [mVec_getD hv hyaV hybV hycV w0, mVec_getD hv haV hbV hcV w0, hka.1, hkb.1, hkc.1]
    · dsimp only [key2]
      rw [mVec_getD hv hyaV hybV hycV w1, mVec_getD hv haV hbV hcV w1, hka.2, hkb.2, hkc.2]

theorem findOne_some_spec {par : BDParams} (hv : validBD par = true) {w0 w1 : ℕ}
    {E : List (ℕ × ℕ)} {R : List (List ℕ)} (hRV : ∀ r ∈ R, ValidVec par r) {y0 : List ℕ}
    (hs : findOne par w0 w1 E R = some y0) :
    ValidVec par y0 ∧ InSubalg par R y0 ∧ (y0.getD w0 0, y0.getD w1 0) ∈ E := by
  have hf := List.find?_eq_some_iff_append.1 hs
  have hmem : y0 ∈ close2 par w0 w1 R := List.mem_of_find?_eq_some hs
  obtain ⟨hV, hSub⟩ := (close2_spec hv w0 w1 hRV).1 y0 hmem
  exact ⟨hV, hSub, List.contains_iff_mem.1 hf.1⟩

theorem findOne_none_spec {par : BDParams} (hv : validBD par = true) {w0 w1 : ℕ}
    {E : List (ℕ × ℕ)} {R : List (List ℕ)} (hRV : ∀ r ∈ R, ValidVec par r)
    (hn : findOne par w0 w1 E R = none) :
    ∀ x, InSubalg par R x → (x.getD w0 0, x.getD w1 0) ∉ E := by
  intro x hx hmemE
  obtain ⟨y, hy, hkey⟩ := (close2_spec hv w0 w1 hRV).2 x hx
  have hnone := List.find?_eq_none.1 hn y hy
  have hcont : E.contains (y.getD w0 0, y.getD w1 0) = true := by
    rw [List.contains_iff_mem]
    have h0 := congrArg Prod.fst hkey
    have h1 := congrArg Prod.snd hkey
    dsimp only [key2] at h0 h1
    rwa [h0, h1]
  exact hnone hcont

/-! ### Subroutine 2: `findForkAt` (6-coordinate projection closure) -/

/-- Generate all pairs `(u, v) ∈ R × R` agreeing on the first `i` coordinates. -/
def buildGi (i : ℕ) (R : List (List ℕ)) : List (List ℕ × List ℕ) :=
  R.flatMap fun u => (R.filter fun v => decide (u.take i = v.take i)).map fun v => (u, v)

theorem mem_buildGi {i : ℕ} {R : List (List ℕ)} {uv : List ℕ × List ℕ} :
    uv ∈ buildGi i R ↔ uv.1 ∈ R ∧ uv.2 ∈ R ∧ uv.1.take i = uv.2.take i := by
  simp only [buildGi, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, heq⟩, rfl⟩; exact ⟨hu, hv, heq⟩
  · rintro ⟨hu, hv, heq⟩; exact ⟨uv.1, hu, uv.2, ⟨hv, heq⟩, rfl⟩

@[fun_prop]
theorem computableInPolyTime_buildGi :
    ComputableInPolyTime (fun p : ℕ × List (List ℕ) => buildGi p.1 p.2)
      (encPair encUnary (encList (encList encUnary)))
      (encList (encPair (encList encUnary) (encList encUnary))) := by
  unfold buildGi
  refine flatMapWithInput (snd _ _) ?_
  have hflt : ComputableInPolyTime
      (fun w : (ℕ × List (List ℕ)) × List ℕ =>
        w.1.2.filter fun v => decide (w.2.take w.1.1 = v.take w.1.1))
      (encPair (encPair encUnary (encList (encList encUnary))) (encList encUnary))
      (encList (encList encUnary)) := by
    refine filterWithInput (by fun_prop) ?_
    exact decide_eq'
      (listTakeWithInput (by fun_prop) (by fun_prop))
      (listTakeWithInput (by fun_prop) (by fun_prop))
  refine mapWithInput hflt ?_
  have hp : ComputableInPolyTime
      (fun w : ((ℕ × List (List ℕ)) × List ℕ) × List ℕ => (w.1.2, w.2))
      (encPair (encPair (encPair encUnary (encList (encList encUnary))) (encList encUnary))
        (encList encUnary))
      (encPair (encList encUnary) (encList encUnary)) := by fun_prop
  exact hp

/-- 6-coordinate projection key `((u[i], v[i]), ((u[w0], u[w1]), (v[w0], v[w1])))`. -/
def key6 (i w0 w1 : ℕ) (uv : List ℕ × List ℕ) :
    (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((uv.1.getD i 0, uv.2.getD i 0),
   ((uv.1.getD w0 0, uv.1.getD w1 0), (uv.2.getD w0 0, uv.2.getD w1 0)))

@[fun_prop]
theorem computableInPolyTime_key6 :
    ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ) => key6 p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair (encList encUnary) (encList encUnary)))
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) := by
  unfold key6
  let encKIn := encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encList encUnary) (encList encUnary))
  have hu : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ) => p.2.1) encKIn (encList encUnary) := by
    fun_prop
  have hv : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ) => p.2.2) encKIn (encList encUnary) := by
    fun_prop
  have hi : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ) => p.1.1) encKIn encUnary := by fun_prop
  have hw0 : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ) => p.1.2.1) encKIn encUnary := by fun_prop
  have hw1 : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ) => p.1.2.2) encKIn encUnary := by fun_prop
  have hi1 := listGetDWithInput hu hi 0
  have hi2 := listGetDWithInput hv hi 0
  have h10 := listGetDWithInput hu hw0 0
  have h11 := listGetDWithInput hu hw1 0
  have h20 := listGetDWithInput hv hw0 0
  have h21 := listGetDWithInput hv hw1 0
  exact (hi1.prod hi2).prod ((h10.prod h11).prod (h20.prod h21))

/-- Deduplicate `G` onto `key6 i w0 w1`. -/
def init6 (i w0 w1 : ℕ) (G : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  G.eraseDupsBy fun a b => decide (key6 i w0 w1 a = key6 i w0 w1 b)

@[fun_prop]
theorem computableInPolyTime_init6 :
    ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × List (List ℕ × List ℕ) =>
        init6 p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encList (encPair (encList encUnary) (encList encUnary))))
      (encList (encPair (encList encUnary) (encList encUnary))) := by
  unfold init6 key6
  refine eraseDupsByWithInput (snd _ _) ?_
  let encPairV := encPair (encList encUnary) (encList encUnary)
  let encI := encPair (encPair encUnary (encPair encUnary encUnary)) (encList encPairV)
  let encArg := encPair (encPair encI encPairV) encPairV
  have hi : ComputableInPolyTime
      (fun p : (((ℕ × (ℕ × ℕ)) × List (List ℕ × List ℕ)) × (List ℕ × List ℕ)) ×
          (List ℕ × List ℕ) => p.1.1.1.1) encArg encUnary := by fun_prop
  have hw0 : ComputableInPolyTime
      (fun p : (((ℕ × (ℕ × ℕ)) × List (List ℕ × List ℕ)) × (List ℕ × List ℕ)) ×
          (List ℕ × List ℕ) => p.1.1.1.2.1) encArg encUnary := by fun_prop
  have hw1 : ComputableInPolyTime
      (fun p : (((ℕ × (ℕ × ℕ)) × List (List ℕ × List ℕ)) × (List ℕ × List ℕ)) ×
          (List ℕ × List ℕ) => p.1.1.1.2.2) encArg encUnary := by fun_prop
  have hp1 : ComputableInPolyTime
      (fun p : (((ℕ × (ℕ × ℕ)) × List (List ℕ × List ℕ)) × (List ℕ × List ℕ)) ×
          (List ℕ × List ℕ) => p.1.2.1) encArg (encList encUnary) := by fun_prop
  have hp2 : ComputableInPolyTime
      (fun p : (((ℕ × (ℕ × ℕ)) × List (List ℕ × List ℕ)) × (List ℕ × List ℕ)) ×
          (List ℕ × List ℕ) => p.1.2.2) encArg (encList encUnary) := by fun_prop
  have hq1 : ComputableInPolyTime
      (fun p : (((ℕ × (ℕ × ℕ)) × List (List ℕ × List ℕ)) × (List ℕ × List ℕ)) ×
          (List ℕ × List ℕ) => p.2.1) encArg (encList encUnary) := by fun_prop
  have hq2 : ComputableInPolyTime
      (fun p : (((ℕ × (ℕ × ℕ)) × List (List ℕ × List ℕ)) × (List ℕ × List ℕ)) ×
          (List ℕ × List ℕ) => p.2.2) encArg (encList encUnary) := by fun_prop
  have ka := ((listGetDWithInput hp1 hi 0).prod (listGetDWithInput hp2 hi 0)).prod
    (((listGetDWithInput hp1 hw0 0).prod (listGetDWithInput hp1 hw1 0)).prod
      ((listGetDWithInput hp2 hw0 0).prod (listGetDWithInput hp2 hw1 0)))
  have kb := ((listGetDWithInput hq1 hi 0).prod (listGetDWithInput hq2 hi 0)).prod
    (((listGetDWithInput hq1 hw0 0).prod (listGetDWithInput hq1 hw1 0)).prod
      ((listGetDWithInput hq2 hw0 0).prod (listGetDWithInput hq2 hw1 0)))
  exact decide_eq' ka kb

/-- Single triple-addition step for 6-coordinate pair closure. -/
def close6Add (par : BDParams) (i w0 w1 : ℕ) (acc : List (List ℕ × List ℕ))
    (t : (List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) :
    List (List ℕ × List ℕ) :=
  let a := t.1; let b := t.2.1; let c := t.2.2
  let ni1 := mCoord par i (a.1.getD i 0) (b.1.getD i 0) (c.1.getD i 0)
  let ni2 := mCoord par i (a.2.getD i 0) (b.2.getD i 0) (c.2.getD i 0)
  let nw10 := mCoord par w0 (a.1.getD w0 0) (b.1.getD w0 0) (c.1.getD w0 0)
  let nw11 := mCoord par w1 (a.1.getD w1 0) (b.1.getD w1 0) (c.1.getD w1 0)
  let nw20 := mCoord par w0 (a.2.getD w0 0) (b.2.getD w0 0) (c.2.getD w0 0)
  let nw21 := mCoord par w1 (a.2.getD w1 0) (b.2.getD w1 0) (c.2.getD w1 0)
  let k := ((ni1, ni2), ((nw10, nw11), (nw20, nw21)))
  if acc.any (fun uv => decide (key6 i w0 w1 uv = k)) then acc
  else acc ++ [(mVec par a.1 b.1 c.1, mVec par a.2 b.2 c.2)]

/-- Input type alias for `computableInPolyTime_close6Add`. -/
abbrev Close6In :=
  ((BDParams × (ℕ × (ℕ × ℕ))) × List (List ℕ × List ℕ)) ×
    ((List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ)))

/-- Encoding for `Close6In`. -/
abbrev encClose6In : Close6In ↪ List Bool :=
  encPair (encPair (encPair encBD (encPair encUnary (encPair encUnary encUnary)))
      (encList (encPair (encList encUnary) (encList encUnary))))
    (encPair (encPair (encList encUnary) (encList encUnary))
      (encPair (encPair (encList encUnary) (encList encUnary))
        (encPair (encList encUnary) (encList encUnary))))

private theorem computableInPolyTime_close6Add_key :
    ComputableInPolyTime
      (fun p : Close6In =>
        let a := p.2.1; let b := p.2.2.1; let c := p.2.2.2
        ((mCoord p.1.1.1 p.1.1.2.1 (a.1.getD p.1.1.2.1 0) (b.1.getD p.1.1.2.1 0)
            (c.1.getD p.1.1.2.1 0),
          mCoord p.1.1.1 p.1.1.2.1 (a.2.getD p.1.1.2.1 0) (b.2.getD p.1.1.2.1 0)
            (c.2.getD p.1.1.2.1 0)),
         ((mCoord p.1.1.1 p.1.1.2.2.1 (a.1.getD p.1.1.2.2.1 0) (b.1.getD p.1.1.2.2.1 0)
            (c.1.getD p.1.1.2.2.1 0),
          mCoord p.1.1.1 p.1.1.2.2.2 (a.1.getD p.1.1.2.2.2 0) (b.1.getD p.1.1.2.2.2 0)
            (c.1.getD p.1.1.2.2.2 0)),
          (mCoord p.1.1.1 p.1.1.2.2.1 (a.2.getD p.1.1.2.2.1 0) (b.2.getD p.1.1.2.2.1 0)
            (c.2.getD p.1.1.2.2.1 0),
          mCoord p.1.1.1 p.1.1.2.2.2 (a.2.getD p.1.1.2.2.2 0) (b.2.getD p.1.1.2.2.2 0)
            (c.2.getD p.1.1.2.2.2 0)))))
      encClose6In
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) := by
  have hpar : ComputableInPolyTime (fun p : Close6In => p.1.1.1) encClose6In encBD := by fun_prop
  have hi : ComputableInPolyTime (fun p : Close6In => p.1.1.2.1) encClose6In encUnary := by fun_prop
  have hw0 : ComputableInPolyTime (fun p : Close6In => p.1.1.2.2.1) encClose6In encUnary := by
    fun_prop
  have hw1 : ComputableInPolyTime (fun p : Close6In => p.1.1.2.2.2) encClose6In encUnary := by
    fun_prop
  have ha1 : ComputableInPolyTime (fun p : Close6In => p.2.1.1) encClose6In (encList encUnary) := by
    fun_prop
  have ha2 : ComputableInPolyTime (fun p : Close6In => p.2.1.2) encClose6In (encList encUnary) := by
    fun_prop
  have hb1 : ComputableInPolyTime (fun p : Close6In => p.2.2.1.1)
      encClose6In (encList encUnary) := by fun_prop
  have hb2 : ComputableInPolyTime (fun p : Close6In => p.2.2.1.2)
      encClose6In (encList encUnary) := by fun_prop
  have hc1 : ComputableInPolyTime (fun p : Close6In => p.2.2.2.1)
      encClose6In (encList encUnary) := by fun_prop
  have hc2 : ComputableInPolyTime (fun p : Close6In => p.2.2.2.2)
      encClose6In (encList encUnary) := by fun_prop
  have mk1 (idx : Close6In → ℕ) (hk : ComputableInPolyTime idx encClose6In encUnary) :=
    computableInPolyTime_mCoord.comp (hpar.prod (hk.prod
      ((listGetDWithInput ha1 hk 0).prod
        ((listGetDWithInput hb1 hk 0).prod (listGetDWithInput hc1 hk 0)))))
  have mk2 (idx : Close6In → ℕ) (hk : ComputableInPolyTime idx encClose6In encUnary) :=
    computableInPolyTime_mCoord.comp (hpar.prod (hk.prod
      ((listGetDWithInput ha2 hk 0).prod
        ((listGetDWithInput hb2 hk 0).prod (listGetDWithInput hc2 hk 0)))))
  exact ((mk1 _ hi).prod (mk2 _ hi)).prod
    (((mk1 _ hw0).prod (mk1 _ hw1)).prod ((mk2 _ hw0).prod (mk2 _ hw1)))

@[fun_prop]
theorem computableInPolyTime_close6Add :
    ComputableInPolyTime
      (fun p : Close6In => close6Add p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2 p.2)
      encClose6In
      (encList (encPair (encList encUnary) (encList encUnary))) := by
  unfold close6Add
  let encPairV := encPair (encList encUnary) (encList encUnary)
  have hacc : ComputableInPolyTime (fun p : Close6In => p.1.2) encClose6In (encList encPairV) := by
    fun_prop
  have hpar : ComputableInPolyTime (fun p : Close6In => p.1.1.1) encClose6In encBD := by fun_prop
  have hcond : ComputableInPolyTime (fun p : Close6In =>
      p.1.2.any fun uv => decide (key6 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 uv =
        ((mCoord p.1.1.1 p.1.1.2.1 (p.2.1.1.getD p.1.1.2.1 0) (p.2.2.1.1.getD p.1.1.2.1 0)
            (p.2.2.2.1.getD p.1.1.2.1 0),
          mCoord p.1.1.1 p.1.1.2.1 (p.2.1.2.getD p.1.1.2.1 0) (p.2.2.1.2.getD p.1.1.2.1 0)
            (p.2.2.2.2.getD p.1.1.2.1 0)),
         ((mCoord p.1.1.1 p.1.1.2.2.1 (p.2.1.1.getD p.1.1.2.2.1 0) (p.2.2.1.1.getD p.1.1.2.2.1 0)
            (p.2.2.2.1.getD p.1.1.2.2.1 0),
          mCoord p.1.1.1 p.1.1.2.2.2 (p.2.1.1.getD p.1.1.2.2.2 0) (p.2.2.1.1.getD p.1.1.2.2.2 0)
            (p.2.2.2.1.getD p.1.1.2.2.2 0)),
          (mCoord p.1.1.1 p.1.1.2.2.1 (p.2.1.2.getD p.1.1.2.2.1 0) (p.2.2.1.2.getD p.1.1.2.2.1 0)
            (p.2.2.2.2.getD p.1.1.2.2.1 0),
          mCoord p.1.1.1 p.1.1.2.2.2 (p.2.1.2.getD p.1.1.2.2.2 0) (p.2.2.1.2.getD p.1.1.2.2.2 0)
            (p.2.2.2.2.getD p.1.1.2.2.2 0)))))) encClose6In encBool := by
    refine anyWithInput hacc ?_
    have hadp : ComputableInPolyTime
        (fun q : Close6In × (List ℕ × List ℕ) => (q.1.1.1.2, q.2))
        (encPair encClose6In encPairV)
        (encPair (encPair encUnary (encPair encUnary encUnary)) encPairV) := by
      fun_prop
    exact decide_eq' (computableInPolyTime_key6.comp hadp)
      (computableInPolyTime_close6Add_key.comp (fst _ _))
  have ht1 : ComputableInPolyTime
      (fun p : Close6In => (p.2.1.1, (p.2.2.1.1, p.2.2.2.1)))
      encClose6In (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary))) := by
    fun_prop
  have ht2 : ComputableInPolyTime
      (fun p : Close6In => (p.2.1.2, (p.2.2.1.2, p.2.2.2.2)))
      encClose6In (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary))) := by
    fun_prop
  have hmv1 : ComputableInPolyTime
      (fun p : Close6In => mVec p.1.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1)
      encClose6In (encList encUnary) :=
    computableInPolyTime_mVec.comp (hpar.prod ht1)
  have hmv2 : ComputableInPolyTime
      (fun p : Close6In => mVec p.1.1.1 p.2.1.2 p.2.2.1.2 p.2.2.2.2)
      encClose6In (encList encUnary) :=
    computableInPolyTime_mVec.comp (hpar.prod ht2)
  have happ : ComputableInPolyTime (fun p : Close6In => p.1.2 ++
      [(mVec p.1.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1,
        mVec p.1.1.1 p.2.1.2 p.2.2.1.2 p.2.2.2.2)]) encClose6In (encList encPairV) :=
    (listAppend encPairV).comp (hacc.prod ((cons encPairV).comp ((hmv1.prod hmv2).prod (const []))))
  exact ite' hcond hacc happ

/-- One closure pass over `allTriples st` for pairs. -/
def close6Step (par : BDParams) (i w0 w1 : ℕ) (st : List (List ℕ × List ℕ)) :
    List (List ℕ × List ℕ) :=
  (allTriples st).foldl (close6Add par i w0 w1) st

/-- Bounded iteration count for 6-coordinate closure. -/
def k6Count (par : BDParams) (i w0 w1 : ℕ) : ℕ :=
  (domBound par i * domBound par i) *
    ((domBound par w0 * domBound par w1) * (domBound par w0 * domBound par w1))

/-- Closed 6-projection pair table for `(i, w0, w1)` starting from `buildGi i R`. -/
def close6 (par : BDParams) (i w0 w1 : ℕ) (R : List (List ℕ)) : List (List ℕ × List ℕ) :=
  let Rf := if validBD par then R.filter (validVecBool par) else []
  (close6Step par i w0 w1)^[k6Count par i w0 w1] (init6 i w0 w1 (buildGi i Rf))

theorem close6Add_prefix (par : BDParams) (i w0 w1 : ℕ) (acc t) :
    acc <+: close6Add par i w0 w1 acc t := by
  dsimp only [close6Add]
  split_ifs
  · exact List.prefix_rfl
  · exact List.prefix_append _ _

theorem close6Step_prefix (par : BDParams) (i w0 w1 : ℕ) (st : List (List ℕ × List ℕ)) :
    st <+: close6Step par i w0 w1 st := by
  unfold close6Step
  have hpre : ∀ (ts : List ((List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))))
      (acc : List (List ℕ × List ℕ)), acc <+: ts.foldl (close6Add par i w0 w1) acc := by
    intro ts acc
    induction ts generalizing acc with
    | nil => exact List.prefix_rfl
    | cons t ts ih => exact (close6Add_prefix par i w0 w1 acc t).trans (ih _)
  exact hpre _ _

private theorem close6Add_inv {par : BDParams} (hv : validBD par = true) (i w0 w1 : ℕ)
    {G : List (List ℕ × List ℕ)} {acc : List (List ℕ × List ℕ)}
    {t : (List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))}
    (haccV : ∀ uv ∈ acc, (ValidVec par uv.1 ∧ ValidVec par uv.2) ∧ InSubalgPair par G uv)
    (haccNd : (acc.map (key6 i w0 w1)).Nodup)
    (htV : ((ValidVec par t.1.1 ∧ ValidVec par t.1.2) ∧ InSubalgPair par G t.1) ∧
      ((ValidVec par t.2.1.1 ∧ ValidVec par t.2.1.2) ∧ InSubalgPair par G t.2.1) ∧
      ((ValidVec par t.2.2.1 ∧ ValidVec par t.2.2.2) ∧ InSubalgPair par G t.2.2)) :
    (∀ uv ∈ close6Add par i w0 w1 acc t,
        (ValidVec par uv.1 ∧ ValidVec par uv.2) ∧ InSubalgPair par G uv) ∧
      ((close6Add par i w0 w1 acc t).map (key6 i w0 w1)).Nodup := by
  dsimp only [close6Add]
  split_ifs with hcond
  · exact ⟨haccV, haccNd⟩
  · refine ⟨fun uv huv => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at huv
      rcases huv with huv | rfl
      · exact haccV uv huv
      · exact ⟨⟨validVec_mVec hv htV.1.1.1 htV.2.1.1.1 htV.2.2.1.1,
            validVec_mVec hv htV.1.1.2 htV.2.1.1.2 htV.2.2.1.2⟩,
          InSubalgPair.step htV.1.2 htV.2.1.2 htV.2.2.2⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨haccNd, List.nodup_singleton _, fun k hk b hmem => ?_⟩
      simp only [List.mem_map] at hk
      simp only [List.mem_singleton] at hmem
      obtain ⟨uv, huv, huvk⟩ := hk
      subst hmem
      simp only [List.any_eq_true, decide_eq_true_eq] at hcond
      intro heq
      apply hcond
      refine ⟨uv, huv, ?_⟩
      rw [huvk, heq]
      simp only [key6,
        mVec_getD hv htV.1.1.1 htV.2.1.1.1 htV.2.2.1.1,
        mVec_getD hv htV.1.1.2 htV.2.1.1.2 htV.2.2.1.2]

private theorem close6Step_inv {par : BDParams} (hv : validBD par = true) (i w0 w1 : ℕ)
    {G : List (List ℕ × List ℕ)} {st : List (List ℕ × List ℕ)}
    (hstV : ∀ uv ∈ st, (ValidVec par uv.1 ∧ ValidVec par uv.2) ∧ InSubalgPair par G uv)
    (hstNd : (st.map (key6 i w0 w1)).Nodup) :
    (∀ uv ∈ close6Step par i w0 w1 st,
        (ValidVec par uv.1 ∧ ValidVec par uv.2) ∧ InSubalgPair par G uv) ∧
      ((close6Step par i w0 w1 st).map (key6 i w0 w1)).Nodup ∧
      (close6Step par i w0 w1 st).length ≤ k6Count par i w0 w1 := by
  have hfold : ∀ (ts : List ((List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))))
      (acc : List (List ℕ × List ℕ)),
      (∀ t ∈ ts, ((ValidVec par t.1.1 ∧ ValidVec par t.1.2) ∧ InSubalgPair par G t.1) ∧
        ((ValidVec par t.2.1.1 ∧ ValidVec par t.2.1.2) ∧ InSubalgPair par G t.2.1) ∧
        ((ValidVec par t.2.2.1 ∧ ValidVec par t.2.2.2) ∧ InSubalgPair par G t.2.2)) →
      (∀ uv ∈ acc, (ValidVec par uv.1 ∧ ValidVec par uv.2) ∧ InSubalgPair par G uv) →
      (acc.map (key6 i w0 w1)).Nodup →
      (∀ uv ∈ ts.foldl (close6Add par i w0 w1) acc,
        (ValidVec par uv.1 ∧ ValidVec par uv.2) ∧ InSubalgPair par G uv) ∧
        ((ts.foldl (close6Add par i w0 w1) acc).map (key6 i w0 w1)).Nodup := by
    intro ts acc hts haccV haccNd
    induction ts generalizing acc with
    | nil => exact ⟨haccV, haccNd⟩
    | cons t ts ih =>
      obtain ⟨h1, h2⟩ := close6Add_inv hv i w0 w1 haccV haccNd (hts t List.mem_cons_self)
      exact ih _ (fun u hu => hts u (List.mem_cons_of_mem _ hu)) h1 h2
  have hts : ∀ t ∈ allTriples st,
      ((ValidVec par t.1.1 ∧ ValidVec par t.1.2) ∧ InSubalgPair par G t.1) ∧
      ((ValidVec par t.2.1.1 ∧ ValidVec par t.2.1.2) ∧ InSubalgPair par G t.2.1) ∧
      ((ValidVec par t.2.2.1 ∧ ValidVec par t.2.2.2) ∧ InSubalgPair par G t.2.2) := by
    intro t ht
    rw [mem_allTriples] at ht
    exact ⟨hstV _ ht.1, hstV _ ht.2.1, hstV _ ht.2.2⟩
  obtain ⟨hV, hNd⟩ := hfold (allTriples st) st hts hstV hstNd
  refine ⟨hV, hNd, ?_⟩
  exact length_le_prod_of_nodup_key6 (key6 i w0 w1) (domBound par i) (domBound par w0)
    (domBound par w1) (close6Step par i w0 w1 st) hNd
    (fun uv huv => ⟨(hV uv huv).1.1.getD_lt i, (hV uv huv).1.2.getD_lt i,
      (hV uv huv).1.1.getD_lt w0, (hV uv huv).1.1.getD_lt w1,
      (hV uv huv).1.2.getD_lt w0, (hV uv huv).1.2.getD_lt w1⟩)

@[fun_prop]
theorem computableInPolyTime_close6Step :
    ComputableInPolyTime
      (fun p : (BDParams × (ℕ × (ℕ × ℕ))) × List (List ℕ × List ℕ) =>
        close6Step p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair (encPair encBD (encPair encUnary (encPair encUnary encUnary)))
        (encList (encPair (encList encUnary) (encList encUnary))))
      (encList (encPair (encList encUnary) (encList encUnary))) := by
  unfold close6Step
  have hlist : ComputableInPolyTime
      (fun p : (BDParams × (ℕ × (ℕ × ℕ))) × List (List ℕ × List ℕ) => allTriples p.2)
      (encPair (encPair encBD (encPair encUnary (encPair encUnary encUnary)))
        (encList (encPair (encList encUnary) (encList encUnary))))
      (encList (encPair (encPair (encList encUnary) (encList encUnary))
        (encPair (encPair (encList encUnary) (encList encUnary))
          (encPair (encList encUnary) (encList encUnary))))) :=
    (computableInPolyTime_allTriples (encPair (encList encUnary) (encList encUnary))).comp
      (snd _ _)
  refine foldlWith_of_bounded_growth
    (encIn := encPair (encPair encBD (encPair encUnary (encPair encUnary encUnary)))
      (encList (encPair (encList encUnary) (encList encUnary))))
    (encA := encPair (encPair (encList encUnary) (encList encUnary))
      (encPair (encPair (encList encUnary) (encList encUnary))
        (encPair (encList encUnary) (encList encUnary))))
    (encB := encList (encPair (encList encUnary) (encList encUnary)))
    (encL := encList (encPair (encPair (encList encUnary) (encList encUnary))
      (encPair (encPair (encList encUnary) (encList encUnary))
        (encPair (encList encUnary) (encList encUnary)))))
    (encP := encPair encBD (encPair encUnary (encPair encUnary encUnary)))
    (par := Prod.fst) (list := fun p => allTriples p.2)
    (init := Prod.snd) (step := fun q acc t => close6Add q.1 q.2.1 q.2.2.1 q.2.2.2 acc t)
    (fst _ _) hlist (snd _ _) (by simpa only using computableInPolyTime_close6Add)
    (growth := fun p =>
      2 * (3 * ((encList (encPair (encList encUnary) (encList encUnary)) p.2).length *
        (2 * bdSize p.1.1 + 1)) + 1) + 10)
    ?_ ?_
  · have hpar : ComputableInPolyTime
        (fun p : (BDParams × (ℕ × (ℕ × ℕ))) × List (List ℕ × List ℕ) => p.1.1)
        (encPair (encPair encBD (encPair encUnary (encPair encUnary encUnary)))
          (encList (encPair (encList encUnary) (encList encUnary)))) encBD := by fun_prop
    have hszP : PolyBounded
        (fun p : (BDParams × (ℕ × (ℕ × ℕ))) × List (List ℕ × List ℕ) =>
          (encPair (encPair encBD (encPair encUnary (encPair encUnary encUnary)))
            (encList (encPair (encList encUnary) (encList encUnary))) p).length)
        (fun p => bdSize p.1.1) := by
      have hbd : ComputableInPolyTime
          (fun p : (BDParams × (ℕ × (ℕ × ℕ))) × List (List ℕ × List ℕ) => bdSize p.1.1)
          (encPair (encPair encBD (encPair encUnary (encPair encUnary encUnary)))
            (encList (encPair (encList encUnary) (encList encUnary)))) encUnary := by
        simp only [bdSize_eq]; exact (encoding_length encBD).comp hpar
      simpa only [encUnary_apply, List.length_replicate] using hbd.polyBounded_length
    have hslP : PolyBounded
        (fun p : (BDParams × (ℕ × (ℕ × ℕ))) × List (List ℕ × List ℕ) =>
          (encPair (encPair encBD (encPair encUnary (encPair encUnary encUnary)))
            (encList (encPair (encList encUnary) (encList encUnary))) p).length)
        (fun p => (encList (encPair (encList encUnary) (encList encUnary)) p.2).length) := by
      have hst : ComputableInPolyTime
          (fun p : (BDParams × (ℕ × (ℕ × ℕ))) × List (List ℕ × List ℕ) =>
            (encList (encPair (encList encUnary) (encList encUnary)) p.2).length)
          (encPair (encPair encBD (encPair encUnary (encPair encUnary encUnary)))
            (encList (encPair (encList encUnary) (encList encUnary)))) encUnary :=
        (encoding_length (encList (encPair (encList encUnary) (encList encUnary)))).comp (snd _ _)
      simpa only [encUnary_apply, List.length_replicate] using hst.polyBounded_length
    exact (PolyBounded.const 2 |>.mul
      ((PolyBounded.const 3 |>.mul
        (hslP.mul ((PolyBounded.const 2 |>.mul hszP).add (PolyBounded.const 1)))).add
        (PolyBounded.const 1))).add (PolyBounded.const 10)
  · intro p acc t ht
    dsimp only [close6Add]
    split_ifs
    · exact Nat.le_add_right _ _
    · rw [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
        length_frame, length_encPair]
      dsimp only
      rw [mem_allTriples] at ht
      have hlen_a :
          (encPair (encList encUnary) (encList encUnary) t.1).length ≤
          (encList (encPair (encList encUnary) (encList encUnary)) p.2).length :=
        SizedListEncoding.length_elem_le _ _ ht.1
      have hlen_a1 :
          (encList encUnary t.1.1).length ≤
          (encPair (encList encUnary) (encList encUnary) t.1).length :=
        length_le_encPair_left _ _ _
      have hlen_a2 :
          (encList encUnary t.1.2).length ≤
          (encPair (encList encUnary) (encList encUnary) t.1).length :=
        length_le_encPair_right _ _ _
      have hmv1_len : (mVec p.1.1 t.1.1 t.2.1.1 t.2.2.1).length ≤ t.1.1.length := by simp [mVec_eq]
      have hmv2_len : (mVec p.1.1 t.1.2 t.2.1.2 t.2.2.2).length ≤ t.1.2.length := by simp [mVec_eq]
      have ht11_len : t.1.1.length ≤ (encList encUnary t.1.1).length := length_le_length_encList _ _
      have ht12_len : t.1.2.length ≤ (encList encUnary t.1.2).length := length_le_length_encList _ _
      have hcoord : ∀ {u v w : List ℕ}, ∀ x ∈ mVec p.1.1 u v w,
          (encUnary x).length ≤ bdSize p.1.1 := by
        intro u v w x hx
        simp only [mVec_eq, List.mem_map, List.mem_zipIdx_iff_getElem?] at hx
        obtain ⟨⟨⟨⟨a, b⟩, c⟩, k⟩, _, rfl⟩ := hx
        simpa only [encUnary_apply, List.length_replicate] using mCoord_enc_le k a b c
      have henc1 : (encList encUnary (mVec p.1.1 t.1.1 t.2.1.1 t.2.2.1)).length ≤
          (encList (encPair (encList encUnary) (encList encUnary)) p.2).length *
            (2 * bdSize p.1.1 + 1) :=
        (length_encList_le encUnary _ hcoord).trans
          (Nat.mul_le_mul_right _ (hmv1_len.trans (ht11_len.trans (hlen_a1.trans hlen_a))))
      have henc2 : (encList encUnary (mVec p.1.1 t.1.2 t.2.1.2 t.2.2.2)).length ≤
          (encList (encPair (encList encUnary) (encList encUnary)) p.2).length *
            (2 * bdSize p.1.1 + 1) :=
        (length_encList_le encUnary _ hcoord).trans
          (Nat.mul_le_mul_right _ (hmv2_len.trans (ht12_len.trans (hlen_a2.trans hlen_a))))
      omega

@[fun_prop]
theorem computableInPolyTime_close6 :
    ComputableInPolyTime
      (fun p : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        close6 p.1.1 p.1.2 p.2.1.1 p.2.1.2.1 p.2.2)
      (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
      (encList (encPair (encList encUnary) (encList encUnary))) := by
  unfold close6
  have hpar : ComputableInPolyTime
      (fun p : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) => p.1.1)
      (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
      encBD := by fun_prop
  have hi : ComputableInPolyTime
      (fun p : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) => p.1.2)
      (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
      encUnary := by fun_prop
  have hw0 : ComputableInPolyTime
      (fun p : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) => p.2.1.1)
      (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
      encUnary := by fun_prop
  have hw1 : ComputableInPolyTime
      (fun p : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) => p.2.1.2.1)
      (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
      encUnary := by fun_prop
  have hR : ComputableInPolyTime
      (fun p : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) => p.2.2)
      (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
      (encList (encList encUnary)) := by fun_prop
  have hRf : ComputableInPolyTime
      (fun p : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        if validBD p.1.1 then p.2.2.filter (validVecBool p.1.1) else [])
      (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
      (encList (encList encUnary)) := by
    refine ite' (computableInPolyTime_validBD.comp hpar) ?_ (const [])
    refine filterWithInput hR ?_
    exact computableInPolyTime_validVecBool.comp ((hpar.comp (fst _ _)).prod (snd _ _))
  have hG : ComputableInPolyTime
      (fun p : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        buildGi p.1.2 (if validBD p.1.1 then p.2.2.filter (validVecBool p.1.1) else []))
      (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
      (encList (encPair (encList encUnary) (encList encUnary))) :=
    computableInPolyTime_buildGi.comp (hi.prod hRf)
  have hinit : ComputableInPolyTime
      (fun p : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        init6 p.1.2 p.2.1.1 p.2.1.2.1
          (buildGi p.1.2 (if validBD p.1.1 then p.2.2.filter (validVecBool p.1.1) else [])))
      (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
      (encList (encPair (encList encUnary) (encList encUnary))) :=
    computableInPolyTime_init6.comp ((hi.prod (hw0.prod hw1)).prod hG)
  have hk6 : ComputableInPolyTime
      (fun p : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        k6Count p.1.1 p.1.2 p.2.1.1 p.2.1.2.1)
      (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
      encUnary := by
    unfold k6Count
    have hiD := computableInPolyTime_domBound.comp (hpar.prod hi)
    have hw0D := computableInPolyTime_domBound.comp (hpar.prod hw0)
    have hw1D := computableInPolyTime_domBound.comp (hpar.prod hw1)
    exact unary_mul' (unary_mul' hiD hiD) (unary_mul' (unary_mul' hw0D hw1D) (unary_mul' hw0D hw1D))
  have hszP : PolyBounded
      (fun x : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))) x).length)
      (fun x => bdSize x.1.1) := by
    have hbd : ComputableInPolyTime
        (fun x : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) => bdSize x.1.1)
        (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
        encUnary := by
      simp only [bdSize_eq]; exact (encoding_length encBD).comp hpar
    simpa only [encUnary_apply, List.length_replicate] using hbd.polyBounded_length
  have hpar4 : ComputableInPolyTime
      (fun p : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        (p.1.1, (p.1.2, (p.2.1.1, p.2.1.2.1))))
      (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
      (encPair encBD (encPair encUnary (encPair encUnary encUnary))) :=
    hpar.prod (hi.prod (hw0.prod hw1))
  refine (iterateWith_spec
    (encIn := encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
    (encState := encList (encPair (encList encUnary) (encList encUnary)))
    (encPar := encPair encBD (encPair encUnary (encPair encUnary encUnary)))
    (par := fun p => (p.1.1, (p.1.2, (p.2.1.1, p.2.1.2.1))))
    (count := fun p => k6Count p.1.1 p.1.2 p.2.1.1 p.2.1.2.1)
    (init := fun p =>
      init6 p.1.2 p.2.1.1 p.2.1.2.1
        (buildGi p.1.2 (if validBD p.1.1 then p.2.2.filter (validVecBool p.1.1) else [])))
    (step := fun q st => close6Step q.1 q.2.1 q.2.2.1 q.2.2.2 st)
    hpar4 hk6 hinit (by simpa only using computableInPolyTime_close6Step)
    (invariant := fun x _ st =>
      (validBD x.1.1 = false → st = []) ∧
      (validBD x.1.1 = true →
        (∀ uv ∈ st, ValidVec x.1.1 uv.1 ∧ ValidVec x.1.1 uv.2) ∧
        (st.map (key6 x.1.2 x.2.1.1 x.2.1.2.1)).Nodup ∧
        st.length ≤ k6Count x.1.1 x.1.2 x.2.1.1 x.2.1.2.1))
    (hbase := fun x => by
      by_cases hv : validBD x.1.1 = true
      · refine ⟨fun h => absurd (hv ▸ h) (by decide), fun _ => ?_⟩
        have hsub : (init6 x.1.2 x.2.1.1 x.2.1.2.1
            (buildGi x.1.2 (x.2.2.filter (validVecBool x.1.1)))).Sublist
            (buildGi x.1.2 (x.2.2.filter (validVecBool x.1.1))) :=
          List.eraseDupsBy_sublist _
        have hV : ∀ uv ∈ init6 x.1.2 x.2.1.1 x.2.1.2.1
            (buildGi x.1.2 (x.2.2.filter (validVecBool x.1.1))),
            ValidVec x.1.1 uv.1 ∧ ValidVec x.1.1 uv.2 := by
          intro uv huv
          obtain ⟨h1, h2, _⟩ := mem_buildGi.1 (hsub.subset huv)
          exact ⟨(validVecBool_eq_true_iff x.1.1 uv.1).1 (List.mem_filter.1 h1).2,
            (validVecBool_eq_true_iff x.1.1 uv.2).1 (List.mem_filter.1 h2).2⟩
        have hNd : ((init6 x.1.2 x.2.1.1 x.2.1.2.1
            (buildGi x.1.2 (x.2.2.filter (validVecBool x.1.1)))).map
            (key6 x.1.2 x.2.1.1 x.2.1.2.1)).Nodup :=
          List.nodup_map_eraseDupsBy _ _
        have hlen := length_le_prod_of_nodup_key6 (key6 x.1.2 x.2.1.1 x.2.1.2.1)
          (domBound x.1.1 x.1.2) (domBound x.1.1 x.2.1.1) (domBound x.1.1 x.2.1.2.1) _ hNd
          (fun uv huv => ⟨(hV uv huv).1.getD_lt _, (hV uv huv).2.getD_lt _,
            (hV uv huv).1.getD_lt _, (hV uv huv).1.getD_lt _,
            (hV uv huv).2.getD_lt _, (hV uv huv).2.getD_lt _⟩)
        simp only [hv, ↓reduceIte]
        exact ⟨hV, hNd, hlen⟩
      · have hfv : validBD x.1.1 = false := Bool.eq_false_iff.2 hv
        simp [hfv, buildGi, init6])
    (hpreserve := fun x _ st _ hinv => by
      by_cases hv : validBD x.1.1 = true
      · refine ⟨fun h => absurd (hv ▸ h) (by decide), fun _ => ?_⟩
        obtain ⟨hV, hNd, _⟩ := hinv.2 hv
        have hV' : ∀ uv ∈ st, (ValidVec x.1.1 uv.1 ∧ ValidVec x.1.1 uv.2) ∧
            InSubalgPair x.1.1 st uv := fun uv huv => ⟨hV uv huv, InSubalgPair.base huv⟩
        obtain ⟨hV1, hNd1, hlen1⟩ := close6Step_inv hv x.1.2 x.2.1.1 x.2.1.2.1 hV' hNd
        exact ⟨fun uv huv => (hV1 uv huv).1, hNd1, hlen1⟩
      · have hfv : validBD x.1.1 = false := Bool.eq_false_iff.2 hv
        rw [hinv.1 hfv]
        simp [hfv, close6Step, allTriples_eq])
    (size := fun x =>
      ((bdSize x.1.1 + 1) * (bdSize x.1.1 + 1)) *
        (((bdSize x.1.1 + 1) * (bdSize x.1.1 + 1)) * ((bdSize x.1.1 + 1) * (bdSize x.1.1 + 1))) *
        (2 * (3 * (bdSize x.1.1 * (2 * bdSize x.1.1 + 1)) + 1) + 1) + 2)
    (hsize := by
      have h1 := hszP.add (PolyBounded.const 1)
      have h2 := h1.mul h1
      have h6 := h2.mul (h2.mul h2)
      have hv := hszP.mul ((PolyBounded.const 2 |>.mul hszP).add (PolyBounded.const 1))
      have he := (PolyBounded.const 2 |>.mul
        ((PolyBounded.const 3 |>.mul hv).add (PolyBounded.const 1))).add (PolyBounded.const 1)
      exact (h6.mul he).add (PolyBounded.const 2))
    (hbound := fun x _ st _ hinv => by
      by_cases hv : validBD x.1.1 = true
      · obtain ⟨hV, _, hlen⟩ := hinv.2 hv
        have hbi := domBound_le_bdSize x.1.1 x.1.2
        have hbw0 := domBound_le_bdSize x.1.1 x.2.1.1
        have hbw1 := domBound_le_bdSize x.1.1 x.2.1.2.1
        have hk6_le : k6Count x.1.1 x.1.2 x.2.1.1 x.2.1.2.1 ≤
            ((bdSize x.1.1 + 1) * (bdSize x.1.1 + 1)) *
              (((bdSize x.1.1 + 1) * (bdSize x.1.1 + 1)) *
                ((bdSize x.1.1 + 1) * (bdSize x.1.1 + 1))) := by
          unfold k6Count
          exact Nat.mul_le_mul (Nat.mul_le_mul hbi hbi)
            (Nat.mul_le_mul (Nat.mul_le_mul hbw0 hbw1) (Nat.mul_le_mul hbw0 hbw1))
        have hsl : st.length ≤ ((bdSize x.1.1 + 1) * (bdSize x.1.1 + 1)) *
            (((bdSize x.1.1 + 1) * (bdSize x.1.1 + 1)) *
              ((bdSize x.1.1 + 1) * (bdSize x.1.1 + 1))) := hlen.trans hk6_le
        have helem : ∀ uv ∈ st,
            (encPair (encList encUnary) (encList encUnary) uv).length ≤
            3 * (bdSize x.1.1 * (2 * bdSize x.1.1 + 1)) + 1 := by
          intro uv huv
          rw [length_encPair]
          have h1 := validVec_enc_length_le (hV uv huv).1
          have h2 := validVec_enc_length_le (hV uv huv).2
          omega
        have henc := length_encList_le (encPair (encList encUnary) (encList encUnary)) st helem
        exact henc.trans (Nat.le_trans (Nat.mul_le_mul_right _ hsl) (Nat.le_add_right _ _))
      · have hfv : validBD x.1.1 = false := Bool.eq_false_iff.2 hv
        rw [hinv.1 hfv]
        simp)).1

theorem close6_spec {par : BDParams} (hv : validBD par = true) (i w0 w1 : ℕ)
    {R : List (List ℕ)} (hRV : ∀ r ∈ R, ValidVec par r) :
    (∀ uv ∈ close6 par i w0 w1 R,
      (ValidVec par uv.1 ∧ ValidVec par uv.2) ∧ InSubalgPair par (buildGi i R) uv) ∧
    (∀ uv, InSubalgPair par (buildGi i R) uv →
      ∃ pq ∈ close6 par i w0 w1 R, key6 i w0 w1 pq = key6 i w0 w1 uv) := by
  have hRf : (if validBD par then R.filter (validVecBool par) else []) = R := by
    simp only [hv, ↓reduceIte, List.filter_eq_self]
    exact fun r hr => (validVecBool_eq_true_iff par r).2 (hRV r hr)
  let G := buildGi i R
  let st0 := init6 i w0 w1 G
  have hGV : ∀ uv ∈ G, ValidVec par uv.1 ∧ ValidVec par uv.2 := by
    intro uv huv
    obtain ⟨h1, h2, _⟩ := mem_buildGi.1 huv
    exact ⟨hRV uv.1 h1, hRV uv.2 h2⟩
  have hsub0 : st0.Sublist G := List.eraseDupsBy_sublist G
  have h0 : (∀ uv ∈ st0, (ValidVec par uv.1 ∧ ValidVec par uv.2) ∧ InSubalgPair par G uv) ∧
      (st0.map (key6 i w0 w1)).Nodup :=
    ⟨fun uv huv => ⟨hGV uv (hsub0.subset huv), InSubalgPair.base (hsub0.subset huv)⟩,
     List.nodup_map_eraseDupsBy (key6 i w0 w1) G⟩
  have htrace : ∀ k,
      (∀ uv ∈ (close6Step par i w0 w1)^[k] st0,
        (ValidVec par uv.1 ∧ ValidVec par uv.2) ∧ InSubalgPair par G uv) ∧
      (((close6Step par i w0 w1)^[k] st0).map (key6 i w0 w1)).Nodup ∧
      ((close6Step par i w0 w1)^[k] st0).length ≤ k6Count par i w0 w1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨h0.1, h0.2, ?_⟩
      exact length_le_prod_of_nodup_key6 (key6 i w0 w1) (domBound par i) (domBound par w0)
        (domBound par w1) st0 h0.2
        (fun uv huv => ⟨(h0.1 uv huv).1.1.getD_lt i, (h0.1 uv huv).1.2.getD_lt i,
          (h0.1 uv huv).1.1.getD_lt w0, (h0.1 uv huv).1.1.getD_lt w1,
          (h0.1 uv huv).1.2.getD_lt w0, (h0.1 uv huv).1.2.getD_lt w1⟩)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact close6Step_inv hv i w0 w1 ih.1 ih.2.1
  have hc6 : close6 par i w0 w1 R = (close6Step par i w0 w1)^[k6Count par i w0 w1] st0 := by
    simp [close6, hRf, st0, G]
  rw [hc6]
  have hfix : (close6Step par i w0 w1 ((close6Step par i w0 w1)^[k6Count par i w0 w1] st0)).length =
      ((close6Step par i w0 w1)^[k6Count par i w0 w1] st0).length :=
    iterate_prefix_fixed (close6Step_prefix par i w0 w1) (k6Count par i w0 w1) st0
      (fun k _ => (htrace k).2.2)
  refine ⟨(htrace (k6Count par i w0 w1)).1, fun uv huv => ?_⟩
  let stF := (close6Step par i w0 w1)^[k6Count par i w0 w1] st0
  have hall_closed : ∀ a b c, a ∈ stF → b ∈ stF → c ∈ stF →
      ∃ pq ∈ stF, key6 i w0 w1 pq =
        key6 i w0 w1 (mVec par a.1 b.1 c.1, mVec par a.2 b.2 c.2) := by
    intro a b c ha hb hc
    have hstep := foldl_prefix_eq_self (close6Add_prefix par i w0 w1) (allTriples stF) stF hfix
      (a, (b, c)) (mem_allTriples.2 ⟨ha, hb, hc⟩)
    dsimp only [close6Add] at hstep
    by_cases hcond : (stF.any fun uv => decide (key6 i w0 w1 uv =
        ((mCoord par i (a.1.getD i 0) (b.1.getD i 0) (c.1.getD i 0),
          mCoord par i (a.2.getD i 0) (b.2.getD i 0) (c.2.getD i 0)),
         ((mCoord par w0 (a.1.getD w0 0) (b.1.getD w0 0) (c.1.getD w0 0),
           mCoord par w1 (a.1.getD w1 0) (b.1.getD w1 0) (c.1.getD w1 0)),
          (mCoord par w0 (a.2.getD w0 0) (b.2.getD w0 0) (c.2.getD w0 0),
           mCoord par w1 (a.2.getD w1 0) (b.2.getD w1 0) (c.2.getD w1 0)))))) = true
    · simp only [List.any_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨pq, hpq, hpqk⟩ := hcond
      have haV := ((htrace (k6Count par i w0 w1)).1 a ha).1
      have hbV := ((htrace (k6Count par i w0 w1)).1 b hb).1
      have hcV := ((htrace (k6Count par i w0 w1)).1 c hc).1
      refine ⟨pq, hpq, hpqk.trans ?_⟩
      simp only [key6,
        mVec_getD hv haV.1 hbV.1 hcV.1,
        mVec_getD hv haV.2 hbV.2 hcV.2]
    · have hcondF : (stF.any fun uv => decide (key6 i w0 w1 uv =
          ((mCoord par i (a.1.getD i 0) (b.1.getD i 0) (c.1.getD i 0),
            mCoord par i (a.2.getD i 0) (b.2.getD i 0) (c.2.getD i 0)),
           ((mCoord par w0 (a.1.getD w0 0) (b.1.getD w0 0) (c.1.getD w0 0),
             mCoord par w1 (a.1.getD w1 0) (b.1.getD w1 0) (c.1.getD w1 0)),
            (mCoord par w0 (a.2.getD w0 0) (b.2.getD w0 0) (c.2.getD w0 0),
             mCoord par w1 (a.2.getD w1 0) (b.2.getD w1 0) (c.2.getD w1 0)))))) = false :=
        Bool.eq_false_iff.2 hcond
      have hlen := congrArg List.length hstep
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons,
        List.length_nil] at hlen
      omega
  have hbase_mem : ∀ u ∈ G, ∃ pq ∈ stF, key6 i w0 w1 pq = key6 i w0 w1 u := by
    intro u hu
    obtain ⟨pq, hpq, heq⟩ := List.exists_mem_eraseDupsBy (l := G)
      (r := fun a b => decide (key6 i w0 w1 a = key6 i w0 w1 b)) hu
    have hpre : st0 <+: stF := by
      have hiter : ∀ k, st0 <+: (close6Step par i w0 w1)^[k] st0 := by
        intro k
        induction k with
        | zero => exact List.prefix_rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans (close6Step_prefix par i w0 w1 _)
      exact hiter (k6Count par i w0 w1)
    rcases heq with heq0 | heq'
    · rw [heq0]; exact ⟨pq, hpre.subset hpq, rfl⟩
    · simp only [decide_eq_true_eq] at heq'
      exact ⟨pq, hpre.subset hpq, heq'.symm⟩
  have hvalid_sub : ∀ {uv}, InSubalgPair par G uv → ValidVec par uv.1 ∧ ValidVec par uv.2 := by
    intro uv huv
    induction huv with
    | base hu => exact hGV _ hu
    | step _ _ _ iha ihb ihc =>
      exact ⟨validVec_mVec hv iha.1 ihb.1 ihc.1, validVec_mVec hv iha.2 ihb.2 ihc.2⟩
  induction huv with
  | base hu => exact hbase_mem _ hu
  | @step a b c ha hb hc iha ihb ihc =>
    obtain ⟨pa, hpa, hka⟩ := iha
    obtain ⟨pb, hpb, hkb⟩ := ihb
    obtain ⟨pc, hpc, hkc⟩ := ihc
    obtain ⟨pq, hpq, hkpq⟩ := hall_closed pa pb pc hpa hpb hpc
    have hpaV := ((htrace (k6Count par i w0 w1)).1 pa hpa).1
    have hpbV := ((htrace (k6Count par i w0 w1)).1 pb hpb).1
    have hpcV := ((htrace (k6Count par i w0 w1)).1 pc hpc).1
    have haV := hvalid_sub ha
    have hbV := hvalid_sub hb
    have hcV := hvalid_sub hc
    refine ⟨pq, hpq, hkpq.trans ?_⟩
    dsimp only [key6] at hka hkb hkc
    simp only [Prod.mk.injEq] at hka hkb hkc
    simp only [key6,
      mVec_getD hv hpaV.1 hpbV.1 hpcV.1, mVec_getD hv hpaV.2 hpbV.2 hpcV.2,
      mVec_getD hv haV.1 hbV.1 hcV.1, mVec_getD hv haV.2 hbV.2 hcV.2,
      hka.1.1, hkb.1.1, hkc.1.1, hka.1.2, hkb.1.2, hkc.1.2,
      hka.2.1.1, hkb.2.1.1, hkc.2.1.1, hka.2.1.2, hkb.2.1.2, hkc.2.1.2,
      hka.2.2.1, hkb.2.2.1, hkc.2.2.1, hka.2.2.2, hkb.2.2.2, hkc.2.2.2]

theorem inSubalgPair_fst_snd {par : BDParams} {i : ℕ} {R : List (List ℕ)}
    {uv : List ℕ × List ℕ} (h : InSubalgPair par (buildGi i R) uv) :
    InSubalg par R uv.1 ∧ InSubalg par R uv.2 := by
  induction h with
  | base huv =>
    obtain ⟨h1, h2, _⟩ := mem_buildGi.1 huv
    exact ⟨InSubalg.base h1, InSubalg.base h2⟩
  | step _ _ _ iha ihb ihc =>
    exact ⟨InSubalg.step iha.1 ihb.1 ihc.1, InSubalg.step iha.2 ihb.2 ihc.2⟩

theorem inSubalgPair_take {par : BDParams} (hv : validBD par = true) {i : ℕ} {R : List (List ℕ)}
    (hRV : ∀ r ∈ R, ValidVec par r) {uv : List ℕ × List ℕ}
    (h : InSubalgPair par (buildGi i R) uv) :
    uv.1.take i = uv.2.take i := by
  have hspec : ∀ {uv}, InSubalgPair par (buildGi i R) uv →
      ValidVec par uv.1 ∧ ValidVec par uv.2 ∧ uv.1.take i = uv.2.take i := by
    intro uv huv
    induction huv with
    | base hm =>
      obtain ⟨h1, h2, htk⟩ := mem_buildGi.1 hm
      exact ⟨hRV _ h1, hRV _ h2, htk⟩
    | @step a b c _ _ _ iha ihb ihc =>
      have hv1 := validVec_mVec hv iha.1 ihb.1 ihc.1
      have hv2 := validVec_mVec hv iha.2.1 ihb.2.1 ihc.2.1
      refine ⟨hv1, hv2, ?_⟩
      apply List.ext_getElem (by simp [hv1.1, hv2.1])
      intro k hk1 hk2
      rw [List.getElem_take, List.getElem_take]
      have hkt : k < i := by simp only [List.length_take] at hk1; exact (Nat.lt_min.1 hk1).1
      have hk1' : k < (mVec par a.1 b.1 c.1).length := by
        simp only [List.length_take] at hk1; exact (Nat.lt_min.1 hk1).2
      have hk2' : k < (mVec par a.2 b.2 c.2).length := by
        simp only [List.length_take] at hk2; exact (Nat.lt_min.1 hk2).2
      have tk_eq : ∀ {x y : List ℕ} (hx : k < x.length) (hy : k < y.length),
          x.take i = y.take i → x[k] = y[k] := by
        intro x y hx hy htk
        have ht := congrArg (fun l => l.getD k 0) htk
        rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hkt, hx]),
          List.getElem?_eq_getElem (by simp [hkt, hy]),
          Option.getD_some, Option.getD_some, List.getElem_take, List.getElem_take] at ht
      have hlen1 := hv1.1 ▸ hk1'
      have hlen2 := hv2.1 ▸ hk2'
      rw [mVec_getElem iha.1.1 ihb.1.1 ihc.1.1 hlen1,
        mVec_getElem iha.2.1.1 ihb.2.1.1 ihc.2.1.1 hlen2,
        tk_eq (iha.1.1 ▸ hlen1) (iha.2.1.1 ▸ hlen2) iha.2.2,
        tk_eq (ihb.1.1 ▸ hlen1) (ihb.2.1.1 ▸ hlen2) ihb.2.2,
        tk_eq (ihc.1.1 ▸ hlen1) (ihc.2.1.1 ▸ hlen2) ihc.2.2]
  exact (hspec h).2.2

theorem buildGi_eq (i : ℕ) (R : List (List ℕ)) :
    buildGi i R = R.flatMap fun u => (R.filter fun v => decide (u.take i = v.take i)).map
      fun v => (u, v) := rfl

theorem init6_eq (i w0 w1 : ℕ) (G : List (List ℕ × List ℕ)) :
    init6 i w0 w1 G = G.eraseDupsBy fun a b => decide (key6 i w0 w1 a = key6 i w0 w1 b) := rfl

theorem close6Step_eq (par : BDParams) (i w0 w1 : ℕ) (st : List (List ℕ × List ℕ)) :
    close6Step par i w0 w1 st = (allTriples st).foldl (close6Add par i w0 w1) st := rfl

theorem close6_eq (par : BDParams) (i w0 w1 : ℕ) (R : List (List ℕ)) :
    close6 par i w0 w1 R =
      let Rf := if validBD par then R.filter (validVecBool par) else []
      (close6Step par i w0 w1)^[k6Count par i w0 w1] (init6 i w0 w1 (buildGi i Rf)) := rfl

end Papers.lipics_icalp_2026_169
