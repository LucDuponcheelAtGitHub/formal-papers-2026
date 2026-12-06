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

public import Papers.lipics_icalp_2026_169.MaltsevFrame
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
# Fork Witness Extraction and Main Bulatov–Dalmau Loop

This module defines:
- `forkPairsAt` and `findForkAt`: fork pair extraction from `close6`;
- `nextStep`, `initRSafe`, and `solveMaltsevCore`: the main polynomial-time
  compact-representation loop across all binary constraints;
- Correctness (`findForkAt_sound`, `findForkAt_complete`, `nextStep_spec`) and polynomial-time
  computability (`computableInPolyTime_solveMaltsevCore`).
-/

@[expose] public section

namespace Papers.lipics_icalp_2026_169

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Fork Pair Extraction (`forkPairsAt`, `findForkAt`) -/

/-- Extract deduplicated fork witness pairs at coordinate `i`. -/
def forkPairsAt (par : BDParams) (i w0 w1 : ℕ) (E : List (ℕ × ℕ)) (R : List (List ℕ)) :
    List (List ℕ × List ℕ) :=
  let st := close6 par i w0 w1 R
  let good := st.filter fun uv =>
    decide (uv.1.getD i 0 ≠ uv.2.getD i 0) &&
    E.contains (uv.1.getD w0 0, uv.1.getD w1 0) &&
    E.contains (uv.2.getD w0 0, uv.2.getD w1 0)
  good.eraseDupsBy fun p q => decide (p.1.getD i 0 = q.1.getD i 0 ∧ p.2.getD i 0 = q.2.getD i 0)

/-- Flatten fork pairs at coordinate `i` into vectors for the new compact representation. -/
def findForkAt (par : BDParams) (i w0 w1 : ℕ) (E : List (ℕ × ℕ)) (R : List (List ℕ)) :
    List (List ℕ) :=
  (forkPairsAt par i w0 w1 E R).flatMap fun uv => [uv.1, uv.2]

@[fun_prop]
theorem computableInPolyTime_forkPairsAt :
    ComputableInPolyTime
      (fun p : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        forkPairsAt p.1.1 p.1.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2)
      (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
      (encList (encPair (encList encUnary) (encList encUnary))) := by
  unfold forkPairsAt
  let encPairV := encPair (encList encUnary) (encList encUnary)
  let encIn := encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary)))
  let encFlt := encPair encIn encPairV
  have hgood : ComputableInPolyTime
      (fun p : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        (close6 p.1.1 p.1.2 p.2.1.1 p.2.1.2.1 p.2.2).filter fun uv =>
          decide (uv.1.getD p.1.2 0 ≠ uv.2.getD p.1.2 0) &&
          p.2.1.2.2.contains (uv.1.getD p.2.1.1 0, uv.1.getD p.2.1.2.1 0) &&
          p.2.1.2.2.contains (uv.2.getD p.2.1.1 0, uv.2.getD p.2.1.2.1 0))
      encIn (encList encPairV) := by
    refine filterWithInput computableInPolyTime_close6 ?_
    have hi1 : ComputableInPolyTime
        (fun w : ((BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ))) ×
            (List ℕ × List ℕ) => w.2.1.getD w.1.1.2 0) encFlt encUnary :=
      listGetDWithInput (by fun_prop) (by fun_prop) 0
    have hi2 : ComputableInPolyTime
        (fun w : ((BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ))) ×
            (List ℕ × List ℕ) => w.2.2.getD w.1.1.2 0) encFlt encUnary :=
      listGetDWithInput (by fun_prop) (by fun_prop) 0
    have hneq : ComputableInPolyTime
        (fun w : ((BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ))) ×
            (List ℕ × List ℕ) =>
          decide (w.2.1.getD w.1.1.2 0 ≠ w.2.2.getD w.1.1.2 0)) encFlt encBool :=
      ((by fun_prop : ComputableInPolyTime
        (fun w : ((BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ))) ×
            (List ℕ × List ℕ) =>
          !(w.2.1.getD w.1.1.2 0 == w.2.2.getD w.1.1.2 0)) encFlt encBool).of_enc_eq
        fun _ => by congr 1)
    have hc1 : ComputableInPolyTime
        (fun w : ((BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ))) ×
            (List ℕ × List ℕ) =>
          w.1.2.1.2.2.contains (w.2.1.getD w.1.2.1.1 0, w.2.1.getD w.1.2.1.2.1 0))
        encFlt encBool := by
      refine contains (by fun_prop) ?_
      exact (listGetDWithInput (by fun_prop) (by fun_prop) 0).prod
        (listGetDWithInput (by fun_prop) (by fun_prop) 0)
    have hc2 : ComputableInPolyTime
        (fun w : ((BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ))) ×
            (List ℕ × List ℕ) =>
          w.1.2.1.2.2.contains (w.2.2.getD w.1.2.1.1 0, w.2.2.getD w.1.2.1.2.1 0))
        encFlt encBool := by
      refine contains (by fun_prop) ?_
      exact (listGetDWithInput (by fun_prop) (by fun_prop) 0).prod
        (listGetDWithInput (by fun_prop) (by fun_prop) 0)
    exact (bool_and' (bool_and' hneq hc1) hc2).of_enc_eq fun _ => rfl
  have hcmp : ComputableInPolyTime
      (fun w : (((BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ))) ×
          (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
        decide (w.1.2.1.getD w.1.1.1.2 0 = w.2.1.getD w.1.1.1.2 0 ∧
          w.1.2.2.getD w.1.1.1.2 0 = w.2.2.getD w.1.1.1.2 0))
      (encPair (encPair encIn encPairV) encPairV) encBool := by
    let encC := encPair (encPair encIn encPairV) encPairV
    have hp1 : ComputableInPolyTime
        (fun w : (((BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ))) ×
            (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
          w.1.2.1.getD w.1.1.1.2 0) encC encUnary :=
      listGetDWithInput (by fun_prop) (by fun_prop) 0
    have hq1 : ComputableInPolyTime
        (fun w : (((BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ))) ×
            (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
          w.2.1.getD w.1.1.1.2 0) encC encUnary :=
      listGetDWithInput (by fun_prop) (by fun_prop) 0
    have hp2 : ComputableInPolyTime
        (fun w : (((BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ))) ×
            (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
          w.1.2.2.getD w.1.1.1.2 0) encC encUnary :=
      listGetDWithInput (by fun_prop) (by fun_prop) 0
    have hq2 : ComputableInPolyTime
        (fun w : (((BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ))) ×
            (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
          w.2.2.getD w.1.1.1.2 0) encC encUnary :=
      listGetDWithInput (by fun_prop) (by fun_prop) 0
    exact (bool_and' (decide_eq' hp1 hq1) (decide_eq' hp2 hq2)).of_enc_eq fun _ => by simp
  exact eraseDupsByWithInput hgood hcmp

@[fun_prop]
theorem computableInPolyTime_findForkAt :
    ComputableInPolyTime
      (fun p : (BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ)) =>
        findForkAt p.1.1 p.1.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2)
      (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
      (encList (encList encUnary)) := by
  unfold findForkAt
  refine flatMapWithInput computableInPolyTime_forkPairsAt ?_
  have h2 : ComputableInPolyTime
      (fun w : ((BDParams × ℕ) × ((ℕ × (ℕ × List (ℕ × ℕ))) × List (List ℕ))) ×
          (List ℕ × List ℕ) => [w.2.1, w.2.2])
      (encPair (encPair (encPair encBD encUnary) (encPair encBin (encList (encList encUnary))))
        (encPair (encList encUnary) (encList encUnary)))
      (encList (encList encUnary)) := by
    fun_prop
  exact h2

theorem forkPairsAt_sound {par : BDParams} (hv : validBD par = true) {i w0 w1 : ℕ}
    {E : List (ℕ × ℕ)} {R : List (List ℕ)} (hRV : ∀ r ∈ R, ValidVec par r)
    {uv : List ℕ × List ℕ} (huv : uv ∈ forkPairsAt par i w0 w1 E R) :
    ValidVec par uv.1 ∧ ValidVec par uv.2 ∧
    InSubalg par R uv.1 ∧ InSubalg par R uv.2 ∧
    uv.1.take i = uv.2.take i ∧ uv.1.getD i 0 ≠ uv.2.getD i 0 ∧
    (uv.1.getD w0 0, uv.1.getD w1 0) ∈ E ∧ (uv.2.getD w0 0, uv.2.getD w1 0) ∈ E := by
  have hsub : (forkPairsAt par i w0 w1 E R).Sublist _ := List.eraseDupsBy_sublist _
  have hmem := hsub.subset huv
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hmem
  obtain ⟨hc6, ⟨⟨hne, he1⟩, he2⟩⟩ := hmem
  obtain ⟨⟨hv1, hv2⟩, hsubP⟩ := (close6_spec hv i w0 w1 hRV).1 uv hc6
  obtain ⟨hs1, hs2⟩ := inSubalgPair_fst_snd hsubP
  exact ⟨hv1, hv2, hs1, hs2, inSubalgPair_take hv hRV hsubP, hne, he1, he2⟩

theorem findForkAt_sound {par : BDParams} (hv : validBD par = true) {i w0 w1 : ℕ}
    {E : List (ℕ × ℕ)} {R : List (List ℕ)} (hRV : ∀ r ∈ R, ValidVec par r)
    {r : List ℕ} (hr : r ∈ findForkAt par i w0 w1 E R) :
    ValidVec par r ∧ InSubalg par R r ∧ (r.getD w0 0, r.getD w1 0) ∈ E := by
  simp only [findForkAt, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨uv, huv, rfl | rfl⟩ := hr
  · obtain ⟨hv1, _, hs1, _, _, _, he1, _⟩ := forkPairsAt_sound hv hRV huv
    exact ⟨hv1, hs1, he1⟩
  · obtain ⟨_, hv2, _, hs2, _, _, _, he2⟩ := forkPairsAt_sound hv hRV huv
    exact ⟨hv2, hs2, he2⟩

theorem findForkAt_complete {par : BDParams} (hv : validBD par = true) {i w0 w1 : ℕ}
    {E : List (ℕ × ℕ)} {R : List (List ℕ)} (hRV : ∀ r ∈ R, ValidVec par r)
    {uv : List ℕ × List ℕ} (huv : InSubalgPair par (buildGi i R) uv)
    (hne : uv.1.getD i 0 ≠ uv.2.getD i 0)
    (he1 : (uv.1.getD w0 0, uv.1.getD w1 0) ∈ E)
    (he2 : (uv.2.getD w0 0, uv.2.getD w1 0) ∈ E) :
    ∃ pq ∈ forkPairsAt par i w0 w1 E R,
      pq.1.getD i 0 = uv.1.getD i 0 ∧ pq.2.getD i 0 = uv.2.getD i 0 := by
  obtain ⟨ab, hab, hkey⟩ := (close6_spec hv i w0 w1 hRV).2 uv huv
  have ha_i : ab.1.getD i 0 = uv.1.getD i 0 := congrArg (fun k => k.1.1) hkey
  have hb_i : ab.2.getD i 0 = uv.2.getD i 0 := congrArg (fun k => k.1.2) hkey
  have ha_w0 : ab.1.getD w0 0 = uv.1.getD w0 0 := congrArg (fun k => k.2.1.1) hkey
  have ha_w1 : ab.1.getD w1 0 = uv.1.getD w1 0 := congrArg (fun k => k.2.1.2) hkey
  have hb_w0 : ab.2.getD w0 0 = uv.2.getD w0 0 := congrArg (fun k => k.2.2.1) hkey
  have hb_w1 : ab.2.getD w1 0 = uv.2.getD w1 0 := congrArg (fun k => k.2.2.2) hkey
  have hgood : ab ∈ (close6 par i w0 w1 R).filter fun p =>
      decide (p.1.getD i 0 ≠ p.2.getD i 0) &&
      E.contains (p.1.getD w0 0, p.1.getD w1 0) &&
      E.contains (p.2.getD w0 0, p.2.getD w1 0) := by
    rw [List.mem_filter]
    refine ⟨hab, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [ha_i, hb_i]; exact hne
    · rw [ha_w0, ha_w1]; exact he1
    · rw [hb_w0, hb_w1]; exact he2
  obtain ⟨pq, hpq, hrel⟩ := List.exists_mem_eraseDupsBy hgood
  refine ⟨pq, hpq, ?_⟩
  rcases hrel with heq0 | heq
  · rw [← heq0]; exact ⟨ha_i, hb_i⟩
  · simp only [decide_eq_true_eq] at heq
    exact ⟨heq.1.symm.trans ha_i, heq.2.symm.trans hb_i⟩

private theorem close6_uncond_valid {par : BDParams} (i w0 w1 : ℕ) (R : List (List ℕ)) :
    (validBD par = false → close6 par i w0 w1 R = []) ∧
    (validBD par = true → ∀ uv ∈ close6 par i w0 w1 R,
      ValidVec par uv.1 ∧ ValidVec par uv.2) := by
  by_cases hv : validBD par = true
  · refine ⟨fun h => absurd (hv ▸ h) (by decide), fun _ => ?_⟩
    let Rf := R.filter (validVecBool par)
    have hRf : ∀ r ∈ Rf, ValidVec par r := fun r hr =>
      (validVecBool_eq_true_iff par r).1 (List.mem_filter.1 hr).2
    have hsub := (close6_spec hv i w0 w1 hRf).1
    have hce : close6 par i w0 w1 R = close6 par i w0 w1 Rf := by
      simp [close6_eq, hv, Rf, List.filter_filter]
    rw [hce]
    exact fun uv huv => (hsub uv huv).1
  · have hfv : validBD par = false := Bool.eq_false_iff.2 hv
    refine ⟨fun _ => ?_, fun h => absurd (hfv ▸ h) (by decide)⟩
    have hz : ∀ k, (close6Step par i w0 w1)^[k] [] = [] := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        simp [close6Step_eq, allTriples_eq]
    simpa [close6_eq, hfv, init6_eq, buildGi_eq] using hz _

theorem forkPairsAt_length_le (par : BDParams) (i w0 w1 : ℕ) (E : List (ℕ × ℕ))
    (R : List (List ℕ)) :
    (forkPairsAt par i w0 w1 E R).length ≤ (bdSize par + 1) * (bdSize par + 1) := by
  by_cases hv : validBD par = true
  · have hsub : (forkPairsAt par i w0 w1 E R).Sublist _ := List.eraseDupsBy_sublist _
    have hV : ∀ uv ∈ forkPairsAt par i w0 w1 E R, ValidVec par uv.1 ∧ ValidVec par uv.2 :=
      fun uv huv => (close6_uncond_valid i w0 w1 R).2 hv uv (List.mem_filter.1 (hsub.subset huv)).1
    let pkey : List ℕ × List ℕ → ℕ × ℕ := fun uv => (uv.1.getD i 0, uv.2.getD i 0)
    have hnd : ((forkPairsAt par i w0 w1 E R).map pkey).Nodup := by
      simpa [forkPairsAt, pkey] using
        List.nodup_map_eraseDupsBy pkey (l := (close6 par i w0 w1 R).filter fun uv =>
          decide (uv.1.getD i 0 ≠ uv.2.getD i 0) &&
          E.contains (uv.1.getD w0 0, uv.1.getD w1 0) &&
          E.contains (uv.2.getD w0 0, uv.2.getD w1 0))
    exact length_le_prod_of_nodup_key2 pkey (bdSize par + 1) (bdSize par + 1) _ hnd
      (fun uv huv => ⟨(hV uv huv).1.getD_lt i |>.trans_le (domBound_le_bdSize par i),
        (hV uv huv).2.getD_lt i |>.trans_le (domBound_le_bdSize par i)⟩)
  · have hfv : validBD par = false := Bool.eq_false_iff.2 hv
    have h0 : close6 par i w0 w1 R = [] := (close6_uncond_valid i w0 w1 R).1 hfv
    simp [forkPairsAt, h0]

theorem findForkAt_valid {par : BDParams} (i w0 w1 : ℕ) (E : List (ℕ × ℕ)) (R : List (List ℕ))
    {r : List ℕ} (hr : r ∈ findForkAt par i w0 w1 E R) : ValidVec par r := by
  by_cases hv : validBD par = true
  · have hsub : (forkPairsAt par i w0 w1 E R).Sublist _ := List.eraseDupsBy_sublist _
    simp only [findForkAt, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain ⟨uv, huv, rfl | rfl⟩ := hr
    · exact ((close6_uncond_valid i w0 w1 R).2 hv uv (List.mem_filter.1 (hsub.subset huv)).1).1
    · exact ((close6_uncond_valid i w0 w1 R).2 hv uv (List.mem_filter.1 (hsub.subset huv)).1).2
  · have hfv : validBD par = false := Bool.eq_false_iff.2 hv
    have h0 : close6 par i w0 w1 R = [] := (close6_uncond_valid i w0 w1 R).1 hfv
    simp [findForkAt, forkPairsAt, h0] at hr

/-! ### Main Bulatov–Dalmau Step and Loop (`nextStep`, `solveMaltsevCore`) -/

/-- Advance compact representation `R` across binary constraint `(w0, w1, E)`. -/
def nextStep (par : BDParams) (w0 w1 : ℕ) (E : List (ℕ × ℕ)) (R : List (List ℕ)) :
    List (List ℕ) :=
  if validBD par then
    let Rf := R.filter (validVecBool par)
    (findOne par w0 w1 E Rf).elim [] fun y0 =>
      y0 :: (List.range (bdN par)).flatMap fun i => findForkAt par i w0 w1 E Rf
  else []

/-- Safe initial compact representation guarded by `validBD par`. -/
def initRSafe (par : BDParams) : List (List ℕ) :=
  if validBD par then initR par else []

/-- Run Bulatov–Dalmau compact-representation loop over all binary constraints `binC`. -/
def solveMaltsevCore (par : BDParams) (binC : List (ℕ × (ℕ × List (ℕ × ℕ)))) :
    List (List ℕ) :=
  binC.foldl (fun R c => nextStep par c.1 c.2.1 c.2.2 R) (initRSafe par)

@[fun_prop]
theorem computableInPolyTime_nextStep :
    ComputableInPolyTime
      (fun p : (BDParams × List (List ℕ)) × (ℕ × (ℕ × List (ℕ × ℕ))) =>
        nextStep p.1.1 p.2.1 p.2.2.1 p.2.2.2 p.1.2)
      (encPair (encPair encBD (encList (encList encUnary))) encBin)
      (encList (encList encUnary)) := by
  unfold nextStep
  refine ite' (computableInPolyTime_validBD.comp
    ((fst encBD (encList (encList encUnary))).comp
      (fst (encPair encBD (encList (encList encUnary))) encBin))) ?_ (const [])
  have hpar : ComputableInPolyTime
      (fun p : (BDParams × List (List ℕ)) × (ℕ × (ℕ × List (ℕ × ℕ))) => p.1.1)
      (encPair (encPair encBD (encList (encList encUnary))) encBin) encBD := by fun_prop
  have hRf : ComputableInPolyTime
      (fun p : (BDParams × List (List ℕ)) × (ℕ × (ℕ × List (ℕ × ℕ))) =>
        p.1.2.filter (validVecBool p.1.1))
      (encPair (encPair encBD (encList (encList encUnary))) encBin)
      (encList (encList encUnary)) := by
    refine filterWithInput (by fun_prop) ?_
    have harg : ComputableInPolyTime
        (fun w : ((BDParams × List (List ℕ)) × (ℕ × (ℕ × List (ℕ × ℕ)))) × List ℕ =>
          (w.1.1.1, w.2))
        (encPair (encPair (encPair encBD (encList (encList encUnary))) encBin)
          (encList encUnary))
        (encPair encBD (encList encUnary)) := by fun_prop
    exact computableInPolyTime_validVecBool.comp harg
  have hfo : ComputableInPolyTime
      (fun p : (BDParams × List (List ℕ)) × (ℕ × (ℕ × List (ℕ × ℕ))) =>
        findOne p.1.1 p.2.1 p.2.2.1 p.2.2.2 (p.1.2.filter (validVecBool p.1.1)))
      (encPair (encPair encBD (encList (encList encUnary))) encBin)
      (encOption (encList encUnary)) :=
    computableInPolyTime_findOne.comp
      (hpar.prod ((snd (encPair encBD (encList (encList encUnary))) encBin).prod hRf))
  refine optionElimWithInput hfo (const []) ?_
  have hrng : ComputableInPolyTime
      (fun w : ((BDParams × List (List ℕ)) × (ℕ × (ℕ × List (ℕ × ℕ)))) × List ℕ =>
        List.range (bdN w.1.1.1))
      (encPair (encPair (encPair encBD (encList (encList encUnary))) encBin)
        (encList encUnary))
      (encList encUnary) :=
    ComputableInPolyTime.range.comp (computableInPolyTime_bdN.comp
      (hpar.comp (fst (encPair (encPair encBD (encList (encList encUnary))) encBin)
        (encList encUnary))))
  have hfm : ComputableInPolyTime
      (fun w : ((BDParams × List (List ℕ)) × (ℕ × (ℕ × List (ℕ × ℕ)))) × List ℕ =>
        (List.range (bdN w.1.1.1)).flatMap fun i =>
          findForkAt w.1.1.1 i w.1.2.1 w.1.2.2.1 w.1.2.2.2
            (w.1.1.2.filter (validVecBool w.1.1.1)))
      (encPair (encPair (encPair encBD (encList (encList encUnary))) encBin)
        (encList encUnary))
      (encList (encList encUnary)) := by
    refine flatMapWithInput hrng ?_
    have hpar2 : ComputableInPolyTime
        (fun q : (((BDParams × List (List ℕ)) × (ℕ × (ℕ × List (ℕ × ℕ)))) × List ℕ) × ℕ =>
          q.1.1.1.1)
        (encPair (encPair (encPair (encPair encBD (encList (encList encUnary))) encBin)
          (encList encUnary)) encUnary)
        encBD := by fun_prop
    have hi2 : ComputableInPolyTime
        (fun q : (((BDParams × List (List ℕ)) × (ℕ × (ℕ × List (ℕ × ℕ)))) × List ℕ) × ℕ => q.2)
        (encPair (encPair (encPair (encPair encBD (encList (encList encUnary))) encBin)
          (encList encUnary)) encUnary)
        encUnary := by fun_prop
    have hbin2 : ComputableInPolyTime
        (fun q : (((BDParams × List (List ℕ)) × (ℕ × (ℕ × List (ℕ × ℕ)))) × List ℕ) × ℕ =>
          q.1.1.2)
        (encPair (encPair (encPair (encPair encBD (encList (encList encUnary))) encBin)
          (encList encUnary)) encUnary)
        encBin := by fun_prop
    have hRf2 : ComputableInPolyTime
        (fun q : (((BDParams × List (List ℕ)) × (ℕ × (ℕ × List (ℕ × ℕ)))) × List ℕ) × ℕ =>
          q.1.1.1.2.filter (validVecBool q.1.1.1.1))
        (encPair (encPair (encPair (encPair encBD (encList (encList encUnary))) encBin)
          (encList encUnary)) encUnary)
        (encList (encList encUnary)) :=
      hRf.comp ((fst (encPair (encPair encBD (encList (encList encUnary))) encBin)
        (encList encUnary)).comp
        (fst (encPair (encPair (encPair encBD (encList (encList encUnary))) encBin)
          (encList encUnary)) encUnary))
    have harg := (hpar2.prod hi2).prod (hbin2.prod hRf2)
    exact (computableInPolyTime_findForkAt.comp harg).of_enc_eq fun _ => rfl
  exact (cons (encList encUnary)).comp ((snd _ _).prod hfm)

theorem nextStep_valid {par : BDParams} (w0 w1 : ℕ) (E : List (ℕ × ℕ)) (R : List (List ℕ)) :
    (∀ r ∈ nextStep par w0 w1 E R, ValidVec par r) ∧
    (nextStep par w0 w1 E R).length ≤
      1 + bdSize par * (2 * ((bdSize par + 1) * (bdSize par + 1))) := by
  by_cases hv : validBD par = true
  · have hRf : ∀ r ∈ R.filter (validVecBool par), ValidVec par r := fun r hr =>
      (validVecBool_eq_true_iff par r).1 (List.mem_filter.1 hr).2
    dsimp only [nextStep]
    simp only [hv, ↓reduceIte]
    cases hfo : findOne par w0 w1 E (R.filter (validVecBool par)) with
    | none => simp
    | some y0 =>
      simp only [Option.elim_some]
      have hy0 := (findOne_some_spec hv hRf hfo).1
      constructor
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hfm
        · exact hy0
        · rw [List.mem_flatMap] at hfm
          obtain ⟨i, _, hi⟩ := hfm
          exact findForkAt_valid i w0 w1 E (R.filter (validVecBool par)) hi
      · have hfm_len : ∀ i,
            (findForkAt par i w0 w1 E (R.filter (validVecBool par))).length ≤
              2 * ((bdSize par + 1) * (bdSize par + 1)) := by
          intro i
          simp only [findForkAt, List.length_flatMap, List.length_cons, List.length_nil,
            List.map_const', List.sum_replicate, smul_eq_mul]
          have := forkPairsAt_length_le par i w0 w1 E (R.filter (validVecBool par))
          omega
        have hsum : ((List.range (bdN par)).flatMap fun i =>
            findForkAt par i w0 w1 E (R.filter (validVecBool par))).length ≤
            bdSize par * (2 * ((bdSize par + 1) * (bdSize par + 1))) := by
          rw [List.length_flatMap]
          have hmap : ((List.range (bdN par)).map fun i =>
              (findForkAt par i w0 w1 E (R.filter (validVecBool par))).length).sum ≤
              (List.range (bdN par)).length * (2 * ((bdSize par + 1) * (bdSize par + 1))) := by
            have hb : ∀ x ∈ (List.range (bdN par)).map
                (fun i => (findForkAt par i w0 w1 E (R.filter (validVecBool par))).length),
                x ≤ 2 * ((bdSize par + 1) * (bdSize par + 1)) := by
              intro x hx
              rw [List.mem_map] at hx
              obtain ⟨i, _, rfl⟩ := hx
              exact hfm_len i
            calc ((List.range (bdN par)).map _).sum
                ≤ ((List.range (bdN par)).map _).length *
                    (2 * ((bdSize par + 1) * (bdSize par + 1))) := List.sum_le_length_nsmul _ _ hb
              _ = (List.range (bdN par)).length * (2 * ((bdSize par + 1) * (bdSize par + 1))) := by
                  simp
          rw [List.length_range] at hmap
          exact hmap.trans (Nat.mul_le_mul_right _ (bdN_le_bdSize par))
        simp only [List.length_cons]
        omega
  · have hfv : validBD par = false := Bool.eq_false_iff.2 hv
    simp [nextStep, hfv]

@[fun_prop]
theorem computableInPolyTime_initRSafe :
    ComputableInPolyTime initRSafe encBD (encList (encList encUnary)) := by
  unfold initRSafe
  exact ite' computableInPolyTime_validBD computableInPolyTime_initR (const [])

@[fun_prop]
theorem computableInPolyTime_solveMaltsevCore :
    ComputableInPolyTime (fun p : BDParams × List (ℕ × (ℕ × List (ℕ × ℕ))) =>
        solveMaltsevCore p.1 p.2)
      (encPair encBD (encList encBin)) (encList (encList encUnary)) := by
  unfold solveMaltsevCore
  refine foldlWith_of_bounded_growth
    (encIn := encPair encBD (encList encBin))
    (encA := encBin)
    (encB := encList (encList encUnary))
    (encL := encList encBin)
    (encP := encBD)
    (par := Prod.fst) (list := Prod.snd)
    (init := fun p => initRSafe p.1) (step := fun par acc c => nextStep par c.1 c.2.1 c.2.2 acc)
    (fst encBD (encList encBin)) (snd encBD (encList encBin))
    (computableInPolyTime_initRSafe.comp (fst encBD (encList encBin)))
    (by simpa only using computableInPolyTime_nextStep)
    (growth := fun p =>
      2 * ((1 + bdSize p.1 * (2 * ((bdSize p.1 + 1) * (bdSize p.1 + 1)))) *
        (2 * (bdSize p.1 * (2 * bdSize p.1 + 1)) + 1)) + 10)
    ?_ ?_
  · have hszP : PolyBounded ((encPair encBD (encList encBin)) · |>.length)
        (fun p : BDParams × List (ℕ × (ℕ × List (ℕ × ℕ))) => bdSize p.1) := by
      have hbd : ComputableInPolyTime
          (fun p : BDParams × List (ℕ × (ℕ × List (ℕ × ℕ))) => bdSize p.1)
          (encPair encBD (encList encBin)) encUnary := by
        rw [show (fun p : BDParams × List (ℕ × (ℕ × List (ℕ × ℕ))) => bdSize p.1) =
            fun p => (encBD p.1).length from funext fun p => bdSize_eq p.1]
        exact (encoding_length encBD).comp (fst _ _)
      simpa only [encUnary_apply, List.length_replicate] using hbd.polyBounded_length
    have h1 := hszP.add (PolyBounded.const 1)
    have h2 := PolyBounded.const 2 |>.mul (h1.mul h1)
    have hcnt := (PolyBounded.const 1).add (hszP.mul h2)
    have hv := (PolyBounded.const 2 |>.mul
      (hszP.mul ((PolyBounded.const 2 |>.mul hszP).add (PolyBounded.const 1)))).add
      (PolyBounded.const 1)
    exact (PolyBounded.const 2 |>.mul (hcnt.mul hv)).add (PolyBounded.const 10)
  · intro p acc c _
    obtain ⟨hV, hlen⟩ := nextStep_valid c.1 c.2.1 c.2.2 acc
    have henc := length_encList_le (encList encUnary) (nextStep p.1 c.1 c.2.1 c.2.2 acc)
      (fun r hr => validVec_enc_length_le (hV r hr))
    have hmul := henc.trans (Nat.mul_le_mul_right _ hlen)
    omega

theorem nextStep_spec {par : BDParams} (hv : validBD par = true) {w0 w1 : ℕ}
    {E : List (ℕ × ℕ)} {R : List (List ℕ)} (hRV : ∀ r ∈ R, ValidVec par r) :
    (∀ r ∈ nextStep par w0 w1 E R,
      ValidVec par r ∧ InSubalg par R r ∧ (r.getD w0 0, r.getD w1 0) ∈ E) ∧
    ((∀ x, InSubalg par R x → (x.getD w0 0, x.getD w1 0) ∉ E) →
      nextStep par w0 w1 E R = []) ∧
    (∀ y0, findOne par w0 w1 E R = some y0 →
      nextStep par w0 w1 E R ≠ [] ∧
      ∀ i u v, InSubalgPair par (buildGi i R) (u, v) →
        u.getD i 0 ≠ v.getD i 0 →
        (u.getD w0 0, u.getD w1 0) ∈ E → (v.getD w0 0, v.getD w1 0) ∈ E →
        ∃ u' v', u' ∈ nextStep par w0 w1 E R ∧ v' ∈ nextStep par w0 w1 E R ∧
          u'.take i = v'.take i ∧ u'.getD i 0 = u.getD i 0 ∧ v'.getD i 0 = v.getD i 0) := by
  have hRf : R.filter (validVecBool par) = R := by
    rw [List.filter_eq_self]
    exact fun r hr => (validVecBool_eq_true_iff par r).2 (hRV r hr)
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    dsimp only [nextStep] at hr
    simp only [hv, ↓reduceIte, hRf] at hr
    cases hfo : findOne par w0 w1 E R with
    | none => rw [hfo] at hr; simp at hr
    | some y0 =>
      rw [hfo] at hr
      rcases List.mem_cons.1 hr with rfl | hfm
      · exact findOne_some_spec hv hRV hfo
      · rw [List.mem_flatMap] at hfm
        obtain ⟨i, _, hi⟩ := hfm
        exact findForkAt_sound hv hRV hi
  · intro hnone
    dsimp only [nextStep]
    simp only [hv, ↓reduceIte, hRf]
    cases hfo : findOne par w0 w1 E R with
    | none => rfl
    | some y0 =>
      exfalso
      have hs := findOne_some_spec hv hRV hfo
      exact hnone y0 hs.2.1 hs.2.2
  · intro y0 hy0
    dsimp only [nextStep]
    simp only [hv, ↓reduceIte, hRf, hy0, Option.elim_some]
    refine ⟨List.cons_ne_nil _ _, fun i u v huv hne he1 he2 => ?_⟩
    by_cases hi : i < bdN par
    · obtain ⟨pq, hpq, hp1, hp2⟩ := findForkAt_complete hv hRV huv hne he1 he2
      have hpq_sound := forkPairsAt_sound hv hRV hpq
      have hm1 : pq.1 ∈ findForkAt par i w0 w1 E R :=
        List.mem_flatMap.2 ⟨pq, hpq, List.mem_cons_self⟩
      have hm2 : pq.2 ∈ findForkAt par i w0 w1 E R :=
        List.mem_flatMap.2 ⟨pq, hpq, List.mem_cons_of_mem _ List.mem_cons_self⟩
      have hi_mem : i ∈ List.range (bdN par) := List.mem_range.2 hi
      refine ⟨pq.1, pq.2,
        List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, hi_mem, hm1⟩),
        List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, hi_mem, hm2⟩),
        hpq_sound.2.2.2.2.1, hp1, hp2⟩
    · exfalso
      have hvalid : ∀ {x}, InSubalg par R x → ValidVec par x := by
        intro x hx
        induction hx with
        | base hx => exact hRV _ hx
        | step _ _ _ iha ihb ihc => exact validVec_mVec hv iha ihb ihc
      have huV : ValidVec par u := hvalid (inSubalgPair_fst_snd huv).1
      have hvV : ValidVec par v := hvalid (inSubalgPair_fst_snd huv).2
      have hlen1 : u.getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [huV.1]; omega)]
        rfl
      have hlen2 : v.getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hvV.1]; omega)]
        rfl
      exact hne (hlen1.trans hlen2.symm)

theorem initRSafe_eq (par : BDParams) :
    initRSafe par = if validBD par then initR par else [] := rfl

theorem solveMaltsevCore_eq (par : BDParams)
    (constraints : List (ℕ × (ℕ × List (ℕ × ℕ)))) :
    solveMaltsevCore par constraints =
      constraints.foldl (fun acc c => nextStep par c.1 c.2.1 c.2.2 acc) (initRSafe par) := rfl

end Papers.lipics_icalp_2026_169
