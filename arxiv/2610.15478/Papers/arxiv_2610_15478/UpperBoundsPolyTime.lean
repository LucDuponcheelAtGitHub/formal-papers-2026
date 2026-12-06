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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import Papers.arxiv_2610_15478.UpperBoundsCommon
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certificates for Flat Region-Graph Operators

This module certifies `Turing.MultiTapeTM.ComputableInPolyTime` for all flat radix and
region-graph operators defined in `UpperBoundsCommon.lean`, together with the Boolean combinators
`pt_and`, `pt_or`, and `pt_not`.
-/

namespace Papers.arxiv_2610_15478

open Turing.MultiTapeTM

public section

/-- Polynomial-time Boolean conjunction combinator. -/
theorem pt_and {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x ↦ f x && g x) encIn encBool := by
  fun_prop

/-- Polynomial-time Boolean disjunction combinator. -/
theorem pt_or {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x ↦ f x || g x) encIn encBool := by
  fun_prop

/-- Polynomial-time Boolean negation combinator. -/
theorem pt_not {α : Type} {encIn : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun x ↦ !f x) encIn encBool := by
  fun_prop

/-- Convert between `encList encBool` and `encBits` in polynomial time. -/
theorem computableInPolyTime_listBool_to_bits :
    ComputableInPolyTime (id : List Bool → List Bool) (encList encBool) encBits :=
  (bits_encList_polyTime encBool).2

/-- Convert from `encBits` to `encList encBool` in polynomial time. -/
theorem computableInPolyTime_bits_to_listBool :
    ComputableInPolyTime (id : List Bool → List Bool) encBits (encList encBool) :=
  (bits_encList_polyTime encBool).1

/-- Raw-bitstring `List.getD` with unary index is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bitsGetD :
    ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.1.getD p.2 false)
      (encPair encBits encUnary) encBool := by
  have h : (fun p : List Bool × ℕ ↦ p.1.getD p.2 false) =
      fun p ↦ (p.1[p.2]?).getD false := by
    funext ⟨l, i⟩; exact List.getD_eq_getElem?_getD
  rw [h]; fun_prop

/-- `flatDecodeFin` is computable in polynomial time in unary. -/
@[fun_prop]
theorem computableInPolyTime_flatDecodeFin :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ flatDecodeFin p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) (encList encUnary) := by
  let step : ℕ → (ℕ × List ℕ) → (ℕ × List ℕ) := fun B st ↦ (st.1 / B, (st.1 % B) :: st.2)
  have hstep : ComputableInPolyTime (fun q : ℕ × (ℕ × List ℕ) ↦ step q.1 q.2)
      (encPair encUnary (encPair encUnary (encList encUnary)))
      (encPair encUnary (encList encUnary)) := by
    dsimp only [step]
    have hdiv := ComputableInPolyTime.unary_div'
      (ComputableInPolyTime.fst encUnary (encList encUnary) |>.comp (ComputableInPolyTime.snd ..))
      (ComputableInPolyTime.fst ..)
    have hmod := ComputableInPolyTime.unary_mod'
      (ComputableInPolyTime.fst encUnary (encList encUnary) |>.comp (ComputableInPolyTime.snd ..))
      (ComputableInPolyTime.fst ..)
    have hcons := (ComputableInPolyTime.cons encUnary).comp
      (hmod.prod ((ComputableInPolyTime.snd encUnary (encList encUnary)).comp
        (ComputableInPolyTime.snd ..)))
    exact hdiv.prod hcons
  have hiter := ComputableInPolyTime.iterateWith
    (encIn := encPair encUnary (encPair encUnary encUnary))
    (encPar := encUnary) (encState := encPair encUnary (encList encUnary))
    (par := Prod.fst) (count := fun p ↦ p.2.1) (init := fun p ↦ (p.2.2, [])) (step := step)
    (by fun_prop) (by fun_prop) (by fun_prop) hstep
    (bound := fun p ↦ 2 * p.2.2 + 2 + p.2.1 * (2 * p.2.2 + 2) + 2)
    (by
      refine ⟨fun n ↦ 2 * n + 2 + n * (2 * n + 2) + 2, by fun_prop, fun ⟨B, n, x⟩ ↦ ?_⟩
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      nlinarith)
    (fun ⟨B, n, x⟩ i hi ↦ ?_)
  · exact (ComputableInPolyTime.snd encUnary (encList encUnary)).comp hiter
  · have hinv : ∀ k, ((step B)^[k] (x, [])).1 ≤ x ∧
        (encList encUnary ((step B)^[k] (x, [])).2).length ≤ k * (2 * x + 2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        dsimp only [step]
        have h1 : ((step B)^[k] (x, [])).1 / B ≤ x := le_trans (Nat.div_le_self _ _) ih.1
        have h2 : ((step B)^[k] (x, [])).1 % B ≤ x := le_trans (Nat.mod_le _ _) ih.1
        refine ⟨h1, ?_⟩
        simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
          List.length_replicate]
        nlinarith
    obtain ⟨h1, h2⟩ := hinv i
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    have h3 : i * (2 * x + 2) ≤ n * (2 * x + 2) := Nat.mul_le_mul_right _ hi
    omega

/-- `flatNormalizeRank` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatNormalizeRank :
    ComputableInPolyTime flatNormalizeRank (encList encUnary) (encList encUnary) := by
  change ComputableInPolyTime (fun raw ↦ flatNormalizeRank raw) (encList encUnary)
    (encList encUnary)
  simp only [flatNormalizeRank_def]
  have hinner : ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦
        if decide (p.2 = 0) then 0
        else 1 + (p.1.filter fun y ↦ decide (0 < y) && decide (y < p.2)).length)
      (encPair (encList encUnary) encUnary) encUnary := by
    have hflt := ComputableInPolyTime.filterWith
      (encIn := encPair (encList encUnary) encUnary)
      (encP := encUnary) (encA := encUnary)
      (test := fun q : ℕ × ℕ ↦ decide (0 < q.2) && decide (q.2 < q.1))
      (par := Prod.snd) (list := Prod.fst) (by fun_prop) (by fun_prop) (by fun_prop)
    have hlen : ComputableInPolyTime
        (fun p : List ℕ × ℕ ↦ (p.1.filter fun y ↦ decide (0 < y) && decide (y < p.2)).length)
        (encPair (encList encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.length encUnary).comp hflt
    fun_prop
  exact ComputableInPolyTime.mapWith
    (encIn := encList encUnary) (encP := encList encUnary) (encA := encUnary) (encB := encUnary)
    hinner ComputableInPolyTime.id' ComputableInPolyTime.id'

/-- `flatDecodeState` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatDecodeState :
    ComputableInPolyTime (fun p : FlatParams × ℕ ↦ flatDecodeState p.1 p.2)
      (encPair encFlatParams encUnary)
      (encPair encBool (encPair encUnary (encPair (encList encUnary) (encList encUnary)))) := by
  simp only [flatDecodeState_def]
  fun_prop

private lemma encList_unary_elem_le {d : ℕ} {xs : List ℕ} (hd : d ∈ xs) :
    d ≤ (encList encUnary xs).length := by
  induction xs with
  | nil => cases hd
  | cons a t ih =>
    simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    rcases List.mem_cons.mp hd with rfl | ht
    · omega
    · have := ih ht; omega

/-- `flatEncodeFin` outputs its binary encoding in polynomial time from unary inputs. -/
theorem computableInPolyTime_flatEncodeFin_bin :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ flatEncodeFin p.1 p.2)
      (encPair encUnary (encList encUnary)) encNat := by
  simp only [flatEncodeFin_def]
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 * q.1.1 + q.2)
      (encPair (encPair encUnary encNat) encUnary) encNat := by
    have hB : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1)
        (encPair (encPair encUnary encNat) encUnary) encNat :=
      computableInPolyTime_unaryToBinary.comp (by fun_prop)
    have hacc : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encUnary encNat) encUnary) encNat := by fun_prop
    have hd : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2)
        (encPair (encPair encUnary encNat) encUnary) encNat :=
      computableInPolyTime_unaryToBinary.comp (by fun_prop)
    exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hacc hB) hd
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encIn := encPair encUnary (encList encUnary))
    (encP := encUnary) (encA := encUnary) (encB := encNat) (encL := encList encUnary)
    (par := Prod.fst) (list := Prod.snd) (init := fun _ ↦ 0)
    (step := fun B acc d ↦ acc * B + d)
    (by fun_prop) (by fun_prop) (ComputableInPolyTime.const 0) hstep
    (growth := fun p ↦ p.1 + (encList encUnary p.2).length + 2)
    (by
      refine ⟨fun n ↦ n + n + 2, by fun_prop, fun ⟨B, xs⟩ ↦ ?_⟩
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega)
    (fun ⟨B, xs⟩ acc d hd ↦ ?_)
  have hd_le : d ≤ (encList encUnary xs).length := encList_unary_elem_le hd
  simp only [encNat_apply, Nat.size_eq_bits_len]
  have h1 : (acc * B + d).size ≤ (acc * B).size + d.size + 1 := Nat.size_add_le (acc * B) d
  have h2 : (acc * B).size ≤ acc.size + B.size := Nat.size_mul_le acc B
  have h3 : B.size ≤ B := Nat.size_le_self B
  have h4 : d.size ≤ d := Nat.size_le_self d
  omega

/-- `flatEncodeState` outputs its binary encoding in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatEncodeState :
    ComputableInPolyTime
      (fun q : FlatParams × Bool × ℕ × List ℕ × List ℕ ↦
        flatEncodeState q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (encPair encFlatParams
        (encPair encBool (encPair encUnary (encPair (encList encUnary) (encList encUnary)))))
      encNat := by
  simp only [flatEncodeState_def]
  let encQ := encPair encFlatParams
    (encPair encBool (encPair encUnary (encPair (encList encUnary) (encList encUnary))))
  have ha : ComputableInPolyTime
      (fun q : FlatParams × Bool × ℕ × List ℕ × List ℕ ↦ flatEncodeFin (q.1.K + 2) q.2.2.2.1)
      encQ encNat :=
    computableInPolyTime_flatEncodeFin_bin.comp
      ((show ComputableInPolyTime (fun q : FlatParams × Bool × ℕ × List ℕ × List ℕ ↦ q.1.K + 2)
          encQ encUnary by fun_prop).prod (by fun_prop))
  have hb : ComputableInPolyTime
      (fun q : FlatParams × Bool × ℕ × List ℕ × List ℕ ↦
        flatEncodeFin (q.1.ta.numClocks + 2) q.2.2.2.2)
      encQ encNat :=
    computableInPolyTime_flatEncodeFin_bin.comp
      ((show ComputableInPolyTime
          (fun q : FlatParams × Bool × ℕ × List ℕ × List ℕ ↦ q.1.ta.numClocks + 2)
          encQ encUnary by fun_prop).prod (by fun_prop))
  have hF : ComputableInPolyTime (fun q : FlatParams × Bool × ℕ × List ℕ × List ℕ ↦ q.1.F)
      encQ encNat := computableInPolyTime_unaryToBinary.comp (by fun_prop)
  have hR : ComputableInPolyTime (fun q : FlatParams × Bool × ℕ × List ℕ × List ℕ ↦ q.1.R)
      encQ encNat := computableInPolyTime_unaryToBinary.comp (by fun_prop)
  have hsp_b : ComputableInPolyTime
      (fun q : FlatParams × Bool × ℕ × List ℕ × List ℕ ↦ if q.2.1 then (1 : ℕ) else 0)
      encQ encNat :=
    ComputableInPolyTime.ite' (by fun_prop) (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 0)
  have hL_b : ComputableInPolyTime
      (fun q : FlatParams × Bool × ℕ × List ℕ × List ℕ ↦ q.1.ta.numLocs)
      encQ encNat := computableInPolyTime_unaryToBinary.comp (by fun_prop)
  have hloc_b : ComputableInPolyTime
      (fun q : FlatParams × Bool × ℕ × List ℕ × List ℕ ↦ q.2.2.1)
      encQ encNat := computableInPolyTime_unaryToBinary.comp (by fun_prop)
  have hpref : ComputableInPolyTime
      (fun q : FlatParams × Bool × ℕ × List ℕ × List ℕ ↦
        (if q.2.1 then 1 else 0) * q.1.ta.numLocs + q.2.2.1)
      encQ encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hsp_b hL_b) hloc_b
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' hpref hR)
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' ha hF) hb)

/-- `flatRegionReset` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatRegionReset :
    ComputableInPolyTime (fun q : ℕ × List ℕ × List ℕ × List ℕ ↦
        flatRegionReset q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encPair encUnary
        (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary))))
      (encPair (encList encUnary) (encList encUnary)) := by
  simp only [flatRegionReset_def]
  let encQ :=
    encPair encUnary (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary)))
  have hip : ComputableInPolyTime
      (fun q : ℕ × List ℕ × List ℕ × List ℕ ↦
        (List.range q.1).map fun c ↦ if q.2.2.2.contains c then 0 else q.2.1.getD c 0)
      encQ (encList encUnary) := by
    have hbody : ComputableInPolyTime
        (fun p : (List ℕ × List ℕ) × ℕ ↦ if p.1.2.contains p.2 then 0 else p.1.1.getD p.2 0)
        (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) encUnary := by fun_prop
    exact ComputableInPolyTime.mapWith
      (encIn := encQ) (encP := encPair (encList encUnary) (encList encUnary))
      (encA := encUnary) (encB := encUnary)
      (par := fun q ↦ (q.2.1, q.2.2.2)) (list := fun q ↦ List.range q.1)
      hbody (by fun_prop) (by fun_prop)
  have hraw : ComputableInPolyTime
      (fun q : ℕ × List ℕ × List ℕ × List ℕ ↦
        (List.range (q.1 + 1)).map fun i ↦
          if decide (i < q.1) then (if q.2.2.2.contains i then 0 else q.2.2.1.getD i 0)
          else q.2.2.1.getD i 0)
      encQ (encList encUnary) := by
    have hbody : ComputableInPolyTime
        (fun p : (ℕ × List ℕ × List ℕ) × ℕ ↦
          if decide (p.2 < p.1.1) then (if p.1.2.2.contains p.2 then 0 else p.1.2.1.getD p.2 0)
          else p.1.2.1.getD p.2 0)
        (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary))) encUnary)
        encUnary := by fun_prop
    exact ComputableInPolyTime.mapWith
      (encIn := encQ) (encP := encPair encUnary (encPair (encList encUnary) (encList encUnary)))
      (encA := encUnary) (encB := encUnary)
      (par := fun q ↦ (q.1, q.2.2.1, q.2.2.2)) (list := fun q ↦ List.range (q.1 + 1))
      hbody (by fun_prop) (by fun_prop)
  exact hip.prod (computableInPolyTime_flatNormalizeRank.comp hraw)

/-- `flatHasActiveZero` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatHasActiveZero :
    ComputableInPolyTime (fun q : ℕ × ℕ × List ℕ × List ℕ ↦
        flatHasActiveZero q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encList encUnary))))
      encBool := by
  simp only [flatHasActiveZero_def]
  let encQ :=
    encPair encUnary (encPair encUnary (encPair (encList encUnary) (encList encUnary)))
  have hbody : ComputableInPolyTime
      (fun p : (ℕ × ℕ × List ℕ × List ℕ) × ℕ ↦
        if decide (p.2 < p.1.2.1) then
          decide (p.1.2.2.1.getD p.2 0 ≤ p.1.1) && decide (p.1.2.2.2.getD p.2 0 = 0)
        else decide (p.1.2.2.2.getD p.2 0 = 0))
      (encPair encQ encUnary) encBool := by fun_prop
  exact ComputableInPolyTime.anyWith (encIn := encQ) (encP := encQ) (encA := encUnary)
    hbody ComputableInPolyTime.id' (by fun_prop)

/-- `flatMaxFracRank` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatMaxFracRank :
    ComputableInPolyTime flatMaxFracRank (encList encUnary) encUnary :=
  ComputableInPolyTime.unary_foldl_max 0

/-- `flatTimeSucc` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatTimeSucc :
    ComputableInPolyTime (fun q : ℕ × ℕ × List ℕ × List ℕ ↦
        flatTimeSucc q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encList encUnary))))
      (encPair (encList encUnary) (encList encUnary)) := by
  let encQ := encPair encUnary (encPair encUnary (encPair (encList encUnary) (encList encUnary)))
  have hbr1_ip : ComputableInPolyTime
      (fun q : ℕ × ℕ × List ℕ × List ℕ ↦
        (List.range q.2.1).map fun c ↦
          if decide (q.2.2.1.getD c 0 = q.1) then q.1 + 1 else q.2.2.1.getD c 0)
      encQ (encList encUnary) :=
    ComputableInPolyTime.mapWith (encIn := encQ) (encP := encQ) (encA := encUnary)
      (encB := encUnary)
      (f := fun p ↦ if decide (p.1.2.2.1.getD p.2 0 = p.1.1) then p.1.1 + 1
        else p.1.2.2.1.getD p.2 0)
      (by fun_prop) ComputableInPolyTime.id' (by fun_prop)
  have hbr1_raw : ComputableInPolyTime
      (fun q : ℕ × ℕ × List ℕ × List ℕ ↦
        (List.range (q.2.1 + 1)).map fun i ↦
          if decide (i < q.2.1) then
            if decide (q.1 ≤ q.2.2.1.getD i 0) then 0
            else if decide (q.2.2.2.getD i 0 = 0) then 1
            else q.2.2.2.getD i 0 + 1
          else
            if decide (q.2.2.2.getD i 0 = 0) then 1 else q.2.2.2.getD i 0 + 1)
      encQ (encList encUnary) :=
    ComputableInPolyTime.mapWith (encIn := encQ) (encP := encQ) (encA := encUnary)
      (encB := encUnary)
      (f := fun p ↦
        if decide (p.2 < p.1.2.1) then
          if decide (p.1.1 ≤ p.1.2.2.1.getD p.2 0) then 0
          else if decide (p.1.2.2.2.getD p.2 0 = 0) then 1
          else p.1.2.2.2.getD p.2 0 + 1
        else
          if decide (p.1.2.2.2.getD p.2 0 = 0) then 1 else p.1.2.2.2.getD p.2 0 + 1)
      (by fun_prop) ComputableInPolyTime.id' (by fun_prop)
  have hbr2_ip : ComputableInPolyTime
      (fun q : ℕ × ℕ × List ℕ × List ℕ ↦
        (List.range q.2.1).map fun c ↦
          if decide (q.2.2.1.getD c 0 < q.1) &&
              decide (q.2.2.2.getD c 0 = flatMaxFracRank q.2.2.2) then
            q.2.2.1.getD c 0 + 1
          else q.2.2.1.getD c 0)
      encQ (encList encUnary) :=
    ComputableInPolyTime.mapWith (encIn := encQ) (encP := encQ) (encA := encUnary)
      (encB := encUnary)
      (f := fun p ↦
        if decide (p.1.2.2.1.getD p.2 0 < p.1.1) &&
            decide (p.1.2.2.2.getD p.2 0 = flatMaxFracRank p.1.2.2.2) then
          p.1.2.2.1.getD p.2 0 + 1
        else p.1.2.2.1.getD p.2 0)
      (by fun_prop) ComputableInPolyTime.id' (by fun_prop)
  have hbr2_raw : ComputableInPolyTime
      (fun q : ℕ × ℕ × List ℕ × List ℕ ↦
        (List.range (q.2.1 + 1)).map fun i ↦
          if decide (q.2.2.2.getD i 0 = flatMaxFracRank q.2.2.2) then 0 else q.2.2.2.getD i 0)
      encQ (encList encUnary) :=
    ComputableInPolyTime.mapWith (encIn := encQ) (encP := encQ) (encA := encUnary)
      (encB := encUnary)
      (f := fun p ↦
        if decide (p.1.2.2.2.getD p.2 0 = flatMaxFracRank p.1.2.2.2) then 0
        else p.1.2.2.2.getD p.2 0)
      (by fun_prop) ComputableInPolyTime.id' (by fun_prop)
  have hbr1 := hbr1_ip.prod (computableInPolyTime_flatNormalizeRank.comp hbr1_raw)
  have hbr2 := hbr2_ip.prod (computableInPolyTime_flatNormalizeRank.comp hbr2_raw)
  exact ComputableInPolyTime.ite' computableInPolyTime_flatHasActiveZero hbr1 hbr2

/-- `flatTick` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatTick :
    ComputableInPolyTime (fun q : ℕ × ℕ × List ℕ × List ℕ ↦
        flatTick q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encList encUnary))))
      encBool := by
  simp only [flatTick_def]; fun_prop

private lemma finite_compOp : Finite CompOp :=
  Finite.of_injective
    (fun op : CompOp ↦ match op with
      | .lt => (0 : Fin 5) | .le => 1 | .eq => 2 | .ge => 3 | .gt => 4)
    (fun a b h ↦ by cases a <;> cases b <;> simp_all)

/-- `flatRegionAtomSat` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatRegionAtomSat :
    ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × ConcreteAtom ↦
        flatRegionAtomSat q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary))) encConcreteAtom)
      encBool := by
  have : Finite CompOp := finite_compOp
  let encQ := encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary)))
    encConcreteAtom
  have hi_u : ComputableInPolyTime
      (fun q : (ℕ × List ℕ × List ℕ) × ConcreteAtom ↦ q.1.2.1.getD q.2.clock 0)
      encQ encUnary := by fun_prop
  have hi_b : ComputableInPolyTime
      (fun q : (ℕ × List ℕ × List ℕ) × ConcreteAtom ↦ q.1.2.1.getD q.2.clock 0)
      encQ encNat := computableInPolyTime_unaryToBinary.comp hi_u
  have hbd : ComputableInPolyTime
      (fun q : (ℕ × List ℕ × List ℕ) × ConcreteAtom ↦ q.2.bound)
      encQ encNat := by fun_prop
  have hlt_ib := ComputableInPolyTime.binary_lt' hi_b hbd
  have hlt_bi := ComputableInPolyTime.binary_lt' hbd hi_b
  have hle_bi := ComputableInPolyTime.binary_le' hbd hi_b
  have heq_ib : ComputableInPolyTime
      (fun q : (ℕ × List ℕ × List ℕ) × ConcreteAtom ↦ decide (q.1.2.1.getD q.2.clock 0 = q.2.bound))
      encQ encBool := by
    have h : (fun q : (ℕ × List ℕ × List ℕ) × ConcreteAtom ↦
        decide (q.1.2.1.getD q.2.clock 0 = q.2.bound)) =
        fun q ↦ decide (q.1.2.1.getD q.2.clock 0 ≤ q.2.bound) &&
          decide (q.2.bound ≤ q.1.2.1.getD q.2.clock 0) := by
      funext q; apply Bool.eq_iff_iff.mpr; simp [Nat.le_antisymm_iff]
    rw [h]
    exact pt_and (ComputableInPolyTime.binary_le' hi_b hbd) hle_bi
  have heq_bi : ComputableInPolyTime
      (fun q : (ℕ × List ℕ × List ℕ) × ConcreteAtom ↦ decide (q.2.bound = q.1.2.1.getD q.2.clock 0))
      encQ encBool := by
    have h : (fun q : (ℕ × List ℕ × List ℕ) × ConcreteAtom ↦
        decide (q.2.bound = q.1.2.1.getD q.2.clock 0)) =
        fun q ↦ decide (q.1.2.1.getD q.2.clock 0 = q.2.bound) := by
      funext q; apply Bool.eq_iff_iff.mpr; simp [eq_comm]
    rw [h]; exact heq_ib
  have hf0 : ComputableInPolyTime
      (fun q : (ℕ × List ℕ × List ℕ) × ConcreteAtom ↦ decide (q.1.2.2.getD q.2.clock 0 = 0))
      encQ encBool := by fun_prop
  have hfpos : ComputableInPolyTime
      (fun q : (ℕ × List ℕ × List ℕ) × ConcreteAtom ↦ decide (0 < q.1.2.2.getD q.2.clock 0))
      encQ encBool := by fun_prop
  have hop_eq : ∀ op₀ : CompOp, ComputableInPolyTime
      (fun q : (ℕ × List ℕ × List ℕ) × ConcreteAtom ↦ decide (q.2.op = op₀)) encQ encBool := by
    intro op₀
    have h1 : ComputableInPolyTime (fun op : CompOp ↦ decide (op = op₀)) encCompOp encBool :=
      ComputableInPolyTime.of_finite _
    exact h1.comp (by fun_prop)
  have hgtK : ComputableInPolyTime
      (fun q : (ℕ × List ℕ × List ℕ) × ConcreteAtom ↦ decide (q.1.1 < q.1.2.1.getD q.2.clock 0))
      encQ encBool := by fun_prop
  have hrew : (fun q : (ℕ × List ℕ × List ℕ) × ConcreteAtom ↦
      flatRegionAtomSat q.1.1 q.1.2.1 q.1.2.2 q.2) =
      fun q ↦
        if decide (q.1.1 < q.1.2.1.getD q.2.clock 0) then
          decide (q.2.op = .ge) || decide (q.2.op = .gt)
        else
          (decide (q.2.op = .lt) && decide (q.1.2.1.getD q.2.clock 0 < q.2.bound)) ||
          (decide (q.2.op = .le) && (decide (q.1.2.1.getD q.2.clock 0 < q.2.bound) ||
            (decide (q.1.2.1.getD q.2.clock 0 = q.2.bound) &&
              decide (q.1.2.2.getD q.2.clock 0 = 0)))) ||
          (decide (q.2.op = .eq) && (decide (q.1.2.1.getD q.2.clock 0 = q.2.bound) &&
            decide (q.1.2.2.getD q.2.clock 0 = 0))) ||
          (decide (q.2.op = .ge) && decide (q.2.bound ≤ q.1.2.1.getD q.2.clock 0)) ||
          (decide (q.2.op = .gt) && (decide (q.2.bound < q.1.2.1.getD q.2.clock 0) ||
            (decide (q.2.bound = q.1.2.1.getD q.2.clock 0) &&
              decide (0 < q.1.2.2.getD q.2.clock 0)))) := by
    funext ⟨⟨K, ip, fr⟩, ⟨c, op, b⟩⟩
    dsimp only [flatRegionAtomSat_def]
    split_ifs <;> cases op <;> simp
  rw [hrew]
  refine ComputableInPolyTime.ite' hgtK (pt_or (hop_eq .ge) (hop_eq .gt)) ?_
  exact pt_or
    (pt_or
      (pt_or
        (pt_or (pt_and (hop_eq .lt) hlt_ib)
          (pt_and (hop_eq .le) (pt_or hlt_ib (pt_and heq_ib hf0))))
        (pt_and (hop_eq .eq) (pt_and heq_ib hf0)))
      (pt_and (hop_eq .ge) hle_bi))
    (pt_and (hop_eq .gt) (pt_or hlt_bi (pt_and heq_bi hfpos)))

/-- `flatRegionSat` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatRegionSat :
    ComputableInPolyTime (fun q : (ℕ × ℕ × List ℕ × List ℕ) × List ConcreteAtom ↦
        flatRegionSat q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
      (encPair (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encList encUnary))))
        encConcreteAtomList) encBool := by
  simp only [flatRegionSat_def]
  let encP := encPair encUnary (encPair encUnary (encPair (encList encUnary) (encList encUnary)))
  have hbody : ComputableInPolyTime
      (fun p : (ℕ × ℕ × List ℕ × List ℕ) × ConcreteAtom ↦
        if decide (p.2.clock < p.1.2.1) then
          flatRegionAtomSat p.1.1 p.1.2.2.1 p.1.2.2.2 p.2
        else true)
      (encPair encP encConcreteAtom) encBool := by
    have harg : ComputableInPolyTime
        (fun p : (ℕ × ℕ × List ℕ × List ℕ) × ConcreteAtom ↦
          ((p.1.1, p.1.2.2.1, p.1.2.2.2), p.2))
        (encPair encP encConcreteAtom)
        (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary)))
          encConcreteAtom) := by fun_prop
    have hsat := computableInPolyTime_flatRegionAtomSat.comp harg
    exact ComputableInPolyTime.ite' (by fun_prop) hsat (ComputableInPolyTime.const true)
  exact ComputableInPolyTime.allWith
    (encIn := encPair encP encConcreteAtomList) (encP := encP) (encA := encConcreteAtom)
    hbody (ComputableInPolyTime.fst encP encConcreteAtomList)
    (ComputableInPolyTime.snd encP encConcreteAtomList)

/-- Helper: `decide (u x = b x)` where `u` is unary and `b` is binary is polynomial-time. -/
private lemma unary_eq_binary_polyTime {α : Type} {encIn : α ↪ List Bool} {u b : α → ℕ}
    (hu : ComputableInPolyTime u encIn encUnary) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x ↦ decide (u x = b x)) encIn encBool := by
  have hub : ComputableInPolyTime u encIn encNat := computableInPolyTime_unaryToBinary.comp hu
  have h : (fun x ↦ decide (u x = b x)) = fun x ↦ decide (u x ≤ b x) && decide (b x ≤ u x) := by
    funext x; apply Bool.eq_iff_iff.mpr; simp [Nat.le_antisymm_iff]
  rw [h]
  exact pt_and (ComputableInPolyTime.binary_le' hub hb) (ComputableInPolyTime.binary_le' hb hub)

/-- Helper: invariant satisfaction at decoded state `(P, idx)` is polynomial-time. -/
private lemma computableInPolyTime_flatInvSat :
    ComputableInPolyTime
      (fun p : FlatParams × ℕ ↦
        let v := flatDecodeState p.1 p.2
        flatRegionSat p.1.K p.1.ta.numClocks v.2.2.1 v.2.2.2 (p.1.ta.invariants.getD v.2.1 []))
      (encPair encFlatParams encUnary) encBool := by
  let encP := encPair encFlatParams encUnary
  have hK : ComputableInPolyTime (fun p : FlatParams × ℕ ↦ p.1.K) encP encUnary := by fun_prop
  have hC : ComputableInPolyTime (fun p : FlatParams × ℕ ↦ p.1.ta.numClocks) encP encUnary := by
    fun_prop
  have hv : ComputableInPolyTime (fun p : FlatParams × ℕ ↦ flatDecodeState p.1 p.2) encP
      (encPair encBool (encPair encUnary (encPair (encList encUnary) (encList encUnary)))) :=
    computableInPolyTime_flatDecodeState
  have hreg : ComputableInPolyTime
      (fun p : FlatParams × ℕ ↦
        ((flatDecodeState p.1 p.2).2.2.1, (flatDecodeState p.1 p.2).2.2.2))
      encP (encPair (encList encUnary) (encList encUnary)) :=
    (ComputableInPolyTime.snd encUnary (encPair (encList encUnary) (encList encUnary))).comp
      ((ComputableInPolyTime.snd encBool
        (encPair encUnary (encPair (encList encUnary) (encList encUnary)))).comp hv)
  have hloc : ComputableInPolyTime (fun p : FlatParams × ℕ ↦ (flatDecodeState p.1 p.2).2.1)
      encP encUnary :=
    (ComputableInPolyTime.fst encUnary (encPair (encList encUnary) (encList encUnary))).comp
      ((ComputableInPolyTime.snd encBool
        (encPair encUnary (encPair (encList encUnary) (encList encUnary)))).comp hv)
  have hinv : ComputableInPolyTime
      (fun p : FlatParams × ℕ ↦ p.1.ta.invariants.getD (flatDecodeState p.1 p.2).2.1 [])
      encP encConcreteAtomList := by
    have hget : ComputableInPolyTime
        (fun q : List (List ConcreteAtom) × ℕ ↦ q.1.getD q.2 [])
        (encPair encConcreteInvList encUnary) encConcreteAtomList := by
      have h : (fun q : List (List ConcreteAtom) × ℕ ↦ q.1.getD q.2 []) =
          fun q ↦ (q.1[q.2]?).getD [] := by
        funext ⟨l, i⟩; exact List.getD_eq_getElem?_getD
      rw [h]; fun_prop
    exact hget.comp ((show ComputableInPolyTime
        (fun p : FlatParams × ℕ ↦ p.1.ta.invariants) encP encConcreteInvList by fun_prop).prod hloc)
  exact computableInPolyTime_flatRegionSat.comp ((hK.prod (hC.prod hreg)).prod hinv)

/-- `flatDiscreteEdge` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatDiscreteEdge :
    ComputableInPolyTime (fun q : (FlatParams × List Bool) × ℕ × ℕ ↦
        flatDiscreteEdge q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encFlatParams encBits) (encPair encUnary encUnary)) encBool := by
  simp only [flatDiscreteEdge_def]
  let encQ := encPair (encPair encFlatParams encBits) (encPair encUnary encUnary)
  let encE := encPair encQ encConcreteEdge
  have hbody : ComputableInPolyTime
      (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
        let u := flatDecodeState p.1.1.1 p.1.2.1
        let v := flatDecodeState p.1.1.1 p.1.2.2
        decide (p.2.src = u.2.1) &&
        decide (p.2.dst = v.2.1) &&
        (match p.2.action with | none => true | some a => p.1.1.2.getD a false) &&
        flatRegionSat p.1.1.1.K p.1.1.1.ta.numClocks u.2.2.1 u.2.2.2 p.2.guard &&
        (let res := flatRegionReset p.1.1.1.ta.numClocks u.2.2.1 u.2.2.2 p.2.reset
         decide (p.1.2.2 =
           flatEncodeState p.1.1.1 (u.1 || p.1.1.1.ta.privLocs.contains v.2.1)
             v.2.1 res.1 res.2)) &&
        flatRegionSat p.1.1.1.K p.1.1.1.ta.numClocks v.2.2.1 v.2.2.2
          (p.1.1.1.ta.invariants.getD v.2.1 []))
      encE encBool := by
    have hP : ComputableInPolyTime
        (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦ p.1.1.1)
        encE encFlatParams := by fun_prop
    have hu : ComputableInPolyTime
        (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
          flatDecodeState p.1.1.1 p.1.2.1)
        encE (encPair encBool (encPair encUnary (encPair (encList encUnary) (encList encUnary)))) :=
      computableInPolyTime_flatDecodeState.comp (hP.prod (by fun_prop))
    have hv : ComputableInPolyTime
        (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
          flatDecodeState p.1.1.1 p.1.2.2)
        encE (encPair encBool (encPair encUnary (encPair (encList encUnary) (encList encUnary)))) :=
      computableInPolyTime_flatDecodeState.comp (hP.prod (by fun_prop))
    have h1 : ComputableInPolyTime
        (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
          decide (p.2.src = (flatDecodeState p.1.1.1 p.1.2.1).2.1)) encE encBool := by fun_prop
    have h2 : ComputableInPolyTime
        (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
          decide (p.2.dst = (flatDecodeState p.1.1.1 p.1.2.2).2.1)) encE encBool := by fun_prop
    have h3 : ComputableInPolyTime
        (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
          match p.2.action with | none => true | some a => p.1.1.2.getD a false)
        encE encBool := by
      have h : (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
          match p.2.action with | none => true | some a => p.1.1.2.getD a false) =
          fun p ↦ (p.2.action.map fun a ↦ p.1.1.2.getD a false).getD true := by
        funext ⟨_, ce⟩; cases ce.action <;> rfl
      rw [h]; fun_prop
    have hK : ComputableInPolyTime
        (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦ p.1.1.1.K)
        encE encUnary := by fun_prop
    have hC : ComputableInPolyTime
        (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦ p.1.1.1.ta.numClocks)
        encE encUnary := by fun_prop
    have hu_reg : ComputableInPolyTime
        (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
          ((flatDecodeState p.1.1.1 p.1.2.1).2.2.1, (flatDecodeState p.1.1.1 p.1.2.1).2.2.2))
        encE (encPair (encList encUnary) (encList encUnary)) :=
      (ComputableInPolyTime.snd encUnary (encPair (encList encUnary) (encList encUnary))).comp
        ((ComputableInPolyTime.snd encBool
          (encPair encUnary (encPair (encList encUnary) (encList encUnary)))).comp hu)
    have h4 : ComputableInPolyTime
        (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
          let u := flatDecodeState p.1.1.1 p.1.2.1
          flatRegionSat p.1.1.1.K p.1.1.1.ta.numClocks u.2.2.1 u.2.2.2 p.2.guard)
        encE encBool :=
      computableInPolyTime_flatRegionSat.comp
        ((hK.prod (hC.prod hu_reg)).prod (by fun_prop))
    have h5 : ComputableInPolyTime
        (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
          let u := flatDecodeState p.1.1.1 p.1.2.1
          let v := flatDecodeState p.1.1.1 p.1.2.2
          let res := flatRegionReset p.1.1.1.ta.numClocks u.2.2.1 u.2.2.2 p.2.reset
          decide (p.1.2.2 =
            flatEncodeState p.1.1.1 (u.1 || p.1.1.1.ta.privLocs.contains v.2.1)
              v.2.1 res.1 res.2))
        encE encBool := by
      refine unary_eq_binary_polyTime (by fun_prop) ?_
      have hsp : ComputableInPolyTime
          (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
            (flatDecodeState p.1.1.1 p.1.2.1).1 ||
              p.1.1.1.ta.privLocs.contains (flatDecodeState p.1.1.1 p.1.2.2).2.1)
          encE encBool := pt_or (by fun_prop) (by fun_prop)
      have hloc : ComputableInPolyTime
          (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
            (flatDecodeState p.1.1.1 p.1.2.2).2.1) encE encUnary :=
        (ComputableInPolyTime.fst encUnary (encPair (encList encUnary) (encList encUnary))).comp
          ((ComputableInPolyTime.snd encBool
            (encPair encUnary (encPair (encList encUnary) (encList encUnary)))).comp hv)
      have hu_ip : ComputableInPolyTime
          (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
            (flatDecodeState p.1.1.1 p.1.2.1).2.2.1) encE (encList encUnary) :=
        (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hu_reg
      have hu_fr : ComputableInPolyTime
          (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
            (flatDecodeState p.1.1.1 p.1.2.1).2.2.2) encE (encList encUnary) :=
        (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hu_reg
      have hres : ComputableInPolyTime
          (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
            flatRegionReset p.1.1.1.ta.numClocks
              (flatDecodeState p.1.1.1 p.1.2.1).2.2.1
              (flatDecodeState p.1.1.1 p.1.2.1).2.2.2 p.2.reset)
          encE (encPair (encList encUnary) (encList encUnary)) := by
        have hrst : ComputableInPolyTime
            (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦ p.2.reset)
            encE (encList encUnary) := by fun_prop
        have h := computableInPolyTime_flatRegionReset.comp
          (hC.prod (hu_ip.prod (hu_fr.prod hrst)))
        convert h using 1
        funext p; simp only [Function.comp_apply]
      have henc := computableInPolyTime_flatEncodeState.comp
        (hP.prod (hsp.prod (hloc.prod hres)))
      have heq :
          (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
            let u := flatDecodeState p.1.1.1 p.1.2.1
            let v := flatDecodeState p.1.1.1 p.1.2.2
            let res := flatRegionReset p.1.1.1.ta.numClocks u.2.2.1 u.2.2.2 p.2.reset
            flatEncodeState p.1.1.1 (u.1 || p.1.1.1.ta.privLocs.contains v.2.1)
              v.2.1 res.1 res.2) =
          (fun q : FlatParams × Bool × ℕ × List ℕ × List ℕ ↦
            flatEncodeState q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∘
          (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
            (p.1.1.1,
              (flatDecodeState p.1.1.1 p.1.2.1).1 ||
                p.1.1.1.ta.privLocs.contains (flatDecodeState p.1.1.1 p.1.2.2).2.1,
              (flatDecodeState p.1.1.1 p.1.2.2).2.1,
              flatRegionReset p.1.1.1.ta.numClocks
                (flatDecodeState p.1.1.1 p.1.2.1).2.2.1
                (flatDecodeState p.1.1.1 p.1.2.1).2.2.2 p.2.reset)) := by
        funext p; simp only [Function.comp_apply]
      rw [heq]; exact henc
    have h6 : ComputableInPolyTime
        (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦
          let v := flatDecodeState p.1.1.1 p.1.2.2
          flatRegionSat p.1.1.1.K p.1.1.1.ta.numClocks v.2.2.1 v.2.2.2
            (p.1.1.1.ta.invariants.getD v.2.1 []))
        encE encBool := by
      have hv_idx : ComputableInPolyTime
          (fun p : ((FlatParams × List Bool) × ℕ × ℕ) × ConcreteEdge ↦ p.1.2.2)
          encE encUnary := by fun_prop
      have h := computableInPolyTime_flatInvSat.comp (hP.prod hv_idx)
      convert h using 1
      funext p; simp only [Function.comp_apply]
    exact pt_and (pt_and (pt_and (pt_and (pt_and h1 h2) h3) h4) h5) h6
  have hedges : ComputableInPolyTime
      (fun q : (FlatParams × List Bool) × ℕ × ℕ ↦ q.1.1.ta.edges)
      encQ (encList encConcreteEdge) := by fun_prop
  have hany := ComputableInPolyTime.anyWith (encIn := encQ) (encP := encQ)
    (encA := encConcreteEdge) hbody ComputableInPolyTime.id' hedges
  have hnotfin : ComputableInPolyTime
      (fun q : (FlatParams × List Bool) × ℕ × ℕ ↦
        !q.1.1.ta.finalLocs.contains (flatDecodeState q.1.1 q.2.1).2.1)
      encQ encBool := pt_not (by fun_prop)
  exact pt_and hnotfin hany

private lemma computableInPolyTime_eq_timeSucc_enc :
    ComputableInPolyTime
      (fun q : FlatParams × ℕ × ℕ ↦
        let u := flatDecodeState q.1 q.2.1
        let nxt := flatTimeSucc q.1.K q.1.ta.numClocks u.2.2.1 u.2.2.2
        decide (q.2.2 = flatEncodeState q.1 u.1 u.2.1 nxt.1 nxt.2))
      (encPair encFlatParams (encPair encUnary encUnary)) encBool := by
  let encQ := encPair encFlatParams (encPair encUnary encUnary)
  refine unary_eq_binary_polyTime (by fun_prop) ?_
  have hP : ComputableInPolyTime (fun q : FlatParams × ℕ × ℕ ↦ q.1) encQ encFlatParams :=
    ComputableInPolyTime.fst encFlatParams (encPair encUnary encUnary)
  have hu : ComputableInPolyTime (fun q : FlatParams × ℕ × ℕ ↦ flatDecodeState q.1 q.2.1)
      encQ (encPair encBool (encPair encUnary (encPair (encList encUnary) (encList encUnary)))) :=
    computableInPolyTime_flatDecodeState.comp (hP.prod (by fun_prop))
  have hsp : ComputableInPolyTime
      (fun q : FlatParams × ℕ × ℕ ↦ (flatDecodeState q.1 q.2.1).1) encQ encBool :=
    (ComputableInPolyTime.fst encBool _).comp hu
  have hloc : ComputableInPolyTime
      (fun q : FlatParams × ℕ × ℕ ↦ (flatDecodeState q.1 q.2.1).2.1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp ((ComputableInPolyTime.snd encBool _).comp hu)
  have hu_reg : ComputableInPolyTime
      (fun q : FlatParams × ℕ × ℕ ↦
        ((flatDecodeState q.1 q.2.1).2.2.1, (flatDecodeState q.1 q.2.1).2.2.2))
      encQ (encPair (encList encUnary) (encList encUnary)) :=
    (ComputableInPolyTime.snd encUnary _).comp ((ComputableInPolyTime.snd encBool _).comp hu)
  have hK : ComputableInPolyTime (fun q : FlatParams × ℕ × ℕ ↦ q.1.K) encQ encUnary := by fun_prop
  have hC : ComputableInPolyTime (fun q : FlatParams × ℕ × ℕ ↦ q.1.ta.numClocks) encQ encUnary := by
    fun_prop
  have hnxt : ComputableInPolyTime
      (fun q : FlatParams × ℕ × ℕ ↦
        flatTimeSucc q.1.K q.1.ta.numClocks
          (flatDecodeState q.1 q.2.1).2.2.1 (flatDecodeState q.1 q.2.1).2.2.2)
      encQ (encPair (encList encUnary) (encList encUnary)) := by
    have h := computableInPolyTime_flatTimeSucc.comp (hK.prod (hC.prod hu_reg))
    have heq :
        (fun q : FlatParams × ℕ × ℕ ↦
          flatTimeSucc q.1.K q.1.ta.numClocks
            (flatDecodeState q.1 q.2.1).2.2.1 (flatDecodeState q.1 q.2.1).2.2.2) =
        (fun q : ℕ × ℕ × List ℕ × List ℕ ↦ flatTimeSucc q.1 q.2.1 q.2.2.1 q.2.2.2) ∘
        (fun q : FlatParams × ℕ × ℕ ↦
          (q.1.K, q.1.ta.numClocks,
            (flatDecodeState q.1 q.2.1).2.2.1, (flatDecodeState q.1 q.2.1).2.2.2)) := by
      funext q; simp only [Function.comp_apply]
    rw [heq]; exact h
  have henc := computableInPolyTime_flatEncodeState.comp (hP.prod (hsp.prod (hloc.prod hnxt)))
  have heq :
      (fun q : FlatParams × ℕ × ℕ ↦
        let u := flatDecodeState q.1 q.2.1
        let nxt := flatTimeSucc q.1.K q.1.ta.numClocks u.2.2.1 u.2.2.2
        flatEncodeState q.1 u.1 u.2.1 nxt.1 nxt.2) =
      (fun q : FlatParams × Bool × ℕ × List ℕ × List ℕ ↦
        flatEncodeState q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∘
      (fun q : FlatParams × ℕ × ℕ ↦
        (q.1, (flatDecodeState q.1 q.2.1).1, (flatDecodeState q.1 q.2.1).2.1,
          flatTimeSucc q.1.K q.1.ta.numClocks
            (flatDecodeState q.1 q.2.1).2.2.1 (flatDecodeState q.1 q.2.1).2.2.2)) := by
    funext q; simp only [Function.comp_apply]
  rw [heq]; exact henc

private lemma computableInPolyTime_src_not_final :
    ComputableInPolyTime
      (fun q : FlatParams × ℕ × ℕ ↦ !q.1.ta.finalLocs.contains (flatDecodeState q.1 q.2.1).2.1)
      (encPair encFlatParams (encPair encUnary encUnary)) encBool :=
  pt_not (by fun_prop)

private lemma computableInPolyTime_src_not_int :
    ComputableInPolyTime
      (fun q : FlatParams × ℕ × ℕ ↦
        !decide ((flatDecodeState q.1 q.2.1).2.2.2.getD q.1.ta.numClocks 0 = 0))
      (encPair encFlatParams (encPair encUnary encUnary)) encBool :=
  pt_not (by fun_prop)

private lemma computableInPolyTime_dst_invSat :
    ComputableInPolyTime
      (fun q : FlatParams × ℕ × ℕ ↦
        let v := flatDecodeState q.1 q.2.2
        flatRegionSat q.1.K q.1.ta.numClocks v.2.2.1 v.2.2.2 (q.1.ta.invariants.getD v.2.1 []))
      (encPair encFlatParams (encPair encUnary encUnary)) encBool :=
  computableInPolyTime_flatInvSat.comp ((ComputableInPolyTime.fst ..).prod (by fun_prop))

/-- `flatEnterOpenEdge` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatEnterOpenEdge :
    ComputableInPolyTime (fun q : FlatParams × ℕ × ℕ ↦ flatEnterOpenEdge q.1 q.2.1 q.2.2)
      (encPair encFlatParams (encPair encUnary encUnary)) encBool := by
  simp only [flatEnterOpenEdge_def]
  have h2 : ComputableInPolyTime
      (fun q : FlatParams × ℕ × ℕ ↦
        decide ((flatDecodeState q.1 q.2.1).2.2.2.getD q.1.ta.numClocks 0 = 0))
      (encPair encFlatParams (encPair encUnary encUnary)) encBool := by fun_prop
  exact pt_and (pt_and (pt_and computableInPolyTime_src_not_final h2)
    computableInPolyTime_eq_timeSucc_enc) computableInPolyTime_dst_invSat

/-- `flatOpenDelayEdge` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatOpenDelayEdge :
    ComputableInPolyTime (fun q : FlatParams × ℕ × ℕ ↦ flatOpenDelayEdge q.1 q.2.1 q.2.2)
      (encPair encFlatParams (encPair encUnary encUnary)) encBool := by
  simp only [flatOpenDelayEdge_def]
  have h3 : ComputableInPolyTime
      (fun q : FlatParams × ℕ × ℕ ↦
        let u := flatDecodeState q.1 q.2.1
        !flatTick q.1.K q.1.ta.numClocks u.2.2.1 u.2.2.2)
      (encPair encFlatParams (encPair encUnary encUnary)) encBool := pt_not (by fun_prop)
  exact pt_and (pt_and (pt_and (pt_and computableInPolyTime_src_not_final
    computableInPolyTime_src_not_int) h3) computableInPolyTime_eq_timeSucc_enc)
    computableInPolyTime_dst_invSat

/-- `flatAdvancePosEdge` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatAdvancePosEdge :
    ComputableInPolyTime (fun q : FlatParams × ℕ × ℕ ↦ flatAdvancePosEdge q.1 q.2.1 q.2.2)
      (encPair encFlatParams (encPair encUnary encUnary)) encBool := by
  simp only [flatAdvancePosEdge_def]
  have hcond : ComputableInPolyTime
      (fun q : FlatParams × ℕ × ℕ ↦
        let u := flatDecodeState q.1 q.2.1
        flatHasActiveZero q.1.K q.1.ta.numClocks u.2.2.1 u.2.2.2)
      (encPair encFlatParams (encPair encUnary encUnary)) encBool := by fun_prop
  have heq_uv : ComputableInPolyTime
      (fun q : FlatParams × ℕ × ℕ ↦ decide (q.2.2 = q.2.1))
      (encPair encFlatParams (encPair encUnary encUnary)) encBool := by fun_prop
  exact pt_and (pt_and computableInPolyTime_src_not_final computableInPolyTime_src_not_int)
    (ComputableInPolyTime.ite' hcond
      (pt_and computableInPolyTime_eq_timeSucc_enc computableInPolyTime_dst_invSat) heq_uv)

/-- `flatLeaveOpenEdge` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatLeaveOpenEdge :
    ComputableInPolyTime (fun q : FlatParams × ℕ × ℕ ↦ flatLeaveOpenEdge q.1 q.2.1 q.2.2)
      (encPair encFlatParams (encPair encUnary encUnary)) encBool := by
  simp only [flatLeaveOpenEdge_def]
  have h3 : ComputableInPolyTime
      (fun q : FlatParams × ℕ × ℕ ↦
        let u := flatDecodeState q.1 q.2.1
        flatTick q.1.K q.1.ta.numClocks u.2.2.1 u.2.2.2)
      (encPair encFlatParams (encPair encUnary encUnary)) encBool := by fun_prop
  exact pt_and (pt_and (pt_and (pt_and computableInPolyTime_src_not_final
    computableInPolyTime_src_not_int) h3) computableInPolyTime_eq_timeSucc_enc)
    computableInPolyTime_dst_invSat

/-- Helper: `(List.range (n x)).map (f x)` as `encBits` is computable in polynomial time. -/
theorem computableInPolyTime_rangeBits {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {f : α × ℕ → Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hf : ComputableInPolyTime f (encPair encIn encUnary) encBool) :
    ComputableInPolyTime (fun x ↦ (List.range (n x)).map fun i ↦ f (x, i)) encIn encBits :=
  computableInPolyTime_listBool_to_bits.comp
    (ComputableInPolyTime.mapWith (encIn := encIn) (encP := encIn) (encA := encUnary)
      (encB := encBool) hf ComputableInPolyTime.id'
      (ComputableInPolyTime.unary_range' hn))

/-- `flatDiscreteStep` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatDiscreteStep :
    ComputableInPolyTime (fun q : (FlatParams × List Bool) × List Bool ↦
        flatDiscreteStep q.1.1 q.1.2 q.2)
      (encPair (encPair encFlatParams encBits) encBits) encBits := by
  simp only [flatDiscreteStep_def]
  let encQ := encPair (encPair encFlatParams encBits) encBits
  refine computableInPolyTime_rangeBits (encIn := encQ) (n := fun q ↦ q.1.1.S)
    (f := fun p ↦ p.1.2.getD p.2 false ||
      (List.range p.1.1.1.S).any fun u ↦
        p.1.2.getD u false && flatDiscreteEdge p.1.1.1 p.1.1.2 u p.2)
    (by fun_prop) ?_
  have hde : ComputableInPolyTime
      (fun r : ((((FlatParams × List Bool) × List Bool) × ℕ) × ℕ) ↦
        flatDiscreteEdge r.1.1.1.1 r.1.1.1.2 r.2 r.1.2)
      (encPair (encPair encQ encUnary) encUnary) encBool :=
    computableInPolyTime_flatDiscreteEdge.comp
      (show ComputableInPolyTime
        (fun r : ((((FlatParams × List Bool) × List Bool) × ℕ) × ℕ) ↦
          ((r.1.1.1.1, r.1.1.1.2), (r.2, r.1.2)))
        (encPair (encPair encQ encUnary) encUnary)
        (encPair (encPair encFlatParams encBits) (encPair encUnary encUnary)) by fun_prop)
  have hany : ComputableInPolyTime
      (fun p : (((FlatParams × List Bool) × List Bool) × ℕ) ↦
        (List.range p.1.1.1.S).any fun u ↦
          p.1.2.getD u false && flatDiscreteEdge p.1.1.1 p.1.1.2 u p.2)
      (encPair encQ encUnary) encBool :=
    ComputableInPolyTime.anyWith (encIn := encPair encQ encUnary)
      (encP := encPair encQ encUnary) (encA := encUnary)
      (test := fun r ↦ r.1.1.2.getD r.2 false && flatDiscreteEdge r.1.1.1.1 r.1.1.1.2 r.2 r.1.2)
      (pt_and (by fun_prop) hde) ComputableInPolyTime.id' (by fun_prop)
  exact pt_or (by fun_prop) hany

/-- `flatCloseDiscrete` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatCloseDiscrete :
    ComputableInPolyTime (fun q : (FlatParams × List Bool) × List Bool ↦
        flatCloseDiscrete q.1.1 q.1.2 q.2)
      (encPair (encPair encFlatParams encBits) encBits) encBits := by
  simp only [flatCloseDiscrete_def]
  refine ComputableInPolyTime.iterateWith
    (encIn := encPair (encPair encFlatParams encBits) encBits)
    (encPar := encPair encFlatParams encBits) (encState := encBits)
    (par := Prod.fst) (count := fun q ↦ q.1.1.S) (init := Prod.snd)
    (step := fun p S ↦ flatDiscreteStep p.1 p.2 S)
    (by fun_prop) (by fun_prop) (by fun_prop) computableInPolyTime_flatDiscreteStep
    (bound := fun q ↦ q.1.1.S + q.2.length)
    (by
      refine ⟨fun n ↦ n + n, by fun_prop, fun ⟨⟨P, B⟩, S⟩ ↦ ?_⟩
      have hS : P.S ≤ (encFlatParams P).length := by
        have h : (encFlatParams P).length =
            (encPair encConcreteTA (encPair encUnary (encPair encUnary (encPair encUnary
              (encPair encUnary encUnary)))) (P.ta, P.K, P.F, P.R, P.S, P.M)).length := rfl
        rw [h]; simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
      simp only [length_encPair, encBits_apply]; omega)
    (fun ⟨⟨P, B⟩, S⟩ i _ ↦ ?_)
  cases i with
  | zero => simp
  | succ k =>
    rw [Function.iterate_succ_apply']
    simp [flatDiscreteStep_def]

/-- `flatEnterOpen` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatEnterOpen :
    ComputableInPolyTime (fun q : FlatParams × List Bool ↦ flatEnterOpen q.1 q.2)
      (encPair encFlatParams encBits) encBits := by
  simp only [flatEnterOpen_def]
  let encQ := encPair encFlatParams encBits
  refine computableInPolyTime_rangeBits (encIn := encQ) (n := fun q ↦ q.1.S)
    (f := fun p ↦ (List.range p.1.1.S).any fun u ↦
      p.1.2.getD u false && flatEnterOpenEdge p.1.1 u p.2)
    (by fun_prop) ?_
  exact ComputableInPolyTime.anyWith
    (encIn := encPair encQ encUnary) (encP := encPair encQ encUnary) (encA := encUnary)
    (test := fun r ↦ r.1.1.2.getD r.2 false && flatEnterOpenEdge r.1.1.1 r.2 r.1.2)
    (pt_and (by fun_prop) (by fun_prop)) ComputableInPolyTime.id' (by fun_prop)

/-- `flatOpenStep` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatOpenStep :
    ComputableInPolyTime (fun q : (FlatParams × List Bool) × List Bool ↦
        flatOpenStep q.1.1 q.1.2 q.2)
      (encPair (encPair encFlatParams encBits) encBits) encBits := by
  simp only [flatOpenStep_def]
  let encQ := encPair (encPair encFlatParams encBits) encBits
  refine computableInPolyTime_rangeBits (encIn := encQ) (n := fun q ↦ q.1.1.S)
    (f := fun p ↦ p.1.2.getD p.2 false ||
      (List.range p.1.1.1.S).any fun u ↦
        p.1.2.getD u false &&
          (flatDiscreteEdge p.1.1.1 p.1.1.2 u p.2 || flatOpenDelayEdge p.1.1.1 u p.2))
    (by fun_prop) ?_
  have hde : ComputableInPolyTime
      (fun r : ((((FlatParams × List Bool) × List Bool) × ℕ) × ℕ) ↦
        flatDiscreteEdge r.1.1.1.1 r.1.1.1.2 r.2 r.1.2)
      (encPair (encPair encQ encUnary) encUnary) encBool :=
    computableInPolyTime_flatDiscreteEdge.comp
      (show ComputableInPolyTime
        (fun r : ((((FlatParams × List Bool) × List Bool) × ℕ) × ℕ) ↦
          ((r.1.1.1.1, r.1.1.1.2), (r.2, r.1.2)))
        (encPair (encPair encQ encUnary) encUnary)
        (encPair (encPair encFlatParams encBits) (encPair encUnary encUnary)) by fun_prop)
  have hany : ComputableInPolyTime
      (fun p : (((FlatParams × List Bool) × List Bool) × ℕ) ↦
        (List.range p.1.1.1.S).any fun u ↦
          p.1.2.getD u false &&
            (flatDiscreteEdge p.1.1.1 p.1.1.2 u p.2 || flatOpenDelayEdge p.1.1.1 u p.2))
      (encPair encQ encUnary) encBool :=
    ComputableInPolyTime.anyWith (encIn := encPair encQ encUnary)
      (encP := encPair encQ encUnary) (encA := encUnary)
      (test := fun r ↦ r.1.1.2.getD r.2 false &&
        (flatDiscreteEdge r.1.1.1.1 r.1.1.1.2 r.2 r.1.2 || flatOpenDelayEdge r.1.1.1.1 r.2 r.1.2))
      (pt_and (by fun_prop) (pt_or hde (by fun_prop))) ComputableInPolyTime.id'
      (by fun_prop)
  exact pt_or (by fun_prop) hany

/-- `flatCloseOpen` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatCloseOpen :
    ComputableInPolyTime (fun q : (FlatParams × List Bool) × List Bool ↦
        flatCloseOpen q.1.1 q.1.2 q.2)
      (encPair (encPair encFlatParams encBits) encBits) encBits := by
  simp only [flatCloseOpen_def]
  refine ComputableInPolyTime.iterateWith
    (encIn := encPair (encPair encFlatParams encBits) encBits)
    (encPar := encPair encFlatParams encBits) (encState := encBits)
    (par := Prod.fst) (count := fun q ↦ q.1.1.S) (init := Prod.snd)
    (step := fun p S ↦ flatOpenStep p.1 p.2 S)
    (by fun_prop) (by fun_prop) (by fun_prop) computableInPolyTime_flatOpenStep
    (bound := fun q ↦ q.1.1.S + q.2.length)
    (by
      refine ⟨fun n ↦ n + n, by fun_prop, fun ⟨⟨P, B⟩, S⟩ ↦ ?_⟩
      have hS : P.S ≤ (encFlatParams P).length := by
        have h : (encFlatParams P).length =
            (encPair encConcreteTA (encPair encUnary (encPair encUnary (encPair encUnary
              (encPair encUnary encUnary)))) (P.ta, P.K, P.F, P.R, P.S, P.M)).length := rfl
        rw [h]; simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
      simp only [length_encPair, encBits_apply]; omega)
    (fun ⟨⟨P, B⟩, S⟩ i _ ↦ ?_)
  cases i with
  | zero => simp
  | succ k =>
    rw [Function.iterate_succ_apply']
    simp [flatOpenStep_def]

/-- `flatAdvancePos` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatAdvancePos :
    ComputableInPolyTime (fun q : FlatParams × List Bool ↦ flatAdvancePos q.1 q.2)
      (encPair encFlatParams encBits) encBits := by
  simp only [flatAdvancePos_def]
  let encQ := encPair encFlatParams encBits
  refine computableInPolyTime_rangeBits (encIn := encQ) (n := fun q ↦ q.1.S)
    (f := fun p ↦ (List.range p.1.1.S).any fun u ↦
      p.1.2.getD u false && flatAdvancePosEdge p.1.1 u p.2)
    (by fun_prop) ?_
  exact ComputableInPolyTime.anyWith
    (encIn := encPair encQ encUnary) (encP := encPair encQ encUnary) (encA := encUnary)
    (test := fun r ↦ r.1.1.2.getD r.2 false && flatAdvancePosEdge r.1.1.1 r.2 r.1.2)
    (pt_and (by fun_prop) (by fun_prop)) ComputableInPolyTime.id' (by fun_prop)

/-- `flatLeaveOpen` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatLeaveOpen :
    ComputableInPolyTime (fun q : FlatParams × List Bool ↦ flatLeaveOpen q.1 q.2)
      (encPair encFlatParams encBits) encBits := by
  simp only [flatLeaveOpen_def]
  let encQ := encPair encFlatParams encBits
  refine computableInPolyTime_rangeBits (encIn := encQ) (n := fun q ↦ q.1.S)
    (f := fun p ↦ (List.range p.1.1.S).any fun u ↦
      p.1.2.getD u false && flatLeaveOpenEdge p.1.1 u p.2)
    (by fun_prop) ?_
  exact ComputableInPolyTime.anyWith
    (encIn := encPair encQ encUnary) (encP := encPair encQ encUnary) (encA := encUnary)
    (test := fun r ↦ r.1.1.2.getD r.2 false && flatLeaveOpenEdge r.1.1.1 r.2 r.1.2)
    (pt_and (by fun_prop) (by fun_prop)) ComputableInPolyTime.id' (by fun_prop)

/-- `flatHasPrivFinal` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatHasPrivFinal :
    ComputableInPolyTime (fun q : FlatParams × List Bool ↦ flatHasPrivFinal q.1 q.2)
      (encPair encFlatParams encBits) encBool := by
  simp only [flatHasPrivFinal_def]
  let encQ := encPair encFlatParams encBits
  exact ComputableInPolyTime.anyWith
    (encIn := encQ) (encP := encQ) (encA := encUnary)
    (test := fun r ↦
      let d := flatDecodeState r.1.1 r.2
      r.1.2.getD r.2 false && d.1 && r.1.1.ta.finalLocs.contains d.2.1)
    (pt_and (pt_and (by fun_prop) (by fun_prop)) (by fun_prop)) ComputableInPolyTime.id'
    (by fun_prop)

/-- `flatHasPubFinal` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatHasPubFinal :
    ComputableInPolyTime (fun q : FlatParams × List Bool ↦ flatHasPubFinal q.1 q.2)
      (encPair encFlatParams encBits) encBool := by
  simp only [flatHasPubFinal_def]
  let encQ := encPair encFlatParams encBits
  exact ComputableInPolyTime.anyWith
    (encIn := encQ) (encP := encQ) (encA := encUnary)
    (test := fun r ↦
      let d := flatDecodeState r.1.1 r.2
      r.1.2.getD r.2 false && (!d.1) && r.1.1.ta.finalLocs.contains d.2.1)
    (pt_and (pt_and (by fun_prop) (pt_not (by fun_prop))) (by fun_prop)) ComputableInPolyTime.id'
    (by fun_prop)

/-- `flatIsOpaqueSet` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatIsOpaqueSet :
    ComputableInPolyTime (fun q : FlatParams × List Bool ↦ flatIsOpaqueSet q.1 q.2)
      (encPair encFlatParams encBits) encBool := by
  simp only [flatIsOpaqueSet_def]
  exact pt_or (pt_not (by fun_prop)) (by fun_prop)

/-- `flatInitIdx` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatInitIdx :
    ComputableInPolyTime flatInitIdx encFlatParams encUnary := by
  change ComputableInPolyTime (fun P ↦ flatInitIdx P) encFlatParams encUnary
  simp only [flatInitIdx_def]
  have hbit : ComputableInPolyTime
      (fun P : FlatParams ↦ if P.ta.privLocs.contains P.ta.initLoc then (1 : ℕ) else 0)
      encFlatParams encUnary :=
    ComputableInPolyTime.ite' (by fun_prop) (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 0)
  have hL : ComputableInPolyTime (fun P : FlatParams ↦ P.ta.numLocs)
      encFlatParams encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun P : FlatParams ↦ P.ta.initLoc)
      encFlatParams encUnary := by fun_prop
  have hR : ComputableInPolyTime (fun P : FlatParams ↦ P.R)
      encFlatParams encUnary := by fun_prop
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hbit hL) hinit) hR

/-- `flatInitVec` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_flatInitVec :
    ComputableInPolyTime flatInitVec encFlatParams encBits := by
  change ComputableInPolyTime (fun P ↦ flatInitVec P) encFlatParams encBits
  simp only [flatInitVec_def]
  exact computableInPolyTime_rangeBits (encIn := encFlatParams) (n := fun P ↦ P.S)
    (f := fun p ↦ decide (p.2 = flatInitIdx p.1)) (by fun_prop) (by fun_prop)

end

end Papers.arxiv_2610_15478
