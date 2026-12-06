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

public import Papers.arxiv_2604_15274.TractabilityMndCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Certificates for `mnd` Reduction and Bit-Carry DP (`arXiv:2604.15274`)

This module proves `ComputableInPolyTime` certificates for the executable clique-type reduction
(`mndReduceVerts`, `mndTypeReps`, `mndTypeSizes`, `mndTypeEdgeBool`, `mndTypeArcBool`) and the
LSB-to-MSB bit-carry ILP dynamic program (`vecAddBool`, `dedupVecs`, `bitCarryVarStep`,
`rhsBitsAt`, `vecParityEq`, `bitCarryRound`, `bitCarrySolve`) used in **Theorem 23**
(`\label{thm:fpt-ndm}`, `paper.tex:923–1037`), under standard Lean axioms.

## Main results

* `Papers.«arxiv-2604.15274».computableInPolyTime_mndReduceVerts`,
  `computableInPolyTime_mndTypeReps`, `computableInPolyTime_mndTypeSizes`,
  `computableInPolyTime_mndTypeEdgeBool`, `computableInPolyTime_mndTypeArcBool`:
  polynomial-time mixed-type reduction and quotient extraction.
* `Papers.«arxiv-2604.15274».computableInPolyTime_bitCarrySolve`: polynomial-time padded bit-carry
  ILP solver.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 1. Shared Encoding-Length and List-Combinator Helpers -/

theorem mnd_encList_le_of_mem_le {α : Type} (enc : α ↪ List Bool) (M : ℕ) (l : List α)
    (hM : ∀ a ∈ l, (enc a).length ≤ M) :
    (encList enc l).length ≤ l.length * (2 * M + 2) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha := hM a List.mem_cons_self
    have hr := ih fun x hx ↦ hM x (List.mem_cons_of_mem _ hx)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have hmul : (rest.length + 1) * (2 * M + 2) = rest.length * (2 * M + 2) + (2 * M + 2) := by
      ring
    omega

theorem mnd_encList_unary_le_of_le (M : ℕ) (l : List ℕ) (hM : ∀ a ∈ l, a ≤ M) :
    (encList encUnary l).length ≤ l.length * (2 * M + 2) :=
  mnd_encList_le_of_mem_le encUnary M l fun a ha ↦ by
    simpa [encUnary_apply] using hM a ha

theorem mnd_encList_mem_le {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α} (ha : a ∈ l) :
    (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => cases ha
  | cons x rest ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | hr
    · omega
    · have := ih hr; omega

theorem mnd_encList_sublist_le {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (h : List.Sublist l₁ l₂) : (encList enc l₁).length ≤ (encList enc l₂).length := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [encList_cons, List.length_append]; omega
  | cons_cons _ _ ih => simp only [encList_cons, List.length_append]; omega

private theorem mnd_dedup_eq_foldl (l : List ℕ) :
    l.dedup = l.reverse.foldl (fun acc v ↦ if decide (v ∈ acc) then acc else v :: acc) [] := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    by_cases h : a ∈ xs
    · simp [List.dedup_cons_of_mem h, h]
    · simp [List.dedup_cons_of_notMem h, h]

theorem computableInPolyTime_mndDedupNat :
    ComputableInPolyTime (fun l : List ℕ ↦ l.dedup) (encList encNat) (encList encNat) := by
  have hrev := ComputableInPolyTime.listReverse encNat
  have hstep : ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ if decide (p.2 ∈ p.1) then p.1 else p.2 :: p.1)
      (encPair (encList encNat) encNat) (encList encNat) :=
    ComputableInPolyTime.ite'
      (by fun_prop : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ decide (p.2 ∈ p.1))
        (encPair (encList encNat) encNat) encBool)
      (ComputableInPolyTime.fst _ _)
      ((ComputableInPolyTime.snd _ _).cons' (ComputableInPolyTime.fst _ _))
  have hfold_le : ∀ (l acc : List ℕ),
      (encList encNat (l.foldl (fun a v ↦ if decide (v ∈ a) then a else v :: a) acc)).length ≤
        (encList encNat acc).length + (encList encNat l).length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons v xs ih =>
      intro acc
      simp only [List.foldl_cons, encList_cons, List.length_append]
      split_ifs
      · exact (ih acc).trans (by omega)
      · exact (ih (v :: acc)).trans (by simp only [encList_cons, List.length_append]; omega)
  have hrev_len : ∀ l : List ℕ, (encList encNat l.reverse).length = (encList encNat l).length := by
    intro l; induction l with
    | nil => rfl
    | cons v xs ih =>
      simp only [List.reverse_cons, encList_append, encList_cons, encList_nil, List.append_nil,
        List.length_append, ih]; omega
  have hfold := ComputableInPolyTime.foldl' hrev (ComputableInPolyTime.const []) hstep
    (B := fun l ↦ (encList encNat l).length)
    (PolyBounded.of_forall_le 1 1 fun _ ↦ by simp)
    (fun l i _ ↦ by
      have h1 := hfold_le (l.reverse.take i) []
      simp only [encList_nil, List.length_nil, zero_add] at h1
      exact h1.trans ((mnd_encList_sublist_le encNat (List.take_sublist i l.reverse)).trans
        (hrev_len l).le))
  exact hfold.of_enc_eq fun l ↦ congrArg (encList encNat) (mnd_dedup_eq_foldl l)

private theorem zipWith_eq_map_range {α β γ : Type*} (f : α → β → γ) (da : α) (db : β)
    (a : List α) (b : List β) :
    List.zipWith f a b =
      (List.range (min a.length b.length)).map fun i ↦ f (a.getD i da) (b.getD i db) := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  simp only [List.length_map, List.length_range, lt_min_iff] at hi2
  rw [List.getElem_zipWith, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi2.1, List.getElem?_eq_getElem hi2.2,
    Option.getD_some, Option.getD_some]

private theorem encNat_getD_eq_bit (b r : ℕ) :
    (encNat b).getD r false = decide ((b / 2 ^ r) % 2 = 1) := by
  induction r generalizing b with
  | zero =>
    rw [encNat_apply, pow_zero, Nat.div_one]
    have h1 := Nat.mod_two_of_bodd b
    have h2 := Nat.bodd_eq_bits_head b
    cases hb : b.bits with
    | nil =>
      rw [hb] at h2
      simp only [List.headI_nil] at h2
      change b.bodd = false at h2
      rw [h2] at h1
      simp [h1]
    | cons x xs =>
      rw [hb] at h2
      simp only [List.headI_cons] at h2
      rw [h2] at h1
      cases x <;> simp [h1]
  | succ r ih =>
    have hdiv : b / 2 ^ (r + 1) = (b / 2) / 2 ^ r := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hdiv, ← ih (b / 2), encNat_apply, encNat_apply]
    have htail := Nat.div2_bits_eq_tail b
    rw [Nat.div2_val] at htail
    rw [htail]
    cases b.bits with
    | nil => simp
    | cons _ _ => rfl

/-! ### 2. Polynomial-Time Certificates for Clique-Type Reduction and Quotient Extraction -/

theorem computableInPolyTime_mndEdgeBool :
    ComputableInPolyTime (fun p : (MixedGraphInstance × ℕ) × ℕ ↦ mndEdgeBool p.1.1 p.1.2 p.2)
      (encPair (encPair encMixedGraphInstance encNat) encNat) encBool :=
  (show ComputableInPolyTime
      (fun p : (MixedGraphInstance × ℕ) × ℕ ↦
        decide (p.1.2 ≠ p.2) &&
          (decide ((p.1.2, p.2) ∈ p.1.1.edges) || decide ((p.2, p.1.2) ∈ p.1.1.edges)) &&
          !decide ((p.1.2, p.2) ∈ p.1.1.arcs) && !decide ((p.2, p.1.2) ∈ p.1.1.arcs))
      (encPair (encPair encMixedGraphInstance encNat) encNat) encBool by
    fun_prop).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_mndArcBool :
    ComputableInPolyTime (fun p : (MixedGraphInstance × ℕ) × ℕ ↦ mndArcBool p.1.1 p.1.2 p.2)
      (encPair (encPair encMixedGraphInstance encNat) encNat) encBool :=
  (show ComputableInPolyTime
      (fun p : (MixedGraphInstance × ℕ) × ℕ ↦
        decide (p.1.2 ≠ p.2) && decide ((p.1.2, p.2) ∈ p.1.1.arcs))
      (encPair (encPair encMixedGraphInstance encNat) encNat) encBool by
    fun_prop).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_sameMixedTypeBool :
    ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦
        sameMixedTypeBool p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encMixedGraphInstance (encList encNat)) encNat) encNat)
      encBool := by
  let encGV := encPair encMixedGraphInstance (encList encNat)
  let encIn := encPair (encPair encGV encNat) encNat
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  let encQ := encPair encIn encNat
  have h1 : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦ decide (q.2 = q.1.1.2))
      encQ encBool := by fun_prop
  have h2 : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦ decide (q.2 = q.1.2))
      encQ encBool := by fun_prop
  have heuw : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦
        mndEdgeBool q.1.1.1.1 q.1.1.2 q.2) encQ encBool :=
    computableInPolyTime_mndEdgeBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦
          ((q.1.1.1.1, q.1.1.2), q.2))
        encQ (encPair (encPair encMixedGraphInstance encNat) encNat))
  have hevw : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦
        mndEdgeBool q.1.1.1.1 q.1.2 q.2) encQ encBool :=
    computableInPolyTime_mndEdgeBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦
          ((q.1.1.1.1, q.1.2), q.2))
        encQ (encPair (encPair encMixedGraphInstance encNat) encNat))
  have hawu : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦
        mndArcBool q.1.1.1.1 q.2 q.1.1.2) encQ encBool :=
    computableInPolyTime_mndArcBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦
          ((q.1.1.1.1, q.2), q.1.1.2))
        encQ (encPair (encPair encMixedGraphInstance encNat) encNat))
  have hawv : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦
        mndArcBool q.1.1.1.1 q.2 q.1.2) encQ encBool :=
    computableInPolyTime_mndArcBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦
          ((q.1.1.1.1, q.2), q.1.2))
        encQ (encPair (encPair encMixedGraphInstance encNat) encNat))
  have hauw : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦
        mndArcBool q.1.1.1.1 q.1.1.2 q.2) encQ encBool :=
    computableInPolyTime_mndArcBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦
          ((q.1.1.1.1, q.1.1.2), q.2))
        encQ (encPair (encPair encMixedGraphInstance encNat) encNat))
  have havw : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦
        mndArcBool q.1.1.1.1 q.1.2 q.2) encQ encBool :=
    computableInPolyTime_mndArcBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun q : (((MixedGraphInstance × List ℕ) × ℕ) × ℕ) × ℕ ↦
          ((q.1.1.1.1, q.1.2), q.2))
        encQ (encPair (encPair encMixedGraphInstance encNat) encNat))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' h1 h2)
        (ComputableInPolyTime.beq heuw hevw))
      (ComputableInPolyTime.beq hawu hawv))
    (ComputableInPolyTime.beq hauw havw)

theorem computableInPolyTime_mndMergeStep :
    ComputableInPolyTime (fun p : MixedGraphInstance × List ℕ ↦ mndMergeStep p.1 p.2)
      (encPair encMixedGraphInstance (encList encNat)) (encList encNat) := by
  let encIn := encPair encMixedGraphInstance (encList encNat)
  have hcands : ComputableInPolyTime
      (fun p : MixedGraphInstance × List ℕ ↦
        p.2.filter fun v ↦
          p.2.any fun u ↦ decide (u ≠ v) && sameMixedTypeBool p.1 p.2 u v && !mndEdgeBool p.1 u v)
      encIn (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    let encQ := encPair (encPair encIn encNat) encNat
    have hne : ComputableInPolyTime
        (fun q : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦ decide (q.2 ≠ q.1.2)) encQ encBool :=
      ComputableInPolyTime.decide_ne (by fun_prop) (by fun_prop)
    have hsame : ComputableInPolyTime
        (fun q : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦
          sameMixedTypeBool q.1.1.1 q.1.1.2 q.2 q.1.2) encQ encBool :=
      computableInPolyTime_sameMixedTypeBool.comp
        (by fun_prop : ComputableInPolyTime
          (fun q : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦ ((q.1.1, q.2), q.1.2))
          encQ (encPair (encPair encIn encNat) encNat))
    have hnoedge : ComputableInPolyTime
        (fun q : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦ !mndEdgeBool q.1.1.1 q.2 q.1.2)
        encQ encBool :=
      ComputableInPolyTime.bool_not.comp (computableInPolyTime_mndEdgeBool.comp
        (by fun_prop : ComputableInPolyTime
          (fun q : ((MixedGraphInstance × List ℕ) × ℕ) × ℕ ↦ ((q.1.1.1, q.2), q.1.2))
          encQ (encPair (encPair encMixedGraphInstance encNat) encNat)))
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hne hsame) hnoedge
  have hhd : ComputableInPolyTime
      (fun p : MixedGraphInstance × List ℕ ↦
        (p.2.filter fun v ↦
          p.2.any fun u ↦
            decide (u ≠ v) && sameMixedTypeBool p.1 p.2 u v && !mndEdgeBool p.1 u v).headD 0)
      encIn encNat :=
    (ComputableInPolyTime.headD 0).comp hcands
  have hfilt : ComputableInPolyTime
      (fun p : MixedGraphInstance × List ℕ ↦
        p.2.filter fun w ↦
          decide (w ≠ (p.2.filter fun v ↦
            p.2.any fun u ↦
              decide (u ≠ v) && sameMixedTypeBool p.1 p.2 u v && !mndEdgeBool p.1 u v).headD 0))
      encIn (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.decide_ne (by fun_prop) (hhd.comp (by fun_prop))
  have hres := ComputableInPolyTime.ite'
    ((ComputableInPolyTime.listIsEmpty' encNat).comp hcands)
    (ComputableInPolyTime.snd encMixedGraphInstance (encList encNat)) hfilt
  exact hres.of_enc_eq fun p ↦ congrArg (encList encNat) (mndMergeStep_eq_filter_headD p.1 p.2)

theorem computableInPolyTime_mndReduceVerts :
    ComputableInPolyTime mndReduceVerts encMixedGraphInstance (encList encNat) := by
  have hV₀ : ComputableInPolyTime (fun G : MixedGraphInstance ↦ G.vertices.dedup)
      encMixedGraphInstance (encList encNat) :=
    computableInPolyTime_mndDedupNat.comp (by fun_prop)
  have hstep_sub : ∀ (G : MixedGraphInstance) (V : List ℕ),
      List.Sublist (mndMergeStep G V) V := by
    intro G V; rw [mndMergeStep_eq_filter_headD]; dsimp only
    split_ifs
    · exact List.Sublist.refl V
    · exact List.filter_sublist
  have hiter_sub : ∀ (G : MixedGraphInstance) (i : ℕ),
      List.Sublist ((mndMergeStep G)^[i] G.vertices.dedup) G.vertices.dedup := by
    intro G i; induction i with
    | zero => exact List.Sublist.refl _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (hstep_sub G _).trans ih
  refine ComputableInPolyTime.iterateWith (encIn := encMixedGraphInstance)
    (par := id)
    (count := fun G : MixedGraphInstance ↦ G.vertices.dedup.length)
    (init := fun G : MixedGraphInstance ↦ G.vertices.dedup)
    (step := mndMergeStep)
    ComputableInPolyTime.id'
    ((ComputableInPolyTime.length_list encNat).comp hV₀)
    hV₀
    computableInPolyTime_mndMergeStep
    (bound := fun G ↦ (encMixedGraphInstance G).length)
    (PolyBounded.of_forall_le 1 1 fun _ ↦ by simp)
    (fun G i _ ↦ ?_)
  calc (encList encNat ((mndMergeStep G)^[i] G.vertices.dedup)).length
      ≤ (encList encNat G.vertices.dedup).length := mnd_encList_sublist_le encNat (hiter_sub G i)
    _ ≤ (encList encNat G.vertices).length := mnd_encList_sublist_le encNat (List.dedup_sublist _)
    _ ≤ (encMixedGraphInstance G).length := by enc_len [encMixedGraphInstance_apply]

theorem computableInPolyTime_mndTypeReps :
    ComputableInPolyTime (fun p : MixedGraphInstance × List ℕ ↦ mndTypeReps p.1 p.2)
      (encPair encMixedGraphInstance (encList encNat)) (encList encNat) := by
  let encIn := encPair encMixedGraphInstance (encList encNat)
  let encStep := encPair (encPair encIn (encList encNat)) encNat
  have hstep : ComputableInPolyTime
      (fun s : ((MixedGraphInstance × List ℕ) × List ℕ) × ℕ ↦
        if s.1.2.any (fun r ↦ sameMixedTypeBool s.1.1.1 s.1.1.2 r s.2) then s.1.2
        else s.1.2 ++ [s.2])
      encStep (encList encNat) := by
    have hany : ComputableInPolyTime
        (fun s : ((MixedGraphInstance × List ℕ) × List ℕ) × ℕ ↦
          s.1.2.any (fun r ↦ sameMixedTypeBool s.1.1.1 s.1.1.2 r s.2))
        encStep encBool := by
      refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
      exact computableInPolyTime_sameMixedTypeBool.comp
        (by fun_prop : ComputableInPolyTime
          (fun q : (((MixedGraphInstance × List ℕ) × List ℕ) × ℕ) × ℕ ↦
            ((q.1.1.1, q.2), q.1.2))
          (encPair encStep encNat) (encPair (encPair encIn encNat) encNat))
    exact ComputableInPolyTime.ite' hany (by fun_prop)
      (ComputableInPolyTime.listAppend' (by fun_prop)
        ((ComputableInPolyTime.snd _ _).cons' (ComputableInPolyTime.const [])))
  have hfold_le : ∀ (G : MixedGraphInstance) (V xs acc : List ℕ),
      (encList encNat (xs.foldl (fun reps v ↦
        if reps.any (fun r ↦ sameMixedTypeBool G V r v) then reps else reps ++ [v]) acc)).length ≤
        (encList encNat acc).length + (encList encNat xs).length := by
    intro G V xs; induction xs with
    | nil => intro acc; simp
    | cons v rest ih =>
      intro acc
      simp only [List.foldl_cons, encList_cons, List.length_append]
      split_ifs
      · exact (ih acc).trans (by omega)
      · exact (ih (acc ++ [v])).trans (by
          simp only [encList_append, encList_cons, encList_nil, List.length_append,
            List.length_nil]; omega)
  exact ComputableInPolyTime.foldlWith (encIn := encIn)
    (par := id) (list := Prod.snd) (init := fun _ ↦ ([] : List ℕ))
    (step := fun par reps v ↦
      if reps.any (fun r ↦ sameMixedTypeBool par.1 par.2 r v) then reps else reps ++ [v])
    ComputableInPolyTime.id' (by fun_prop) (ComputableInPolyTime.const []) hstep
    (B := fun p ↦ (encIn p).length)
    (PolyBounded.of_forall_le 1 1 fun _ ↦ by simp)
    (fun p i _ ↦ by
      have h1 := hfold_le p.1 p.2 (p.2.take i) []
      simp only [encList_nil, List.length_nil, zero_add] at h1
      have h2 : (encList encNat p.2).length ≤ (encIn p).length := by enc_len [encIn]
      exact h1.trans ((mnd_encList_sublist_le encNat (List.take_sublist i p.2)).trans h2))

theorem computableInPolyTime_mndTypeSizes :
    ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × List ℕ ↦ mndTypeSizes p.1.1 p.1.2 p.2)
      (encPair (encPair encMixedGraphInstance (encList encNat)) (encList encNat))
      (encList encUnary) := by
  let encGV := encPair encMixedGraphInstance (encList encNat)
  let encIn := encPair encGV (encList encNat)
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  refine (ComputableInPolyTime.length_list encNat).comp ?_
  refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
  exact computableInPolyTime_sameMixedTypeBool.comp
    (by fun_prop : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × List ℕ) × ℕ) × ℕ ↦ ((q.1.1.1, q.1.2), q.2))
      (encPair (encPair encIn encNat) encNat) (encPair (encPair encGV encNat) encNat))

theorem computableInPolyTime_mndTypeEdgeBool :
    ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ mndTypeEdgeBool p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encMixedGraphInstance (encList encNat)) (encPair encUnary encUnary))
      encBool := by
  let encIn := encPair (encPair encMixedGraphInstance (encList encNat)) (encPair encUnary encUnary)
  have hu : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.1.2.getD p.2.1 0) encIn encNat :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hv : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.1.2.getD p.2.2 0) encIn encNat :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hne : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ decide (p.2.1 ≠ p.2.2)) encIn encBool :=
    ComputableInPolyTime.decide_ne (by fun_prop) (by fun_prop)
  have he := computableInPolyTime_mndEdgeBool.comp
    (((by fun_prop : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.1.1) encIn
      encMixedGraphInstance).prod hu).prod hv)
  exact ComputableInPolyTime.bool_and' hne he

theorem computableInPolyTime_mndTypeArcBool :
    ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ mndTypeArcBool p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encMixedGraphInstance (encList encNat)) (encPair encUnary encUnary))
      encBool := by
  let encIn := encPair (encPair encMixedGraphInstance (encList encNat)) (encPair encUnary encUnary)
  have hu : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.1.2.getD p.2.1 0) encIn encNat :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hv : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.1.2.getD p.2.2 0) encIn encNat :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  exact computableInPolyTime_mndArcBool.comp
    (((by fun_prop : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.1.1) encIn
      encMixedGraphInstance).prod hu).prod hv)

/-! ### 3. Polynomial-Time Certificates for the Bit-Carry ILP Dynamic Program -/

theorem computableInPolyTime_vecAddBool :
    ComputableInPolyTime (fun p : List ℕ × List Bool ↦ vecAddBool p.1 p.2)
      (encPair (encList encUnary) (encList encBool)) (encList encUnary) := by
  let encIn := encPair (encList encUnary) (encList encBool)
  have hmin : ComputableInPolyTime (fun p : List ℕ × List Bool ↦ min p.1.length p.2.length)
      encIn encUnary :=
    ComputableInPolyTime.unary_min'
      ((ComputableInPolyTime.length_list encUnary).comp (by fun_prop))
      ((ComputableInPolyTime.length_list encBool).comp (by fun_prop))
  have hmap : ComputableInPolyTime
      (fun p : List ℕ × List Bool ↦
        (List.range (min p.1.length p.2.length)).map fun i ↦
          if p.2.getD i false then p.1.getD i 0 + 1 else p.1.getD i 0)
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hmin) ?_
    have hb : ComputableInPolyTime (fun q : (List ℕ × List Bool) × ℕ ↦ q.1.2.getD q.2 false)
        (encPair encIn encUnary) encBool :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) false
    have ha : ComputableInPolyTime (fun q : (List ℕ × List Bool) × ℕ ↦ q.1.1.getD q.2 0)
        (encPair encIn encUnary) encUnary :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
    exact ComputableInPolyTime.ite' hb
      (ComputableInPolyTime.unary_add' ha (ComputableInPolyTime.const 1)) ha
  exact hmap.of_enc_eq fun p ↦ congrArg (encList encUnary) <| by
    rw [vecAddBool_eq_zipWith]
    exact zipWith_eq_map_range (fun a b ↦ if b then a + 1 else a) 0 false p.1 p.2

theorem computableInPolyTime_dedupVecs :
    ComputableInPolyTime dedupVecs (encList (encList encUnary)) (encList (encList encUnary)) := by
  let encV := encList encUnary
  let encL := encList encV
  have hrev := ComputableInPolyTime.listReverse encV
  have hstep : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ ↦ if decide (p.2 ∈ p.1) then p.1 else p.2 :: p.1)
      (encPair encL encV) encL :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_mem (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.fst _ _)
      ((ComputableInPolyTime.snd _ _).cons' (ComputableInPolyTime.fst _ _))
  have hfold_le : ∀ (l acc : List (List ℕ)),
      (encL (l.foldl (fun a v ↦ if decide (v ∈ a) then a else v :: a) acc)).length ≤
        (encL acc).length + (encL l).length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons v xs ih =>
      intro acc
      simp only [List.foldl_cons, encL, encList_cons, List.length_append]
      split_ifs
      · exact (ih acc).trans (by dsimp only [encL]; omega)
      · exact (ih (v :: acc)).trans (by simp only [encL, encList_cons, List.length_append]; omega)
  have hrev_len : ∀ l : List (List ℕ), (encL l.reverse).length = (encL l).length := by
    intro l; induction l with
    | nil => rfl
    | cons v xs ih =>
      simp only [List.reverse_cons, encL, encList_append, encList_cons, encList_nil,
        List.append_nil, List.length_append] at ih ⊢; omega
  exact ComputableInPolyTime.foldl' hrev (ComputableInPolyTime.const []) hstep
    (B := fun l ↦ (encL l).length)
    (PolyBounded.of_forall_le 1 1 fun _ ↦ by simp [encL, encV])
    (fun l i _ ↦ by
      have h1 := hfold_le (l.reverse.take i) []
      simp only [encL, encList_nil, List.length_nil, zero_add] at h1
      exact h1.trans ((mnd_encList_sublist_le encV (List.take_sublist i l.reverse)).trans
        (hrev_len l).le))

theorem computableInPolyTime_bitCarryVarStep :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × List Bool ↦ bitCarryVarStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encUnary))) (encList encBool))
      (encList (encList encUnary)) := by
  let encV := encList encUnary
  let encL := encList encV
  let encIn := encPair (encPair encUnary encL) (encList encBool)
  refine ComputableInPolyTime.listTakeWithInput ?_ (by fun_prop)
  refine computableInPolyTime_dedupVecs.comp ?_
  refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
  have hadd : ComputableInPolyTime
      (fun q : ((ℕ × List (List ℕ)) × List Bool) × List ℕ ↦ vecAddBool q.2 q.1.2)
      (encPair encIn encV) encV :=
    computableInPolyTime_vecAddBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun q : ((ℕ × List (List ℕ)) × List Bool) × List ℕ ↦ (q.2, q.1.2))
        (encPair encIn encV) (encPair encV (encList encBool)))
  exact (ComputableInPolyTime.snd encIn encV).cons'
    (hadd.cons' (ComputableInPolyTime.const []))

theorem computableInPolyTime_rhsBitsAt :
    ComputableInPolyTime (fun p : List ℕ × ℕ ↦ rhsBitsAt p.1 p.2)
      (encPair (encList encUnary) encUnary) (encList encBool) := by
  let encIn := encPair (encList encUnary) encUnary
  have hmap : ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ p.1.map fun b ↦ (encNat b).getD p.2 false)
      encIn (encList encBool) := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have hbits : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ ↦ encNat q.2)
        (encPair encIn encUnary) encBits :=
      (ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ ↦ rfl).comp
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
    exact ComputableInPolyTime.bitsGetDWithInput hbits (by fun_prop) false
  exact hmap.of_enc_eq fun p ↦ congrArg (encList encBool) <| by
    rw [rhsBitsAt_eq]
    exact List.map_congr_left fun b _ ↦ (encNat_getD_eq_bit b p.2).symm

theorem computableInPolyTime_vecParityEq :
    ComputableInPolyTime (fun p : List ℕ × List Bool ↦ vecParityEq p.1 p.2)
      (encPair (encList encUnary) (encList encBool)) encBool := by
  let encIn := encPair (encList encUnary) (encList encBool)
  have hmin : ComputableInPolyTime (fun p : List ℕ × List Bool ↦ min p.1.length p.2.length)
      encIn encUnary :=
    ComputableInPolyTime.unary_min'
      ((ComputableInPolyTime.length_list encUnary).comp (by fun_prop))
      ((ComputableInPolyTime.length_list encBool).comp (by fun_prop))
  have hall : ComputableInPolyTime
      (fun p : List ℕ × List Bool ↦
        ((List.range (min p.1.length p.2.length)).map fun i ↦
          decide (p.1.getD i 0 % 2 = 1) == p.2.getD i false).all id)
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput ?_ (by fun_prop)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hmin) ?_
    let encQ := encPair encIn encUnary
    have ha : ComputableInPolyTime (fun q : (List ℕ × List Bool) × ℕ ↦ q.1.1.getD q.2 0)
        encQ encUnary :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
    have hb : ComputableInPolyTime (fun q : (List ℕ × List Bool) × ℕ ↦ q.1.2.getD q.2 false)
        encQ encBool :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) false
    have hmod : ComputableInPolyTime (fun q : (List ℕ × List Bool) × ℕ ↦ q.1.1.getD q.2 0 % 2)
        encQ encUnary :=
      ComputableInPolyTime.unary_mod' ha (ComputableInPolyTime.const 2)
    have hodd : ComputableInPolyTime
        (fun q : (List ℕ × List Bool) × ℕ ↦ decide (q.1.1.getD q.2 0 % 2 = 1)) encQ encBool :=
      ComputableInPolyTime.decide_eq' hmod (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.beq hodd hb
  exact hall.of_enc_eq fun p ↦ congrArg encBool <| by
    rw [vecParityEq_eq_zipWith]
    rw [zipWith_eq_map_range (fun a b ↦ decide (a % 2 = 1) == b) 0 false p.1 p.2]

private theorem bitCarryVarStep_fold_bounds (P : ℕ) (l : List (List Bool))
    (init : List (List ℕ)) (R M : ℕ)
    (hinit : ∀ c ∈ init, c.length ≤ R ∧ ∀ a ∈ c, a ≤ M) :
    let out := l.foldl (bitCarryVarStep P) init
    out.length ≤ max init.length P ∧
    ∀ c ∈ out, c.length ≤ R ∧ ∀ a ∈ c, a ≤ M + l.length := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨le_max_left _ _, fun c hc ↦ hinit c hc⟩
  | append_singleton xs col ih =>
    dsimp only at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨(List.length_take_le P _).trans (le_max_right _ _), fun c hc ↦ ?_⟩
    have hc1 := List.mem_of_mem_take hc
    rw [dedupVecs_mem_iff, List.mem_flatMap] at hc1
    obtain ⟨c', hc', hmem⟩ := hc1
    obtain ⟨hcl, hcb⟩ := ih.2 c' hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨hcl, fun a ha ↦ (hcb a ha).trans (by simp)⟩
    · refine ⟨by rw [length_vecAddBool]; omega, fun a ha ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi_lt : i < c'.length ∧ i < col.length := by
        simpa [length_vecAddBool, lt_min_iff] using hi
      rw [getElem_vecAddBool]
      have := hcb _ (List.getElem_mem hi_lt.1)
      split_ifs <;> simp <;> omega

private abbrev BCRPar := (List (List Bool) × List ℕ) × ℕ
private abbrev BCRIn := (BCRPar × List (List ℕ)) × ℕ

theorem computableInPolyTime_bitCarryRound :
    ComputableInPolyTime
      (fun p : (((List (List Bool) × List ℕ) × ℕ) × List (List ℕ)) × ℕ ↦
        bitCarryRound p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encList (encList encBool)) (encList encUnary)) encUnary)
        (encList (encList encUnary))) encUnary)
      (encList (encList encUnary)) := by
  let encV := encList encUnary
  let encL := encList encV
  let encPar := encPair (encPair (encList (encList encBool)) (encList encUnary)) encUnary
  let encIn := encPair (encPair encPar encL) encUnary
  have hexp : ComputableInPolyTime
      (fun p : BCRIn ↦ p.1.1.1.1.foldl (bitCarryVarStep p.1.1.2) p.1.2)
      encIn encL := by
    refine ComputableInPolyTime.foldlWith (encIn := encIn)
      (par := fun p : BCRIn ↦ p.1.1.2)
      (list := fun p : BCRIn ↦ p.1.1.1.1)
      (init := fun p : BCRIn ↦ p.1.2)
      (step := fun P cur col ↦ bitCarryVarStep P cur col)
      (by fun_prop) (by fun_prop) (by fun_prop)
      computableInPolyTime_bitCarryVarStep
      (B := fun p : BCRIn ↦
        ((encIn p).length + 1) * (2 * ((encIn p).length * (2 * (2 * (encIn p).length) + 2)) + 2))
      (PolyBounded.of_forall_le 64 3 fun p ↦ by
        set L := (encIn p).length
        have h : (L + 1) * (2 * (L * (2 * (2 * L) + 2)) + 2) +
            (56 * L ^ 3 + 180 * L ^ 2 + 186 * L + 62) = 64 * (L + 1) ^ 3 := by ring
        omega)
      (fun p i _ ↦ ?_)
    set L := (encIn p).length
    have hcar_enc : (encL p.1.2).length ≤ L := by
      dsimp only [L]; enc_len [encIn, encPar, encL, encV]
    have hcols_len : p.1.1.1.1.length ≤ L := by
      calc p.1.1.1.1.length ≤ (encList (encList encBool) p.1.1.1.1).length :=
            length_le_length_encList _ _
        _ ≤ L := by dsimp only [L]; enc_len [encIn, encPar, encL, encV]
    have hP_le : p.1.1.2 ≤ L := by
      have : p.1.1.2 = (encUnary p.1.1.2).length := by simp [encUnary_apply]
      rw [this]; dsimp only [L]; enc_len [encIn, encPar, encL, encV]
    have hcar_len : p.1.2.length ≤ L := (length_le_length_encList encV p.1.2).trans hcar_enc
    have hinit_bd : ∀ c ∈ p.1.2, c.length ≤ L ∧ ∀ a ∈ c, a ≤ L := fun c hc ↦ by
      have hc_enc : (encV c).length ≤ L := (mnd_encList_mem_le encV hc).trans hcar_enc
      refine ⟨(length_le_length_encList encUnary c).trans hc_enc, fun a ha ↦ ?_⟩
      have ha_enc : (encUnary a).length ≤ L := (mnd_encList_mem_le encUnary ha).trans hc_enc
      simpa [encUnary_apply] using ha_enc
    obtain ⟨hl, hm⟩ := bitCarryVarStep_fold_bounds p.1.1.2 (p.1.1.1.1.take i) p.1.2 L L hinit_bd
    have htake_le : (p.1.1.1.1.take i).length ≤ L :=
      ((List.length_take).le.trans (Nat.min_le_right _ _)).trans hcols_len
    have h1 := mnd_encList_le_of_mem_le encV (L * (2 * (2 * L) + 2)) _ (fun c hc ↦ by
      obtain ⟨hcl, hca⟩ := hm c hc
      exact (mnd_encList_unary_le_of_le (2 * L) c fun a ha ↦ (hca a ha).trans (by omega)).trans
        (Nat.mul_le_mul_right _ hcl))
    exact h1.trans (Nat.mul_le_mul_right _ (hl.trans (by omega)))
  have hbits : ComputableInPolyTime (fun p : BCRIn ↦ rhsBitsAt p.1.1.1.2 p.2)
      encIn (encList encBool) :=
    computableInPolyTime_rhsBitsAt.comp
      (by fun_prop : ComputableInPolyTime
        (fun p : BCRIn ↦ (p.1.1.1.2, p.2)) encIn (encPair (encList encUnary) encUnary))
  have hmatch : ComputableInPolyTime
      (fun p : BCRIn ↦
        (p.1.1.1.1.foldl (bitCarryVarStep p.1.1.2) p.1.2).filter fun c ↦
          vecParityEq c (rhsBitsAt p.1.1.1.2 p.2))
      encIn encL := by
    refine ComputableInPolyTime.filterWithInput hexp ?_
    exact computableInPolyTime_vecParityEq.comp
      ((ComputableInPolyTime.snd encIn encV).prod (hbits.comp (by fun_prop)))
  have hdiv : ComputableInPolyTime
      (fun p : BCRIn ↦
        ((p.1.1.1.1.foldl (bitCarryVarStep p.1.1.2) p.1.2).filter fun c ↦
          vecParityEq c (rhsBitsAt p.1.1.1.2 p.2)).map fun c ↦ c.map (· / 2))
      encIn encL := by
    refine ComputableInPolyTime.mapWithInput hmatch ?_
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd encIn encV) ?_
    exact (ComputableInPolyTime.unary_div_const 2).comp (by fun_prop)
  exact ComputableInPolyTime.listTakeWithInput (computableInPolyTime_dedupVecs.comp hdiv)
    (by fun_prop)

private abbrev BCSIn := ((List (List Bool) × List ℕ) × ℕ) × ℕ

theorem computableInPolyTime_bitCarrySolve :
    ComputableInPolyTime
      (fun p : ((List (List Bool) × List ℕ) × ℕ) × ℕ ↦
        bitCarrySolve p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList encBool)) (encList encUnary)) encUnary) encUnary)
      encBool := by
  let encV := encList encUnary
  let encL := encList encV
  let encCR := encPair (encList (encList encBool)) (encList encUnary)
  let encIn := encPair (encPair encCR encUnary) encUnary
  have hzero : ComputableInPolyTime (fun p : BCSIn ↦ List.replicate p.1.1.2.length 0) encIn encV :=
    ComputableInPolyTime.replicate (by fun_prop) (ComputableInPolyTime.const 0)
  have hfinal : ComputableInPolyTime
      (fun p : BCSIn ↦
        (List.range p.1.2).foldl (bitCarryRound p.1.1.1 p.1.1.2 p.2)
          [List.replicate p.1.1.2.length 0])
      encIn encL := by
    refine ComputableInPolyTime.foldlWith (encIn := encIn)
      (par := fun p : BCSIn ↦ (p.1.1, p.2))
      (list := fun p : BCSIn ↦ List.range p.1.2)
      (init := fun p : BCSIn ↦ [List.replicate p.1.1.2.length 0])
      (step := fun par carries r ↦ bitCarryRound par.1.1 par.1.2 par.2 carries r)
      (by fun_prop) (by fun_prop)
      (hzero.cons' (ComputableInPolyTime.const []))
      computableInPolyTime_bitCarryRound
      (B := fun p : BCSIn ↦
        (p.2 + 1) * (2 * (p.1.1.2.length * (2 * p.1.1.1.length + 2)) + 2))
      (PolyBounded.of_forall_le 64 3 fun p ↦ by
        set L := (encIn p).length
        have hP : p.2 ≤ L := by
          have : p.2 = (encUnary p.2).length := by simp [encUnary_apply]
          rw [this]; dsimp only [L]; enc_len [encIn, encCR]
        have hR : p.1.1.2.length ≤ L := by
          calc p.1.1.2.length ≤ (encList encUnary p.1.1.2).length := length_le_length_encList _ _
            _ ≤ L := by dsimp only [L]; enc_len [encIn, encCR]
        have hN : p.1.1.1.length ≤ L := by
          calc p.1.1.1.length ≤ (encList (encList encBool) p.1.1.1).length :=
                length_le_length_encList _ _
            _ ≤ L := by dsimp only [L]; enc_len [encIn, encCR]
        have h1 : (p.2 + 1) * (2 * (p.1.1.2.length * (2 * p.1.1.1.length + 2)) + 2) ≤
            (L + 1) * (2 * (L * (2 * L + 2)) + 2) :=
          Nat.mul_le_mul (by omega) (by
            have := Nat.mul_le_mul hR (show 2 * p.1.1.1.length + 2 ≤ 2 * L + 2 by omega); omega)
        have h2 : (L + 1) * (2 * (L * (2 * L + 2)) + 2) ≤ 64 * (L + 1) ^ 3 := by
          have : (L + 1) * (2 * (L * (2 * L + 2)) + 2) +
              (60 * L ^ 3 + 184 * L ^ 2 + 186 * L + 62) = 64 * (L + 1) ^ 3 := by ring
          omega
        exact h1.trans h2)
      (fun p i _ ↦ ?_)
    rw [List.take_range]
    have hinv : ∀ t,
        let st := (List.range t).foldl (bitCarryRound p.1.1.1 p.1.1.2 p.2)
          [List.replicate p.1.1.2.length 0]
        st.length ≤ max 1 p.2 ∧
        ∀ c ∈ st, c.length ≤ p.1.1.2.length ∧ ∀ a ∈ c, a ≤ p.1.1.1.length := by
      intro t; induction t with
      | zero =>
        refine ⟨by simp, fun c hc ↦ ?_⟩
        rw [List.mem_singleton.mp hc]
        refine ⟨by simp, fun a ha ↦ ?_⟩
        rw [List.eq_of_mem_replicate ha]; exact Nat.zero_le _
      | succ t ih =>
        dsimp only at ih ⊢
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, bitCarryRound_eq]
        refine ⟨(List.length_take_le p.2 _).trans (le_max_right 1 p.2), fun c hc ↦ ?_⟩
        have hc1 := List.mem_of_mem_take hc
        rw [dedupVecs_mem_iff, List.mem_map] at hc1
        obtain ⟨s, hs, rfl⟩ := hc1
        have hs_exp := (List.mem_filter.mp hs).1
        obtain ⟨_, hexp_bd⟩ := bitCarryVarStep_fold_bounds p.2 p.1.1.1 _ p.1.1.2.length
          p.1.1.1.length ih.2
        obtain ⟨hsl, hsa⟩ := hexp_bd s hs_exp
        refine ⟨by simpa using hsl, fun a ha ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have hx_le := hsa x hx
        omega
    obtain ⟨hl, hm⟩ := hinv (min i p.1.2)
    have h1 := mnd_encList_le_of_mem_le encV (p.1.1.2.length * (2 * p.1.1.1.length + 2)) _
      (fun c hc ↦ by
        obtain ⟨hcl, hca⟩ := hm c hc
        exact (mnd_encList_unary_le_of_le p.1.1.1.length c hca).trans
          (Nat.mul_le_mul_right _ hcl))
    exact h1.trans (Nat.mul_le_mul_right _ (hl.trans (by omega)))
  exact ComputableInPolyTime.decide_mem hfinal hzero

end Papers.arxiv_2604_15274
