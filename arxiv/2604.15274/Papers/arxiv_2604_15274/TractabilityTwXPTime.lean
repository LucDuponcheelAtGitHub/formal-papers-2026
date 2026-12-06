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

public import Papers.arxiv_2604_15274.TractabilityTwXPCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Certificates for Treewidth `XP` Primitives (`arXiv:2604.15274`)

This module proves `ComputableInPolyTime` certificates for the core executable primitives of the
treewidth `XP` dynamic program (`xpCappedBudget`, `xpEdgeBool`, `xpArcBool`, `xpUndirAdj`,
`xpComp`, `xpInsert`, `xpSubsets`, `xpColorings`, `xpExtendCol`, `xpValidExt`, `xpProperOn`, and
`xpGoodTD`) under standard Lean axioms.

## Main results

* `Papers.«arxiv-2604.15274».computableInPolyTime_dedupNat'`, `computableInPolyTime_xpCappedBudget`,
  `computableInPolyTime_xpComp`, `computableInPolyTime_xpSubsets`,
  `computableInPolyTime_xpColorings`, `computableInPolyTime_xpGoodTD`: polynomial-time certificates
  consumed by `TractabilityTwXP`.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 1. Generic Encoding-Length Helpers and Polynomial-Time Certificates -/

theorem encList_le_of_mem_le {α : Type} (enc : α ↪ List Bool) (M : ℕ) (l : List α)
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

theorem encList_unary_le_of_le (M : ℕ) (l : List ℕ) (hM : ∀ a ∈ l, a ≤ M) :
    (encList encUnary l).length ≤ l.length * (2 * M + 2) :=
  encList_le_of_mem_le encUnary M l fun a ha ↦ by
    simpa [encUnary_apply] using hM a ha

private theorem getLastD_eq_reverse_headD (l : List ℕ) (d : ℕ) :
    l.getLastD d = l.reverse.headD d := by
  induction l generalizing d with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      have hne : (b :: ys).reverse ≠ [] := by simp
      have hhd : ∀ (m : List ℕ) (c e : ℕ), m ≠ [] → (m ++ [c]).headD e = m.headD e := by
        intro m c e hm; cases m with | nil => exact (hm rfl).elim | cons _ _ => rfl
      have hhd_eq : ∀ (m : List ℕ) (e₁ e₂ : ℕ), m ≠ [] → m.headD e₁ = m.headD e₂ := by
        intro m e₁ e₂ hm; cases m with | nil => exact (hm rfl).elim | cons _ _ => rfl
      rw [List.getLastD_cons, ih a]
      conv_rhs => rw [List.reverse_cons]
      rw [hhd _ _ _ hne, hhd_eq _ a d hne]

private theorem dedup_eq_foldl' (l : List ℕ) :
    l.dedup = l.reverse.foldl (fun acc v ↦ if decide (v ∈ acc) then acc else v :: acc) [] := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    by_cases h : a ∈ xs
    · simp [List.dedup_cons_of_mem h, h]
    · simp [List.dedup_cons_of_notMem h, h]

theorem computableInPolyTime_dedupNat' :
    ComputableInPolyTime (fun l : List ℕ ↦ l.dedup) (encList encNat) (encList encNat) := by
  have hrev := ComputableInPolyTime.listReverse encNat
  have hstep : ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ if decide (p.2 ∈ p.1) then p.1 else p.2 :: p.1)
      (encPair (encList encNat) encNat) (encList encNat) := by
    have hmem : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ decide (p.2 ∈ p.1))
        (encPair (encList encNat) encNat) encBool := by fun_prop
    exact ComputableInPolyTime.ite' hmem (ComputableInPolyTime.fst _ _)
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
  have htake_le : ∀ (l : List ℕ) (i : ℕ),
      (encList encNat (l.take i)).length ≤ (encList encNat l).length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a xs ih =>
      intro i; cases i with
      | zero => simp
      | succ i =>
        simp only [List.take_succ_cons, encList_cons, List.length_append]
        have := ih i; omega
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
      exact h1.trans ((htake_le l.reverse i).trans (hrev_len l).le))
  exact hfold.of_enc_eq fun l ↦ congrArg (encList encNat) (dedup_eq_foldl' l)

theorem computableInPolyTime_xpCappedBudget :
    ComputableInPolyTime xpCappedBudget encMixedColoringInstance encUnary := by
  have hcap : ComputableInPolyTime
      (fun x : MixedColoringInstance ↦ x.graph.vertices.length + 1)
      encMixedColoringInstance encUnary :=
    ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1)
  have hbits : ComputableInPolyTime
      (fun x : MixedColoringInstance ↦ (encNat x.k).reverse)
      encMixedColoringInstance encBits :=
    ComputableInPolyTime.bitsReverse.comp
      ((ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ ↦ rfl).comp
        (by fun_prop))
  exact (ComputableInPolyTime.bitsBoundedBinaryValueWithInput hcap hbits).of_enc_eq fun x ↦ by
    simp [xpCappedBudget_eq, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_reverse_bits, encNat_apply]

theorem computableInPolyTime_xpEdgeBool :
    ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ xpEdgeBool p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encMixedGraphInstance (encList encNat)) (encPair encUnary encUnary))
      encBool := by
  let encIn := encPair (encPair encMixedGraphInstance (encList encNat)) (encPair encUnary encUnary)
  have hG : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.1.1) encIn encMixedGraphInstance := by
    fun_prop
  have hV : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.1.2) encIn (encList encNat) := by
    fun_prop
  have hi : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.2.1) encIn encUnary := by fun_prop
  have hj : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.2.2) encIn encUnary := by fun_prop
  have hu : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.1.2.getD p.2.1 0) encIn encNat :=
    (ComputableInPolyTime.listGetD 0).comp (hV.prod hi)
  have hv : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.1.2.getD p.2.2 0) encIn encNat :=
    (ComputableInPolyTime.listGetD 0).comp (hV.prod hj)
  have hne := ComputableInPolyTime.decide_ne hu hv
  have hedges := encMixedGraphInstance_edges_polyTime hG
  have harcs := encMixedGraphInstance_arcs_polyTime hG
  have he1 := ComputableInPolyTime.decide_mem hedges (hu.prod hv)
  have he2 := ComputableInPolyTime.decide_mem hedges (hv.prod hu)
  have ha1 := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.decide_mem harcs (hu.prod hv))
  have ha2 := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.decide_mem harcs (hv.prod hu))
  exact (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' hne (ComputableInPolyTime.bool_or' he1 he2)) ha1)
    ha2).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_xpArcBool :
    ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ xpArcBool p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encMixedGraphInstance (encList encNat)) (encPair encUnary encUnary))
      encBool := by
  let encIn := encPair (encPair encMixedGraphInstance (encList encNat)) (encPair encUnary encUnary)
  have hG : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.1.1) encIn encMixedGraphInstance := by
    fun_prop
  have hV : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.1.2) encIn (encList encNat) := by
    fun_prop
  have hi : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.2.1) encIn encUnary := by fun_prop
  have hj : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.2.2) encIn encUnary := by fun_prop
  have hu : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.1.2.getD p.2.1 0) encIn encNat :=
    (ComputableInPolyTime.listGetD 0).comp (hV.prod hi)
  have hv : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ p.1.2.getD p.2.2 0) encIn encNat :=
    (ComputableInPolyTime.listGetD 0).comp (hV.prod hj)
  have hne := ComputableInPolyTime.decide_ne hu hv
  have harcs := encMixedGraphInstance_arcs_polyTime hG
  have ha := ComputableInPolyTime.decide_mem harcs (hu.prod hv)
  exact (ComputableInPolyTime.bool_and' hne ha).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_xpUndirAdj :
    ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ xpUndirAdj p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encMixedGraphInstance (encList encNat)) (encPair encUnary encUnary))
      encBool := by
  let encIn := encPair (encPair encMixedGraphInstance (encList encNat)) (encPair encUnary encUnary)
  have hswap : ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ (p.1, (p.2.2, p.2.1))) encIn encIn := by
    fun_prop
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_or' computableInPolyTime_xpEdgeBool computableInPolyTime_xpArcBool)
    (computableInPolyTime_xpArcBool.comp hswap)

theorem computableInPolyTime_xpComp :
    ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List ℕ) × List ℕ) × ℕ ↦ xpComp p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encMixedGraphInstance (encList encNat)) (encList encUnary))
        encUnary)
      (encList encUnary) := by
  let encGV := encPair encMixedGraphInstance (encList encNat)
  let encPar := encPair encGV (encList encUnary)
  let encIn := encPair encPar encUnary
  let encStep := encPair (encPair encPar (encList encUnary)) encUnary
  have hstep : ComputableInPolyTime
      (fun s : (((MixedGraphInstance × List ℕ) × List ℕ) × List ℕ) × ℕ ↦
        xpCompRound s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.1.2)
      encStep (encList encUnary) := by
    have hrng : ComputableInPolyTime
        (fun s : (((MixedGraphInstance × List ℕ) × List ℕ) × List ℕ) × ℕ ↦
          List.range s.1.1.1.2.length)
        encStep (encList encUnary) := by fun_prop
    refine ComputableInPolyTime.filterWithInput hrng ?_
    let encQ := encPair encStep encUnary
    have h1 : ComputableInPolyTime
        (fun q : ((((MixedGraphInstance × List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ ↦
          decide (q.2 ∈ q.1.1.2)) encQ encBool := by fun_prop
    have h2 : ComputableInPolyTime
        (fun q : ((((MixedGraphInstance × List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ ↦
          !decide (q.2 ∈ q.1.1.1.2)) encQ encBool :=
      ComputableInPolyTime.bool_not.comp (by fun_prop)
    have h3 : ComputableInPolyTime
        (fun q : ((((MixedGraphInstance × List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ ↦
          q.1.1.2.any fun y ↦ xpUndirAdj q.1.1.1.1.1 q.1.1.1.1.2 y q.2)
        encQ encBool :=
      ComputableInPolyTime.anyWithInput (by fun_prop)
        (computableInPolyTime_xpUndirAdj.comp
          (by fun_prop : ComputableInPolyTime
            (fun r : (((((MixedGraphInstance × List ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ ↦
              ((r.1.1.1.1.1.1, r.1.1.1.1.1.2), (r.2, r.1.2)))
            (encPair encQ encUnary) (encPair encGV (encPair encUnary encUnary))))
    exact ComputableInPolyTime.bool_or' h1 (ComputableInPolyTime.bool_and' h2 h3)
  have hfold_bound : ∀ (p : ((MixedGraphInstance × List ℕ) × List ℕ) × ℕ) (i : ℕ),
      let r := ((List.range p.1.1.2.length).take i).foldl
        (fun reach _ ↦ xpCompRound p.1.1.1 p.1.1.2 p.1.2 reach) [p.2]
      (encList encUnary r).length ≤
        (p.1.1.2.length + 1) * (2 * (p.1.1.2.length + p.2) + 2) := by
    intro p i
    rw [List.take_range]
    cases hmin : min i p.1.1.2.length with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      have h1 := encList_unary_le_of_le (p.1.1.2.length + p.2) [p.2] (fun a ha ↦ by
        rw [List.mem_singleton.mp ha]; omega)
      simp only [List.length_singleton, one_mul] at h1
      exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    | succ m =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range m).foldl (fun reach _ ↦ xpCompRound p.1.1.1 p.1.1.2 p.1.2 reach) [p.2]
      have hlen : (xpCompRound p.1.1.1 p.1.1.2 p.1.2 prev).length ≤ p.1.1.2.length :=
        (List.length_filter_le _ _).trans (by rw [List.length_range])
      have h1 := encList_unary_le_of_le (p.1.1.2.length + p.2)
        (xpCompRound p.1.1.1 p.1.1.2 p.1.2 prev) (fun a ha ↦ by
          have := List.mem_range.mp (List.mem_filter.mp ha).1; omega)
      exact h1.trans (Nat.mul_le_mul_right _ (hlen.trans (Nat.le_succ _)))
  have hfold := ComputableInPolyTime.foldlWith
    (par := fun p : ((MixedGraphInstance × List ℕ) × List ℕ) × ℕ ↦ p.1)
    (list := fun p : ((MixedGraphInstance × List ℕ) × List ℕ) × ℕ ↦ List.range p.1.1.2.length)
    (init := fun p : ((MixedGraphInstance × List ℕ) × List ℕ) × ℕ ↦ [p.2])
    (step := fun par reach _ ↦ xpCompRound par.1.1 par.1.2 par.2 reach)
    (by fun_prop) (by fun_prop)
    ((ComputableInPolyTime.snd encPar encUnary).cons' (ComputableInPolyTime.const []))
    hstep
    (B := fun p : ((MixedGraphInstance × List ℕ) × List ℕ) × ℕ ↦
      (p.1.1.2.length + 1) * (2 * (p.1.1.2.length + p.2) + 2))
    (PolyBounded.of_forall_le 16 2 fun p ↦ by
      have hV : p.1.1.2.length ≤ (encIn p).length := by
        calc p.1.1.2.length ≤ (encList encNat p.1.1.2).length := length_le_length_encList _ _
          _ ≤ (encIn p).length := by enc_len [encIn, encPar, encGV]
      have hu : p.2 ≤ (encIn p).length := by
        have : p.2 = (encUnary p.2).length := by simp [encUnary_apply]
        rw [this]; enc_len [encIn]
      nlinarith)
    (fun p i _ ↦ hfold_bound p i)
  have hcond : ComputableInPolyTime
      (fun p : ((MixedGraphInstance × List ℕ) × List ℕ) × ℕ ↦
        decide (p.2 < p.1.1.2.length) && !decide (p.2 ∈ p.1.2)) encIn encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' (by fun_prop) (by fun_prop))
      (ComputableInPolyTime.bool_not.comp (by fun_prop))
  exact (ComputableInPolyTime.ite' hcond hfold (ComputableInPolyTime.const [])).of_enc_eq
    fun _ ↦ rfl

theorem computableInPolyTime_xpInsert :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ ↦ xpInsert p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encUnary) := by
  let encIn := encPair (encPair encUnary (encList encUnary)) encUnary
  have hrng : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × ℕ ↦ List.range p.1.1) encIn (encList encUnary) := by fun_prop
  refine ComputableInPolyTime.filterWithInput hrng ?_
  let encQ := encPair encIn encUnary
  have heq : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × ℕ) × ℕ ↦ decide (q.2 = q.1.2)) encQ encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_ne
        (by fun_prop : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ ↦ q.2) encQ encUnary)
        (by fun_prop : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ ↦ q.1.2)
          encQ encUnary))).of_enc_eq fun _ ↦ by simp
  exact ComputableInPolyTime.bool_or' heq (by fun_prop)

theorem computableInPolyTime_xpSubsets :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ xpSubsets p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encList encUnary)) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  let encPar := encPair encUnary encUnary
  let encSt := encList (encList encUnary)
  let encStep := encPair (encPair encPar encSt) encUnary
  have hstep : ComputableInPolyTime
      (fun s : ((ℕ × ℕ) × List (List ℕ)) × ℕ ↦
        let cur := s.1.2.filter fun S ↦ decide (S.length = s.2)
        let ext := cur.flatMap fun S ↦
          ((List.range s.1.1.1).filter fun u ↦
            if S.isEmpty then true else decide (S.getLastD 0 < u)).map fun u ↦ S ++ [u]
        (s.1.2 ++ ext).take s.1.1.2)
      encStep encSt := by
    have hcur : ComputableInPolyTime
        (fun s : ((ℕ × ℕ) × List (List ℕ)) × ℕ ↦
          s.1.2.filter fun S ↦ decide (S.length = s.2)) encStep encSt := by
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      exact (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_ne
          ((ComputableInPolyTime.length_list encUnary).comp
            (by fun_prop : ComputableInPolyTime
              (fun q : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × List ℕ ↦ q.2)
              (encPair encStep (encList encUnary)) (encList encUnary)))
          (by fun_prop : ComputableInPolyTime
            (fun q : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × List ℕ ↦ q.1.2)
            (encPair encStep (encList encUnary)) encUnary))).of_enc_eq fun _ ↦ by simp
    have hext : ComputableInPolyTime
        (fun s : ((ℕ × ℕ) × List (List ℕ)) × ℕ ↦
          (s.1.2.filter fun S ↦ decide (S.length = s.2)).flatMap fun S ↦
            ((List.range s.1.1.1).filter fun u ↦
              if S.isEmpty then true else decide (S.getLastD 0 < u)).map fun u ↦ S ++ [u])
        encStep encSt := by
      refine ComputableInPolyTime.flatMapWithInput hcur ?_
      let encQ := encPair encStep (encList encUnary)
      have hrng : ComputableInPolyTime
          (fun q : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × List ℕ ↦ List.range q.1.1.1.1)
          encQ (encList encUnary) := by fun_prop
      have hfilt : ComputableInPolyTime
          (fun q : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × List ℕ ↦
            (List.range q.1.1.1.1).filter fun u ↦
              if q.2.isEmpty then true else decide (q.2.getLastD 0 < u))
          encQ (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput hrng ?_
        let encR := encPair encQ encUnary
        have hlast : ComputableInPolyTime
            (fun r : ((((ℕ × ℕ) × List (List ℕ)) × ℕ) × List ℕ) × ℕ ↦ r.1.2.getLastD 0)
            encR encUnary :=
          ((ComputableInPolyTime.headD 0).comp
            ((ComputableInPolyTime.listReverse encUnary).comp (by fun_prop))).of_enc_eq fun r ↦
              congrArg encUnary (getLastD_eq_reverse_headD r.1.2 0)
        exact ComputableInPolyTime.ite'
          ((ComputableInPolyTime.listIsEmpty' encUnary).comp (by fun_prop))
          (ComputableInPolyTime.const true)
          (ComputableInPolyTime.unary_lt' hlast (by fun_prop))
      refine ComputableInPolyTime.mapWithInput hfilt ?_
      exact ComputableInPolyTime.listAppend' (by fun_prop)
        ((ComputableInPolyTime.snd _ _).cons' (ComputableInPolyTime.const []))
    exact ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.listAppend' (by fun_prop) hext) (by fun_prop)
  have hfold_bd : ∀ (p : (ℕ × ℕ) × ℕ) (i : ℕ), i ≤ p.1.2 + 1 →
      let st := ((List.range (p.1.2 + 1)).take i).foldl
        (fun acc r ↦
          let cur := acc.filter fun S ↦ decide (S.length = r)
          let ext := cur.flatMap fun S ↦
            ((List.range p.1.1).filter fun u ↦
              if S.isEmpty then true else decide (S.getLastD 0 < u)).map fun u ↦ S ++ [u]
          (acc ++ ext).take p.2) [[]]
      (encSt st).length ≤ (p.2 + 1) * (2 * ((p.1.2 + 1) * (2 * p.1.1 + 2)) + 2) := by
    intro p i hi
    rw [List.take_range, Nat.min_eq_left hi]
    have hinv : ∀ t,
        let acc := (List.range t).foldl
          (fun acc r ↦
            let cur := acc.filter fun S ↦ decide (S.length = r)
            let ext := cur.flatMap fun S ↦
              ((List.range p.1.1).filter fun u ↦
                if S.isEmpty then true else decide (S.getLastD 0 < u)).map fun u ↦ S ++ [u]
            (acc ++ ext).take p.2) [[]]
        acc.length ≤ max 1 p.2 ∧ ∀ S ∈ acc, S.length ≤ t ∧ ∀ u ∈ S, u < p.1.1 := by
      intro t; induction t with
      | zero => exact ⟨by simp, fun S hS ↦ by
          rw [List.mem_singleton.mp hS]; exact ⟨le_rfl, fun _ h ↦ nomatch h⟩⟩
      | succ t ih =>
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨(List.length_take_le p.2 _).trans (le_max_right 1 p.2), fun S hS ↦ ?_⟩
        rcases List.mem_append.mp (List.mem_of_mem_take hS) with h1 | h2
        · obtain ⟨a, b⟩ := ih.2 S h1; exact ⟨a.trans (Nat.le_succ _), b⟩
        · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            decide_eq_true_eq] at h2
          obtain ⟨S₀, ⟨hS₀, hS₀l⟩, u, ⟨hu, _⟩, rfl⟩ := h2
          refine ⟨by simp [hS₀l], fun x hx ↦ ?_⟩
          rcases List.mem_append.mp hx with h3 | h4
          · exact (ih.2 S₀ hS₀).2 x h3
          · rw [List.mem_singleton.mp h4]; exact hu
    obtain ⟨hl, hm⟩ := hinv i
    have h1 := encList_le_of_mem_le (encList encUnary) ((p.1.2 + 1) * (2 * p.1.1 + 2)) _
      (fun S hS ↦ by
        obtain ⟨hsl, hsu⟩ := hm S hS
        exact (encList_unary_le_of_le p.1.1 S fun u hu ↦ (hsu u hu).le).trans
          (Nat.mul_le_mul_right _ (hsl.trans hi)))
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  have hfold := ComputableInPolyTime.foldlWith (encIn := encIn)
    (par := fun p : (ℕ × ℕ) × ℕ ↦ (p.1.1, p.2))
    (list := fun p : (ℕ × ℕ) × ℕ ↦ List.range (p.1.2 + 1))
    (init := fun _ ↦ ([[]] : List (List ℕ)))
    (step := fun par acc r ↦
      let cur := acc.filter fun S ↦ decide (S.length = r)
      let ext := cur.flatMap fun S ↦
        ((List.range par.1).filter fun u ↦
          if S.isEmpty then true else decide (S.getLastD 0 < u)).map fun u ↦ S ++ [u]
      (acc ++ ext).take par.2)
    (by fun_prop)
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1)))
    (ComputableInPolyTime.const [[]])
    hstep
    (B := fun p : (ℕ × ℕ) × ℕ ↦ (p.2 + 1) * (2 * ((p.1.2 + 1) * (2 * p.1.1 + 2)) + 2))
    (PolyBounded.of_forall_le 64 3 fun p ↦ by
      have hn : p.1.1 ≤ (encIn p).length := by
        have : p.1.1 = (encUnary p.1.1).length := by simp [encUnary_apply]
        rw [this]; enc_len [encIn]
      have hw : p.1.2 ≤ (encIn p).length := by
        have : p.1.2 = (encUnary p.1.2).length := by simp [encUnary_apply]
        rw [this]; enc_len [encIn]
      have hP : p.2 ≤ (encIn p).length := by
        have : p.2 = (encUnary p.2).length := by simp [encUnary_apply]
        rw [this]; enc_len [encIn]
      set L := (encIn p).length
      have h1 : (p.2 + 1) * (2 * ((p.1.2 + 1) * (2 * p.1.1 + 2)) + 2) ≤
          (L + 1) * (2 * ((L + 1) * (2 * L + 2)) + 2) :=
        Nat.mul_le_mul (by omega) (by
          have := Nat.mul_le_mul (show p.1.2 + 1 ≤ L + 1 by omega)
            (show 2 * p.1.1 + 2 ≤ 2 * L + 2 by omega)
          omega)
      have h2 : (L + 1) * (2 * ((L + 1) * (2 * L + 2)) + 2) ≤ 64 * (L + 1) ^ 3 := by
        have : (L + 1) * (2 * ((L + 1) * (2 * L + 2)) + 2) +
            (60 * L ^ 3 + 180 * L ^ 2 + 178 * L + 58) = 64 * (L + 1) ^ 3 := by ring
        omega
      exact h1.trans h2)
    (fun p i hi ↦ hfold_bd p i (by simpa using hi))
  exact hfold.of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_xpColorings :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ ↦ xpColorings p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encUnary) (encList (encList encUnary)) := by
  let encIn := encPair (encPair encUnary (encList encUnary)) encUnary
  let encPar := encPair encUnary encUnary
  let encSt := encList (encList encUnary)
  let encStep := encPair (encPair encPar encSt) encUnary
  have hstep : ComputableInPolyTime
      (fun s : ((ℕ × ℕ) × List (List ℕ)) × ℕ ↦
        (s.1.2.flatMap fun φ ↦ (List.range s.1.1.1).map fun c ↦ φ ++ [c]).take s.1.1.2)
      encStep encSt := by
    refine ComputableInPolyTime.listTakeWithInput ?_ (by fun_prop)
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (by fun_prop)) ?_
    exact ComputableInPolyTime.listAppend' (by fun_prop)
      ((ComputableInPolyTime.snd _ _).cons' (ComputableInPolyTime.const []))
  have hfold_bd : ∀ (p : (ℕ × List ℕ) × ℕ) (i : ℕ), i ≤ p.1.2.length →
      let st := (p.1.2.take i).foldl
        (fun acc _ ↦ (acc.flatMap fun φ ↦ (List.range p.1.1).map fun c ↦ φ ++ [c]).take p.2) [[]]
      (encSt st).length ≤ (p.2 + 1) * (2 * (p.1.2.length * (2 * p.1.1 + 2)) + 2) := by
    intro p i hi
    have hinv : ∀ l : List ℕ,
        let acc := l.foldl
          (fun acc _ ↦ (acc.flatMap fun φ ↦ (List.range p.1.1).map fun c ↦ φ ++ [c]).take p.2) [[]]
        acc.length ≤ max 1 p.2 ∧ ∀ φ ∈ acc, φ.length = l.length ∧ ∀ c ∈ φ, c < p.1.1 := by
      intro l
      refine ⟨?_, xpColorings_inv_uncond p.1.1 l p.2⟩
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton xs a _ =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact (List.length_take_le p.2 _).trans (le_max_right 1 p.2)
    obtain ⟨hl, hm⟩ := hinv (p.1.2.take i)
    have h1 := encList_le_of_mem_le (encList encUnary) (p.1.2.length * (2 * p.1.1 + 2)) _
      (fun φ hφ ↦ by
        obtain ⟨hφl, hφc⟩ := hm φ hφ
        have hlen_t : (p.1.2.take i).length ≤ p.1.2.length := (List.length_take_le i p.1.2).trans hi
        exact (encList_unary_le_of_le p.1.1 φ fun c hc ↦ (hφc c hc).le).trans
          (Nat.mul_le_mul_right _ (by omega)))
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  have hfold := ComputableInPolyTime.foldlWith (encIn := encIn)
    (par := fun p : (ℕ × List ℕ) × ℕ ↦ (p.1.1, p.2))
    (list := fun p : (ℕ × List ℕ) × ℕ ↦ p.1.2)
    (init := fun _ ↦ ([[]] : List (List ℕ)))
    (step := fun par acc _ ↦
      (acc.flatMap fun φ ↦ (List.range par.1).map fun c ↦ φ ++ [c]).take par.2)
    (by fun_prop) (by fun_prop) (ComputableInPolyTime.const [[]]) hstep
    (B := fun p : (ℕ × List ℕ) × ℕ ↦ (p.2 + 1) * (2 * (p.1.2.length * (2 * p.1.1 + 2)) + 2))
    (PolyBounded.of_forall_le 64 3 fun p ↦ by
      have hk : p.1.1 ≤ (encIn p).length := by
        have : p.1.1 = (encUnary p.1.1).length := by simp [encUnary_apply]
        rw [this]; enc_len [encIn]
      have hS : p.1.2.length ≤ (encIn p).length := by
        calc p.1.2.length ≤ (encList encUnary p.1.2).length := length_le_length_encList _ _
          _ ≤ (encIn p).length := by enc_len [encIn]
      have hP : p.2 ≤ (encIn p).length := by
        have : p.2 = (encUnary p.2).length := by simp [encUnary_apply]
        rw [this]; enc_len [encIn]
      set L := (encIn p).length
      have h1 : (p.2 + 1) * (2 * (p.1.2.length * (2 * p.1.1 + 2)) + 2) ≤
          (L + 1) * (2 * (L * (2 * L + 2)) + 2) :=
        Nat.mul_le_mul (by omega) (by
          have := Nat.mul_le_mul hS (show 2 * p.1.1 + 2 ≤ 2 * L + 2 by omega); omega)
      have h2 : (L + 1) * (2 * (L * (2 * L + 2)) + 2) ≤ 64 * (L + 1) ^ 3 := by
        have : (L + 1) * (2 * (L * (2 * L + 2)) + 2) +
            (60 * L ^ 3 + 184 * L ^ 2 + 186 * L + 62) = 64 * (L + 1) ^ 3 := by ring
        omega
      exact h1.trans h2)
    (fun p i hi ↦ hfold_bd p i hi)
  exact hfold.of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_xpExtendCol :
    ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ) ↦
        xpExtendCol p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair (encList encUnary) (encList encUnary))
        (encPair encUnary encUnary)) (encList encUnary))
      (encList encUnary) := by
  let encIn := encPair (encPair (encPair (encList encUnary) (encList encUnary))
    (encPair encUnary encUnary)) (encList encUnary)
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  let encQ := encPair encIn encUnary
  have heq : ComputableInPolyTime
      (fun q : (((List ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ ↦ decide (q.2 = q.1.1.2.1))
      encQ encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_ne
        (by fun_prop : ComputableInPolyTime
          (fun q : (((List ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ ↦ q.2) encQ encUnary)
        (by fun_prop : ComputableInPolyTime
          (fun q : (((List ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ ↦ q.1.1.2.1)
          encQ encUnary))).of_enc_eq fun _ ↦ by simp
  have hidx : ComputableInPolyTime
      (fun q : (((List ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ ↦ q.1.1.1.1.idxOf q.2)
      encQ encUnary :=
    ComputableInPolyTime.idxOfWithInput (by fun_prop) (by fun_prop)
  have hget : ComputableInPolyTime
      (fun q : (((List ℕ × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ ↦
        q.1.1.1.2.getD (q.1.1.1.1.idxOf q.2) 0)
      encQ encUnary :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) hidx 0
  exact ComputableInPolyTime.ite' heq (by fun_prop) hget

theorem computableInPolyTime_xpValidExt :
    ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × List ℕ) × (ℕ × ℕ) ↦
        xpValidExt p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair encMixedGraphInstance (encList encNat))
        (encPair (encList encUnary) (encList encUnary))) (encList encUnary))
        (encPair encUnary encUnary))
      encBool := by
  let encGV := encPair encMixedGraphInstance (encList encNat)
  let encIn := encPair (encPair (encPair encGV
    (encPair (encList encUnary) (encList encUnary))) (encList encUnary))
    (encPair encUnary encUnary)
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  let encQ := encPair encIn encUnary
  have hidx : ComputableInPolyTime
      (fun q : ((((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × List ℕ) × (ℕ × ℕ)) × ℕ ↦
        q.1.1.1.2.1.idxOf q.2) encQ encUnary :=
    ComputableInPolyTime.idxOfWithInput (by fun_prop) (by fun_prop)
  have hcs : ComputableInPolyTime
      (fun q : ((((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × List ℕ) × (ℕ × ℕ)) × ℕ ↦
        q.1.1.1.2.2.getD (q.1.1.1.2.1.idxOf q.2) 0)
      encQ encUnary :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) hidx 0
  have hcv : ComputableInPolyTime
      (fun q : ((((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × List ℕ) × (ℕ × ℕ)) × ℕ ↦
        q.1.2.2) encQ encUnary := by fun_prop
  have he : ComputableInPolyTime
      (fun q : ((((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × List ℕ) × (ℕ × ℕ)) × ℕ ↦
        !xpEdgeBool q.1.1.1.1.1 q.1.1.1.1.2 q.2 q.1.2.1) encQ encBool :=
    ComputableInPolyTime.bool_not.comp (computableInPolyTime_xpEdgeBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun q : ((((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × List ℕ) × (ℕ × ℕ)) × ℕ ↦
          ((q.1.1.1.1.1, q.1.1.1.1.2), (q.2, q.1.2.1)))
        encQ (encPair encGV (encPair encUnary encUnary))))
  have ha1 : ComputableInPolyTime
      (fun q : ((((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × List ℕ) × (ℕ × ℕ)) × ℕ ↦
        !xpArcBool q.1.1.1.1.1 q.1.1.1.1.2 q.2 q.1.2.1) encQ encBool :=
    ComputableInPolyTime.bool_not.comp (computableInPolyTime_xpArcBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun q : ((((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × List ℕ) × (ℕ × ℕ)) × ℕ ↦
          ((q.1.1.1.1.1, q.1.1.1.1.2), (q.2, q.1.2.1)))
        encQ (encPair encGV (encPair encUnary encUnary))))
  have ha2 : ComputableInPolyTime
      (fun q : ((((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × List ℕ) × (ℕ × ℕ)) × ℕ ↦
        !xpArcBool q.1.1.1.1.1 q.1.1.1.1.2 q.1.2.1 q.2) encQ encBool :=
    ComputableInPolyTime.bool_not.comp (computableInPolyTime_xpArcBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun q : ((((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × List ℕ) × (ℕ × ℕ)) × ℕ ↦
          ((q.1.1.1.1.1, q.1.1.1.1.2), (q.1.2.1, q.2)))
        encQ (encPair encGV (encPair encUnary encUnary))))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_or' he (ComputableInPolyTime.decide_ne hcs hcv))
      (ComputableInPolyTime.bool_or' ha1 (ComputableInPolyTime.unary_lt' hcs hcv)))
    (ComputableInPolyTime.bool_or' ha2 (ComputableInPolyTime.unary_lt' hcv hcs))

theorem computableInPolyTime_xpProperOn :
    ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (List ℕ × List ℕ) ↦
        xpProperOn p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encMixedGraphInstance (encList encNat))
        (encPair (encList encUnary) (encList encUnary)))
      encBool := by
  let encIn := encPair (encPair encMixedGraphInstance (encList encNat))
    (encPair (encList encUnary) (encList encUnary))
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  let encQ1 := encPair encIn encUnary
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  let encQ2 := encPair encQ1 encUnary
  have hsi : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦
        q.1.1.2.1.getD q.1.2 0) encQ2 encUnary :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hsj : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦
        q.1.1.2.1.getD q.2 0) encQ2 encUnary :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hci : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦
        q.1.1.2.2.getD q.1.2 0) encQ2 encUnary :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hcj : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦
        q.1.1.2.2.getD q.2 0) encQ2 encUnary :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hgv : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦
        (q.1.1.1.1, q.1.1.1.2))
      encQ2 (encPair encMixedGraphInstance (encList encNat)) := by fun_prop
  have he : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦
        !xpEdgeBool q.1.1.1.1 q.1.1.1.2 (q.1.1.2.1.getD q.1.2 0)
          (q.1.1.2.1.getD q.2 0)) encQ2 encBool :=
    ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_xpEdgeBool.comp (hgv.prod (hsi.prod hsj)))
  have ha : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ ↦
        !xpArcBool q.1.1.1.1 q.1.1.1.2 (q.1.1.2.1.getD q.1.2 0)
          (q.1.1.2.1.getD q.2 0)) encQ2 encBool :=
    ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_xpArcBool.comp (hgv.prod (hsi.prod hsj)))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_or' he (ComputableInPolyTime.decide_ne hci hcj))
    (ComputableInPolyTime.bool_or' ha (ComputableInPolyTime.unary_lt' hci hcj))

private abbrev XPTDIn := (MixedGraphInstance × List ℕ) × (ℕ × ℕ)
private abbrev XPTDPar := XPTDIn × List (List ℕ)
private abbrev XPTDStep := (XPTDPar × List (List ℕ × ℕ)) × ℕ
private abbrev XPTDQ1 := XPTDStep × List ℕ
private abbrev XPTDQ2 := XPTDQ1 × ℕ
private abbrev XPTDQ3 := XPTDQ2 × ℕ
private abbrev XPTDQ4 := XPTDQ3 × ℕ

theorem computableInPolyTime_xpGoodTD :
    ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × (ℕ × ℕ) ↦ xpGoodTD p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encMixedGraphInstance (encList encNat)) (encPair encUnary encUnary))
      (encList (encPair (encList encUnary) encUnary)) := by
  let encGV := encPair encMixedGraphInstance (encList encNat)
  let encIn := encPair encGV (encPair encUnary encUnary)
  let encEntry := encPair (encList encUnary) encUnary
  let encTab := encList encEntry
  let encPar := encPair encIn (encList (encList encUnary))
  let encStep := encPair (encPair encPar encTab) encUnary
  have hstep : ComputableInPolyTime
      (fun st : XPTDStep ↦
        let G := st.1.1.1.1.1; let V := st.1.1.1.1.2; let w := st.1.1.1.2.1
        let P := st.1.1.1.2.2; let subs := st.1.1.2; let good := st.1.2; let sz := st.2 + 1
        let newly := subs.flatMap fun S ↦
          ((List.range V.length).filter fun u ↦
            !decide (u ∈ S) &&
              let C := xpComp G V S u
              decide (C.headD V.length = u) && decide (C.length = sz) &&
                let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
                decide (S₀.length ≤ w) &&
                  C.any fun v ↦
                    let S₁ := xpInsert V.length S₀ v
                    (C.filter fun z ↦
                      decide (z ≠ v) &&
                        decide ((xpComp G V S₁ z).headD V.length = z)).all fun z ↦
                        decide ((S₁, z) ∈ good)).map fun u ↦ (S, u)
        (good ++ newly).take P)
      encStep encTab := by
    refine ComputableInPolyTime.listTakeWithInput ?_ (by fun_prop)
    refine ComputableInPolyTime.listAppend' (by fun_prop) ?_
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    let encQ1 := encPair encStep (encList encUnary)
    have hfiltU : ComputableInPolyTime
        (fun q1 : XPTDQ1 ↦
          (List.range q1.1.1.1.1.1.2.length).filter fun u ↦
            !decide (u ∈ q1.2) &&
              let C := xpComp q1.1.1.1.1.1.1 q1.1.1.1.1.1.2 q1.2 u
              decide (C.headD q1.1.1.1.1.1.2.length = u) && decide (C.length = q1.1.2 + 1) &&
                let S₀ := q1.2.filter fun s ↦
                  C.any fun c ↦ xpUndirAdj q1.1.1.1.1.1.1 q1.1.1.1.1.1.2 s c
                decide (S₀.length ≤ q1.1.1.1.1.2.1) &&
                  C.any fun v ↦
                    let S₁ := xpInsert q1.1.1.1.1.1.2.length S₀ v
                    (C.filter fun z ↦
                      decide (z ≠ v) &&
                        decide ((xpComp q1.1.1.1.1.1.1 q1.1.1.1.1.1.2 S₁ z).headD
                          q1.1.1.1.1.1.2.length = z)).all fun z ↦
                        decide ((S₁, z) ∈ q1.1.1.2))
        encQ1 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      let encQ2 := encPair encQ1 encUnary
      have hC : ComputableInPolyTime
          (fun q2 : XPTDQ2 ↦ xpComp q2.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.2 q2.1.2 q2.2)
          encQ2 (encList encUnary) :=
        computableInPolyTime_xpComp.comp
          (by fun_prop : ComputableInPolyTime
            (fun q2 : XPTDQ2 ↦ (((q2.1.1.1.1.1.1.1, q2.1.1.1.1.1.1.2), q2.1.2), q2.2))
            encQ2 (encPair (encPair encGV (encList encUnary)) encUnary))
      have hS₀ : ComputableInPolyTime
          (fun q2 : XPTDQ2 ↦ q2.1.2.filter fun s ↦
            (xpComp q2.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.2 q2.1.2 q2.2).any fun c ↦
              xpUndirAdj q2.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.2 s c)
          encQ2 (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
        refine ComputableInPolyTime.anyWithInput (hC.comp (by fun_prop)) ?_
        exact computableInPolyTime_xpUndirAdj.comp
          (by fun_prop : ComputableInPolyTime
            (fun r : (XPTDQ2 × ℕ) × ℕ ↦
              ((r.1.1.1.1.1.1.1.1.1, r.1.1.1.1.1.1.1.1.2), (r.1.2, r.2)))
            (encPair (encPair encQ2 encUnary) encUnary)
            (encPair encGV (encPair encUnary encUnary)))
      have h1 : ComputableInPolyTime (fun q2 : XPTDQ2 ↦ !decide (q2.2 ∈ q2.1.2)) encQ2 encBool :=
        ComputableInPolyTime.bool_not.comp (by fun_prop)
      have hhd : ComputableInPolyTime
          (fun q2 : XPTDQ2 ↦
            decide ((xpComp q2.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.2 q2.1.2 q2.2).headD
              q2.1.1.1.1.1.1.2.length = q2.2)) encQ2 encBool :=
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.decide_ne
            (ComputableInPolyTime.listHeadDWithInput hC
              (by fun_prop : ComputableInPolyTime
                (fun q2 : XPTDQ2 ↦ q2.1.1.1.1.1.1.2.length) encQ2 encUnary))
            (by fun_prop : ComputableInPolyTime (fun q2 : XPTDQ2 ↦ q2.2) encQ2 encUnary))).of_enc_eq
          fun _ ↦ by simp
      have hsz : ComputableInPolyTime
          (fun q2 : XPTDQ2 ↦
            decide ((xpComp q2.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.2 q2.1.2 q2.2).length =
              q2.1.1.2 + 1)) encQ2 encBool :=
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.decide_ne
            ((ComputableInPolyTime.length_list encUnary).comp hC)
            (ComputableInPolyTime.unary_add'
              (by fun_prop : ComputableInPolyTime (fun q2 : XPTDQ2 ↦ q2.1.1.2) encQ2 encUnary)
              (ComputableInPolyTime.const 1)))).of_enc_eq fun _ ↦ by simp
      have hS₀le : ComputableInPolyTime
          (fun q2 : XPTDQ2 ↦ decide ((q2.1.2.filter fun s ↦
            (xpComp q2.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.2 q2.1.2 q2.2).any fun c ↦
              xpUndirAdj q2.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.2 s c).length ≤ q2.1.1.1.1.1.2.1))
          encQ2 encBool :=
        ComputableInPolyTime.unary_le'
          ((ComputableInPolyTime.length_list encUnary).comp hS₀) (by fun_prop)
      have hanyV : ComputableInPolyTime
          (fun q2 : XPTDQ2 ↦
            (xpComp q2.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.2 q2.1.2 q2.2).any fun v ↦
              let S₁ := xpInsert q2.1.1.1.1.1.1.2.length
                (q2.1.2.filter fun s ↦
                  (xpComp q2.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.2 q2.1.2 q2.2).any fun c ↦
                    xpUndirAdj q2.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.2 s c) v
              ((xpComp q2.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.2 q2.1.2 q2.2).filter fun z ↦
                decide (z ≠ v) &&
                  decide ((xpComp q2.1.1.1.1.1.1.1 q2.1.1.1.1.1.1.2 S₁ z).headD
                    q2.1.1.1.1.1.1.2.length = z)).all fun z ↦
                  decide ((S₁, z) ∈ q2.1.1.1.2))
          encQ2 encBool := by
        refine ComputableInPolyTime.anyWithInput hC ?_
        let encQ3 := encPair encQ2 encUnary
        have hS₁ : ComputableInPolyTime
            (fun q3 : XPTDQ3 ↦ xpInsert q3.1.1.1.1.1.1.1.2.length
              (q3.1.1.2.filter fun s ↦
                (xpComp q3.1.1.1.1.1.1.1.1 q3.1.1.1.1.1.1.1.2 q3.1.1.2 q3.1.2).any fun c ↦
                  xpUndirAdj q3.1.1.1.1.1.1.1.1 q3.1.1.1.1.1.1.1.2 s c) q3.2)
            encQ3 (encList encUnary) :=
          computableInPolyTime_xpInsert.comp
            (((by fun_prop : ComputableInPolyTime
              (fun q3 : XPTDQ3 ↦ q3.1.1.1.1.1.1.1.2.length) encQ3 encUnary).prod
              (hS₀.comp (by fun_prop))).prod (by fun_prop))
        have hfiltZ : ComputableInPolyTime
            (fun q3 : XPTDQ3 ↦
              (xpComp q3.1.1.1.1.1.1.1.1 q3.1.1.1.1.1.1.1.2 q3.1.1.2 q3.1.2).filter fun z ↦
                decide (z ≠ q3.2) &&
                  decide ((xpComp q3.1.1.1.1.1.1.1.1 q3.1.1.1.1.1.1.1.2
                    (xpInsert q3.1.1.1.1.1.1.1.2.length
                      (q3.1.1.2.filter fun s ↦
                        (xpComp q3.1.1.1.1.1.1.1.1 q3.1.1.1.1.1.1.1.2 q3.1.1.2 q3.1.2).any fun c ↦
                          xpUndirAdj q3.1.1.1.1.1.1.1.1 q3.1.1.1.1.1.1.1.2 s c) q3.2) z).headD
                    q3.1.1.1.1.1.1.1.2.length = z))
            encQ3 (encList encUnary) := by
          refine ComputableInPolyTime.filterWithInput (hC.comp (by fun_prop)) ?_
          let encQ4 := encPair encQ3 encUnary
          have hCz : ComputableInPolyTime
              (fun q4 : XPTDQ4 ↦ xpComp q4.1.1.1.1.1.1.1.1.1 q4.1.1.1.1.1.1.1.1.2
                (xpInsert q4.1.1.1.1.1.1.1.1.2.length
                  (q4.1.1.1.2.filter fun s ↦
                    (xpComp q4.1.1.1.1.1.1.1.1.1 q4.1.1.1.1.1.1.1.1.2 q4.1.1.1.2 q4.1.1.2).any
                      fun c ↦ xpUndirAdj q4.1.1.1.1.1.1.1.1.1 q4.1.1.1.1.1.1.1.1.2 s c)
                  q4.1.2) q4.2)
              encQ4 (encList encUnary) :=
            computableInPolyTime_xpComp.comp
              ((((by fun_prop : ComputableInPolyTime
                  (fun q4 : XPTDQ4 ↦ (q4.1.1.1.1.1.1.1.1.1, q4.1.1.1.1.1.1.1.1.2)) encQ4 encGV).prod
                (hS₁.comp (by fun_prop))).prod (by fun_prop)))
          have hne := ComputableInPolyTime.decide_ne
            (by fun_prop : ComputableInPolyTime (fun q4 : XPTDQ4 ↦ q4.2) encQ4 encUnary)
            (by fun_prop : ComputableInPolyTime (fun q4 : XPTDQ4 ↦ q4.1.2) encQ4 encUnary)
          have hhdZ : ComputableInPolyTime
              (fun q4 : XPTDQ4 ↦ decide ((xpComp q4.1.1.1.1.1.1.1.1.1 q4.1.1.1.1.1.1.1.1.2
                (xpInsert q4.1.1.1.1.1.1.1.1.2.length
                  (q4.1.1.1.2.filter fun s ↦
                    (xpComp q4.1.1.1.1.1.1.1.1.1 q4.1.1.1.1.1.1.1.1.2 q4.1.1.1.2 q4.1.1.2).any
                      fun c ↦ xpUndirAdj q4.1.1.1.1.1.1.1.1.1 q4.1.1.1.1.1.1.1.1.2 s c)
                  q4.1.2) q4.2).headD q4.1.1.1.1.1.1.1.1.2.length = q4.2))
              encQ4 encBool :=
            (ComputableInPolyTime.bool_not.comp
              (ComputableInPolyTime.decide_ne
                (ComputableInPolyTime.listHeadDWithInput hCz
                  (by fun_prop : ComputableInPolyTime
                    (fun q4 : XPTDQ4 ↦ q4.1.1.1.1.1.1.1.1.2.length) encQ4 encUnary))
                (by fun_prop : ComputableInPolyTime
                  (fun q4 : XPTDQ4 ↦ q4.2) encQ4 encUnary))).of_enc_eq fun _ ↦ by simp
          exact ComputableInPolyTime.bool_and' hne hhdZ
        refine ComputableInPolyTime.allWithInput hfiltZ ?_
        exact ComputableInPolyTime.decide_mem (by fun_prop)
          ((hS₁.comp (by fun_prop)).prod (by fun_prop))
      exact ComputableInPolyTime.bool_and' h1
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' hhd hsz)
          (ComputableInPolyTime.bool_and' hS₀le hanyV))
    refine ComputableInPolyTime.mapWithInput hfiltU ?_
    exact (by fun_prop : ComputableInPolyTime (fun q : XPTDQ1 × ℕ ↦ q.1.2)
      (encPair encQ1 encUnary) (encList encUnary)).prod (by fun_prop)
  have hfold_bd : ∀ (p : XPTDIn) (i : ℕ),
      let subs := xpSubsets p.1.2.length p.2.1 p.2.2
      let st := ((List.range p.1.2.length).take i).foldl
        (fun good idx ↦
          let sz := idx + 1
          let newly := subs.flatMap fun S ↦
            ((List.range p.1.2.length).filter fun u ↦
              !decide (u ∈ S) &&
                let C := xpComp p.1.1 p.1.2 S u
                decide (C.headD p.1.2.length = u) && decide (C.length = sz) &&
                  let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj p.1.1 p.1.2 s c
                  decide (S₀.length ≤ p.2.1) &&
                    C.any fun v ↦
                      let S₁ := xpInsert p.1.2.length S₀ v
                      (C.filter fun z ↦
                        decide (z ≠ v) &&
                          decide ((xpComp p.1.1 p.1.2 S₁ z).headD p.1.2.length = z)).all fun z ↦
                          decide ((S₁, z) ∈ good)).map fun u ↦ (S, u)
          (good ++ newly).take p.2.2) []
      (encTab st).length ≤
        p.2.2 * (2 * (2 * ((p.2.1 + 1) * (2 * p.1.2.length + 2)) + 1 + p.1.2.length) + 2) := by
    intro p i
    rw [List.take_range]
    have hinv : ∀ t,
        let subs := xpSubsets p.1.2.length p.2.1 p.2.2
        let st := (List.range t).foldl
          (fun good idx ↦
            let sz := idx + 1
            let newly := subs.flatMap fun S ↦
              ((List.range p.1.2.length).filter fun u ↦
                !decide (u ∈ S) &&
                  let C := xpComp p.1.1 p.1.2 S u
                  decide (C.headD p.1.2.length = u) && decide (C.length = sz) &&
                    let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj p.1.1 p.1.2 s c
                    decide (S₀.length ≤ p.2.1) &&
                      C.any fun v ↦
                        let S₁ := xpInsert p.1.2.length S₀ v
                        (C.filter fun z ↦
                          decide (z ≠ v) &&
                            decide ((xpComp p.1.1 p.1.2 S₁ z).headD p.1.2.length = z)).all fun z ↦
                            decide ((S₁, z) ∈ good)).map fun u ↦ (S, u)
            (good ++ newly).take p.2.2) []
        st.length ≤ p.2.2 ∧ ∀ e ∈ st,
          e.1.length ≤ p.2.1 + 1 ∧ (∀ s ∈ e.1, s < p.1.2.length) ∧ e.2 < p.1.2.length := by
      intro t; induction t with
      | zero => exact ⟨Nat.zero_le _, fun _ h ↦ nomatch h⟩
      | succ t ih =>
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨List.length_take_le _ _, fun e he ↦ ?_⟩
        rcases List.mem_append.mp (List.mem_of_mem_take he) with h1 | h2
        · exact ih.2 e h1
        · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at h2
          obtain ⟨S, hS, u, ⟨hu, _⟩, rfl⟩ := h2
          obtain ⟨hSs, hSl⟩ := xpSubsets_inv_uncond p.1.2.length p.2.1 p.2.2 S hS
          exact ⟨hSl, hSs.2, hu⟩
    obtain ⟨hl, hm⟩ := hinv (min i p.1.2.length)
    have h1 := encList_le_of_mem_le encEntry
      (2 * ((p.2.1 + 1) * (2 * p.1.2.length + 2)) + 1 + p.1.2.length) _ (fun e he ↦ by
        obtain ⟨hsl, hsu, hu⟩ := hm e he
        have hSenc := (encList_unary_le_of_le p.1.2.length e.1 fun s hs ↦ (hsu s hs).le).trans
          (Nat.mul_le_mul_right _ hsl)
        simp only [encEntry, length_encPair, encUnary_apply, List.length_replicate]
        omega)
    exact h1.trans (Nat.mul_le_mul_right _ hl)
  have hsubs : ComputableInPolyTime
      (fun p : XPTDIn ↦ xpSubsets p.1.2.length p.2.1 p.2.2) encIn (encList (encList encUnary)) :=
    computableInPolyTime_xpSubsets.comp
      (by fun_prop : ComputableInPolyTime
        (fun p : XPTDIn ↦ ((p.1.2.length, p.2.1), p.2.2))
        encIn (encPair (encPair encUnary encUnary) encUnary))
  have hfold := ComputableInPolyTime.foldlWith (encIn := encIn)
    (par := fun p : XPTDIn ↦ (p, xpSubsets p.1.2.length p.2.1 p.2.2))
    (list := fun p : XPTDIn ↦ List.range p.1.2.length)
    (init := fun _ ↦ ([] : List (List ℕ × ℕ)))
    (step := fun par good idx ↦
      let sz := idx + 1
      let newly := par.2.flatMap fun S ↦
        ((List.range par.1.1.2.length).filter fun u ↦
          !decide (u ∈ S) &&
            let C := xpComp par.1.1.1 par.1.1.2 S u
            decide (C.headD par.1.1.2.length = u) && decide (C.length = sz) &&
              let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj par.1.1.1 par.1.1.2 s c
              decide (S₀.length ≤ par.1.2.1) &&
                C.any fun v ↦
                  let S₁ := xpInsert par.1.1.2.length S₀ v
                  (C.filter fun z ↦
                    decide (z ≠ v) &&
                      decide ((xpComp par.1.1.1 par.1.1.2 S₁ z).headD par.1.1.2.length = z)).all
                      fun z ↦ decide ((S₁, z) ∈ good)).map fun u ↦ (S, u)
      (good ++ newly).take par.1.2.2)
    (ComputableInPolyTime.id'.prod hsubs)
    (by fun_prop)
    (ComputableInPolyTime.const [])
    hstep
    (B := fun p : XPTDIn ↦
      p.2.2 * (2 * (2 * ((p.2.1 + 1) * (2 * p.1.2.length + 2)) + 1 + p.1.2.length) + 2))
    (PolyBounded.of_forall_le 128 3 fun p ↦ by
      have hn : p.1.2.length ≤ (encIn p).length := by
        calc p.1.2.length ≤ (encList encNat p.1.2).length := length_le_length_encList _ _
          _ ≤ (encIn p).length := by enc_len [encIn, encGV]
      have hw : p.2.1 ≤ (encIn p).length := by
        have : p.2.1 = (encUnary p.2.1).length := by simp [encUnary_apply]
        rw [this]; enc_len [encIn]
      have hP : p.2.2 ≤ (encIn p).length := by
        have : p.2.2 = (encUnary p.2.2).length := by simp [encUnary_apply]
        rw [this]; enc_len [encIn]
      set L := (encIn p).length
      have h1 : p.2.2 * (2 * (2 * ((p.2.1 + 1) * (2 * p.1.2.length + 2)) + 1 + p.1.2.length) + 2) ≤
          L * (2 * (2 * ((L + 1) * (2 * L + 2)) + 1 + L) + 2) :=
        Nat.mul_le_mul hP (by
          have := Nat.mul_le_mul (show p.2.1 + 1 ≤ L + 1 by omega)
            (show 2 * p.1.2.length + 2 ≤ 2 * L + 2 by omega); omega)
      have h2 : L * (2 * (2 * ((L + 1) * (2 * L + 2)) + 1 + L) + 2) ≤ 128 * (L + 1) ^ 3 := by
        have : L * (2 * (2 * ((L + 1) * (2 * L + 2)) + 1 + L) + 2) +
            (120 * L ^ 3 + 366 * L ^ 2 + 372 * L + 128) = 128 * (L + 1) ^ 3 := by ring
        omega
      exact h1.trans h2)
    (fun p i _ ↦ hfold_bd p i)
  exact hfold.of_enc_eq fun _ ↦ rfl

end Papers.arxiv_2604_15274
