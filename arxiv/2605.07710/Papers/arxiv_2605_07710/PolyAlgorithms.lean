module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kopystiański, Jan Otop, "Learning
   Tree Automata with Term Rewriting", arXiv:2605.07710, https://arxiv.org/abs/2605.07710.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07710.Encoding
public import Papers.arxiv_2605_07710.Consistency
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup

/-!
# Polynomial-Time DFTA Algorithms: Reachability, Subsumption, and State Equivalence

This module implements polynomial-time algorithms on encoded DFTAs (`EncDFTA`) together with exact
semantic correctness proofs and `ComputableInPolyTime` certificates:

- `EncDFTA.computeReach`: bottom-up reachability of states in `O(|Q| · |A|)` iterations.
- `EncDFTA.computeSubsumed`: greatest fixed-point computation of the context subsumption relation
  `≤_A` (`main.tex:610-617`) in `|Q|^2 + 1` iterations.
- `EncDFTA.computeEquiv`: exact state equivalence (`q₁ ~_A q₂ ↔ q₁ ≤_A q₂ ∧ q₂ ≤_A q₁`).

## Main definitions

- `Papers.arxiv_2605_07710.listSet`
- `Papers.arxiv_2605_07710.EncDFTA.computeReach`
- `Papers.arxiv_2605_07710.EncDFTA.computeSubsumed`
- `Papers.arxiv_2605_07710.EncDFTA.computeEquiv`

## Main results

- `Papers.arxiv_2605_07710.EncDFTA.computeReach_eq_true_iff`
- `Papers.arxiv_2605_07710.EncDFTA.computableInPolyTime_computeReach`
- `Papers.arxiv_2605_07710.EncDFTA.computeSubsumed_eq_true_iff`
- `Papers.arxiv_2605_07710.EncDFTA.computableInPolyTime_computeSubsumed`
- `Papers.arxiv_2605_07710.EncDFTA.computeEquiv_eq_true_iff`
- `Papers.arxiv_2605_07710.EncDFTA.computableInPolyTime_computeEquiv`
-/

namespace Papers.arxiv_2605_07710

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime (fst snd prod)

public section

/-! ### Reusable Boolean combinators and `listSet` -/

theorem pt_boolAnd {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ f x && g x) enc encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    (fun p : Bool × Bool ↦ p.1 && p.2)).comp (hf.prod hg)

theorem pt_boolOr {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ f x || g x) enc encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    (fun p : Bool × Bool ↦ p.1 || p.2)).comp (hf.prod hg)

theorem pt_boolNot {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x ↦ !f x) enc encBool :=
  (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool)
    (fun b : Bool ↦ !b)).comp hf

/-- Replace entry `idx` of a list `u` by `val` using `take` and `drop`. -/
@[expose] def listSet (u : List ℕ) (idx val : ℕ) : List ℕ :=
  u.take idx ++ [val] ++ u.drop (idx + 1)

theorem listSet_length {u : List ℕ} {idx val : ℕ} (hidx : idx < u.length) :
    (listSet u idx val).length = u.length := by
  simp only [listSet, List.length_append, List.length_take, List.length_singleton, List.length_drop]
  omega

theorem listSet_getElem_self {u : List ℕ} {idx val : ℕ} (hidx : idx < u.length) :
    (listSet u idx val)[idx]'(by rw [listSet_length hidx]; exact hidx) = val := by
  have htake : (u.take idx).length = idx := by simp [List.length_take]; omega
  simp only [listSet, List.append_assoc]
  rw [List.getElem_append_right (by omega : (u.take idx).length ≤ idx)]
  simp [htake]

theorem listSet_getElem_ne {u : List ℕ} {idx j val : ℕ} (hidx : idx < u.length)
    (hj : j < u.length) (hne : j ≠ idx) :
    (listSet u idx val)[j]'(by rw [listSet_length hidx]; exact hj) = u[j] := by
  have htake : (u.take idx).length = idx := by simp [List.length_take]; omega
  by_cases hlt : j < idx
  · simp only [listSet, List.append_assoc]
    rw [List.getElem_append_left (by omega : j < (u.take idx).length), List.getElem_take]
  · have hgt : idx + 1 ≤ j := by omega
    simp only [listSet, List.append_assoc]
    rw [List.getElem_append_right (by omega : (u.take idx).length ≤ j)]
    have hsub : j - (u.take idx).length = (j - idx - 1) + 1 := by omega
    simp only [List.singleton_append, hsub, List.getElem_cons_succ, List.getElem_drop]
    congr 1; omega

@[fun_prop] theorem computableInPolyTime_listSet :
    ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ ↦ listSet p.1 p.2.1 p.2.2)
      (encPair (encList encNat) (encPair encUnary encNat)) (encList encNat) := by
  unfold listSet
  let encP := encPair (encList encNat) (encPair encUnary encNat)
  have hu : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ ↦ p.1) encP (encList encNat) := fst _ _
  have hidx : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ ↦ p.2.1) encP encUnary :=
    (fst encUnary encNat).comp (snd _ _)
  have hval : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ ↦ p.2.2) encP encNat :=
    (snd encUnary encNat).comp (snd _ _)
  have hidx1 : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ ↦ p.2.1 + 1) encP encUnary :=
    ComputableInPolyTime.unary_add' hidx (ComputableInPolyTime.const 1)
  have htake : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ ↦ p.1.take p.2.1)
      encP (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput hu hidx
  have hsing : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ ↦ [p.2.2]) encP (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (hval.prod (ComputableInPolyTime.const []))
  have hdrop : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ ↦ p.1.drop (p.2.1 + 1))
      encP (encList encNat) :=
    ComputableInPolyTime.listDropWithInput hu hidx1
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' htake hsing) hdrop

private theorem length_encBool_le (b : Bool) : (encBool b).length ≤ 2 := by
  cases b <;> decide

private theorem length_encList_bool_le (l : List Bool) :
    (encList encBool l).length ≤ 5 * l.length := by
  induction l with
  | nil =>
    have h0 : encList encBool [] = [] := rfl
    simp [h0]
  | cons b l ih =>
    have hb := length_encBool_le b
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    omega

private theorem length_encList_listBool_le (m : List (List Bool)) (n : ℕ)
    (hrows : ∀ row ∈ m, row.length ≤ n) :
    (encList (encList encBool) m).length ≤ m.length * (10 * n + 1) := by
  induction m with
  | nil =>
    have h0 : encList (encList encBool) [] = [] := rfl
    simp [h0]
  | cons row m ih =>
    have hrow := hrows row (by simp)
    have hrl := length_encList_bool_le row
    have hm := ih fun r hr ↦ hrows r (List.mem_cons_of_mem row hr)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

/-! ### Polynomial-time reachability (`EncDFTA.computeReach`) -/

namespace EncDFTA

/-- One bottom-up reachability step on a Boolean state-membership vector `r`. -/
@[expose] def reachStep (A : EncDFTA) (r : List Bool) : List Bool :=
  (List.range A.accept.length).map fun q ↦
    r.getD q false ||
    A.transitions.any fun e ↦
      decide (e.2.2 = q) && (e.2.1.all fun s ↦ r.getD s false)

/-- Compute the Boolean reachability vector of `A` in `|Q|` iterations. -/
@[expose] def computeReach (A : EncDFTA) : List Bool :=
  (A.reachStep)^[A.accept.length] (List.replicate A.accept.length false)

private theorem reachStep_length (A : EncDFTA) (r : List Bool) :
    (A.reachStep r).length = A.accept.length := by
  simp [reachStep]

private theorem reachStep_iter_length (A : EncDFTA) (k : ℕ) :
    ((A.reachStep)^[k] (List.replicate A.accept.length false)).length = A.accept.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact reachStep_length A _

theorem computeReach_length (A : EncDFTA) : A.computeReach.length = A.accept.length :=
  reachStep_iter_length A A.accept.length

private theorem reachStep_getD_eq_true_iff (A : EncDFTA) (r : List Bool) {q : ℕ}
    (hq : q < A.accept.length) :
    (A.reachStep r).getD q false = true ↔
      r.getD q false = true ∨
      ∃ e ∈ A.transitions, e.2.2 = q ∧ ∀ s ∈ e.2.1, r.getD s false = true := by
  have hlen : q < (A.reachStep r).length := by rw [reachStep_length]; exact hq
  rw [List.getD_eq_getElem _ _ hlen]
  simp [reachStep, List.getElem_map, List.getElem_range]

private theorem reachStep_mono (A : EncDFTA) {r₁ r₂ : List Bool}
    (h : ∀ q, r₁.getD q false = true → r₂.getD q false = true) :
    ∀ q, (A.reachStep r₁).getD q false = true → (A.reachStep r₂).getD q false = true := by
  intro q hq
  by_cases hlt : q < A.accept.length
  · rw [reachStep_getD_eq_true_iff A r₁ hlt] at hq
    rw [reachStep_getD_eq_true_iff A r₂ hlt]
    rcases hq with h1 | ⟨e, he, hq', hall⟩
    · exact Or.inl (h q h1)
    · exact Or.inr ⟨e, he, hq', fun s hs ↦ h s (hall s hs)⟩
  · have hlen : (A.reachStep r₁).length ≤ q := by rw [reachStep_length]; omega
    rw [List.getD_eq_default _ _ hlen] at hq
    cases hq

private theorem reachStep_iter_mono (A : EncDFTA) (k : ℕ) (q : ℕ)
    (h : ((A.reachStep)^[k] (List.replicate A.accept.length false)).getD q false = true) :
    ((A.reachStep)^[k + 1] (List.replicate A.accept.length false)).getD q false = true := by
  by_cases hlt : q < A.accept.length
  · rw [Function.iterate_succ_apply', reachStep_getD_eq_true_iff A _ hlt]
    exact Or.inl h
  · have hlen : ((A.reachStep)^[k] (List.replicate A.accept.length false)).length ≤ q := by
      rw [reachStep_iter_length]; omega
    rw [List.getD_eq_default _ _ hlen] at h
    cases h

private theorem reachStep_iter_sound {A : EncDFTA} (hA : A.WellFormed) (k : ℕ) :
    ∀ (q : ℕ) (hq : q < A.accept.length),
      ((A.reachStep)^[k] (List.replicate A.accept.length false)).getD q false = true →
      (A.toDFTA hA.accept_pos).Reachable ⟨q, hq⟩ := by
  induction k with
  | zero =>
    intro q hq h
    rw [Function.iterate_zero_apply] at h
    have hlen : q < (List.replicate A.accept.length false).length := by simp [hq]
    rw [List.getD_eq_getElem _ _ hlen, List.getElem_replicate] at h
    cases h
  | succ k ih =>
    intro q hq h
    rw [Function.iterate_succ_apply', reachStep_getD_eq_true_iff A _ hq] at h
    rcases h with hprev | ⟨⟨f, u, q'⟩, hmem, rfl, hall⟩
    · exact ih q hq hprev
    · rcases hA.entries _ hmem with ⟨hf, hlen, hvals, _⟩
      have hlen' : u.length = A.toSignature.arity ⟨f, hf⟩ := by
        rw [toSignature_arity_eq_getD]; exact hlen
      have hreach_i : ∀ i : Fin (A.toSignature.arity ⟨f, hf⟩),
          ∃ t : Tree A.toSignature,
            (A.toDFTA hA.accept_pos).evalTree t =
              ⟨u[i.val]'(by rw [hlen']; exact i.isLt), hvals _ (List.getElem_mem _)⟩ := by
        intro i
        have hi := ih (u[i.val]'(by rw [hlen']; exact i.isLt)) (hvals _ (List.getElem_mem _))
          (hall _ (List.getElem_mem _))
        exact ((A.toDFTA hA.accept_pos).reachable_iff _).1 hi
      let ts : Fin (A.toSignature.arity ⟨f, hf⟩) → Tree A.toSignature :=
        fun i ↦ Classical.choose (hreach_i i)
      have hts : ∀ i, (A.toDFTA hA.accept_pos).evalTree (ts i) =
          ⟨u[i.val]'(by rw [hlen']; exact i.isLt), hvals _ (List.getElem_mem _)⟩ :=
        fun i ↦ Classical.choose_spec (hreach_i i)
      rw [(A.toDFTA hA.accept_pos).reachable_iff]
      refine ⟨.app ⟨f, hf⟩ ts, Fin.ext ?_⟩
      rw [DFTA.evalTree_app, toDFTA_delta_val hA]
      have hu_eq : (List.ofFn fun i ↦ ((A.toDFTA hA.accept_pos).evalTree (ts i)).val) = u := by
        apply List.ext_getElem
        · simp [hlen']
        · intro i hi₁ hi₂
          simp only [List.getElem_ofFn]
          rw [hts ⟨i, by simpa using hi₁⟩]
      rw [hu_eq]
      exact lookupDelta_eq_of_mem hA hmem

private theorem reachStep_fixed_complete {A : EncDFTA} (hA : A.WellFormed) {r : List Bool}
    (hfp : ∀ q < A.accept.length, (A.reachStep r).getD q false = true → r.getD q false = true)
    (t : Tree A.toSignature) :
    r.getD ((A.toDFTA hA.accept_pos).evalTree t).val false = true := by
  induction t with
  | var e => exact e.elim
  | app f args ih =>
    have hlt := ((A.toDFTA hA.accept_pos).evalTree (.app f args)).isLt
    apply hfp _ hlt
    rw [reachStep_getD_eq_true_iff A r hlt]
    right
    let u : List ℕ := List.ofFn fun i ↦ ((A.toDFTA hA.accept_pos).evalTree (args i)).val
    have hu_len : u.length = A.arities.getD f.val 0 := by
      simp [u]
    have hu_vals : ∀ s ∈ u, s < A.accept.length := by
      intro s hs
      simp only [u, List.mem_ofFn] at hs
      rcases hs with ⟨i, rfl⟩
      exact ((A.toDFTA hA.accept_pos).evalTree (args i)).isLt
    have hspec := (lookupDelta_spec hA f.isLt hu_len hu_vals).1
    refine ⟨(f.val, u, A.lookupDelta f.val u), hspec, ?_, ?_⟩
    · simp only [DFTA.evalTree_app, toDFTA_delta_val hA, u]
    · intro s hs
      simp only [u, List.mem_ofFn] at hs
      rcases hs with ⟨i, rfl⟩
      exact ih i

/-- Exact semantic correctness of `computeReach`: entry `q` is `true` iff state `q` is reachable
in `A.toDFTA`. -/
theorem computeReach_eq_true_iff {A : EncDFTA} (hA : A.WellFormed) {q : ℕ}
    (hq : q < A.accept.length) :
    A.computeReach.getD q false = true ↔ (A.toDFTA hA.accept_pos).Reachable ⟨q, hq⟩ := by
  classical
  constructor
  · exact reachStep_iter_sound hA A.accept.length q hq
  · intro hreach
    let Rset (k : ℕ) : Finset (Fin A.accept.length) :=
      Finset.univ.filter fun s ↦
        ((A.reachStep)^[k] (List.replicate A.accept.length false)).getD s.val false = true
    have hsub : ∀ k, Rset k ⊆ Rset (k + 1) := by
      intro k s hs
      simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact reachStep_iter_mono A k s.val hs
    have hstab : ∃ k ≤ A.accept.length, Rset (k + 1) = Rset k := by
      by_contra hno
      push Not at hno
      have hgt : ∀ k ≤ A.accept.length, (Rset k).card < (Rset (k + 1)).card := by
        intro k hk
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub k, (hno k hk).symm⟩)
      have hgrow : ∀ k ≤ A.accept.length + 1, k ≤ (Rset k).card := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have h1 := ih (Nat.le_of_succ_le hk)
          have h2 := hgt k (Nat.le_of_succ_le_succ hk)
          omega
      have hfin := hgrow (A.accept.length + 1) le_rfl
      have hle : (Rset (A.accept.length + 1)).card ≤ A.accept.length := by
        simpa [Fintype.card_fin] using (Finset.card_le_univ (Rset (A.accept.length + 1)))
      omega
    rcases hstab with ⟨k, hk, heq⟩
    have hfp : ∀ s < A.accept.length,
        (A.reachStep ((A.reachStep)^[k] (List.replicate A.accept.length false))).getD s false =
          true →
        ((A.reachStep)^[k] (List.replicate A.accept.length false)).getD s false = true := by
      intro s hs hstep
      have hmem : (⟨s, hs⟩ : Fin A.accept.length) ∈ Rset (k + 1) := by
        simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, Function.iterate_succ_apply']
        exact hstep
      rw [heq] at hmem
      simpa [Rset] using hmem
    rcases ((A.toDFTA hA.accept_pos).reachable_iff ⟨q, hq⟩).1 hreach with ⟨t, ht⟩
    have hk_true :
        ((A.reachStep)^[k] (List.replicate A.accept.length false)).getD q false = true := by
      have := reachStep_fixed_complete hA hfp t
      rwa [ht] at this
    have hmono_le : ∀ m,
        ((A.reachStep)^[k] (List.replicate A.accept.length false)).getD q false = true →
        ((A.reachStep)^[k + m] (List.replicate A.accept.length false)).getD q false = true := by
      intro m
      induction m with
      | zero => exact id
      | succ m ih => intro h; exact reachStep_iter_mono A (k + m) q (ih h)
    have hadd : k + (A.accept.length - k) = A.accept.length := by omega
    have hfin := hmono_le (A.accept.length - k) hk_true
    rwa [hadd] at hfin

/-- Polynomial-time computability of `EncDFTA.computeReach`. -/
@[fun_prop] theorem computableInPolyTime_computeReach :
    ComputableInPolyTime EncDFTA.computeReach encEncDFTA (encList encBool) := by
  unfold computeReach
  have hn : ComputableInPolyTime (fun A : EncDFTA ↦ A.accept.length) encEncDFTA encUnary :=
    (ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp
      encEncDFTA_accept_deg.computableInPolyTime
  have hinit : ComputableInPolyTime (fun A : EncDFTA ↦ List.replicate A.accept.length false)
      encEncDFTA (encList encBool) :=
    ComputableInPolyTime.replicate hn (ComputableInPolyTime.const false)
  have hstep : ComputableInPolyTime (fun p : EncDFTA × List Bool ↦ p.1.reachStep p.2)
      (encPair encEncDFTA (encList encBool)) (encList encBool) := by
    unfold reachStep
    let encP := encPair encEncDFTA (encList encBool)
    have hrange : ComputableInPolyTime (fun p : EncDFTA × List Bool ↦ List.range p.1.accept.length)
        encP (encList encUnary) :=
      ComputableInPolyTime.unary_range' (hn.comp (fst encEncDFTA (encList encBool)))
    refine ComputableInPolyTime.mapWithInput hrange ?_
    let encQ := encPair encP encUnary
    have hA : ComputableInPolyTime (fun x : (EncDFTA × List Bool) × ℕ ↦ x.1.1) encQ encEncDFTA :=
      (fst encEncDFTA (encList encBool)).comp (fst encP encUnary)
    have hr : ComputableInPolyTime (fun x : (EncDFTA × List Bool) × ℕ ↦ x.1.2)
        encQ (encList encBool) :=
      (snd encEncDFTA (encList encBool)).comp (fst encP encUnary)
    have hq : ComputableInPolyTime (fun x : (EncDFTA × List Bool) × ℕ ↦ x.2) encQ encUnary :=
      snd encP encUnary
    have h1 : ComputableInPolyTime (fun x : (EncDFTA × List Bool) × ℕ ↦ x.1.2.getD x.2 false)
        encQ encBool :=
      ComputableInPolyTime.listGetDWithInput hr hq false
    have htrans : ComputableInPolyTime (fun x : (EncDFTA × List Bool) × ℕ ↦ x.1.1.transitions)
        encQ (encList encTransition) :=
      encEncDFTA_transitions_deg.computableInPolyTime.comp hA
    have h2 : ComputableInPolyTime
        (fun x : (EncDFTA × List Bool) × ℕ ↦
          x.1.1.transitions.any fun e ↦
            decide (e.2.2 = x.2) && (e.2.1.all fun s ↦ x.1.2.getD s false))
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput htrans ?_
      let encE := encPair encQ encTransition
      have hrE : ComputableInPolyTime
          (fun y : ((EncDFTA × List Bool) × ℕ) × EncTransition ↦ y.1.1.2) encE (encList encBool) :=
        hr.comp (fst encQ encTransition)
      have hqB : ComputableInPolyTime
          (fun y : ((EncDFTA × List Bool) × ℕ) × EncTransition ↦ y.1.2) encE encNat :=
        ComputableInPolyTime.unary_to_binary.comp (hq.comp (fst encQ encTransition))
      have he22 : ComputableInPolyTime
          (fun y : ((EncDFTA × List Bool) × ℕ) × EncTransition ↦ y.2.2.2) encE encNat :=
        (snd (encList encNat) encNat).comp ((snd encNat _).comp (snd encQ encTransition))
      have he21 : ComputableInPolyTime
          (fun y : ((EncDFTA × List Bool) × ℕ) × EncTransition ↦ y.2.2.1) encE (encList encNat) :=
        (fst (encList encNat) encNat).comp ((snd encNat _).comp (snd encQ encTransition))
      have hdeq := ComputableInPolyTime.decide_eq' he22 hqB
      have hall : ComputableInPolyTime
          (fun y : ((EncDFTA × List Bool) × ℕ) × EncTransition ↦
            y.2.2.1.all fun s ↦ y.1.1.2.getD s false) encE encBool := by
        refine ComputableInPolyTime.allWithInput he21 ?_
        exact ComputableInPolyTime.listGetD_binary false
          (hrE.comp (fst encE encNat)) (snd encE encNat)
      exact pt_boolAnd hdeq hall
    exact pt_boolOr h1 h2
  refine ComputableInPolyTime.iterateWith (encPar := encEncDFTA)
    (par := fun A : EncDFTA ↦ A) (count := fun A : EncDFTA ↦ A.accept.length)
    (init := fun A : EncDFTA ↦ List.replicate A.accept.length false)
    (step := fun A r ↦ A.reachStep r)
    ComputableInPolyTime.id' hn hinit hstep
    (bound := fun A : EncDFTA ↦ 5 * A.accept.length) ?_ ?_
  · refine PolyBounded.of_forall_le 5 1 fun A ↦ ?_
    have hle : A.accept.length ≤ (encEncDFTA A).length := encEncDFTA_accept_length_le A
    simp only [pow_one]
    omega
  · intro A i _
    exact (length_encList_bool_le _).trans (by rw [reachStep_iter_length])

/-! ### Polynomial-time context subsumption (`EncDFTA.computeSubsumed`) -/

/-- One greatest fixed-point refinement step for the state subsumption matrix `≤_A`. -/
@[expose] def subsumedStepBool (A : EncDFTA) (reach : List Bool)
    (mat : List (List Bool)) : List (List Bool) :=
  let n := A.accept.length
  (List.range n).map fun q₁ ↦
    (List.range n).map fun q₂ ↦
      (mat.getD q₁ []).getD q₂ false &&
      (!A.accept.getD q₁ false || A.accept.getD q₂ false) &&
      A.transitions.all fun e ↦
        (List.range e.2.1.length).all fun idx ↦
          !(decide (e.2.1.getD idx 0 = q₁) &&
            (List.range e.2.1.length).all fun j ↦
              decide (j = idx) || reach.getD (e.2.1.getD j 0) false) ||
          (mat.getD e.2.2 []).getD (A.lookupDelta e.1 (listSet e.2.1 idx q₂)) false

/-- Compute the `|Q| × |Q|` Boolean context subsumption matrix `≤_A` in `|Q|^2 + 1` iterations
(`main.tex:610-617`). -/
@[expose] def computeSubsumed (A : EncDFTA) : List (List Bool) :=
  let n := A.accept.length
  let reach := A.computeReach
  (A.subsumedStepBool reach)^[n * n + 1] (List.replicate n (List.replicate n true))

private theorem subsumedStepBool_dims (A : EncDFTA) (reach : List Bool) (mat : List (List Bool)) :
    (A.subsumedStepBool reach mat).length = A.accept.length ∧
    ∀ row ∈ A.subsumedStepBool reach mat, row.length = A.accept.length := by
  refine ⟨by simp [subsumedStepBool], fun row hrow ↦ ?_⟩
  simp only [subsumedStepBool, List.mem_map, List.mem_range] at hrow
  rcases hrow with ⟨_, _, rfl⟩
  simp

private theorem subsumedStepBool_iter_dims (A : EncDFTA) (reach : List Bool) (k : ℕ) :
    let m := (A.subsumedStepBool reach)^[k]
      (List.replicate A.accept.length (List.replicate A.accept.length true))
    m.length = A.accept.length ∧ ∀ row ∈ m, row.length = A.accept.length := by
  induction k with
  | zero =>
    refine ⟨by simp, fun row hrow ↦ ?_⟩
    simp only [Function.iterate_zero_apply, List.mem_replicate] at hrow
    rw [hrow.2]
    simp
  | succ k _ =>
    simpa only [Function.iterate_succ_apply'] using subsumedStepBool_dims A reach _

private theorem subsumedStepBool_getD_eq_true_iff (A : EncDFTA) (reach : List Bool)
    (mat : List (List Bool)) {q₁ q₂ : ℕ} (hq₁ : q₁ < A.accept.length)
    (hq₂ : q₂ < A.accept.length) :
    ((A.subsumedStepBool reach mat).getD q₁ []).getD q₂ false = true ↔
      (mat.getD q₁ []).getD q₂ false = true ∧
      (A.accept.getD q₁ false = true → A.accept.getD q₂ false = true) ∧
      ∀ e ∈ A.transitions, ∀ idx < e.2.1.length,
        e.2.1.getD idx 0 = q₁ →
        (∀ j < e.2.1.length, j ≠ idx → reach.getD (e.2.1.getD j 0) false = true) →
        (mat.getD e.2.2 []).getD (A.lookupDelta e.1 (listSet e.2.1 idx q₂)) false = true := by
  have h1 : q₁ < (A.subsumedStepBool reach mat).length := by
    rw [(subsumedStepBool_dims A reach mat).1]; exact hq₁
  rw [List.getD_eq_getElem _ _ h1]
  have hrow : ((A.subsumedStepBool reach mat)[q₁]'h1).length = A.accept.length :=
    (subsumedStepBool_dims A reach mat).2 _ (List.getElem_mem _)
  rw [List.getD_eq_getElem _ _ (by rw [hrow]; exact hq₂)]
  have hbool_imp : ∀ a b : Bool, (!a || b) = true ↔ (a = true → b = true) := by
    intro a b; cases a <;> cases b <;> simp
  simp only [subsumedStepBool, List.getElem_map, List.getElem_range, Bool.and_eq_true,
    hbool_imp, List.all_eq_true, List.mem_range, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun e _ ↦ forall₂_congr fun idx _ ↦ ?_
  constructor
  · intro h hq1 hsibs
    exact h ⟨hq1, fun j hj ↦ by
      by_cases hje : j = idx
      · exact Bool.or_eq_true_iff.2 (Or.inl (decide_eq_true hje))
      · exact Bool.or_eq_true_iff.2 (Or.inr (hsibs j hj hje))⟩
  · rintro h ⟨hq1, hall⟩
    refine h hq1 fun j hj hjne ↦ ?_
    have hjj := hall j hj
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hjj
    exact hjj.resolve_left hjne

private theorem subsumedStepBool_iter_iff {A : EncDFTA} (hA : A.WellFormed) (k : ℕ) :
    ∀ (q₁ q₂ : ℕ) (hq₁ : q₁ < A.accept.length) (hq₂ : q₂ < A.accept.length),
      (((A.subsumedStepBool A.computeReach)^[k]
        (List.replicate A.accept.length (List.replicate A.accept.length true))).getD q₁ []).getD
        q₂ false = true ↔
        (A.toDFTA hA.accept_pos).subsumedIter k ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ := by
  induction k with
  | zero =>
    intro q₁ q₂ hq₁ hq₂
    simp only [Function.iterate_zero_apply, DFTA.subsumedIter_zero, iff_true]
    have h1 : (List.replicate A.accept.length (List.replicate A.accept.length true)).getD q₁ [] =
        List.replicate A.accept.length true := by
      rw [List.getD_eq_getElem _ _ (by simp [hq₁]), List.getElem_replicate]
    rw [h1, List.getD_eq_getElem _ _ (by simp [hq₂]), List.getElem_replicate]
  | succ k ih =>
    intro q₁ q₂ hq₁ hq₂
    simp only [Function.iterate_succ_apply', DFTA.subsumedIter_succ, DFTA.subsumedStep_iff]
    rw [subsumedStepBool_getD_eq_true_iff A A.computeReach _ hq₁ hq₂]
    have hacc_iff : (A.accept.getD q₁ false = true → A.accept.getD q₂ false = true) ↔
        ((⟨q₁, hq₁⟩ : Fin A.accept.length) ∈ (A.toDFTA hA.accept_pos).accept →
         (⟨q₂, hq₂⟩ : Fin A.accept.length) ∈ (A.toDFTA hA.accept_pos).accept) := by
      rw [List.getD_eq_getElem _ _ hq₁, List.getD_eq_getElem _ _ hq₂]
      rfl
    rw [ih q₁ q₂ hq₁ hq₂, hacc_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · intro htrans f idx sibs hsibs
      let u : List ℕ := List.ofFn fun j : Fin (A.toSignature.arity f) ↦
        if h : j = idx then q₁ else (sibs j h).val
      have hu_len : u.length = A.arities.getD f.val 0 := by
        simp [u]
      have hu_vals : ∀ s ∈ u, s < A.accept.length := by
        intro s hs
        simp only [u, List.mem_ofFn] at hs
        rcases hs with ⟨j, rfl⟩
        split_ifs
        · exact hq₁
        · exact (sibs j _).isLt
      have hspec := lookupDelta_spec hA f.isLt hu_len hu_vals
      have hidx_lt : idx.val < u.length := by simp [u]
      have hq1_at : u.getD idx.val 0 = q₁ := by
        rw [List.getD_eq_getElem _ _ hidx_lt]
        simp [u]
      have hsibs_reach : ∀ j < u.length, j ≠ idx.val →
          A.computeReach.getD (u.getD j 0) false = true := by
        intro j hj hjne
        have hj' : j < A.toSignature.arity f := by simpa [u] using hj
        have hne_fin : (⟨j, hj'⟩ : Fin (A.toSignature.arity f)) ≠ idx := fun h ↦
          hjne (congrArg Fin.val h)
        have hu_j : u.getD j 0 = (sibs ⟨j, hj'⟩ hne_fin).val := by
          rw [List.getD_eq_getElem _ _ hj]
          simp [u, hne_fin]
        rw [hu_j, computeReach_eq_true_iff hA (sibs ⟨j, hj'⟩ hne_fin).isLt]
        exact hsibs ⟨j, hj'⟩ hne_fin
      have hstep := htrans (f.val, u, A.lookupDelta f.val u) hspec.1 idx.val hidx_lt hq1_at
        hsibs_reach
      have hd1 : ((A.toDFTA hA.accept_pos).delta f fun j ↦
          if h : j = idx then ⟨q₁, hq₁⟩ else sibs j h).val = A.lookupDelta f.val u := by
        rw [toDFTA_delta_val hA]
        congr 1; apply List.ext_getElem
        · simp [u]
        · intro j hj₁ hj₂; simp only [u, List.getElem_ofFn]; split_ifs <;> rfl
      have hlistSet : listSet u idx.val q₂ = List.ofFn fun j : Fin (A.toSignature.arity f) ↦
          if h : j = idx then q₂ else (sibs j h).val := by
        apply List.ext_getElem
        · rw [listSet_length hidx_lt]; simp [u]
        · intro j hj₁ hj₂
          have hj_u : j < u.length := by rwa [listSet_length hidx_lt] at hj₁
          by_cases hje : j = idx.val
          · subst hje
            rw [listSet_getElem_self hidx_lt, List.getElem_ofFn]
            simp
          · rw [listSet_getElem_ne hidx_lt hj_u hje, List.getElem_ofFn]
            have hj' : j < A.toSignature.arity f := by simpa [u] using hj_u
            have hne_fin : (⟨j, hj'⟩ : Fin (A.toSignature.arity f)) ≠ idx :=
              fun h ↦ hje (congrArg Fin.val h)
            simp [hne_fin]
      have hd2 : ((A.toDFTA hA.accept_pos).delta f fun j ↦
          if h : j = idx then ⟨q₂, hq₂⟩ else sibs j h).val =
          A.lookupDelta f.val (listSet u idx.val q₂) := by
        rw [toDFTA_delta_val hA, hlistSet]
        congr 1; apply List.ext_getElem
        · simp
        · intro j hj₁ hj₂; simp only [List.getElem_ofFn]; split_ifs <;> rfl
      have hq2'_lt : A.lookupDelta f.val (listSet u idx.val q₂) < A.accept.length := by
        rw [← hd2]; exact ((A.toDFTA hA.accept_pos).delta f _).isLt
      have hih := (ih (A.lookupDelta f.val u) (A.lookupDelta f.val (listSet u idx.val q₂))
        hspec.2 hq2'_lt).1 hstep
      have he1 : (⟨A.lookupDelta f.val u, hspec.2⟩ : Fin A.accept.length) =
          (A.toDFTA hA.accept_pos).delta f fun j ↦
            if h : j = idx then ⟨q₁, hq₁⟩ else sibs j h := Fin.ext hd1.symm
      have he2 : (⟨A.lookupDelta f.val (listSet u idx.val q₂), hq2'_lt⟩ : Fin A.accept.length) =
          (A.toDFTA hA.accept_pos).delta f fun j ↦
            if h : j = idx then ⟨q₂, hq₂⟩ else sibs j h := Fin.ext hd2.symm
      rwa [he1, he2] at hih
    · intro hsem e he idx hidx hq1 hsibs
      rcases e with ⟨f, u, q'⟩
      rcases hA.entries _ he with ⟨hf, hlen, hvals, hq'lt⟩
      have hlen' : u.length = A.toSignature.arity ⟨f, hf⟩ := by
        rw [toSignature_arity_eq_getD]; exact hlen
      let idx' : Fin (A.toSignature.arity ⟨f, hf⟩) := ⟨idx, hlen' ▸ hidx⟩
      let sibs : (j : Fin (A.toSignature.arity ⟨f, hf⟩)) → j ≠ idx' → Fin A.accept.length :=
        fun j _ ↦ ⟨u[j.val]'(hlen'.symm ▸ j.isLt), hvals _ (List.getElem_mem _)⟩
      have hsibs_r : ∀ j hj, (A.toDFTA hA.accept_pos).Reachable (sibs j hj) := by
        intro j hj
        have hne : j.val ≠ idx := fun h ↦ hj (Fin.ext h)
        have hj_u : j.val < u.length := hlen'.symm ▸ j.isLt
        have hmem := hsibs j.val hj_u hne
        have hu_j : u.getD j.val 0 = u[j.val]'hj_u := List.getD_eq_getElem _ _ hj_u
        rw [hu_j] at hmem
        exact (computeReach_eq_true_iff hA (hvals _ (List.getElem_mem _))).1 hmem
      have hstep := hsem ⟨f, hf⟩ idx' sibs hsibs_r
      have hd1 : ((A.toDFTA hA.accept_pos).delta ⟨f, hf⟩ fun j ↦
          if h : j = idx' then ⟨q₁, hq₁⟩ else sibs j h).val = q' := by
        rw [toDFTA_delta_val hA]
        have hu_eq : (List.ofFn fun j : Fin (A.toSignature.arity ⟨f, hf⟩) ↦
            (if h : j = idx' then (⟨q₁, hq₁⟩ : Fin A.accept.length) else sibs j h).val) = u := by
          apply List.ext_getElem
          · simp [hlen']
          · intro j hj₁ hj₂
            simp only [List.getElem_ofFn]
            split_ifs with hj
            · have hje : j = idx := congrArg Fin.val hj
              subst hje
              rw [List.getD_eq_getElem _ _ hidx] at hq1
              exact hq1.symm
            · rfl
        rw [hu_eq]
        exact lookupDelta_eq_of_mem hA he
      have hd2 : ((A.toDFTA hA.accept_pos).delta ⟨f, hf⟩ fun j ↦
          if h : j = idx' then ⟨q₂, hq₂⟩ else sibs j h).val =
          A.lookupDelta f (listSet u idx q₂) := by
        rw [toDFTA_delta_val hA]
        congr 1; apply List.ext_getElem
        · rw [listSet_length hidx]; simp [hlen']
        · intro j hj₁ hj₂
          simp only [List.getElem_ofFn]
          have hj_u : j < u.length := by rwa [listSet_length hidx] at hj₂
          split_ifs with hj
          · have hje : j = idx := congrArg Fin.val hj
            subst hje
            exact (listSet_getElem_self hidx).symm
          · have hjne : j ≠ idx := fun h ↦ hj (Fin.ext h)
            exact (listSet_getElem_ne hidx hj_u hjne).symm
      have hq2'_lt : A.lookupDelta f (listSet u idx q₂) < A.accept.length := by
        rw [← hd2]; exact ((A.toDFTA hA.accept_pos).delta ⟨f, hf⟩ _).isLt
      have he1 : (A.toDFTA hA.accept_pos).delta ⟨f, hf⟩ (fun j ↦
          if h : j = idx' then ⟨q₁, hq₁⟩ else sibs j h) = ⟨q', hq'lt⟩ := Fin.ext hd1
      have he2 : (A.toDFTA hA.accept_pos).delta ⟨f, hf⟩ (fun j ↦
          if h : j = idx' then ⟨q₂, hq₂⟩ else sibs j h) =
          ⟨A.lookupDelta f (listSet u idx q₂), hq2'_lt⟩ := Fin.ext hd2
      rw [he1, he2] at hstep
      exact (ih q' (A.lookupDelta f (listSet u idx q₂)) hq'lt hq2'_lt).2 hstep

/-- Exact semantic correctness of `computeSubsumed`: entry `(q₁, q₂)` is `true` iff
`q₁ ≤_A q₂` (`ContextSubsumed`) in `A.toDFTA` (`main.tex:610-617`). -/
theorem computeSubsumed_eq_true_iff {A : EncDFTA} (hA : A.WellFormed) {q₁ q₂ : ℕ}
    (hq₁ : q₁ < A.accept.length) (hq₂ : q₂ < A.accept.length) :
    (A.computeSubsumed.getD q₁ []).getD q₂ false = true ↔
      (A.toDFTA hA.accept_pos).ContextSubsumed ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ := by
  rw [computeSubsumed, subsumedStepBool_iter_iff hA (A.accept.length * A.accept.length + 1)
    q₁ q₂ hq₁ hq₂]
  have hsq : A.accept.length * A.accept.length + 1 =
      Fintype.card (Fin A.accept.length) ^ 2 + 1 := by
    simp [sq]
  rw [hsq]
  exact (A.toDFTA hA.accept_pos).subsumedIter_card_sq_iff ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩

/-- Polynomial-time computability of `EncDFTA.subsumedStepBool`. -/
@[fun_prop] theorem computableInPolyTime_subsumedStepBool :
    ComputableInPolyTime
      (fun p : (EncDFTA × List Bool) × List (List Bool) ↦ p.1.1.subsumedStepBool p.1.2 p.2)
      (encPair (encPair encEncDFTA (encList encBool)) (encList (encList encBool)))
      (encList (encList encBool)) := by
  unfold subsumedStepBool
  let encPar := encPair encEncDFTA (encList encBool)
  let encMat := encList (encList encBool)
  let encP := encPair encPar encMat
  have hnP : ComputableInPolyTime
      (fun p : (EncDFTA × List Bool) × List (List Bool) ↦ p.1.1.accept.length) encP encUnary :=
    ((ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp
      encEncDFTA_accept_deg.computableInPolyTime).comp ((fst _ _).comp (fst _ _))
  have hrange1 : ComputableInPolyTime
      (fun p : (EncDFTA × List Bool) × List (List Bool) ↦ List.range p.1.1.accept.length)
      encP (encList encUnary) :=
    ComputableInPolyTime.unary_range' hnP
  refine ComputableInPolyTime.mapWithInput hrange1 ?_
  let encQ1 := encPair encP encUnary
  have hrange2 : ComputableInPolyTime
      (fun p : ((EncDFTA × List Bool) × List (List Bool)) × ℕ ↦
        List.range p.1.1.1.accept.length) encQ1 (encList encUnary) :=
    hrange1.comp (fst encP encUnary)
  refine ComputableInPolyTime.mapWithInput hrange2 ?_
  let encQ2 := encPair encQ1 encUnary
  have hA : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦ x.1.1.1.1)
      encQ2 encEncDFTA :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hR : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦ x.1.1.1.2)
      encQ2 (encList encBool) :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hM : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦ x.1.1.2)
      encQ2 encMat :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hq1 : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦ x.1.2)
      encQ2 encUnary :=
    (snd _ _).comp (fst _ _)
  have hq2 : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦ x.2)
      encQ2 encUnary :=
    snd _ _
  have hAcc : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦ x.1.1.1.1.accept)
      encQ2 encBits :=
    encEncDFTA_accept_deg.computableInPolyTime.comp hA
  have hM12 : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦
        (x.1.1.2.getD x.1.2 []).getD x.2 false) encQ2 encBool :=
    ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput hM hq1 []) hq2 false
  have hAcc1 : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦
        x.1.1.1.1.accept.getD x.1.2 false) encQ2 encBool :=
    (ComputableInPolyTime.listGetD (encA := encBool) (encL := encBits) false).comp (hAcc.prod hq1)
  have hAcc2 : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦
        x.1.1.1.1.accept.getD x.2 false) encQ2 encBool :=
    (ComputableInPolyTime.listGetD (encA := encBool) (encL := encBits) false).comp (hAcc.prod hq2)
  have hTrans : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦ x.1.1.1.1.transitions)
      encQ2 (encList encTransition) :=
    encEncDFTA_transitions_deg.computableInPolyTime.comp hA
  have hAllE : ComputableInPolyTime
      (fun x : (((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ ↦
        x.1.1.1.1.transitions.all fun e ↦
          (List.range e.2.1.length).all fun idx ↦
            !(decide (e.2.1.getD idx 0 = x.1.2) &&
              (List.range e.2.1.length).all fun j ↦
                decide (j = idx) || x.1.1.1.2.getD (e.2.1.getD j 0) false) ||
            (x.1.1.2.getD e.2.2 []).getD
              (x.1.1.1.1.lookupDelta e.1 (listSet e.2.1 idx x.2)) false)
      encQ2 encBool := by
    refine ComputableInPolyTime.allWithInput hTrans ?_
    let encE := encPair encQ2 encTransition
    have he21 : ComputableInPolyTime
        (fun y : ((((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ) × EncTransition ↦
          y.2.2.1) encE (encList encNat) :=
      (fst (encList encNat) encNat).comp ((snd encNat _).comp (snd _ _))
    have hUlen : ComputableInPolyTime
        (fun y : ((((EncDFTA × List Bool) × List (List Bool)) × ℕ) × ℕ) × EncTransition ↦
          List.range y.2.2.1.length) encE (encList encUnary) :=
      ComputableInPolyTime.unary_range'
        ((ComputableInPolyTime.length (enc := encNat) (encL := encList encNat)).comp he21)
    refine ComputableInPolyTime.allWithInput hUlen ?_
    let encI := encPair encE encUnary
    have hAE : ComputableInPolyTime (fun z ↦ z.1.1.1.1.1.1) encI encEncDFTA :=
      hA.comp ((fst _ _).comp (fst _ _))
    have hRE : ComputableInPolyTime (fun z ↦ z.1.1.1.1.1.2) encI (encList encBool) :=
      hR.comp ((fst _ _).comp (fst _ _))
    have hME : ComputableInPolyTime (fun z ↦ z.1.1.1.1.2) encI encMat :=
      hM.comp ((fst _ _).comp (fst _ _))
    have hq1B : ComputableInPolyTime (fun z ↦ z.1.1.1.2) encI encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hq1.comp ((fst _ _).comp (fst _ _)))
    have hq2B : ComputableInPolyTime (fun z ↦ z.1.1.2) encI encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hq2.comp ((fst _ _).comp (fst _ _)))
    have he1I : ComputableInPolyTime (fun z ↦ z.1.2.1) encI encNat :=
      (fst encNat _).comp ((snd _ _).comp (fst _ _))
    have he21I : ComputableInPolyTime (fun z ↦ z.1.2.2.1) encI (encList encNat) :=
      he21.comp (fst _ _)
    have he22I : ComputableInPolyTime (fun z ↦ z.1.2.2.2) encI encNat :=
      (snd (encList encNat) encNat).comp ((snd encNat _).comp ((snd _ _).comp (fst _ _)))
    have hidx : ComputableInPolyTime (fun z ↦ z.2) encI encUnary := snd _ _
    have hgetIdx : ComputableInPolyTime (fun z ↦ z.1.2.2.1.getD z.2 0) encI encNat :=
      ComputableInPolyTime.listGetDWithInput he21I hidx 0
    have hmatchQ1 := ComputableInPolyTime.decide_eq' hgetIdx hq1B
    have hAllJ : ComputableInPolyTime
        (fun z ↦ (List.range z.1.2.2.1.length).all fun j ↦
          decide (j = z.2) || z.1.1.1.1.1.2.getD (z.1.2.2.1.getD j 0) false) encI encBool := by
      refine ComputableInPolyTime.allWithInput (hUlen.comp (fst _ _)) ?_
      let encJ := encPair encI encUnary
      have hj : ComputableInPolyTime (fun w ↦ w.2) encJ encUnary := snd _ _
      have hidxJ : ComputableInPolyTime (fun w ↦ w.1.2) encJ encUnary := hidx.comp (fst _ _)
      have he21J : ComputableInPolyTime (fun w ↦ w.1.1.2.2.1) encJ (encList encNat) :=
        he21I.comp (fst _ _)
      have hRJ : ComputableInPolyTime (fun w ↦ w.1.1.1.1.1.1.2) encJ (encList encBool) :=
        hRE.comp (fst _ _)
      have hgetJ : ComputableInPolyTime (fun w ↦ w.1.1.2.2.1.getD w.2 0) encJ encNat :=
        ComputableInPolyTime.listGetDWithInput he21J hj 0
      exact pt_boolOr (ComputableInPolyTime.decide_eq' hj hidxJ)
        (ComputableInPolyTime.listGetD_binary false hRJ hgetJ)
    have hset : ComputableInPolyTime (fun z ↦ listSet z.1.2.2.1 z.2 z.1.1.2)
        encI (encList encNat) :=
      computableInPolyTime_listSet.comp (he21I.prod (hidx.prod hq2B))
    have hlu : ComputableInPolyTime
        (fun z ↦ z.1.1.1.1.1.1.lookupDelta z.1.2.1 (listSet z.1.2.2.1 z.2 z.1.1.2)) encI encNat :=
      computableInPolyTime_lookupDelta.comp (hAE.prod (he1I.prod hset))
    have hrowM : ComputableInPolyTime (fun z ↦ z.1.1.1.1.2.getD z.1.2.2.2 [])
        encI (encList encBool) :=
      ComputableInPolyTime.listGetD_binary [] hME he22I
    have hcellM : ComputableInPolyTime
        (fun z ↦ (z.1.1.1.1.2.getD z.1.2.2.2 []).getD
          (z.1.1.1.1.1.1.lookupDelta z.1.2.1 (listSet z.1.2.2.1 z.2 z.1.1.2)) false)
        encI encBool :=
      ComputableInPolyTime.listGetD_binary false hrowM hlu
    exact pt_boolOr (pt_boolNot (pt_boolAnd hmatchQ1 hAllJ)) hcellM
  exact pt_boolAnd (pt_boolAnd hM12 (pt_boolOr (pt_boolNot hAcc1) hAcc2)) hAllE

/-- Polynomial-time computability of `EncDFTA.computeSubsumed`. -/
@[fun_prop] theorem computableInPolyTime_computeSubsumed :
    ComputableInPolyTime EncDFTA.computeSubsumed encEncDFTA (encList (encList encBool)) := by
  unfold computeSubsumed
  have hn : ComputableInPolyTime (fun A : EncDFTA ↦ A.accept.length) encEncDFTA encUnary :=
    (ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp
      encEncDFTA_accept_deg.computableInPolyTime
  have hcnt : ComputableInPolyTime (fun A : EncDFTA ↦ A.accept.length * A.accept.length + 1)
      encEncDFTA encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hn hn)
      (ComputableInPolyTime.const 1)
  have hrow0 : ComputableInPolyTime (fun A : EncDFTA ↦ List.replicate A.accept.length true)
      encEncDFTA (encList encBool) :=
    ComputableInPolyTime.replicate hn (ComputableInPolyTime.const true)
  have hinit : ComputableInPolyTime
      (fun A : EncDFTA ↦ List.replicate A.accept.length (List.replicate A.accept.length true))
      encEncDFTA (encList (encList encBool)) :=
    ComputableInPolyTime.replicate hn hrow0
  have hpar : ComputableInPolyTime (fun A : EncDFTA ↦ (A, A.computeReach))
      encEncDFTA (encPair encEncDFTA (encList encBool)) :=
    (ComputableInPolyTime.id').prod computableInPolyTime_computeReach
  refine ComputableInPolyTime.iterateWith (encPar := encPair encEncDFTA (encList encBool))
    (par := fun A : EncDFTA ↦ (A, A.computeReach))
    (count := fun A : EncDFTA ↦ A.accept.length * A.accept.length + 1)
    (init := fun A : EncDFTA ↦
      List.replicate A.accept.length (List.replicate A.accept.length true))
    (step := fun p mat ↦ p.1.subsumedStepBool p.2 mat)
    hpar hcnt hinit computableInPolyTime_subsumedStepBool
    (bound := fun A : EncDFTA ↦ A.accept.length * (10 * A.accept.length + 1)) ?_ ?_
  · refine PolyBounded.of_forall_le 11 2 fun A ↦ ?_
    have hle : A.accept.length ≤ (encEncDFTA A).length := encEncDFTA_accept_length_le A
    nlinarith
  · intro A i _
    rcases subsumedStepBool_iter_dims A A.computeReach i with ⟨hlen, hrows⟩
    exact (length_encList_listBool_le _ A.accept.length (fun r hr ↦ (hrows r hr).le)).trans
      (by rw [hlen])

/-! ### Polynomial-time state equivalence (`EncDFTA.computeEquiv`) -/

/-- Compute the `|Q| × |Q|` Boolean state equivalence matrix `q₁ ~_A q₂` in polynomial time. -/
@[expose] def computeEquiv (A : EncDFTA) : List (List Bool) :=
  let sub := A.computeSubsumed
  let n := A.accept.length
  (List.range n).map fun q₁ ↦
    (List.range n).map fun q₂ ↦
      (sub.getD q₁ []).getD q₂ false && (sub.getD q₂ []).getD q₁ false

/-- `computeEquiv` produces an `|Q| × |Q|` Boolean matrix. -/
theorem computeEquiv_dims (A : EncDFTA) :
    A.computeEquiv.length = A.accept.length ∧
    ∀ r ∈ A.computeEquiv, r.length = A.accept.length := by
  refine ⟨by simp [computeEquiv], fun r hr ↦ ?_⟩
  simp only [computeEquiv, List.mem_map] at hr
  rcases hr with ⟨_, _, rfl⟩
  simp

/-- Exact semantic correctness of `computeEquiv`: entry `(q₁, q₂)` is `true` iff `q₁ ~_A q₂`
(`StateEquiv`) in `A.toDFTA`. -/
theorem computeEquiv_eq_true_iff {A : EncDFTA} (hA : A.WellFormed) {q₁ q₂ : ℕ}
    (hq₁ : q₁ < A.accept.length) (hq₂ : q₂ < A.accept.length) :
    (A.computeEquiv.getD q₁ []).getD q₂ false = true ↔
      (A.toDFTA hA.accept_pos).StateEquiv ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ := by
  have hlen1 : q₁ < A.computeEquiv.length := by simp [computeEquiv, hq₁]
  rw [List.getD_eq_getElem _ _ hlen1]
  have hlen2 : q₂ < (A.computeEquiv[q₁]'hlen1).length := by simp [computeEquiv, hq₂]
  rw [List.getD_eq_getElem _ _ hlen2]
  simp only [computeEquiv, List.getElem_map, List.getElem_range, Bool.and_eq_true,
    computeSubsumed_eq_true_iff hA hq₁ hq₂, computeSubsumed_eq_true_iff hA hq₂ hq₁,
    DFTA.contextSubsumed_iff]
  rw [(A.toDFTA hA.accept_pos).stateEquiv_iff]
  constructor
  · rintro ⟨h12, h21⟩ c
    exact ⟨h12 c, h21 c⟩
  · intro h
    exact ⟨fun c hc ↦ (h c).1 hc, fun c hc ↦ (h c).2 hc⟩

/-- Polynomial-time computability of `EncDFTA.computeEquiv`. -/
@[fun_prop] theorem computableInPolyTime_computeEquiv :
    ComputableInPolyTime EncDFTA.computeEquiv encEncDFTA (encList (encList encBool)) := by
  have hn : ComputableInPolyTime (fun A : EncDFTA ↦ A.accept.length) encEncDFTA encUnary :=
    (ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp
      encEncDFTA_accept_deg.computableInPolyTime
  have hsub : ComputableInPolyTime EncDFTA.computeSubsumed encEncDFTA (encList (encList encBool)) :=
    computableInPolyTime_computeSubsumed
  have hpar : ComputableInPolyTime (fun A : EncDFTA ↦ (A, A.computeSubsumed))
      encEncDFTA (encPair encEncDFTA (encList (encList encBool))) :=
    (ComputableInPolyTime.id').prod hsub
  let encP := encPair encEncDFTA (encList (encList encBool))
  have hcore : ComputableInPolyTime
      (fun p : EncDFTA × List (List Bool) ↦
        (List.range p.1.accept.length).map fun q₁ ↦
          (List.range p.1.accept.length).map fun q₂ ↦
            (p.2.getD q₁ []).getD q₂ false && (p.2.getD q₂ []).getD q₁ false)
      encP (encList (encList encBool)) := by
    have hr1 : ComputableInPolyTime
        (fun p : EncDFTA × List (List Bool) ↦ List.range p.1.accept.length)
        encP (encList encUnary) :=
      ComputableInPolyTime.unary_range' (hn.comp (fst _ _))
    refine ComputableInPolyTime.mapWithInput hr1 ?_
    let encQ1 := encPair encP encUnary
    refine ComputableInPolyTime.mapWithInput (hr1.comp (fst _ _)) ?_
    let encQ2 := encPair encQ1 encUnary
    have hM : ComputableInPolyTime
        (fun x : ((EncDFTA × List (List Bool)) × ℕ) × ℕ ↦ x.1.1.2)
        encQ2 (encList (encList encBool)) :=
      (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hq1 : ComputableInPolyTime
        (fun x : ((EncDFTA × List (List Bool)) × ℕ) × ℕ ↦ x.1.2) encQ2 encUnary :=
      (snd _ _).comp (fst _ _)
    have hq2 : ComputableInPolyTime
        (fun x : ((EncDFTA × List (List Bool)) × ℕ) × ℕ ↦ x.2) encQ2 encUnary :=
      snd _ _
    have h12 := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput hM hq1 []) hq2 false
    have h21 := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput hM hq2 []) hq1 false
    exact pt_boolAnd h12 h21
  have heq :
      ((fun p : EncDFTA × List (List Bool) ↦
        (List.range p.1.accept.length).map fun q₁ ↦
          (List.range p.1.accept.length).map fun q₂ ↦
            (p.2.getD q₁ []).getD q₂ false && (p.2.getD q₂ []).getD q₁ false) ∘
      (fun A : EncDFTA ↦ (A, A.computeSubsumed))) = EncDFTA.computeEquiv := rfl
  rw [← heq]
  exact hcore.comp hpar

end EncDFTA

end

end Papers.arxiv_2605_07710
