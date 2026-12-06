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

public import Papers.arxiv_2604_15274.TractabilityMndTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 23: `FPT` Algorithm Parameterized by Mixed Neighborhood Diversity (`arXiv:2604.15274`)

This module proves polynomial-time computability of the preorder/subset/mode enumerators,
`mndCheckPreorder`, and `mndSolvePadded` with unary cap `P`, and applies
`ComputableInPolyTime.exists_computableInO_pad` with exponent `10 * (m + 1) ^ 2 + 10` to
establish **Theorem 23** (`\label{thm:fpt-ndm}`, `paper.tex:924–927`) purely under standard Lean
axioms (without any megatheorems).

## Main results

* `Papers.«arxiv-2604.15274».thm_fpt_ndm`: **Theorem 23** (`\label{thm:fpt-ndm}`,
  `paper.tex:924–927`) — `MixedColoring ∈ FPT encMixedColoringInstance mndInstParam`.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 1. Polynomial-Time Certificates for Enumerators and `mndCheckPreorder` -/

private theorem computableInPolyTime_mndBitstrings :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ mndBitstrings p.1 p.2)
      (encPair encUnary encUnary) (encList (encList encBool)) := by
  let encS := encList encBool
  let encL := encList encS
  let encIn := encPair encUnary encUnary
  let encStep := encPair (encPair encUnary encL) encUnary
  have hstep : ComputableInPolyTime
      (fun st : (ℕ × List (List Bool)) × ℕ ↦
        (st.1.2.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take st.1.1)
      encStep encL := by
    refine ComputableInPolyTime.listTakeWithInput ?_ (by fun_prop)
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    have hf : ComputableInPolyTime
        (fun q : ((ℕ × List (List Bool)) × ℕ) × List Bool ↦ q.2 ++ [false])
        (encPair encStep encS) encS :=
      ComputableInPolyTime.listAppend' (by fun_prop) (ComputableInPolyTime.const [false])
    have ht : ComputableInPolyTime
        (fun q : ((ℕ × List (List Bool)) × ℕ) × List Bool ↦ q.2 ++ [true])
        (encPair encStep encS) encS :=
      ComputableInPolyTime.listAppend' (by fun_prop) (ComputableInPolyTime.const [true])
    exact hf.cons' (ht.cons' (ComputableInPolyTime.const []))
  refine ComputableInPolyTime.foldlWith (encIn := encIn)
    (par := Prod.snd) (list := fun p : ℕ × ℕ ↦ List.range p.1)
    (init := fun _ ↦ ([[]] : List (List Bool)))
    (step := fun P acc _ ↦ (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take P)
    (by fun_prop) (by fun_prop) (ComputableInPolyTime.const [[]]) hstep
    (B := fun p : ℕ × ℕ ↦ (p.2 + 1) * (2 * (4 * p.1) + 2))
    (PolyBounded.of_forall_le 32 2 fun p ↦ by
      set L := (encIn p).length
      have hm : p.1 ≤ L := by
        have : p.1 = (encUnary p.1).length := by simp [encUnary_apply]
        rw [this]; dsimp only [L]; enc_len [encIn]
      have hP : p.2 ≤ L := by
        have : p.2 = (encUnary p.2).length := by simp [encUnary_apply]
        rw [this]; dsimp only [L]; enc_len [encIn]
      have h1 : (p.2 + 1) * (2 * (4 * p.1) + 2) ≤ (L + 1) * (2 * (4 * L) + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : (L + 1) * (2 * (4 * L) + 2) ≤ 32 * (L + 1) ^ 2 := by
        have : (L + 1) * (2 * (4 * L) + 2) + (24 * L ^ 2 + 54 * L + 30) = 32 * (L + 1) ^ 2 := by
          ring
        omega
      exact h1.trans h2)
    (fun p i hi ↦ ?_)
  have hi' : i ≤ p.1 := by simpa using hi
  rw [List.take_range, Nat.min_eq_left hi']
  have hinv : ∀ t,
      let acc := (List.range t).foldl
        (fun acc _ ↦ (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take p.2) [[]]
      acc.length ≤ max 1 p.2 ∧ ∀ s ∈ acc, s.length = t := by
    intro t; induction t with
    | zero => exact ⟨by simp, fun s hs ↦ by rw [List.mem_singleton.mp hs]; rfl⟩
    | succ t ih =>
      dsimp only at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨(List.length_take_le p.2 _).trans (le_max_right 1 p.2), fun s hs ↦ ?_⟩
      obtain ⟨s₀, hs₀, hm⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hs)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> simp [ih.2 s₀ hs₀]
  obtain ⟨hl, hm⟩ := hinv i
  have h1 := mnd_encList_le_of_mem_le encS (4 * p.1) _ fun s hs ↦ by
    have hsb := mnd_encList_le_of_mem_le encBool 1 s fun b _ ↦ by simp [encBool_apply]
    have hsl := hm s hs
    have : s.length * (2 * 1 + 2) = 4 * s.length := by ring
    dsimp only [encS]; omega
  exact h1.trans (Nat.mul_le_mul_right _ (by omega))

private theorem computableInPolyTime_mndEndpointPairs :
    ComputableInPolyTime mndEndpointPairs encUnary (encList (encPair encUnary encUnary)) := by
  refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
  have hfilt : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦ (List.range q.1).filter fun h ↦ decide (q.2 < h))
      (encPair encUnary encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.unary_lt' (by fun_prop) (by fun_prop)
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  exact (by fun_prop : ComputableInPolyTime
    (fun r : (ℕ × ℕ) × ℕ ↦ (r.1.2, r.2))
    (encPair (encPair encUnary encUnary) encUnary) (encPair encUnary encUnary))

private theorem computableInPolyTime_mndPreorderTuples :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ mndPreorderTuples p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary)
      (encList (encList (encPair encUnary encUnary))) := by
  let encEP := encPair encUnary encUnary
  let encT := encList encEP
  let encL := encList encT
  let encIn := encPair (encPair encUnary encUnary) encUnary
  let encPar := encPair (encList encEP) encUnary
  let encStep := encPair (encPair encPar encL) encUnary
  have hstep : ComputableInPolyTime
      (fun st : ((List (ℕ × ℕ) × ℕ) × List (List (ℕ × ℕ))) × ℕ ↦
        (st.1.2.flatMap fun t ↦ st.1.1.1.map fun q ↦ t ++ [q]).take st.1.1.2)
      encStep encL := by
    refine ComputableInPolyTime.listTakeWithInput ?_ (by fun_prop)
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.listAppend' (by fun_prop)
      ((ComputableInPolyTime.snd _ _).cons' (ComputableInPolyTime.const []))
  have hpairs : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ ↦ (mndEndpointPairs p.1.2, p.2)) encIn encPar :=
    (computableInPolyTime_mndEndpointPairs.comp (by fun_prop)).prod (by fun_prop)
  refine ComputableInPolyTime.foldlWith (encIn := encIn)
    (par := fun p : (ℕ × ℕ) × ℕ ↦ (mndEndpointPairs p.1.2, p.2))
    (list := fun p : (ℕ × ℕ) × ℕ ↦ List.range p.1.1)
    (init := fun _ ↦ ([[]] : List (List (ℕ × ℕ))))
    (step := fun par acc _ ↦ (acc.flatMap fun t ↦ par.1.map fun q ↦ t ++ [q]).take par.2)
    hpairs (by fun_prop) (ComputableInPolyTime.const [[]]) hstep
    (B := fun p : (ℕ × ℕ) × ℕ ↦ (p.2 + 1) * (2 * (p.1.1 * (2 * (3 * p.1.2 + 1) + 2)) + 2))
    (PolyBounded.of_forall_le 64 3 fun p ↦ by
      set L := (encIn p).length
      have hm : p.1.1 ≤ L := by
        have : p.1.1 = (encUnary p.1.1).length := by simp [encUnary_apply]
        rw [this]; dsimp only [L]; enc_len [encIn]
      have hℓ : p.1.2 ≤ L := by
        have : p.1.2 = (encUnary p.1.2).length := by simp [encUnary_apply]
        rw [this]; dsimp only [L]; enc_len [encIn]
      have hP : p.2 ≤ L := by
        have : p.2 = (encUnary p.2).length := by simp [encUnary_apply]
        rw [this]; dsimp only [L]; enc_len [encIn]
      have h1 : (p.2 + 1) * (2 * (p.1.1 * (2 * (3 * p.1.2 + 1) + 2)) + 2) ≤
          (L + 1) * (2 * (L * (2 * (3 * L + 1) + 2)) + 2) :=
        Nat.mul_le_mul (by omega) (by
          have := Nat.mul_le_mul hm (show 2 * (3 * p.1.2 + 1) + 2 ≤ 2 * (3 * L + 1) + 2 by omega)
          omega)
      have h2 : (L + 1) * (2 * (L * (2 * (3 * L + 1) + 2)) + 2) ≤ 64 * (L + 1) ^ 3 := by
        have : (L + 1) * (2 * (L * (2 * (3 * L + 1) + 2)) + 2) +
            (52 * L ^ 3 + 172 * L ^ 2 + 182 * L + 62) = 64 * (L + 1) ^ 3 := by ring
        omega
      exact h1.trans h2)
    (fun p i hi ↦ ?_)
  have hi' : i ≤ p.1.1 := by simpa using hi
  rw [List.take_range, Nat.min_eq_left hi']
  have hinv : ∀ t,
      let acc := (List.range t).foldl
        (fun acc _ ↦ (acc.flatMap fun u ↦ (mndEndpointPairs p.1.2).map fun q ↦ u ++ [q]).take p.2)
        [[]]
      acc.length ≤ max 1 p.2 ∧
      ∀ ps ∈ acc, ps.length = t ∧ ∀ q ∈ ps, q.1 < p.1.2 ∧ q.2 < p.1.2 := by
    intro t; induction t with
    | zero =>
      exact ⟨by simp, fun ps hps ↦ by
        rw [List.mem_singleton.mp hps]; exact ⟨rfl, fun _ h ↦ nomatch h⟩⟩
    | succ t ih =>
      dsimp only at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨(List.length_take_le p.2 _).trans (le_max_right 1 p.2), fun ps hps ↦ ?_⟩
      obtain ⟨u, hu, hmap⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hps)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmap
      have hq_lt : q.1 < p.1.2 ∧ q.2 < p.1.2 := by
        have ⟨h1, h2⟩ := (mem_mndEndpointPairs_iff p.1.2 q).mp hq
        exact ⟨lt_trans h1 h2, h2⟩
      obtain ⟨hul, hub⟩ := ih.2 u hu
      refine ⟨by simp [hul], fun e he ↦ ?_⟩
      rcases List.mem_append.mp he with h1 | h2
      · exact hub e h1
      · rw [List.mem_singleton.mp h2]; exact hq_lt
  obtain ⟨hl, hm⟩ := hinv i
  have h1 := mnd_encList_le_of_mem_le encT (p.1.1 * (2 * (3 * p.1.2 + 1) + 2)) _ fun ps hps ↦ by
    obtain ⟨hpsl, hpsb⟩ := hm ps hps
    have h2 := mnd_encList_le_of_mem_le encEP (3 * p.1.2 + 1) ps fun q hq ↦ by
      obtain ⟨h1, h2⟩ := hpsb q hq
      simp only [encEP, length_encPair, encUnary_apply, List.length_replicate]
      omega
    exact h2.trans (Nat.mul_le_mul_right _ (by omega))
  exact h1.trans (Nat.mul_le_mul_right _ (by omega))

private theorem computableInPolyTime_mndPreorderProperBool :
    ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × List (ℕ × ℕ) ↦
        mndPreorderProperBool p.1.1 p.1.2 p.2)
      (encPair (encPair encMixedGraphInstance (encList encNat))
        (encList (encPair encUnary encUnary)))
      encBool := by
  let encGR := encPair encMixedGraphInstance (encList encNat)
  let encEP := encPair encUnary encUnary
  let encIn := encPair encGR (encList encEP)
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  let encQ1 := encPair encIn encUnary
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  let encQ2 := encPair encQ1 encUnary
  have harc : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ ↦
        !mndTypeArcBool q.1.1.1.1 q.1.1.1.2 q.1.2 q.2) encQ2 encBool :=
    ComputableInPolyTime.bool_not.comp (computableInPolyTime_mndTypeArcBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun q : (((MixedGraphInstance × List ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ ↦
          (q.1.1.1, (q.1.2, q.2)))
        encQ2 (encPair encGR (encPair encUnary encUnary))))
  have hp1 : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ ↦
        (q.1.1.2.getD q.1.2 (0, 0)).2) encQ2 encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) (0, 0))
  have hp2 : ComputableInPolyTime
      (fun q : (((MixedGraphInstance × List ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ ↦
        (q.1.1.2.getD q.2 (0, 0)).1) encQ2 encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) (0, 0))
  exact ComputableInPolyTime.bool_or' harc (ComputableInPolyTime.unary_le' hp1 hp2)

private abbrev MndVSIn := (((MixedGraphInstance × List ℕ) × List (ℕ × ℕ)) × ℕ) × List Bool

private theorem computableInPolyTime_mndValidSubsetBool :
    ComputableInPolyTime
      (fun p : MndVSIn ↦ mndValidSubsetBool p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encMixedGraphInstance (encList encNat))
        (encList (encPair encUnary encUnary))) encUnary) (encList encBool))
      encBool := by
  let encGR := encPair encMixedGraphInstance (encList encNat)
  let encEP := encPair encUnary encUnary
  let encIn := encPair (encPair (encPair encGR (encList encEP)) encUnary) (encList encBool)
  have hne : ComputableInPolyTime (fun p : MndVSIn ↦ p.2.any id) encIn encBool :=
    ComputableInPolyTime.anyWithInput (by fun_prop) (by fun_prop)
  have hall : ComputableInPolyTime
      (fun p : MndVSIn ↦
        (List.range p.1.1.1.2.length).all fun t ↦
          !p.2.getD t false ||
            (decide ((p.1.1.2.getD t (0, 0)).1 ≤ p.1.2) &&
              decide (p.1.2 < (p.1.1.2.getD t (0, 0)).2) &&
              (List.range p.1.1.1.2.length).all fun t' ↦
                !p.2.getD t' false || !mndTypeEdgeBool p.1.1.1.1 p.1.1.1.2 t t'))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    let encQ1 := encPair encIn encUnary
    have hnotS : ComputableInPolyTime (fun q : MndVSIn × ℕ ↦ !q.1.2.getD q.2 false) encQ1 encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) false)
    have hlo : ComputableInPolyTime
        (fun q : MndVSIn × ℕ ↦ decide ((q.1.1.1.2.getD q.2 (0, 0)).1 ≤ q.1.1.2)) encQ1 encBool :=
      ComputableInPolyTime.unary_le'
        ((ComputableInPolyTime.fst encUnary encUnary).comp
          (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) (0, 0)))
        (by fun_prop)
    have hhi : ComputableInPolyTime
        (fun q : MndVSIn × ℕ ↦ decide (q.1.1.2 < (q.1.1.1.2.getD q.2 (0, 0)).2)) encQ1 encBool :=
      ComputableInPolyTime.unary_lt' (by fun_prop)
        ((ComputableInPolyTime.snd encUnary encUnary).comp
          (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) (0, 0)))
    have hind : ComputableInPolyTime
        (fun q : MndVSIn × ℕ ↦
          (List.range q.1.1.1.1.2.length).all fun t' ↦
            !q.1.2.getD t' false || !mndTypeEdgeBool q.1.1.1.1.1 q.1.1.1.1.2 q.2 t')
        encQ1 encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      let encQ2 := encPair encQ1 encUnary
      have hnotS' : ComputableInPolyTime
          (fun r : (MndVSIn × ℕ) × ℕ ↦ !r.1.1.2.getD r.2 false) encQ2 encBool :=
        ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) false)
      have hne' : ComputableInPolyTime
          (fun r : (MndVSIn × ℕ) × ℕ ↦ !mndTypeEdgeBool r.1.1.1.1.1.1 r.1.1.1.1.1.2 r.1.2 r.2)
          encQ2 encBool :=
        ComputableInPolyTime.bool_not.comp (computableInPolyTime_mndTypeEdgeBool.comp
          (by fun_prop : ComputableInPolyTime
            (fun r : (MndVSIn × ℕ) × ℕ ↦ (r.1.1.1.1.1, (r.1.2, r.2)))
            encQ2 (encPair encGR (encPair encUnary encUnary))))
      exact ComputableInPolyTime.bool_or' hnotS' hne'
    exact ComputableInPolyTime.bool_or' hnotS
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlo hhi) hind)
  exact ComputableInPolyTime.bool_and' hne hall

private theorem computableInPolyTime_mndModes :
    ComputableInPolyTime (fun p : List (List (List Bool)) × ℕ ↦ mndModes p.1 p.2)
      (encPair (encList (encList (encList encBool))) encUnary)
      (encList (encList (encList encBool))) := by
  let encS := encList encBool
  let encMd := encList encS
  let encL := encList encMd
  let encIn := encPair encL encUnary
  let encStep := encPair (encPair encUnary encL) encMd
  have hstep : ComputableInPolyTime
      (fun st : (ℕ × List (List (List Bool))) × List (List Bool) ↦
        (st.1.2.flatMap fun md ↦ ([] :: st.2).map fun ch ↦ md ++ [ch]).take st.1.1)
      encStep encL := by
    refine ComputableInPolyTime.listTakeWithInput ?_ (by fun_prop)
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    have hcands : ComputableInPolyTime
        (fun q : ((ℕ × List (List (List Bool))) × List (List Bool)) × List (List Bool) ↦
          ([] : List Bool) :: q.1.2)
        (encPair encStep encMd) encMd :=
      (ComputableInPolyTime.const []).cons' (by fun_prop)
    refine ComputableInPolyTime.mapWithInput hcands ?_
    exact ComputableInPolyTime.listAppend' (by fun_prop)
      ((ComputableInPolyTime.snd _ _).cons' (ComputableInPolyTime.const []))
  refine ComputableInPolyTime.foldlWith (encIn := encIn)
    (par := Prod.snd) (list := Prod.fst)
    (init := fun _ ↦ ([[]] : List (List (List Bool))))
    (step := fun P acc cands ↦ (acc.flatMap fun md ↦ ([] :: cands).map fun ch ↦ md ++ [ch]).take P)
    (by fun_prop) (by fun_prop) (ComputableInPolyTime.const [[]]) hstep
    (B := fun p : List (List (List Bool)) × ℕ ↦
      ((encIn p).length + 1) * (2 * ((encIn p).length * (2 * (encIn p).length + 2)) + 2))
    (PolyBounded.of_forall_le 32 3 fun p ↦ by
      set L := (encIn p).length
      have : (L + 1) * (2 * (L * (2 * L + 2)) + 2) +
          (28 * L ^ 3 + 88 * L ^ 2 + 90 * L + 30) = 32 * (L + 1) ^ 3 := by ring
      omega)
    (fun p i _ ↦ ?_)
  set L := (encIn p).length
  have hv_enc : (encL p.1).length ≤ L := by dsimp only [L]; enc_len [encIn, encL]
  have hv_len : p.1.length ≤ L := (length_le_length_encList encMd p.1).trans hv_enc
  have hP_le : p.2 ≤ L := by
    have : p.2 = (encUnary p.2).length := by simp [encUnary_apply]
    rw [this]; dsimp only [L]; enc_len [encIn, encL]
  have hinv : ∀ l : List (List (List Bool)), (∀ cs ∈ l, cs ∈ p.1) →
      let acc := l.foldl
        (fun acc cands ↦ (acc.flatMap fun md ↦ ([] :: cands).map fun ch ↦ md ++ [ch]).take p.2)
        [[]]
      acc.length ≤ max 1 p.2 ∧
      ∀ md ∈ acc, md.length = l.length ∧ ∀ ch ∈ md, (encS ch).length ≤ L := by
    intro l; induction l using List.reverseRecOn with
    | nil =>
      intro _; exact ⟨by simp, fun md hmd ↦ by
        rw [List.mem_singleton.mp hmd]; exact ⟨rfl, fun _ h ↦ nomatch h⟩⟩
    | append_singleton xs cands ih =>
      intro hsub
      dsimp only at ih ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨_, ih_m⟩ := ih fun cs hcs ↦ hsub cs (List.mem_append_left _ hcs)
      have hcands_in : cands ∈ p.1 := hsub cands (List.mem_append_right _ List.mem_cons_self)
      refine ⟨(List.length_take_le p.2 _).trans (le_max_right 1 p.2), fun md hmd ↦ ?_⟩
      obtain ⟨md₀, hmd₀, hmap⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hmd)
      obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hmap
      obtain ⟨hml, hmb⟩ := ih_m md₀ hmd₀
      refine ⟨by simp [hml], fun u hu ↦ ?_⟩
      rcases List.mem_append.mp hu with h1 | h2
      · exact hmb u h1
      · rw [List.mem_singleton.mp h2]
        rcases List.mem_cons.mp hch with rfl | hch_in
        · simp [encS]
        · exact (mnd_encList_mem_le encS hch_in).trans
            ((mnd_encList_mem_le encMd hcands_in).trans hv_enc)
  obtain ⟨hl, hm⟩ := hinv (p.1.take i) fun cs hcs ↦ List.mem_of_mem_take hcs
  have htake_le : (p.1.take i).length ≤ L :=
    ((List.length_take).le.trans (Nat.min_le_right _ _)).trans hv_len
  have h1 := mnd_encList_le_of_mem_le encMd (L * (2 * L + 2)) _ fun md hmd ↦ by
    obtain ⟨hml, hmb⟩ := hm md hmd
    exact (mnd_encList_le_of_mem_le encS L md hmb).trans
      (Nat.mul_le_mul_right _ (hml.le.trans htake_le))
  exact h1.trans (Nat.mul_le_mul_right _ (by omega))

private abbrev MndCPIn :=
  (((MixedGraphInstance × List ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ))

private theorem computableInPolyTime_mndCheckPreorder :
    ComputableInPolyTime
      (fun p : MndCPIn ↦
        mndCheckPreorder p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair encMixedGraphInstance (encList encNat))
        (encPair (encList encUnary) encUnary)) (encPair encUnary encUnary))
        (encPair encUnary (encList (encPair encUnary encUnary))))
      encBool := by
  let encGR := encPair encMixedGraphInstance (encList encNat)
  let encEP := encPair encUnary encUnary
  let encS := encList encBool
  let encMd := encList encS
  let encIn := encPair (encPair (encPair encGR (encPair (encList encUnary) encUnary))
    (encPair encUnary encUnary)) (encPair encUnary (encList encEP))
  have hm : ComputableInPolyTime (fun p : MndCPIn ↦ p.1.1.1.2.length) encIn encUnary := by
    fun_prop
  have hℓ1 : ComputableInPolyTime (fun p : MndCPIn ↦ p.2.1 - 1) encIn encUnary :=
    ComputableInPolyTime.unary_sub' (by fun_prop) (ComputableInPolyTime.const 1)
  have hsmall : ComputableInPolyTime (fun p : MndCPIn ↦ decide (p.1.1.2.2 < p.2.1 - 1))
      encIn encBool :=
    ComputableInPolyTime.unary_lt' (by fun_prop) hℓ1
  have hallSubs : ComputableInPolyTime
      (fun p : MndCPIn ↦ mndBitstrings p.1.1.1.2.length p.1.2.2) encIn encMd :=
    computableInPolyTime_mndBitstrings.comp (hm.prod (by fun_prop))
  have hvalid : ComputableInPolyTime
      (fun p : MndCPIn ↦
        (List.range (p.2.1 - 1)).map fun i ↦
          (mndBitstrings p.1.1.1.2.length p.1.2.2).filter fun S ↦
            mndValidSubsetBool p.1.1.1.1 p.1.1.1.2 p.2.2 i S)
      encIn (encList encMd) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hℓ1) ?_
    refine ComputableInPolyTime.filterWithInput (hallSubs.comp (by fun_prop)) ?_
    exact computableInPolyTime_mndValidSubsetBool.comp
      (by fun_prop : ComputableInPolyTime
        (fun r : (MndCPIn × ℕ) × List Bool ↦ (((r.1.1.1.1.1, r.1.1.2.2), r.1.2), r.2))
        (encPair (encPair encIn encUnary) encS)
        (encPair (encPair (encPair encGR (encList encEP)) encUnary) encS))
  have hmodes : ComputableInPolyTime
      (fun p : MndCPIn ↦
        mndModes ((List.range (p.2.1 - 1)).map fun i ↦
          (mndBitstrings p.1.1.1.2.length p.1.2.2).filter fun S ↦
            mndValidSubsetBool p.1.1.1.1 p.1.1.1.2 p.2.2 i S) p.1.2.2)
      encIn (encList encMd) :=
    computableInPolyTime_mndModes.comp (hvalid.prod (by fun_prop))
  have hbody : ComputableInPolyTime
      (fun p : MndCPIn ↦
        (mndModes ((List.range (p.2.1 - 1)).map fun i ↦
          (mndBitstrings p.1.1.1.2.length p.1.2.2).filter fun S ↦
            mndValidSubsetBool p.1.1.1.1 p.1.1.1.2 p.2.2 i S) p.1.2.2).any fun mode ↦
          let used := (List.range p.1.1.1.2.length).map fun t ↦
            (mode.filter fun ch ↦ ch.getD t false).length
          if (List.range p.1.1.1.2.length).all fun t ↦
              decide (used.getD t 0 ≤ p.1.1.2.1.getD t 0) then
            let rhs := ((List.range p.1.1.1.2.length).map fun t ↦
              p.1.1.2.1.getD t 0 - used.getD t 0) ++ [p.1.1.2.2 - (p.2.1 - 1)]
            let validPerInt := (List.range (p.2.1 - 1)).map fun i ↦
              (mndBitstrings p.1.1.1.2.length p.1.2.2).filter fun S ↦
                mndValidSubsetBool p.1.1.1.1 p.1.1.1.2 p.2.2 i S
            let activeCols := ((List.range (p.2.1 - 1)).flatMap fun i ↦
              if (mode.getD i []).isEmpty then []
              else (validPerInt.getD i []).map fun S ↦ S ++ [true]) ++
              [List.replicate p.1.1.1.2.length false ++ [true]]
            bitCarrySolve activeCols rhs p.1.2.1 p.1.2.2
          else false)
      encIn encBool := by
    refine ComputableInPolyTime.anyWithInput hmodes ?_
    let encQ := encPair encIn encMd
    have hused : ComputableInPolyTime
        (fun q : MndCPIn × List (List Bool) ↦
          (List.range q.1.1.1.1.2.length).map fun t ↦
            (q.2.filter fun ch ↦ ch.getD t false).length)
        encQ (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      refine (ComputableInPolyTime.length_list encS).comp ?_
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      exact ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) false
    have hok : ComputableInPolyTime
        (fun q : MndCPIn × List (List Bool) ↦
          (List.range q.1.1.1.1.2.length).all fun t ↦
            decide (((List.range q.1.1.1.1.2.length).map fun t' ↦
              (q.2.filter fun ch ↦ ch.getD t' false).length).getD t 0 ≤
              q.1.1.1.2.1.getD t 0))
        encQ encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      exact ComputableInPolyTime.unary_le'
        (ComputableInPolyTime.listGetDWithInput (hused.comp (by fun_prop)) (by fun_prop) 0)
        (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0)
    have hrhs : ComputableInPolyTime
        (fun q : MndCPIn × List (List Bool) ↦
          ((List.range q.1.1.1.1.2.length).map fun t ↦
            q.1.1.1.2.1.getD t 0 - ((List.range q.1.1.1.1.2.length).map fun t' ↦
              (q.2.filter fun ch ↦ ch.getD t' false).length).getD t 0) ++
          [q.1.1.1.2.2 - (q.1.2.1 - 1)])
        encQ (encList encUnary) := by
      have hpre : ComputableInPolyTime
          (fun q : MndCPIn × List (List Bool) ↦
            (List.range q.1.1.1.1.2.length).map fun t ↦
              q.1.1.1.2.1.getD t 0 - ((List.range q.1.1.1.1.2.length).map fun t' ↦
                (q.2.filter fun ch ↦ ch.getD t' false).length).getD t 0)
          encQ (encList encUnary) := by
        refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
        exact ComputableInPolyTime.unary_sub'
          (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0)
          (ComputableInPolyTime.listGetDWithInput (hused.comp (by fun_prop)) (by fun_prop) 0)
      have hlast : ComputableInPolyTime
          (fun q : MndCPIn × List (List Bool) ↦ q.1.1.1.2.2 - (q.1.2.1 - 1)) encQ encUnary :=
        ComputableInPolyTime.unary_sub' (by fun_prop) (hℓ1.comp (by fun_prop))
      exact ComputableInPolyTime.listAppend' hpre (hlast.cons' (ComputableInPolyTime.const []))
    have hcols : ComputableInPolyTime
        (fun q : MndCPIn × List (List Bool) ↦
          ((List.range (q.1.2.1 - 1)).flatMap fun i ↦
            if (q.2.getD i []).isEmpty then []
            else (((List.range (q.1.2.1 - 1)).map fun j ↦
              (mndBitstrings q.1.1.1.1.2.length q.1.1.2.2).filter fun S ↦
                mndValidSubsetBool q.1.1.1.1.1 q.1.1.1.1.2 q.1.2.2 j S).getD i []).map fun S ↦
              S ++ [true]) ++
          [List.replicate q.1.1.1.1.2.length false ++ [true]])
        encQ encMd := by
      have hfl : ComputableInPolyTime
          (fun q : MndCPIn × List (List Bool) ↦
            (List.range (q.1.2.1 - 1)).flatMap fun i ↦
              if (q.2.getD i []).isEmpty then []
              else (((List.range (q.1.2.1 - 1)).map fun j ↦
                (mndBitstrings q.1.1.1.1.2.length q.1.1.2.2).filter fun S ↦
                  mndValidSubsetBool q.1.1.1.1.1 q.1.1.1.1.2 q.1.2.2 j S).getD i []).map fun S ↦
                S ++ [true])
          encQ encMd := by
        refine ComputableInPolyTime.flatMapWithInput
          (ComputableInPolyTime.range.comp (hℓ1.comp (by fun_prop))) ?_
        have hcond : ComputableInPolyTime
            (fun r : (MndCPIn × List (List Bool)) × ℕ ↦ (r.1.2.getD r.2 []).isEmpty)
            (encPair encQ encUnary) encBool :=
          (ComputableInPolyTime.listIsEmpty' encBool).comp
            (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) [])
        have hgetV : ComputableInPolyTime
            (fun r : (MndCPIn × List (List Bool)) × ℕ ↦
              ((List.range (r.1.1.2.1 - 1)).map fun j ↦
                (mndBitstrings r.1.1.1.1.1.2.length r.1.1.1.2.2).filter fun S ↦
                  mndValidSubsetBool r.1.1.1.1.1.1 r.1.1.1.1.1.2 r.1.1.2.2 j S).getD r.2 [])
            (encPair encQ encUnary) encMd :=
          ComputableInPolyTime.listGetDWithInput (hvalid.comp (by fun_prop)) (by fun_prop) []
        have hmap : ComputableInPolyTime
            (fun r : (MndCPIn × List (List Bool)) × ℕ ↦
              (((List.range (r.1.1.2.1 - 1)).map fun j ↦
                (mndBitstrings r.1.1.1.1.1.2.length r.1.1.1.2.2).filter fun S ↦
                  mndValidSubsetBool r.1.1.1.1.1.1 r.1.1.1.1.1.2 r.1.1.2.2 j S).getD r.2 []).map
                fun S ↦ S ++ [true])
            (encPair encQ encUnary) encMd := by
          refine ComputableInPolyTime.mapWithInput hgetV ?_
          exact ComputableInPolyTime.listAppend' (by fun_prop) (ComputableInPolyTime.const [true])
        exact ComputableInPolyTime.ite' hcond (ComputableInPolyTime.const []) hmap
      have hslack : ComputableInPolyTime
          (fun q : MndCPIn × List (List Bool) ↦
            List.replicate q.1.1.1.1.2.length false ++ [true]) encQ encS :=
        ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.replicate (by fun_prop) (ComputableInPolyTime.const false))
          (ComputableInPolyTime.const [true])
      exact ComputableInPolyTime.listAppend' hfl (hslack.cons' (ComputableInPolyTime.const []))
    have hsolve : ComputableInPolyTime
        (fun q : MndCPIn × List (List Bool) ↦
          bitCarrySolve
            (((List.range (q.1.2.1 - 1)).flatMap fun i ↦
              if (q.2.getD i []).isEmpty then []
              else (((List.range (q.1.2.1 - 1)).map fun j ↦
                (mndBitstrings q.1.1.1.1.2.length q.1.1.2.2).filter fun S ↦
                  mndValidSubsetBool q.1.1.1.1.1 q.1.1.1.1.2 q.1.2.2 j S).getD i []).map fun S ↦
                S ++ [true]) ++
            [List.replicate q.1.1.1.1.2.length false ++ [true]])
            (((List.range q.1.1.1.1.2.length).map fun t ↦
              q.1.1.1.2.1.getD t 0 - ((List.range q.1.1.1.1.2.length).map fun t' ↦
                (q.2.filter fun ch ↦ ch.getD t' false).length).getD t 0) ++
            [q.1.1.1.2.2 - (q.1.2.1 - 1)])
            q.1.1.2.1 q.1.1.2.2)
        encQ encBool :=
      computableInPolyTime_bitCarrySolve.comp
        (((hcols.prod hrhs).prod (by fun_prop)).prod (by fun_prop))
    exact ComputableInPolyTime.ite' hok hsolve (ComputableInPolyTime.const false)
  exact (ComputableInPolyTime.ite' hsmall (ComputableInPolyTime.const false) hbody).of_enc_eq
    fun _ ↦ rfl

/-! ### 2. Polynomial-Time `mndSolvePadded`, Pad Exponent, and Theorem 23 (`thm:fpt-ndm`) -/

private theorem computableInPolyTime_mndCappedK :
    ComputableInPolyTime
      (fun x : MixedColoringInstance ↦ min (x.graph.vertices.length + 1) x.k)
      encMixedColoringInstance encUnary := by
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
    simp [Cslib.BitString.boundedBinaryValue_eq, Cslib.BitString.binaryValue_reverse_bits,
      encNat_apply]

private theorem computableInPolyTime_mndSolvePadded :
    ComputableInPolyTime (fun p : MixedColoringInstance × ℕ ↦ mndSolvePadded p.1 p.2)
      (encPair encMixedColoringInstance encUnary) encBool := by
  let encIn := encPair encMixedColoringInstance encUnary
  let encEP := encPair encUnary encUnary
  have hG : ComputableInPolyTime (fun p : MixedColoringInstance × ℕ ↦ p.1.graph)
      encIn encMixedGraphInstance := by fun_prop
  have hacyc : ComputableInPolyTime (fun p : MixedColoringInstance × ℕ ↦ !p.1.graph.isAcyclicBool)
      encIn encBool :=
    ComputableInPolyTime.bool_not.comp
      (MixedGraphInstance.computableInPolyTime_isAcyclicBool.comp hG)
  have hV₀ : ComputableInPolyTime (fun p : MixedColoringInstance × ℕ ↦ p.1.graph.vertices.dedup)
      encIn (encList encNat) :=
    computableInPolyTime_mndDedupNat.comp (by fun_prop)
  have hk : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦ min (p.1.graph.vertices.length + 1) p.1.k)
      encIn encUnary :=
    computableInPolyTime_mndCappedK.comp (by fun_prop)
  have hbig : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦
        decide (p.1.graph.vertices.dedup.length ≤ min (p.1.graph.vertices.length + 1) p.1.k))
      encIn encBool :=
    ComputableInPolyTime.unary_le' ((ComputableInPolyTime.length_list encNat).comp hV₀) hk
  have hV' : ComputableInPolyTime (fun p : MixedColoringInstance × ℕ ↦ mndReduceVerts p.1.graph)
      encIn (encList encNat) :=
    computableInPolyTime_mndReduceVerts.comp hG
  have hemp : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦ (mndReduceVerts p.1.graph).isEmpty) encIn encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp hV'
  have hG' : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦ mndSubgraph p.1.graph (mndReduceVerts p.1.graph))
      encIn encMixedGraphInstance :=
    encMixedGraphInstance_mk_polyTime hV' (by fun_prop) (by fun_prop)
  have hreps : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦ mndTypeReps p.1.graph (mndReduceVerts p.1.graph))
      encIn (encList encNat) :=
    computableInPolyTime_mndTypeReps.comp (hG.prod hV')
  have hsizes : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦
        mndTypeSizes p.1.graph (mndReduceVerts p.1.graph)
          (mndTypeReps p.1.graph (mndReduceVerts p.1.graph)))
      encIn (encList encUnary) :=
    computableInPolyTime_mndTypeSizes.comp ((hG.prod hV').prod hreps)
  have hm : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦
        (mndTypeReps p.1.graph (mndReduceVerts p.1.graph)).length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hreps
  have hB : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦ (encNat (p.1.graph.vertices.length + 1)).length)
      encIn encUnary :=
    ComputableInPolyTime.length_bits.comp
      ((ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ ↦ rfl).comp
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1))))
  have hℓs : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦
        (List.range (2 * (mndTypeReps p.1.graph (mndReduceVerts p.1.graph)).length + 1)).filter
          fun ℓ ↦ decide (2 ≤ ℓ))
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hm)
          (ComputableInPolyTime.const 1))) ?_
    exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 2) (by fun_prop)
  have hsearch : ComputableInPolyTime
      (fun p : MixedColoringInstance × ℕ ↦
        let V' := mndReduceVerts p.1.graph
        let G' := mndSubgraph p.1.graph V'
        let reps := mndTypeReps p.1.graph V'
        let sizes := mndTypeSizes p.1.graph V' reps
        let m := reps.length
        let k := min (p.1.graph.vertices.length + 1) p.1.k
        let B := (encNat (p.1.graph.vertices.length + 1)).length
        ((List.range (2 * m + 1)).filter fun ℓ ↦ decide (2 ≤ ℓ)).any fun ℓ ↦
          ((mndPreorderTuples m ℓ p.2).filter fun ps ↦
            mndPreorderProperBool G' reps ps).any fun ps ↦
            mndCheckPreorder G' reps sizes k B p.2 ℓ ps)
      encIn encBool := by
    refine ComputableInPolyTime.anyWithInput hℓs ?_
    let encQ1 := encPair encIn encUnary
    have htups : ComputableInPolyTime
        (fun q : (MixedColoringInstance × ℕ) × ℕ ↦
          mndPreorderTuples (mndTypeReps q.1.1.graph (mndReduceVerts q.1.1.graph)).length q.2 q.1.2)
        encQ1 (encList (encList encEP)) :=
      computableInPolyTime_mndPreorderTuples.comp
        (((hm.comp (by fun_prop)).prod (by fun_prop)).prod (by fun_prop))
    have hfilt : ComputableInPolyTime
        (fun q : (MixedColoringInstance × ℕ) × ℕ ↦
          (mndPreorderTuples (mndTypeReps q.1.1.graph (mndReduceVerts q.1.1.graph)).length q.2
            q.1.2).filter fun ps ↦
              mndPreorderProperBool (mndSubgraph q.1.1.graph (mndReduceVerts q.1.1.graph))
                (mndTypeReps q.1.1.graph (mndReduceVerts q.1.1.graph)) ps)
        encQ1 (encList (encList encEP)) := by
      refine ComputableInPolyTime.filterWithInput htups ?_
      exact computableInPolyTime_mndPreorderProperBool.comp
        (((hG'.comp (by fun_prop)).prod (hreps.comp (by fun_prop))).prod (by fun_prop))
    refine ComputableInPolyTime.anyWithInput hfilt ?_
    exact computableInPolyTime_mndCheckPreorder.comp
      (((((hG'.comp (by fun_prop)).prod (hreps.comp (by fun_prop))).prod
        ((hsizes.comp (by fun_prop)).prod (hk.comp (by fun_prop)))).prod
        ((hB.comp (by fun_prop)).prod (by fun_prop))).prod
        ((by fun_prop : ComputableInPolyTime
          (fun r : ((MixedColoringInstance × ℕ) × ℕ) × List (ℕ × ℕ) ↦ r.1.2)
          (encPair encQ1 (encList encEP)) encUnary).prod (by fun_prop)))
  exact (ComputableInPolyTime.ite' hacyc (ComputableInPolyTime.const false)
    (ComputableInPolyTime.ite' hbig (ComputableInPolyTime.const true)
      (ComputableInPolyTime.ite' hemp (ComputableInPolyTime.const true) hsearch))).of_enc_eq
    fun _ ↦ rfl

/-- Padding exponent `10 * (m + 1) ^ 2 + 10` for the reduced mixed-type count `m`. -/
private def mndPadExp (x : MixedColoringInstance) : ℕ :=
  10 * ((mndTypeReps x.graph (mndReduceVerts x.graph)).length + 1) ^ 2 + 10

private theorem computableInPolyTime_mndPadExp :
    ComputableInPolyTime mndPadExp encMixedColoringInstance encUnary := by
  have hm : ComputableInPolyTime
      (fun x : MixedColoringInstance ↦
        (mndTypeReps x.graph (mndReduceVerts x.graph)).length + 1)
      encMixedColoringInstance encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length_list encNat).comp
        (computableInPolyTime_mndTypeReps.comp
          ((by fun_prop : ComputableInPolyTime (fun x : MixedColoringInstance ↦ x.graph)
              encMixedColoringInstance encMixedGraphInstance).prod
            (computableInPolyTime_mndReduceVerts.comp (by fun_prop)))))
      (ComputableInPolyTime.const 1)
  have hsq : ComputableInPolyTime
      (fun x : MixedColoringInstance ↦
        10 * (((mndTypeReps x.graph (mndReduceVerts x.graph)).length + 1) *
          ((mndTypeReps x.graph (mndReduceVerts x.graph)).length + 1)) + 10)
      encMixedColoringInstance encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 10)
        (ComputableInPolyTime.unary_mul' hm hm))
      (ComputableInPolyTime.const 10)
  exact hsq.of_enc_eq fun x ↦ by simp [mndPadExp, sq]

private theorem mndPadExp_le (x : MixedColoringInstance) :
    mndPadExp x ≤ 10 * (mndInstParam x + 1) ^ 2 + 10 := by
  have h1 : (mndTypeReps x.graph (mndReduceVerts x.graph)).length ≤ mndInstParam x := by
    rw [mndTypeReps_length_eq_mnd x.graph (mndReduceVerts x.graph)]
    exact (mndReduceVerts_spec x.graph).2.2.2.2
  unfold mndPadExp
  have hsq : ((mndTypeReps x.graph (mndReduceVerts x.graph)).length + 1) ^ 2 ≤
      (mndInstParam x + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- **Theorem 23 (`\label{thm:fpt-ndm}`, `paper.tex:924–927`)**:
`MixedColoring` is `FPT` parameterized by mixed neighborhood diversity, proved purely under
standard Lean axioms (without any megatheorems). -/
theorem thm_fpt_ndm :
    MixedColoring ∈ FPT encMixedColoringInstance mndInstParam := by
  obtain ⟨C, D, hO⟩ :=
    ComputableInPolyTime.exists_computableInO_pad
      computableInPolyTime_mndSolvePadded computableInPolyTime_mndPadExp
  let F : ℕ → ℕ := fun m ↦ C * 2 ^ (D * (10 * (m + 1) ^ 2 + 10))
  have hFPT : ComputableInFPTTime (fun x ↦ mndSolvePadded x (2 ^ mndPadExp x))
      encMixedColoringInstance encBool mndInstParam :=
    (hO.mono_le
      (T' := fun x ↦ F (mndInstParam x) * ((encMixedColoringInstance x).length + 1) ^ D)
      (S' := fun x ↦ F (mndInstParam x) * ((encMixedColoringInstance x).length + 1) ^ D)
      (fun x ↦ Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left D (mndPadExp_le x)))))
      (fun x ↦ Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left D (mndPadExp_le x)))))
    ).computableInFPTTime
  exact mem_FPT_iff_computableInFPTTime.mpr
    ⟨fun x ↦ mndSolvePadded x (2 ^ mndPadExp x), hFPT,
      fun x ↦ mndSolvePadded_eq_true_iff x (2 ^ mndPadExp x) le_rfl⟩

end Papers.arxiv_2604_15274
