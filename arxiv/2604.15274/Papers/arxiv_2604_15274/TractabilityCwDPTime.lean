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

public import Papers.arxiv_2604_15274.TractabilityCwDP
public import Papers.arxiv_2604_15274.TractabilityCwDecompTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Certificate for Cut-Rank Color-Profile DP (`arXiv:2604.15274`)

This module proves polynomial-time computability (`ComputableInPolyTime`) for `cwColorDP`
(with unary color count `k` and profile-table budget `P`) defined and verified in
`TractabilityCwDP`.

## Main definitions

* `Papers.«arxiv-2604.15274».encCwProfile`: binary encoding of `CwProfile`.
* `Papers.«arxiv-2604.15274».encCwDPPar`: binary encoding of `CwDPPar` with unary `k, P`.

## Main results

* `Papers.«arxiv-2604.15274».computableInPolyTime_cwColorDP`: polynomial-time computability
  of `cwColorDP`.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-- Encoding of a color profile `List (List Bool)`. -/
@[expose] def encCwProfile : CwProfile ↪ List Bool :=
  encList (encList encBool)

/-- Encoding of `CwDPPar` with unary `k, P`. -/
@[expose] def encCwDPPar : CwDPPar ↪ List Bool :=
  encPair (encPair (encPair encMixedGraphInstance (encList encNat)) (encPair encUnary encUnary))
    (encList encCwNode)

private theorem computableInPolyTime_cwSameExt :
    ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × List ℕ) × ℕ) × ℕ ↦
        cwSameExt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encMixedGraphInstance (encList encNat)) (encList encNat))
        encNat) encNat) encBool := by
  let encL := encList encNat
  let encGV := encPair encMixedGraphInstance encL
  let encGVW := encPair encGV encL
  let encGVWu := encPair encGVW encNat
  let encIn := encPair encGVWu encNat
  let encQ := encPair encIn encNat
  let TIn := (((MixedGraphInstance × List ℕ) × List ℕ) × ℕ) × ℕ
  have hIn_1 : ComputableInPolyTime (fun p : TIn ↦ p.1) encIn encGVWu :=
    ComputableInPolyTime.fst encGVWu encNat
  have hIn_u2 : ComputableInPolyTime (fun p : TIn ↦ p.2) encIn encNat :=
    ComputableInPolyTime.snd encGVWu encNat
  have hIn_GVW : ComputableInPolyTime (fun p : TIn ↦ p.1.1) encIn encGVW :=
    ((ComputableInPolyTime.fst encGVW encNat).comp hIn_1).of_enc_eq fun _ ↦ rfl
  have hIn_u1 : ComputableInPolyTime (fun p : TIn ↦ p.1.2) encIn encNat :=
    ((ComputableInPolyTime.snd encGVW encNat).comp hIn_1).of_enc_eq fun _ ↦ rfl
  have hIn_GV : ComputableInPolyTime (fun p : TIn ↦ p.1.1.1) encIn encGV :=
    ((ComputableInPolyTime.fst encGV encL).comp hIn_GVW).of_enc_eq fun _ ↦ rfl
  have hIn_W : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2) encIn encL :=
    ((ComputableInPolyTime.snd encGV encL).comp hIn_GVW).of_enc_eq fun _ ↦ rfl
  have hIn_G : ComputableInPolyTime (fun p : TIn ↦ p.1.1.1.1) encIn encMixedGraphInstance :=
    ((ComputableInPolyTime.fst encMixedGraphInstance encL).comp hIn_GV).of_enc_eq fun _ ↦ rfl
  have hIn_V : ComputableInPolyTime (fun p : TIn ↦ p.1.1.1.2) encIn encL :=
    ((ComputableInPolyTime.snd encMixedGraphInstance encL).comp hIn_GV).of_enc_eq fun _ ↦ rfl
  have hQ_p : ComputableInPolyTime (fun q : TIn × ℕ ↦ q.1) encQ encIn :=
    ComputableInPolyTime.fst encIn encNat
  have hQ_v : ComputableInPolyTime (fun q : TIn × ℕ ↦ q.2) encQ encNat :=
    ComputableInPolyTime.snd encIn encNat
  have hQ_G : ComputableInPolyTime (fun q : TIn × ℕ ↦ q.1.1.1.1.1) encQ encMixedGraphInstance :=
    (hIn_G.comp hQ_p).of_enc_eq fun _ ↦ rfl
  have hQ_W : ComputableInPolyTime (fun q : TIn × ℕ ↦ q.1.1.1.2) encQ encL :=
    (hIn_W.comp hQ_p).of_enc_eq fun _ ↦ rfl
  have hQ_u1 : ComputableInPolyTime (fun q : TIn × ℕ ↦ q.1.1.2) encQ encNat :=
    (hIn_u1.comp hQ_p).of_enc_eq fun _ ↦ rfl
  have hQ_u2 : ComputableInPolyTime (fun q : TIn × ℕ ↦ q.1.2) encQ encNat :=
    (hIn_u2.comp hQ_p).of_enc_eq fun _ ↦ rfl
  have hnotmem : ComputableInPolyTime (fun q : TIn × ℕ ↦ !(decide (q.2 ∈ q.1.1.1.2)))
      encQ encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem hQ_W hQ_v)).of_enc_eq
      fun _ ↦ rfl
  have hWc : ComputableInPolyTime
      (fun p : TIn ↦ p.1.1.1.2.filter fun v ↦ !(decide (v ∈ p.1.1.2))) encIn encL :=
    ComputableInPolyTime.filterWithInput (test := fun p v ↦ !(decide (v ∈ p.1.1.2))) hIn_V hnotmem
  have he1 : ComputableInPolyTime
      (fun q : TIn × ℕ ↦ gf4Entry q.1.1.1.1.1 q.1.1.2 q.2) encQ encGF4 :=
    (computableInPolyTime_gf4Entry.comp ((hQ_G.prod hQ_u1).prod hQ_v)).of_enc_eq fun _ ↦ rfl
  have he2 : ComputableInPolyTime
      (fun q : TIn × ℕ ↦ gf4Entry q.1.1.1.1.1 q.1.2 q.2) encQ encGF4 :=
    (computableInPolyTime_gf4Entry.comp ((hQ_G.prod hQ_u2).prod hQ_v)).of_enc_eq fun _ ↦ rfl
  have heq : ComputableInPolyTime
      (fun q : TIn × ℕ ↦ decide (gf4Entry q.1.1.1.1.1 q.1.1.2 q.2 =
        gf4Entry q.1.1.1.1.1 q.1.2 q.2)) encQ encBool :=
    (ComputableInPolyTime.decide_eq' he1 he2).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.allWithInput hWc heq).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_cwExtReps :
    ComputableInPolyTime
      (fun p : (MixedGraphInstance × List ℕ) × List ℕ ↦ cwExtReps p.1.1 p.1.2 p.2)
      (encPair (encPair encMixedGraphInstance (encList encNat)) (encList encNat))
      (encList encNat) := by
  let encL := encList encNat
  let encGV := encPair encMixedGraphInstance encL
  let encIn := encPair encGV encL
  let encStep := encPair (encPair encIn encL) encNat
  let TIn := (MixedGraphInstance × List ℕ) × List ℕ
  let TStep := (TIn × List ℕ) × ℕ
  have hS_1 : ComputableInPolyTime (fun s : TStep ↦ s.1) encStep (encPair encIn encL) :=
    ComputableInPolyTime.fst (encPair encIn encL) encNat
  have hS_u : ComputableInPolyTime (fun s : TStep ↦ s.2) encStep encNat :=
    ComputableInPolyTime.snd (encPair encIn encL) encNat
  have hS_in : ComputableInPolyTime (fun s : TStep ↦ s.1.1) encStep encIn :=
    ((ComputableInPolyTime.fst encIn encL).comp hS_1).of_enc_eq fun _ ↦ rfl
  have hS_reps : ComputableInPolyTime (fun s : TStep ↦ s.1.2) encStep encL :=
    ((ComputableInPolyTime.snd encIn encL).comp hS_1).of_enc_eq fun _ ↦ rfl
  let encQ := encPair encStep encNat
  have hQ_s : ComputableInPolyTime (fun q : TStep × ℕ ↦ q.1) encQ encStep :=
    ComputableInPolyTime.fst encStep encNat
  have hQ_r : ComputableInPolyTime (fun q : TStep × ℕ ↦ q.2) encQ encNat :=
    ComputableInPolyTime.snd encStep encNat
  have hQ_in : ComputableInPolyTime (fun q : TStep × ℕ ↦ q.1.1.1) encQ encIn :=
    (hS_in.comp hQ_s).of_enc_eq fun _ ↦ rfl
  have hQ_u : ComputableInPolyTime (fun q : TStep × ℕ ↦ q.1.2) encQ encNat :=
    (hS_u.comp hQ_s).of_enc_eq fun _ ↦ rfl
  have hsame : ComputableInPolyTime
      (fun q : TStep × ℕ ↦ cwSameExt q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2 q.1.2)
      encQ encBool :=
    (computableInPolyTime_cwSameExt.comp ((hQ_in.prod hQ_r).prod hQ_u)).of_enc_eq fun _ ↦ rfl
  have hstep : ComputableInPolyTime
      (fun s : TStep ↦
        if s.1.2.any (cwSameExt s.1.1.1.1 s.1.1.1.2 s.1.1.2 · s.2) then s.1.2
        else s.1.2 ++ [s.2]) encStep encL := by
    have hany : ComputableInPolyTime
        (fun s : TStep ↦ s.1.2.any (cwSameExt s.1.1.1.1 s.1.1.1.2 s.1.1.2 · s.2))
        encStep encBool :=
      (ComputableInPolyTime.anyWithInput hS_reps hsame).of_enc_eq fun _ ↦ rfl
    have happ : ComputableInPolyTime (fun s : TStep ↦ s.1.2 ++ [s.2]) encStep encL :=
      (ComputableInPolyTime.listAppend' hS_reps
        (hS_u.cons' (ComputableInPolyTime.const []))).of_enc_eq fun _ ↦ rfl
    exact (ComputableInPolyTime.ite' hany hS_reps happ).of_enc_eq fun _ ↦ rfl
  have hfold_le : ∀ (G : MixedGraphInstance) (V W xs acc : List ℕ),
      (encList encNat (xs.foldl (fun reps u ↦
        if reps.any (cwSameExt G V W · u) then reps else reps ++ [u]) acc)).length ≤
        (encList encNat acc).length + (encList encNat xs).length := by
    intro G V W xs; induction xs with
    | nil => intro acc; simp
    | cons u rest ih =>
      intro acc
      simp only [List.foldl_cons, encList_cons, List.length_append]
      split_ifs
      · exact (ih acc).trans (by omega)
      · exact (ih (acc ++ [u])).trans (by
          simp only [encList_append, encList_cons, encList_nil, List.length_append,
            List.length_nil]; omega)
  exact (ComputableInPolyTime.foldlWith (encIn := encIn)
    (par := id) (list := Prod.snd) (init := fun _ ↦ ([] : List ℕ))
    (step := fun par reps u ↦
      if reps.any (cwSameExt par.1.1 par.1.2 par.2 · u) then reps else reps ++ [u])
    ComputableInPolyTime.id' (ComputableInPolyTime.snd encGV encL)
    (ComputableInPolyTime.const []) hstep
    (B := fun p ↦ (encIn p).length)
    (PolyBounded.of_forall_le 1 1 fun _ ↦ by simp)
    (fun p i _ ↦ by
      have h1 := hfold_le p.1.1 p.1.2 p.2 (p.2.take i) []
      simp only [encList_nil, List.length_nil, zero_add] at h1
      have h2 : (encList encNat p.2).length ≤ (encIn p).length := by
        simp only [encIn, encL, length_encPair]; omega
      exact h1.trans
        ((mnd_encList_sublist_le encNat (List.take_sublist i p.2)).trans h2))).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_cwLeafProfs :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ cwLeafProfs p.1 p.2)
      (encPair encUnary encUnary) (encList encCwProfile) := by
  let encIn := encPair encUnary encUnary
  have hIn_k : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) encIn encUnary :=
    ComputableInPolyTime.fst encUnary encUnary
  have hIn_P : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) encIn encUnary :=
    ComputableInPolyTime.snd encUnary encUnary
  let encQ := encPair encIn encUnary
  have hQ_p : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1) encQ encIn :=
    ComputableInPolyTime.fst encIn encUnary
  have hQ_c : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2) encQ encUnary :=
    ComputableInPolyTime.snd encIn encUnary
  have hQ_k : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) encQ encUnary :=
    (hIn_k.comp hQ_p).of_enc_eq fun _ ↦ rfl
  let encQ2 := encPair encQ encUnary
  have hQ2_c : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.2) encQ2 encUnary :=
    (hQ_c.comp (ComputableInPolyTime.fst encQ encUnary)).of_enc_eq fun _ ↦ rfl
  have hQ2_j : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.2) encQ2 encUnary :=
    ComputableInPolyTime.snd encQ encUnary
  have hmask : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ ↦ (List.range q.1.1).map fun j ↦ decide (j = q.2))
      encQ (encList encBool) :=
    (ComputableInPolyTime.mapWithInput
      ((ComputableInPolyTime.range.comp hQ_k).of_enc_eq fun _ ↦ rfl)
      ((ComputableInPolyTime.decide_eq' hQ2_j hQ2_c).of_enc_eq fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl
  have hprof : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ ↦ [(List.range q.1.1).map fun j ↦ decide (j = q.2)])
      encQ encCwProfile :=
    (hmask.cons' (ComputableInPolyTime.const [])).of_enc_eq fun _ ↦ rfl
  have hmap : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range p.1).map fun c ↦ [(List.range p.1).map fun j ↦ decide (j = c)])
      encIn (encList encCwProfile) :=
    (ComputableInPolyTime.mapWithInput
      ((ComputableInPolyTime.range.comp hIn_k).of_enc_eq fun _ ↦ rfl) hprof).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.listTakeWithInput hmap hIn_P).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_cwProfCompat :
    ComputableInPolyTime
      (fun p : ((MixedGraphInstance × (List ℕ × List ℕ)) × ℕ) × (CwProfile × CwProfile) ↦
        cwProfCompat p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encMixedGraphInstance (encPair (encList encNat) (encList encNat)))
        encUnary) (encPair encCwProfile encCwProfile))
      encBool := by
  let encL := encList encNat
  let encLL := encPair encL encL
  let encGLL := encPair encMixedGraphInstance encLL
  let encGLLk := encPair encGLL encUnary
  let encPP := encPair encCwProfile encCwProfile
  let encIn := encPair encGLLk encPP
  let TIn := ((MixedGraphInstance × (List ℕ × List ℕ)) × ℕ) × (CwProfile × CwProfile)
  have hIn_1 : ComputableInPolyTime (fun p : TIn ↦ p.1) encIn encGLLk :=
    ComputableInPolyTime.fst encGLLk encPP
  have hIn_2 : ComputableInPolyTime (fun p : TIn ↦ p.2) encIn encPP :=
    ComputableInPolyTime.snd encGLLk encPP
  have hIn_GLL : ComputableInPolyTime (fun p : TIn ↦ p.1.1) encIn encGLL :=
    ((ComputableInPolyTime.fst encGLL encUnary).comp hIn_1).of_enc_eq fun _ ↦ rfl
  have hIn_k : ComputableInPolyTime (fun p : TIn ↦ p.1.2) encIn encUnary :=
    ((ComputableInPolyTime.snd encGLL encUnary).comp hIn_1).of_enc_eq fun _ ↦ rfl
  have hIn_G : ComputableInPolyTime (fun p : TIn ↦ p.1.1.1) encIn encMixedGraphInstance :=
    ((ComputableInPolyTime.fst encMixedGraphInstance encLL).comp hIn_GLL).of_enc_eq fun _ ↦ rfl
  have hIn_LL : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2) encIn encLL :=
    ((ComputableInPolyTime.snd encMixedGraphInstance encLL).comp hIn_GLL).of_enc_eq fun _ ↦ rfl
  have hIn_rL : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2.1) encIn encL :=
    ((ComputableInPolyTime.fst encL encL).comp hIn_LL).of_enc_eq fun _ ↦ rfl
  have hIn_rR : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2.2) encIn encL :=
    ((ComputableInPolyTime.snd encL encL).comp hIn_LL).of_enc_eq fun _ ↦ rfl
  have hIn_pL : ComputableInPolyTime (fun p : TIn ↦ p.2.1) encIn encCwProfile :=
    ((ComputableInPolyTime.fst encCwProfile encCwProfile).comp hIn_2).of_enc_eq fun _ ↦ rfl
  have hIn_pR : ComputableInPolyTime (fun p : TIn ↦ p.2.2) encIn encCwProfile :=
    ((ComputableInPolyTime.snd encCwProfile encCwProfile).comp hIn_2).of_enc_eq fun _ ↦ rfl
  let encI := encPair encIn encUnary
  let TI := TIn × ℕ
  have hI_p : ComputableInPolyTime (fun q : TI ↦ q.1) encI encIn :=
    ComputableInPolyTime.fst encIn encUnary
  have hI_i : ComputableInPolyTime (fun q : TI ↦ q.2) encI encUnary :=
    ComputableInPolyTime.snd encIn encUnary
  have hI_rR : ComputableInPolyTime (fun q : TI ↦ q.1.1.1.2.2) encI encL :=
    (hIn_rR.comp hI_p).of_enc_eq fun _ ↦ rfl
  let encJ := encPair encI encUnary
  let TJ := TI × ℕ
  have hJ_I : ComputableInPolyTime (fun q : TJ ↦ q.1) encJ encI :=
    ComputableInPolyTime.fst encI encUnary
  have hJ_j : ComputableInPolyTime (fun q : TJ ↦ q.2) encJ encUnary :=
    ComputableInPolyTime.snd encI encUnary
  have hJ_p : ComputableInPolyTime (fun q : TJ ↦ q.1.1) encJ encIn :=
    (hI_p.comp hJ_I).of_enc_eq fun _ ↦ rfl
  have hJ_i : ComputableInPolyTime (fun q : TJ ↦ q.1.2) encJ encUnary :=
    (hI_i.comp hJ_I).of_enc_eq fun _ ↦ rfl
  have hJ_G : ComputableInPolyTime (fun q : TJ ↦ q.1.1.1.1.1) encJ encMixedGraphInstance :=
    (hIn_G.comp hJ_p).of_enc_eq fun _ ↦ rfl
  have hJ_k : ComputableInPolyTime (fun q : TJ ↦ q.1.1.1.2) encJ encUnary :=
    (hIn_k.comp hJ_p).of_enc_eq fun _ ↦ rfl
  have hJ_rL : ComputableInPolyTime (fun q : TJ ↦ q.1.1.1.1.2.1) encJ encL :=
    (hIn_rL.comp hJ_p).of_enc_eq fun _ ↦ rfl
  have hJ_rR : ComputableInPolyTime (fun q : TJ ↦ q.1.1.1.1.2.2) encJ encL :=
    (hIn_rR.comp hJ_p).of_enc_eq fun _ ↦ rfl
  have hJ_pL : ComputableInPolyTime (fun q : TJ ↦ q.1.1.2.1) encJ encCwProfile :=
    (hIn_pL.comp hJ_p).of_enc_eq fun _ ↦ rfl
  have hJ_pR : ComputableInPolyTime (fun q : TJ ↦ q.1.1.2.2) encJ encCwProfile :=
    (hIn_pR.comp hJ_p).of_enc_eq fun _ ↦ rfl
  have hu : ComputableInPolyTime (fun q : TJ ↦ q.1.1.1.1.2.1.getD q.1.2 0) encJ encNat :=
    (ComputableInPolyTime.listGetDWithInput hJ_rL hJ_i 0).of_enc_eq fun _ ↦ rfl
  have hv : ComputableInPolyTime (fun q : TJ ↦ q.1.1.1.1.2.2.getD q.2 0) encJ encNat :=
    (ComputableInPolyTime.listGetDWithInput hJ_rR hJ_j 0).of_enc_eq fun _ ↦ rfl
  have hmL : ComputableInPolyTime (fun q : TJ ↦ q.1.1.2.1.getD q.1.2 []) encJ (encList encBool) :=
    (ComputableInPolyTime.listGetDWithInput hJ_pL hJ_i ([] : List Bool)).of_enc_eq fun _ ↦ rfl
  have hmR : ComputableInPolyTime (fun q : TJ ↦ q.1.1.2.2.getD q.2 []) encJ (encList encBool) :=
    (ComputableInPolyTime.listGetDWithInput hJ_pR hJ_j ([] : List Bool)).of_enc_eq fun _ ↦ rfl
  have he : ComputableInPolyTime
      (fun q : TJ ↦ mndEdgeBool q.1.1.1.1.1 (q.1.1.1.1.2.1.getD q.1.2 0)
        (q.1.1.1.1.2.2.getD q.2 0)) encJ encBool :=
    (computableInPolyTime_mndEdgeBool.comp ((hJ_G.prod hu).prod hv)).of_enc_eq fun _ ↦ rfl
  have ha1 : ComputableInPolyTime
      (fun q : TJ ↦ mndArcBool q.1.1.1.1.1 (q.1.1.1.1.2.1.getD q.1.2 0)
        (q.1.1.1.1.2.2.getD q.2 0)) encJ encBool :=
    (computableInPolyTime_mndArcBool.comp ((hJ_G.prod hu).prod hv)).of_enc_eq fun _ ↦ rfl
  have ha2 : ComputableInPolyTime
      (fun q : TJ ↦ mndArcBool q.1.1.1.1.1 (q.1.1.1.1.2.2.getD q.2 0)
        (q.1.1.1.1.2.1.getD q.1.2 0)) encJ encBool :=
    (computableInPolyTime_mndArcBool.comp ((hJ_G.prod hv).prod hu)).of_enc_eq fun _ ↦ rfl
  let encC1 := encPair encJ encUnary
  let TC1 := TJ × ℕ
  have hC1_J : ComputableInPolyTime (fun q : TC1 ↦ q.1) encC1 encJ :=
    ComputableInPolyTime.fst encJ encUnary
  have hC1_c : ComputableInPolyTime (fun q : TC1 ↦ q.2) encC1 encUnary :=
    ComputableInPolyTime.snd encJ encUnary
  have hC1_mL : ComputableInPolyTime (fun q : TC1 ↦ q.1.1.1.2.1.getD q.1.1.2 [])
      encC1 (encList encBool) :=
    (hmL.comp hC1_J).of_enc_eq fun _ ↦ rfl
  have hC1_mR : ComputableInPolyTime (fun q : TC1 ↦ q.1.1.1.2.2.getD q.1.2 [])
      encC1 (encList encBool) :=
    (hmR.comp hC1_J).of_enc_eq fun _ ↦ rfl
  have hC1_k : ComputableInPolyTime (fun q : TC1 ↦ q.1.1.1.1.2) encC1 encUnary :=
    (hJ_k.comp hC1_J).of_enc_eq fun _ ↦ rfl
  have hJ_rk : ComputableInPolyTime (fun q : TJ ↦ List.range q.1.1.1.2) encJ (encList encUnary) :=
    (ComputableInPolyTime.range.comp hJ_k).of_enc_eq fun _ ↦ rfl
  have hC1_rk : ComputableInPolyTime (fun q : TC1 ↦ List.range q.1.1.1.1.2)
      encC1 (encList encUnary) :=
    (ComputableInPolyTime.range.comp hC1_k).of_enc_eq fun _ ↦ rfl
  have hchkE_in : ComputableInPolyTime
      (fun q : TC1 ↦ !((q.1.1.1.2.1.getD q.1.1.2 []).getD q.2 false &&
        (q.1.1.1.2.2.getD q.1.2 []).getD q.2 false)) encC1 encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bool_and'
        ((ComputableInPolyTime.listGetDWithInput hC1_mL hC1_c false).of_enc_eq fun _ ↦ rfl)
        ((ComputableInPolyTime.listGetDWithInput hC1_mR hC1_c false).of_enc_eq
          fun _ ↦ rfl))).of_enc_eq fun _ ↦ rfl
  have hchkE : ComputableInPolyTime
      (fun q : TJ ↦ (List.range q.1.1.1.2).all fun c ↦
        !((q.1.1.2.1.getD q.1.2 []).getD c false && (q.1.1.2.2.getD q.2 []).getD c false))
      encJ encBool :=
    (ComputableInPolyTime.allWithInput hJ_rk hchkE_in).of_enc_eq fun _ ↦ rfl
  let encC2 := encPair encC1 encUnary
  let TC2 := TC1 × ℕ
  have hC2_1 : ComputableInPolyTime (fun q : TC2 ↦ q.1) encC2 encC1 :=
    ComputableInPolyTime.fst encC1 encUnary
  have hC2_c2 : ComputableInPolyTime (fun q : TC2 ↦ q.2) encC2 encUnary :=
    ComputableInPolyTime.snd encC1 encUnary
  have hC2_c1 : ComputableInPolyTime (fun q : TC2 ↦ q.1.2) encC2 encUnary :=
    (hC1_c.comp hC2_1).of_enc_eq fun _ ↦ rfl
  have hC2_mL : ComputableInPolyTime (fun q : TC2 ↦ q.1.1.1.1.2.1.getD q.1.1.1.2 [])
      encC2 (encList encBool) :=
    (hC1_mL.comp hC2_1).of_enc_eq fun _ ↦ rfl
  have hC2_mR : ComputableInPolyTime (fun q : TC2 ↦ q.1.1.1.1.2.2.getD q.1.1.2 [])
      encC2 (encList encBool) :=
    (hC1_mR.comp hC2_1).of_enc_eq fun _ ↦ rfl
  have hboth : ComputableInPolyTime
      (fun q : TC2 ↦ (q.1.1.1.1.2.1.getD q.1.1.1.2 []).getD q.1.2 false &&
        (q.1.1.1.1.2.2.getD q.1.1.2 []).getD q.2 false) encC2 encBool :=
    (ComputableInPolyTime.bool_and'
      ((ComputableInPolyTime.listGetDWithInput hC2_mL hC2_c1 false).of_enc_eq fun _ ↦ rfl)
      ((ComputableInPolyTime.listGetDWithInput hC2_mR hC2_c2 false).of_enc_eq
        fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl
  have hnotboth : ComputableInPolyTime
      (fun q : TC2 ↦ !((q.1.1.1.1.2.1.getD q.1.1.1.2 []).getD q.1.2 false &&
        (q.1.1.1.1.2.2.getD q.1.1.2 []).getD q.2 false)) encC2 encBool :=
    (ComputableInPolyTime.bool_not.comp hboth).of_enc_eq fun _ ↦ rfl
  have hchkA1_in : ComputableInPolyTime
      (fun q : TC2 ↦ !((q.1.1.1.1.2.1.getD q.1.1.1.2 []).getD q.1.2 false &&
        (q.1.1.1.1.2.2.getD q.1.1.2 []).getD q.2 false) || decide (q.1.2 < q.2)) encC2 encBool :=
    (ComputableInPolyTime.bool_or' hnotboth
      ((ComputableInPolyTime.unary_lt' hC2_c1 hC2_c2).of_enc_eq fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl
  have hchkA2_in : ComputableInPolyTime
      (fun q : TC2 ↦ !((q.1.1.1.1.2.1.getD q.1.1.1.2 []).getD q.1.2 false &&
        (q.1.1.1.1.2.2.getD q.1.1.2 []).getD q.2 false) || decide (q.2 < q.1.2)) encC2 encBool :=
    (ComputableInPolyTime.bool_or' hnotboth
      ((ComputableInPolyTime.unary_lt' hC2_c2 hC2_c1).of_enc_eq fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl
  have hchkA1 : ComputableInPolyTime
      (fun q : TJ ↦ (List.range q.1.1.1.2).all fun c₁ ↦ (List.range q.1.1.1.2).all fun c₂ ↦
        !((q.1.1.2.1.getD q.1.2 []).getD c₁ false &&
          (q.1.1.2.2.getD q.2 []).getD c₂ false) || decide (c₁ < c₂)) encJ encBool :=
    (ComputableInPolyTime.allWithInput hJ_rk
      ((ComputableInPolyTime.allWithInput hC1_rk hchkA1_in).of_enc_eq fun _ ↦ rfl)).of_enc_eq
      fun _ ↦ rfl
  have hchkA2 : ComputableInPolyTime
      (fun q : TJ ↦ (List.range q.1.1.1.2).all fun c₁ ↦ (List.range q.1.1.1.2).all fun c₂ ↦
        !((q.1.1.2.1.getD q.1.2 []).getD c₁ false &&
          (q.1.1.2.2.getD q.2 []).getD c₂ false) || decide (c₂ < c₁)) encJ encBool :=
    (ComputableInPolyTime.allWithInput hJ_rk
      ((ComputableInPolyTime.allWithInput hC1_rk hchkA2_in).of_enc_eq fun _ ↦ rfl)).of_enc_eq
      fun _ ↦ rfl
  have hJ_body : ComputableInPolyTime
      (fun q : TJ ↦
        let u := q.1.1.1.1.2.1.getD q.1.2 0
        let v := q.1.1.1.1.2.2.getD q.2 0
        let mL := q.1.1.2.1.getD q.1.2 []
        let mR := q.1.1.2.2.getD q.2 []
        (!mndEdgeBool q.1.1.1.1.1 u v ||
          (List.range q.1.1.1.2).all fun c ↦ !(mL.getD c false && mR.getD c false)) &&
        (!mndArcBool q.1.1.1.1.1 u v ||
          (List.range q.1.1.1.2).all fun c₁ ↦ (List.range q.1.1.1.2).all fun c₂ ↦
            !(mL.getD c₁ false && mR.getD c₂ false) || decide (c₁ < c₂)) &&
        (!mndArcBool q.1.1.1.1.1 v u ||
          (List.range q.1.1.1.2).all fun c₁ ↦ (List.range q.1.1.1.2).all fun c₂ ↦
            !(mL.getD c₁ false && mR.getD c₂ false) || decide (c₂ < c₁))) encJ encBool :=
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_or'
          ((ComputableInPolyTime.bool_not.comp he).of_enc_eq fun _ ↦ rfl) hchkE)
        (ComputableInPolyTime.bool_or'
          ((ComputableInPolyTime.bool_not.comp ha1).of_enc_eq fun _ ↦ rfl) hchkA1))
      (ComputableInPolyTime.bool_or'
        ((ComputableInPolyTime.bool_not.comp ha2).of_enc_eq fun _ ↦ rfl) hchkA2)).of_enc_eq
      fun _ ↦ rfl
  have hI_range : ComputableInPolyTime (fun q : TI ↦ List.range q.1.1.1.2.2.length)
      encI (encList encUnary) :=
    (ComputableInPolyTime.range.comp
      (((ComputableInPolyTime.length_list encNat).comp hI_rR).of_enc_eq fun _ ↦ rfl)).of_enc_eq
      fun _ ↦ rfl
  have hIn_range : ComputableInPolyTime (fun p : TIn ↦ List.range p.1.1.2.1.length)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.range.comp
      (((ComputableInPolyTime.length_list encNat).comp hIn_rL).of_enc_eq fun _ ↦ rfl)).of_enc_eq
      fun _ ↦ rfl
  have hI_all : ComputableInPolyTime
      (fun q : TI ↦ (List.range q.1.1.1.2.2.length).all fun j ↦
        let u := q.1.1.1.2.1.getD q.2 0
        let v := q.1.1.1.2.2.getD j 0
        let mL := q.1.2.1.getD q.2 []
        let mR := q.1.2.2.getD j []
        (!mndEdgeBool q.1.1.1.1 u v ||
          (List.range q.1.1.2).all fun c ↦ !(mL.getD c false && mR.getD c false)) &&
        (!mndArcBool q.1.1.1.1 u v ||
          (List.range q.1.1.2).all fun c₁ ↦ (List.range q.1.1.2).all fun c₂ ↦
            !(mL.getD c₁ false && mR.getD c₂ false) || decide (c₁ < c₂)) &&
        (!mndArcBool q.1.1.1.1 v u ||
          (List.range q.1.1.2).all fun c₁ ↦ (List.range q.1.1.2).all fun c₂ ↦
            !(mL.getD c₁ false && mR.getD c₂ false) || decide (c₂ < c₁))) encI encBool :=
    (ComputableInPolyTime.allWithInput
      (test := fun (q : TI) (j : ℕ) ↦
        let u := q.1.1.1.2.1.getD q.2 0
        let v := q.1.1.1.2.2.getD j 0
        let mL := q.1.2.1.getD q.2 []
        let mR := q.1.2.2.getD j []
        (!mndEdgeBool q.1.1.1.1 u v ||
          (List.range q.1.1.2).all fun c ↦ !(mL.getD c false && mR.getD c false)) &&
        (!mndArcBool q.1.1.1.1 u v ||
          (List.range q.1.1.2).all fun c₁ ↦ (List.range q.1.1.2).all fun c₂ ↦
            !(mL.getD c₁ false && mR.getD c₂ false) || decide (c₁ < c₂)) &&
        (!mndArcBool q.1.1.1.1 v u ||
          (List.range q.1.1.2).all fun c₁ ↦ (List.range q.1.1.2).all fun c₂ ↦
            !(mL.getD c₁ false && mR.getD c₂ false) || decide (c₂ < c₁)))
      hI_range hJ_body).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.allWithInput
    (test := fun (p : TIn) (i : ℕ) ↦ (List.range p.1.1.2.2.length).all fun j ↦
      let u := p.1.1.2.1.getD i 0
      let v := p.1.1.2.2.getD j 0
      let mL := p.2.1.getD i []
      let mR := p.2.2.getD j []
      (!mndEdgeBool p.1.1.1 u v ||
        (List.range p.1.2).all fun c ↦ !(mL.getD c false && mR.getD c false)) &&
      (!mndArcBool p.1.1.1 u v ||
        (List.range p.1.2).all fun c₁ ↦ (List.range p.1.2).all fun c₂ ↦
          !(mL.getD c₁ false && mR.getD c₂ false) || decide (c₁ < c₂)) &&
      (!mndArcBool p.1.1.1 v u ||
        (List.range p.1.2).all fun c₁ ↦ (List.range p.1.2).all fun c₂ ↦
          !(mL.getD c₁ false && mR.getD c₂ false) || decide (c₂ < c₁)))
    hIn_range hI_all).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_cwCombineProf :
    ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × List ℕ) ×
          ((List ℕ × List ℕ) × (List ℕ × ℕ))) × (CwProfile × CwProfile) ↦
        cwCombineProf p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2
          p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair encMixedGraphInstance (encList encNat)) (encList encNat))
        (encPair (encPair (encList encNat) (encList encNat)) (encPair (encList encNat) encUnary)))
        (encPair encCwProfile encCwProfile))
      encCwProfile := by
  let encL := encList encNat
  let encGV := encPair encMixedGraphInstance encL
  let encGVW := encPair encGV encL
  let encLR := encPair encL encL
  let encWk := encPair encL encUnary
  let encR := encPair encLR encWk
  let encPar := encPair encGVW encR
  let encPP := encPair encCwProfile encCwProfile
  let encIn := encPair encPar encPP
  let TIn := (((MixedGraphInstance × List ℕ) × List ℕ) ×
    ((List ℕ × List ℕ) × (List ℕ × ℕ))) × (CwProfile × CwProfile)
  have hIn_par : ComputableInPolyTime (fun p : TIn ↦ p.1) encIn encPar :=
    ComputableInPolyTime.fst encPar encPP
  have hIn_pp : ComputableInPolyTime (fun p : TIn ↦ p.2) encIn encPP :=
    ComputableInPolyTime.snd encPar encPP
  have hIn_GVW : ComputableInPolyTime (fun p : TIn ↦ p.1.1) encIn encGVW :=
    ((ComputableInPolyTime.fst encGVW encR).comp hIn_par).of_enc_eq fun _ ↦ rfl
  have hIn_R : ComputableInPolyTime (fun p : TIn ↦ p.1.2) encIn encR :=
    ((ComputableInPolyTime.snd encGVW encR).comp hIn_par).of_enc_eq fun _ ↦ rfl
  have hIn_LR : ComputableInPolyTime (fun p : TIn ↦ p.1.2.1) encIn encLR :=
    ((ComputableInPolyTime.fst encLR encWk).comp hIn_R).of_enc_eq fun _ ↦ rfl
  have hIn_Wk : ComputableInPolyTime (fun p : TIn ↦ p.1.2.2) encIn encWk :=
    ((ComputableInPolyTime.snd encLR encWk).comp hIn_R).of_enc_eq fun _ ↦ rfl
  have hIn_rL : ComputableInPolyTime (fun p : TIn ↦ p.1.2.1.1) encIn encL :=
    ((ComputableInPolyTime.fst encL encL).comp hIn_LR).of_enc_eq fun _ ↦ rfl
  have hIn_rR : ComputableInPolyTime (fun p : TIn ↦ p.1.2.1.2) encIn encL :=
    ((ComputableInPolyTime.snd encL encL).comp hIn_LR).of_enc_eq fun _ ↦ rfl
  have hIn_rW : ComputableInPolyTime (fun p : TIn ↦ p.1.2.2.1) encIn encL :=
    ((ComputableInPolyTime.fst encL encUnary).comp hIn_Wk).of_enc_eq fun _ ↦ rfl
  have hIn_k : ComputableInPolyTime (fun p : TIn ↦ p.1.2.2.2) encIn encUnary :=
    ((ComputableInPolyTime.snd encL encUnary).comp hIn_Wk).of_enc_eq fun _ ↦ rfl
  have hIn_pL : ComputableInPolyTime (fun p : TIn ↦ p.2.1) encIn encCwProfile :=
    ((ComputableInPolyTime.fst encCwProfile encCwProfile).comp hIn_pp).of_enc_eq fun _ ↦ rfl
  have hIn_pR : ComputableInPolyTime (fun p : TIn ↦ p.2.2) encIn encCwProfile :=
    ((ComputableInPolyTime.snd encCwProfile encCwProfile).comp hIn_pp).of_enc_eq fun _ ↦ rfl
  let encQ1 := encPair encIn encNat
  let TQ1 := TIn × ℕ
  have hQ1_p : ComputableInPolyTime (fun q : TQ1 ↦ q.1) encQ1 encIn :=
    ComputableInPolyTime.fst encIn encNat
  have hQ1_r : ComputableInPolyTime (fun q : TQ1 ↦ q.2) encQ1 encNat :=
    ComputableInPolyTime.snd encIn encNat
  have hQ1_rk : ComputableInPolyTime (fun q : TQ1 ↦ List.range q.1.1.2.2.2)
      encQ1 (encList encUnary) :=
    (ComputableInPolyTime.range.comp ((hIn_k.comp hQ1_p).of_enc_eq fun _ ↦ rfl)).of_enc_eq
      fun _ ↦ rfl
  let encQ2 := encPair encQ1 encUnary
  let TQ2 := TQ1 × ℕ
  have hQ2_1 : ComputableInPolyTime (fun q : TQ2 ↦ q.1) encQ2 encQ1 :=
    ComputableInPolyTime.fst encQ1 encUnary
  have hQ2_c : ComputableInPolyTime (fun q : TQ2 ↦ q.2) encQ2 encUnary :=
    ComputableInPolyTime.snd encQ1 encUnary
  have hQ2_p : ComputableInPolyTime (fun q : TQ2 ↦ q.1.1) encQ2 encIn :=
    (hQ1_p.comp hQ2_1).of_enc_eq fun _ ↦ rfl
  have hQ2_r : ComputableInPolyTime (fun q : TQ2 ↦ q.1.2) encQ2 encNat :=
    (hQ1_r.comp hQ2_1).of_enc_eq fun _ ↦ rfl
  have hQ2_rL : ComputableInPolyTime (fun q : TQ2 ↦ q.1.1.1.2.1.1) encQ2 encL :=
    (hIn_rL.comp hQ2_p).of_enc_eq fun _ ↦ rfl
  have hQ2_rR : ComputableInPolyTime (fun q : TQ2 ↦ q.1.1.1.2.1.2) encQ2 encL :=
    (hIn_rR.comp hQ2_p).of_enc_eq fun _ ↦ rfl
  have hQ2_rngL : ComputableInPolyTime (fun q : TQ2 ↦ List.range q.1.1.1.2.1.1.length)
      encQ2 (encList encUnary) :=
    (ComputableInPolyTime.range.comp
      (((ComputableInPolyTime.length_list encNat).comp hQ2_rL).of_enc_eq fun _ ↦ rfl)).of_enc_eq
      fun _ ↦ rfl
  have hQ2_rngR : ComputableInPolyTime (fun q : TQ2 ↦ List.range q.1.1.1.2.1.2.length)
      encQ2 (encList encUnary) :=
    (ComputableInPolyTime.range.comp
      (((ComputableInPolyTime.length_list encNat).comp hQ2_rR).of_enc_eq fun _ ↦ rfl)).of_enc_eq
      fun _ ↦ rfl
  let encQ3 := encPair encQ2 encUnary
  let TQ3 := TQ2 × ℕ
  have hQ3_2 : ComputableInPolyTime (fun q : TQ3 ↦ q.1) encQ3 encQ2 :=
    ComputableInPolyTime.fst encQ2 encUnary
  have hQ3_i : ComputableInPolyTime (fun q : TQ3 ↦ q.2) encQ3 encUnary :=
    ComputableInPolyTime.snd encQ2 encUnary
  have hQ3_p : ComputableInPolyTime (fun q : TQ3 ↦ q.1.1.1) encQ3 encIn :=
    (hQ2_p.comp hQ3_2).of_enc_eq fun _ ↦ rfl
  have hQ3_r : ComputableInPolyTime (fun q : TQ3 ↦ q.1.1.2) encQ3 encNat :=
    (hQ2_r.comp hQ3_2).of_enc_eq fun _ ↦ rfl
  have hQ3_c : ComputableInPolyTime (fun q : TQ3 ↦ q.1.2) encQ3 encUnary :=
    (hQ2_c.comp hQ3_2).of_enc_eq fun _ ↦ rfl
  have hQ3_GVW : ComputableInPolyTime (fun q : TQ3 ↦ q.1.1.1.1.1) encQ3 encGVW :=
    (hIn_GVW.comp hQ3_p).of_enc_eq fun _ ↦ rfl
  have hQ3_rL : ComputableInPolyTime (fun q : TQ3 ↦ q.1.1.1.1.2.1.1) encQ3 encL :=
    (hIn_rL.comp hQ3_p).of_enc_eq fun _ ↦ rfl
  have hQ3_rR : ComputableInPolyTime (fun q : TQ3 ↦ q.1.1.1.1.2.1.2) encQ3 encL :=
    (hIn_rR.comp hQ3_p).of_enc_eq fun _ ↦ rfl
  have hQ3_pL : ComputableInPolyTime (fun q : TQ3 ↦ q.1.1.1.2.1) encQ3 encCwProfile :=
    (hIn_pL.comp hQ3_p).of_enc_eq fun _ ↦ rfl
  have hQ3_pR : ComputableInPolyTime (fun q : TQ3 ↦ q.1.1.1.2.2) encQ3 encCwProfile :=
    (hIn_pR.comp hQ3_p).of_enc_eq fun _ ↦ rfl
  have hsameL : ComputableInPolyTime
      (fun q : TQ3 ↦ cwSameExt q.1.1.1.1.1.1.1 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.2
        (q.1.1.1.1.2.1.1.getD q.2 0)) encQ3 encBool :=
    (computableInPolyTime_cwSameExt.comp
      ((hQ3_GVW.prod hQ3_r).prod
        ((ComputableInPolyTime.listGetDWithInput hQ3_rL hQ3_i 0).of_enc_eq
          fun _ ↦ rfl))).of_enc_eq fun _ ↦ rfl
  have hbitL : ComputableInPolyTime
      (fun q : TQ3 ↦ (q.1.1.1.2.1.getD q.2 []).getD q.1.2 false) encQ3 encBool :=
    (ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.listGetDWithInput hQ3_pL hQ3_i ([] : List Bool)).of_enc_eq
        fun _ ↦ rfl) hQ3_c false).of_enc_eq fun _ ↦ rfl
  have hsameR : ComputableInPolyTime
      (fun q : TQ3 ↦ cwSameExt q.1.1.1.1.1.1.1 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.2
        (q.1.1.1.1.2.1.2.getD q.2 0)) encQ3 encBool :=
    (computableInPolyTime_cwSameExt.comp
      ((hQ3_GVW.prod hQ3_r).prod
        ((ComputableInPolyTime.listGetDWithInput hQ3_rR hQ3_i 0).of_enc_eq
          fun _ ↦ rfl))).of_enc_eq fun _ ↦ rfl
  have hbitR : ComputableInPolyTime
      (fun q : TQ3 ↦ (q.1.1.1.2.2.getD q.2 []).getD q.1.2 false) encQ3 encBool :=
    (ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.listGetDWithInput hQ3_pR hQ3_i ([] : List Bool)).of_enc_eq
        fun _ ↦ rfl) hQ3_c false).of_enc_eq fun _ ↦ rfl
  have hanyL : ComputableInPolyTime
      (fun q : TQ2 ↦ (List.range q.1.1.1.2.1.1.length).any fun i ↦
        cwSameExt q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.2 (q.1.1.1.2.1.1.getD i 0) &&
          (q.1.1.2.1.getD i []).getD q.2 false) encQ2 encBool :=
    (ComputableInPolyTime.anyWithInput hQ2_rngL
      ((ComputableInPolyTime.bool_and' hsameL hbitL).of_enc_eq fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl
  have hanyR : ComputableInPolyTime
      (fun q : TQ2 ↦ (List.range q.1.1.1.2.1.2.length).any fun j ↦
        cwSameExt q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.2 (q.1.1.1.2.1.2.getD j 0) &&
          (q.1.1.2.2.getD j []).getD q.2 false) encQ2 encBool :=
    (ComputableInPolyTime.anyWithInput hQ2_rngR
      ((ComputableInPolyTime.bool_and' hsameR hbitR).of_enc_eq fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl
  have hor : ComputableInPolyTime
      (fun q : TQ2 ↦
        (List.range q.1.1.1.2.1.1.length).any (fun i ↦
          cwSameExt q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.2 (q.1.1.1.2.1.1.getD i 0) &&
            (q.1.1.2.1.getD i []).getD q.2 false) ||
        (List.range q.1.1.1.2.1.2.length).any (fun j ↦
          cwSameExt q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.2 (q.1.1.1.2.1.2.getD j 0) &&
            (q.1.1.2.2.getD j []).getD q.2 false)) encQ2 encBool :=
    (ComputableInPolyTime.bool_or' hanyL hanyR).of_enc_eq fun _ ↦ rfl
  have hrow : ComputableInPolyTime
      (fun q : TQ1 ↦ (List.range q.1.1.2.2.2).map fun c ↦
        (List.range q.1.1.2.1.1.length).any (fun i ↦
          cwSameExt q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2 (q.1.1.2.1.1.getD i 0) &&
            (q.1.2.1.getD i []).getD c false) ||
        (List.range q.1.1.2.1.2.length).any (fun j ↦
          cwSameExt q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2 (q.1.1.2.1.2.getD j 0) &&
            (q.1.2.2.getD j []).getD c false)) encQ1 (encList encBool) :=
    (ComputableInPolyTime.mapWithInput
      (f := fun (q : TQ1) (c : ℕ) ↦
        (List.range q.1.1.2.1.1.length).any (fun i ↦
          cwSameExt q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2 (q.1.1.2.1.1.getD i 0) &&
            (q.1.2.1.getD i []).getD c false) ||
        (List.range q.1.1.2.1.2.length).any (fun j ↦
          cwSameExt q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2 (q.1.1.2.1.2.getD j 0) &&
            (q.1.2.2.getD j []).getD c false))
      hQ1_rk hor).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.mapWithInput
    (f := fun (p : TIn) (r : ℕ) ↦ (List.range p.1.2.2.2).map fun c ↦
      (List.range p.1.2.1.1.length).any (fun i ↦
        cwSameExt p.1.1.1.1 p.1.1.1.2 p.1.1.2 r (p.1.2.1.1.getD i 0) &&
          (p.2.1.getD i []).getD c false) ||
      (List.range p.1.2.1.2.length).any (fun j ↦
        cwSameExt p.1.1.1.1 p.1.1.1.2 p.1.1.2 r (p.1.2.1.2.getD j 0) &&
          (p.2.2.getD j []).getD c false))
    hIn_rW hrow).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_cwDedupTake :
    ComputableInPolyTime (fun p : ℕ × List CwProfile ↦ cwDedupTake p.1 p.2)
      (encPair encUnary (encList encCwProfile)) (encList encCwProfile) := by
  let encL := encList encCwProfile
  let encIn := encPair encUnary encL
  let encStep := encPair (encPair encUnary encL) encCwProfile
  let TStep := (ℕ × List CwProfile) × CwProfile
  have hS_1 : ComputableInPolyTime (fun s : TStep ↦ s.1) encStep (encPair encUnary encL) :=
    ComputableInPolyTime.fst (encPair encUnary encL) encCwProfile
  have hS_x : ComputableInPolyTime (fun s : TStep ↦ s.2) encStep encCwProfile :=
    ComputableInPolyTime.snd (encPair encUnary encL) encCwProfile
  have hS_P : ComputableInPolyTime (fun s : TStep ↦ s.1.1) encStep encUnary :=
    ((ComputableInPolyTime.fst encUnary encL).comp hS_1).of_enc_eq fun _ ↦ rfl
  have hS_acc : ComputableInPolyTime (fun s : TStep ↦ s.1.2) encStep encL :=
    ((ComputableInPolyTime.snd encUnary encL).comp hS_1).of_enc_eq fun _ ↦ rfl
  have hstep : ComputableInPolyTime
      (fun s : TStep ↦
        if decide (s.2 ∈ s.1.2) then s.1.2
        else if decide (s.1.2.length < s.1.1) then s.1.2 ++ [s.2]
        else s.1.2) encStep encL := by
    have hmem : ComputableInPolyTime (fun s : TStep ↦ decide (s.2 ∈ s.1.2)) encStep encBool :=
      (ComputableInPolyTime.decide_mem hS_acc hS_x).of_enc_eq fun _ ↦ rfl
    have hlen : ComputableInPolyTime (fun s : TStep ↦ s.1.2.length) encStep encUnary :=
      ((ComputableInPolyTime.length_list encCwProfile).comp hS_acc).of_enc_eq fun _ ↦ rfl
    have hlt : ComputableInPolyTime (fun s : TStep ↦ decide (s.1.2.length < s.1.1))
        encStep encBool :=
      (ComputableInPolyTime.unary_lt' hlen hS_P).of_enc_eq fun _ ↦ rfl
    have happ : ComputableInPolyTime (fun s : TStep ↦ s.1.2 ++ [s.2]) encStep encL :=
      (ComputableInPolyTime.listAppend' hS_acc
        (hS_x.cons' (ComputableInPolyTime.const []))).of_enc_eq fun _ ↦ rfl
    exact (ComputableInPolyTime.ite' hmem hS_acc
      (ComputableInPolyTime.ite' hlt happ hS_acc)).of_enc_eq fun _ ↦ rfl
  have hfold_le : ∀ (P : ℕ) (xs acc : List CwProfile),
      (encList encCwProfile (xs.foldl (fun a x ↦
        if decide (x ∈ a) then a
        else if decide (a.length < P) then a ++ [x] else a) acc)).length ≤
        (encList encCwProfile acc).length + (encList encCwProfile xs).length := by
    intro P xs; induction xs with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons, encList_cons, List.length_append]
      split_ifs
      · exact (ih acc).trans (by omega)
      · exact (ih (acc ++ [x])).trans (by
          simp only [encList_append, encList_cons, encList_nil, List.length_append,
            List.length_nil]; omega)
      · exact (ih acc).trans (by omega)
  exact (ComputableInPolyTime.foldlWith (encIn := encIn)
    (par := Prod.fst) (list := Prod.snd) (init := fun _ ↦ ([] : List CwProfile))
    (step := fun P a x ↦
      if decide (x ∈ a) then a else if decide (a.length < P) then a ++ [x] else a)
    (ComputableInPolyTime.fst encUnary encL) (ComputableInPolyTime.snd encUnary encL)
    (ComputableInPolyTime.const []) hstep
    (B := fun p ↦ (encIn p).length)
    (PolyBounded.of_forall_le 1 1 fun _ ↦ by simp)
    (fun p i _ ↦ by
      have h1 := hfold_le p.1 (p.2.take i) []
      simp only [encList_nil, List.length_nil, zero_add] at h1
      have h2 : (encList encCwProfile p.2).length ≤ (encIn p).length := by
        simp only [encIn, encL, length_encPair]; omega
      exact h1.trans
        ((mnd_encList_sublist_le encCwProfile (List.take_sublist i p.2)).trans h2))).of_enc_eq
    fun _ ↦ rfl

private def cwJoinTablesWithReps (G : MixedGraphInstance) (V W repsL repsR repsW : List ℕ)
    (k P : ℕ) (tL tR : List CwProfile) : List CwProfile :=
  let raw := tL.flatMap fun pL ↦
    (tR.filter fun pR ↦ cwProfCompat G repsL repsR k pL pR).map fun pR ↦
      cwCombineProf G V W repsL repsR repsW k pL pR
  cwDedupTake P raw

private theorem computableInPolyTime_cwJoinTablesWithReps :
    ComputableInPolyTime
      (fun p : ((((MixedGraphInstance × List ℕ) × List ℕ) ×
          ((List ℕ × List ℕ) × List ℕ)) × (ℕ × ℕ)) × (List CwProfile × List CwProfile) ↦
        cwJoinTablesWithReps p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2.1.1 p.1.1.2.1.2 p.1.1.2.2
          p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair (encPair encMixedGraphInstance (encList encNat))
        (encList encNat)) (encPair (encPair (encList encNat) (encList encNat)) (encList encNat)))
        (encPair encUnary encUnary))
        (encPair (encList encCwProfile) (encList encCwProfile)))
      (encList encCwProfile) := by
  let encL := encList encNat
  let encGV := encPair encMixedGraphInstance encL
  let encGVW := encPair encGV encL
  let encR2 := encPair encL encL
  let encR3 := encPair encR2 encL
  let encBody := encPair encGVW encR3
  let encU2 := encPair encUnary encUnary
  let encA := encPair encBody encU2
  let encLT := encList encCwProfile
  let encT := encPair encLT encLT
  let encIn := encPair encA encT
  let TIn := ((((MixedGraphInstance × List ℕ) × List ℕ) ×
    ((List ℕ × List ℕ) × List ℕ)) × (ℕ × ℕ)) × (List CwProfile × List CwProfile)
  have hIn_A : ComputableInPolyTime (fun p : TIn ↦ p.1) encIn encA :=
    ComputableInPolyTime.fst encA encT
  have hIn_T : ComputableInPolyTime (fun p : TIn ↦ p.2) encIn encT :=
    ComputableInPolyTime.snd encA encT
  have hIn_Body : ComputableInPolyTime (fun p : TIn ↦ p.1.1) encIn encBody :=
    ((ComputableInPolyTime.fst encBody encU2).comp hIn_A).of_enc_eq fun _ ↦ rfl
  have hIn_kP : ComputableInPolyTime (fun p : TIn ↦ p.1.2) encIn encU2 :=
    ((ComputableInPolyTime.snd encBody encU2).comp hIn_A).of_enc_eq fun _ ↦ rfl
  have hIn_GVW : ComputableInPolyTime (fun p : TIn ↦ p.1.1.1) encIn encGVW :=
    ((ComputableInPolyTime.fst encGVW encR3).comp hIn_Body).of_enc_eq fun _ ↦ rfl
  have hIn_R3 : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2) encIn encR3 :=
    ((ComputableInPolyTime.snd encGVW encR3).comp hIn_Body).of_enc_eq fun _ ↦ rfl
  have hIn_GV : ComputableInPolyTime (fun p : TIn ↦ p.1.1.1.1) encIn encGV :=
    ((ComputableInPolyTime.fst encGV encL).comp hIn_GVW).of_enc_eq fun _ ↦ rfl
  have hIn_G : ComputableInPolyTime (fun p : TIn ↦ p.1.1.1.1.1) encIn encMixedGraphInstance :=
    ((ComputableInPolyTime.fst encMixedGraphInstance encL).comp hIn_GV).of_enc_eq fun _ ↦ rfl
  have hIn_R2 : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2.1) encIn encR2 :=
    ((ComputableInPolyTime.fst encR2 encL).comp hIn_R3).of_enc_eq fun _ ↦ rfl
  have hIn_rW : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2.2) encIn encL :=
    ((ComputableInPolyTime.snd encR2 encL).comp hIn_R3).of_enc_eq fun _ ↦ rfl
  have hIn_k : ComputableInPolyTime (fun p : TIn ↦ p.1.2.1) encIn encUnary :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp hIn_kP).of_enc_eq fun _ ↦ rfl
  have hIn_P : ComputableInPolyTime (fun p : TIn ↦ p.1.2.2) encIn encUnary :=
    ((ComputableInPolyTime.snd encUnary encUnary).comp hIn_kP).of_enc_eq fun _ ↦ rfl
  have hIn_tL : ComputableInPolyTime (fun p : TIn ↦ p.2.1) encIn encLT :=
    ((ComputableInPolyTime.fst encLT encLT).comp hIn_T).of_enc_eq fun _ ↦ rfl
  have hIn_tR : ComputableInPolyTime (fun p : TIn ↦ p.2.2) encIn encLT :=
    ((ComputableInPolyTime.snd encLT encLT).comp hIn_T).of_enc_eq fun _ ↦ rfl
  let encQ1 := encPair encIn encCwProfile
  let TQ1 := TIn × CwProfile
  have hQ1_p : ComputableInPolyTime (fun q : TQ1 ↦ q.1) encQ1 encIn :=
    ComputableInPolyTime.fst encIn encCwProfile
  have hQ1_pL : ComputableInPolyTime (fun q : TQ1 ↦ q.2) encQ1 encCwProfile :=
    ComputableInPolyTime.snd encIn encCwProfile
  have hQ1_tR : ComputableInPolyTime (fun q : TQ1 ↦ q.1.2.2) encQ1 encLT :=
    (hIn_tR.comp hQ1_p).of_enc_eq fun _ ↦ rfl
  let encQ2 := encPair encQ1 encCwProfile
  let TQ2 := TQ1 × CwProfile
  have hQ2_1 : ComputableInPolyTime (fun q : TQ2 ↦ q.1) encQ2 encQ1 :=
    ComputableInPolyTime.fst encQ1 encCwProfile
  have hQ2_pR : ComputableInPolyTime (fun q : TQ2 ↦ q.2) encQ2 encCwProfile :=
    ComputableInPolyTime.snd encQ1 encCwProfile
  have hQ2_p : ComputableInPolyTime (fun q : TQ2 ↦ q.1.1) encQ2 encIn :=
    (hQ1_p.comp hQ2_1).of_enc_eq fun _ ↦ rfl
  have hQ2_pL : ComputableInPolyTime (fun q : TQ2 ↦ q.1.2) encQ2 encCwProfile :=
    (hQ1_pL.comp hQ2_1).of_enc_eq fun _ ↦ rfl
  have hQ2_G : ComputableInPolyTime (fun q : TQ2 ↦ q.1.1.1.1.1.1.1) encQ2 encMixedGraphInstance :=
    (hIn_G.comp hQ2_p).of_enc_eq fun _ ↦ rfl
  have hQ2_GVW : ComputableInPolyTime (fun q : TQ2 ↦ q.1.1.1.1.1) encQ2 encGVW :=
    (hIn_GVW.comp hQ2_p).of_enc_eq fun _ ↦ rfl
  have hQ2_R2 : ComputableInPolyTime (fun q : TQ2 ↦ q.1.1.1.1.2.1) encQ2 encR2 :=
    (hIn_R2.comp hQ2_p).of_enc_eq fun _ ↦ rfl
  have hQ2_rW : ComputableInPolyTime (fun q : TQ2 ↦ q.1.1.1.1.2.2) encQ2 encL :=
    (hIn_rW.comp hQ2_p).of_enc_eq fun _ ↦ rfl
  have hQ2_k : ComputableInPolyTime (fun q : TQ2 ↦ q.1.1.1.2.1) encQ2 encUnary :=
    (hIn_k.comp hQ2_p).of_enc_eq fun _ ↦ rfl
  have hcompat : ComputableInPolyTime
      (fun q : TQ2 ↦ cwProfCompat q.1.1.1.1.1.1.1 q.1.1.1.1.2.1.1 q.1.1.1.1.2.1.2
        q.1.1.1.2.1 q.1.2 q.2) encQ2 encBool :=
    (computableInPolyTime_cwProfCompat.comp
      (((hQ2_G.prod hQ2_R2).prod hQ2_k).prod (hQ2_pL.prod hQ2_pR))).of_enc_eq fun _ ↦ rfl
  have hcomb : ComputableInPolyTime
      (fun q : TQ2 ↦ cwCombineProf q.1.1.1.1.1.1.1 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2
        q.1.1.1.1.2.1.1 q.1.1.1.1.2.1.2 q.1.1.1.1.2.2 q.1.1.1.2.1 q.1.2 q.2)
      encQ2 encCwProfile :=
    (computableInPolyTime_cwCombineProf.comp
      ((hQ2_GVW.prod (hQ2_R2.prod (hQ2_rW.prod hQ2_k))).prod
        (hQ2_pL.prod hQ2_pR))).of_enc_eq fun _ ↦ rfl
  have hfilt : ComputableInPolyTime
      (fun q : TQ1 ↦ q.1.2.2.filter fun pR ↦ cwProfCompat q.1.1.1.1.1.1 q.1.1.1.2.1.1
        q.1.1.1.2.1.2 q.1.1.2.1 q.2 pR) encQ1 encLT :=
    (ComputableInPolyTime.filterWithInput
      (test := fun q pR ↦ cwProfCompat q.1.1.1.1.1.1 q.1.1.1.2.1.1
        q.1.1.1.2.1.2 q.1.1.2.1 q.2 pR) hQ1_tR hcompat).of_enc_eq fun _ ↦ rfl
  have hmapped : ComputableInPolyTime
      (fun q : TQ1 ↦
        (q.1.2.2.filter fun pR ↦ cwProfCompat q.1.1.1.1.1.1 q.1.1.1.2.1.1
          q.1.1.1.2.1.2 q.1.1.2.1 q.2 pR).map fun pR ↦
          cwCombineProf q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2.1.1
            q.1.1.1.2.1.2 q.1.1.1.2.2 q.1.1.2.1 q.2 pR) encQ1 encLT :=
    (ComputableInPolyTime.mapWithInput
      (f := fun q pR ↦ cwCombineProf q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2.1.1
        q.1.1.1.2.1.2 q.1.1.1.2.2 q.1.1.2.1 q.2 pR) hfilt hcomb).of_enc_eq fun _ ↦ rfl
  have hraw : ComputableInPolyTime
      (fun p : TIn ↦ p.2.1.flatMap fun pL ↦
        (p.2.2.filter fun pR ↦ cwProfCompat p.1.1.1.1.1 p.1.1.2.1.1 p.1.1.2.1.2 p.1.2.1 pL pR).map
          fun pR ↦ cwCombineProf p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2.1.1 p.1.1.2.1.2
            p.1.1.2.2 p.1.2.1 pL pR) encIn encLT :=
    (ComputableInPolyTime.flatMapWithInput
      (f := fun p pL ↦
        (p.2.2.filter fun pR ↦ cwProfCompat p.1.1.1.1.1 p.1.1.2.1.1 p.1.1.2.1.2 p.1.2.1 pL pR).map
          fun pR ↦ cwCombineProf p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2.1.1 p.1.1.2.1.2
            p.1.1.2.2 p.1.2.1 pL pR) hIn_tL hmapped).of_enc_eq fun _ ↦ rfl
  unfold cwJoinTablesWithReps
  exact (computableInPolyTime_cwDedupTake.comp (hIn_P.prod hraw)).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_cwJoinTables :
    ComputableInPolyTime
      (fun p : (((MixedGraphInstance × List ℕ) × (List ℕ × (List ℕ × List ℕ))) × (ℕ × ℕ)) ×
          (List CwProfile × List CwProfile) ↦
        cwJoinTables p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2.1 p.1.2.2
          p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair encMixedGraphInstance (encList encNat))
        (encPair (encList encNat) (encPair (encList encNat) (encList encNat))))
        (encPair encUnary encUnary))
        (encPair (encList encCwProfile) (encList encCwProfile)))
      (encList encCwProfile) := by
  let encL := encList encNat
  let encGV := encPair encMixedGraphInstance encL
  let encW2 := encPair encL encL
  let encW3 := encPair encL encW2
  let encGVW3 := encPair encGV encW3
  let encU2 := encPair encUnary encUnary
  let encA := encPair encGVW3 encU2
  let encLT := encList encCwProfile
  let encT := encPair encLT encLT
  let encIn := encPair encA encT
  let TIn := (((MixedGraphInstance × List ℕ) × (List ℕ × (List ℕ × List ℕ))) × (ℕ × ℕ)) ×
    (List CwProfile × List CwProfile)
  have hIn_A : ComputableInPolyTime (fun p : TIn ↦ p.1) encIn encA :=
    ComputableInPolyTime.fst encA encT
  have hIn_T : ComputableInPolyTime (fun p : TIn ↦ p.2) encIn encT :=
    ComputableInPolyTime.snd encA encT
  have hIn_GVW3 : ComputableInPolyTime (fun p : TIn ↦ p.1.1) encIn encGVW3 :=
    ((ComputableInPolyTime.fst encGVW3 encU2).comp hIn_A).of_enc_eq fun _ ↦ rfl
  have hIn_kP : ComputableInPolyTime (fun p : TIn ↦ p.1.2) encIn encU2 :=
    ((ComputableInPolyTime.snd encGVW3 encU2).comp hIn_A).of_enc_eq fun _ ↦ rfl
  have hIn_GV : ComputableInPolyTime (fun p : TIn ↦ p.1.1.1) encIn encGV :=
    ((ComputableInPolyTime.fst encGV encW3).comp hIn_GVW3).of_enc_eq fun _ ↦ rfl
  have hIn_W3 : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2) encIn encW3 :=
    ((ComputableInPolyTime.snd encGV encW3).comp hIn_GVW3).of_enc_eq fun _ ↦ rfl
  have hIn_W : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2.1) encIn encL :=
    ((ComputableInPolyTime.fst encL encW2).comp hIn_W3).of_enc_eq fun _ ↦ rfl
  have hIn_WlWr : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2.2) encIn encW2 :=
    ((ComputableInPolyTime.snd encL encW2).comp hIn_W3).of_enc_eq fun _ ↦ rfl
  have hIn_Wl : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2.2.1) encIn encL :=
    ((ComputableInPolyTime.fst encL encL).comp hIn_WlWr).of_enc_eq fun _ ↦ rfl
  have hIn_Wr : ComputableInPolyTime (fun p : TIn ↦ p.1.1.2.2.2) encIn encL :=
    ((ComputableInPolyTime.snd encL encL).comp hIn_WlWr).of_enc_eq fun _ ↦ rfl
  have hrL : ComputableInPolyTime
      (fun p : TIn ↦ cwExtReps p.1.1.1.1 p.1.1.1.2 p.1.1.2.2.1) encIn encL :=
    (computableInPolyTime_cwExtReps.comp (hIn_GV.prod hIn_Wl)).of_enc_eq fun _ ↦ rfl
  have hrR : ComputableInPolyTime
      (fun p : TIn ↦ cwExtReps p.1.1.1.1 p.1.1.1.2 p.1.1.2.2.2) encIn encL :=
    (computableInPolyTime_cwExtReps.comp (hIn_GV.prod hIn_Wr)).of_enc_eq fun _ ↦ rfl
  have hrW : ComputableInPolyTime
      (fun p : TIn ↦ cwExtReps p.1.1.1.1 p.1.1.1.2 p.1.1.2.1) encIn encL :=
    (computableInPolyTime_cwExtReps.comp (hIn_GV.prod hIn_W)).of_enc_eq fun _ ↦ rfl
  exact (computableInPolyTime_cwJoinTablesWithReps.comp
    ((((hIn_GV.prod hIn_W).prod ((hrL.prod hrR).prod hrW)).prod hIn_kP).prod hIn_T)).of_enc_eq
    fun _ ↦ rfl

/-- Polynomial-time computability of `cwColorDP` (with unary `k, P`). -/
theorem computableInPolyTime_cwColorDP :
    ComputableInPolyTime
      (fun p : CwDPPar ↦ cwColorDP p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      encCwDPPar encBool := by
  let encL := encList encNat
  let encGV := encPair encMixedGraphInstance encL
  let encU2 := encPair encUnary encUnary
  let encPar1 := encPair encGV encU2
  let encNodes := encList encCwNode
  let encTbl := encList (encList encCwProfile)
  have hP_1 : ComputableInPolyTime (fun p : CwDPPar ↦ p.1) encCwDPPar encPar1 :=
    ComputableInPolyTime.fst encPar1 encNodes
  have hP_nodes : ComputableInPolyTime (fun p : CwDPPar ↦ p.2) encCwDPPar encNodes :=
    ComputableInPolyTime.snd encPar1 encNodes
  have hP_GV : ComputableInPolyTime (fun p : CwDPPar ↦ p.1.1) encCwDPPar encGV :=
    ((ComputableInPolyTime.fst encGV encU2).comp hP_1).of_enc_eq fun _ ↦ rfl
  have hP_kP : ComputableInPolyTime (fun p : CwDPPar ↦ p.1.2) encCwDPPar encU2 :=
    ((ComputableInPolyTime.snd encGV encU2).comp hP_1).of_enc_eq fun _ ↦ rfl
  have hP_V : ComputableInPolyTime (fun p : CwDPPar ↦ p.1.1.2) encCwDPPar encL :=
    ((ComputableInPolyTime.snd encMixedGraphInstance encL).comp hP_GV).of_enc_eq fun _ ↦ rfl
  let encStep := encPair (encPair encCwDPPar encTbl) encUnary
  let TStep := (CwDPPar × List (List CwProfile)) × ℕ
  have hS_1 : ComputableInPolyTime (fun s : TStep ↦ s.1) encStep (encPair encCwDPPar encTbl) :=
    ComputableInPolyTime.fst (encPair encCwDPPar encTbl) encUnary
  have hS_t : ComputableInPolyTime (fun s : TStep ↦ s.2) encStep encUnary :=
    ComputableInPolyTime.snd (encPair encCwDPPar encTbl) encUnary
  have hS_par : ComputableInPolyTime (fun s : TStep ↦ s.1.1) encStep encCwDPPar :=
    ((ComputableInPolyTime.fst encCwDPPar encTbl).comp hS_1).of_enc_eq fun _ ↦ rfl
  have hS_rev : ComputableInPolyTime (fun s : TStep ↦ s.1.2) encStep encTbl :=
    ((ComputableInPolyTime.snd encCwDPPar encTbl).comp hS_1).of_enc_eq fun _ ↦ rfl
  have hS_nodes : ComputableInPolyTime (fun s : TStep ↦ s.1.1.2) encStep encNodes :=
    (hP_nodes.comp hS_par).of_enc_eq fun _ ↦ rfl
  have hS_GV : ComputableInPolyTime (fun s : TStep ↦ s.1.1.1.1) encStep encGV :=
    (hP_GV.comp hS_par).of_enc_eq fun _ ↦ rfl
  have hS_kP : ComputableInPolyTime (fun s : TStep ↦ s.1.1.1.2) encStep encU2 :=
    (hP_kP.comp hS_par).of_enc_eq fun _ ↦ rfl
  have hstep : ComputableInPolyTime
      (fun s : TStep ↦ cwDPStep s.1.1 s.1.2 s.2) encStep encTbl := by
    have hn : ComputableInPolyTime (fun s : TStep ↦ s.1.1.2.length) encStep encUnary :=
      ((ComputableInPolyTime.length_list encCwNode).comp hS_nodes).of_enc_eq fun _ ↦ rfl
    have hn1 : ComputableInPolyTime (fun s : TStep ↦ s.1.1.2.length - 1) encStep encUnary :=
      (ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.const 1)).of_enc_eq fun _ ↦ rfl
    have hidx : ComputableInPolyTime (fun s : TStep ↦ s.1.1.2.length - 1 - s.2) encStep encUnary :=
      (ComputableInPolyTime.unary_sub' hn1 hS_t).of_enc_eq fun _ ↦ rfl
    have hnd : ComputableInPolyTime
        (fun s : TStep ↦ s.1.1.2.getD (s.1.1.2.length - 1 - s.2) ([], (0, 0))) encStep encCwNode :=
      (ComputableInPolyTime.listGetDWithInput hS_nodes hidx ([], (0, 0))).of_enc_eq fun _ ↦ rfl
    have hW : ComputableInPolyTime
        (fun s : TStep ↦ (s.1.1.2.getD (s.1.1.2.length - 1 - s.2) ([], (0, 0))).1) encStep encL :=
      ((ComputableInPolyTime.fst encL encU2).comp hnd).of_enc_eq fun _ ↦ rfl
    have hlr : ComputableInPolyTime
        (fun s : TStep ↦ (s.1.1.2.getD (s.1.1.2.length - 1 - s.2) ([], (0, 0))).2)
        encStep encU2 :=
      ((ComputableInPolyTime.snd encL encU2).comp hnd).of_enc_eq fun _ ↦ rfl
    have hl : ComputableInPolyTime
        (fun s : TStep ↦ (s.1.1.2.getD (s.1.1.2.length - 1 - s.2) ([], (0, 0))).2.1)
        encStep encUnary :=
      ((ComputableInPolyTime.fst encUnary encUnary).comp hlr).of_enc_eq fun _ ↦ rfl
    have hr : ComputableInPolyTime
        (fun s : TStep ↦ (s.1.1.2.getD (s.1.1.2.length - 1 - s.2) ([], (0, 0))).2.2)
        encStep encUnary :=
      ((ComputableInPolyTime.snd encUnary encUnary).comp hlr).of_enc_eq fun _ ↦ rfl
    have hWl : ComputableInPolyTime
        (fun s : TStep ↦ (s.1.1.2.getD
          ((s.1.1.2.getD (s.1.1.2.length - 1 - s.2) ([], (0, 0))).2.1) ([], (0, 0))).1)
        encStep encL :=
      ((ComputableInPolyTime.fst encL encU2).comp
        ((ComputableInPolyTime.listGetDWithInput hS_nodes hl ([], (0, 0))).of_enc_eq
          fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl
    have hWr : ComputableInPolyTime
        (fun s : TStep ↦ (s.1.1.2.getD
          ((s.1.1.2.getD (s.1.1.2.length - 1 - s.2) ([], (0, 0))).2.2) ([], (0, 0))).1)
        encStep encL :=
      ((ComputableInPolyTime.fst encL encU2).comp
        ((ComputableInPolyTime.listGetDWithInput hS_nodes hr ([], (0, 0))).of_enc_eq
          fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl
    have htL : ComputableInPolyTime
        (fun s : TStep ↦ s.1.2.getD
          (s.1.1.2.length - 1 - (s.1.1.2.getD (s.1.1.2.length - 1 - s.2) ([], (0, 0))).2.1) [])
        encStep (encList encCwProfile) :=
      (ComputableInPolyTime.listGetDWithInput hS_rev
        ((ComputableInPolyTime.unary_sub' hn1 hl).of_enc_eq fun _ ↦ rfl)
        ([] : List CwProfile)).of_enc_eq fun _ ↦ rfl
    have htR : ComputableInPolyTime
        (fun s : TStep ↦ s.1.2.getD
          (s.1.1.2.length - 1 - (s.1.1.2.getD (s.1.1.2.length - 1 - s.2) ([], (0, 0))).2.2) [])
        encStep (encList encCwProfile) :=
      (ComputableInPolyTime.listGetDWithInput hS_rev
        ((ComputableInPolyTime.unary_sub' hn1 hr).of_enc_eq fun _ ↦ rfl)
        ([] : List CwProfile)).of_enc_eq fun _ ↦ rfl
    have hleaf : ComputableInPolyTime
        (fun s : TStep ↦ decide ((s.1.1.2.getD (s.1.1.2.length - 1 - s.2) ([], (0, 0))).1.length ≤
          1)) encStep encBool :=
      (ComputableInPolyTime.unary_le'
        (((ComputableInPolyTime.length_list encNat).comp hW).of_enc_eq fun _ ↦ rfl)
        (ComputableInPolyTime.const 1)).of_enc_eq fun _ ↦ rfl
    have htabLeaf : ComputableInPolyTime
        (fun s : TStep ↦ cwLeafProfs s.1.1.1.2.1 s.1.1.1.2.2) encStep (encList encCwProfile) :=
      (computableInPolyTime_cwLeafProfs.comp hS_kP).of_enc_eq fun _ ↦ rfl
    have htabJoin : ComputableInPolyTime
        (fun s : TStep ↦
          let nd := s.1.1.2.getD (s.1.1.2.length - 1 - s.2) ([], (0, 0))
          cwJoinTables s.1.1.1.1.1 s.1.1.1.1.2 nd.1
            (s.1.1.2.getD nd.2.1 ([], (0, 0))).1 (s.1.1.2.getD nd.2.2 ([], (0, 0))).1
            s.1.1.1.2.1 s.1.1.1.2.2
            (s.1.2.getD (s.1.1.2.length - 1 - nd.2.1) [])
            (s.1.2.getD (s.1.1.2.length - 1 - nd.2.2) []))
        encStep (encList encCwProfile) :=
      (computableInPolyTime_cwJoinTables.comp
        (((hS_GV.prod (hW.prod (hWl.prod hWr))).prod hS_kP).prod (htL.prod htR))).of_enc_eq
        fun _ ↦ rfl
    have htab := (ComputableInPolyTime.ite' hleaf htabLeaf htabJoin).of_enc_eq fun _ ↦ rfl
    exact (ComputableInPolyTime.listAppend' hS_rev
      (htab.cons' (ComputableInPolyTime.const []))).of_enc_eq fun _ ↦ rfl
  have hfold : ComputableInPolyTime
      (fun p : CwDPPar ↦ (List.range p.2.length).foldl (cwDPStep p) [])
      encCwDPPar encTbl := by
    refine ComputableInPolyTime.foldlWith (encIn := encCwDPPar)
      (par := id) (list := fun p : CwDPPar ↦ List.range p.2.length)
      (init := fun _ ↦ ([] : List (List CwProfile))) (step := cwDPStep)
      ComputableInPolyTime.id'
      ((ComputableInPolyTime.range.comp
        (((ComputableInPolyTime.length_list encCwNode).comp hP_nodes).of_enc_eq
          fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl)
      (ComputableInPolyTime.const []) hstep
      (B := fun p ↦ 128 * ((encCwDPPar p).length + 1) ^ 4)
      (PolyBounded.of_forall_le 128 4 fun _ ↦ le_rfl)
      (fun p i hi ↦ ?_)
    have hi' : i ≤ p.2.length := by simpa using hi
    rw [List.take_range, Nat.min_eq_left hi']
    set L := (encCwDPPar p).length
    have hk_le : p.1.2.1 ≤ L := by
      have : p.1.2.1 = (encUnary p.1.2.1).length := by simp [encUnary_apply]
      rw [this]; simp only [L, encCwDPPar, length_encPair]; omega
    have hP_le : p.1.2.2 ≤ L := by
      have : p.1.2.2 = (encUnary p.1.2.2).length := by simp [encUnary_apply]
      rw [this]; simp only [L, encCwDPPar, length_encPair]; omega
    have hnodes_enc : (encList encCwNode p.2).length ≤ L := by
      simp only [L, encCwDPPar, length_encPair]; omega
    have hnodes_len : p.2.length ≤ L := (length_le_length_encList encCwNode p.2).trans hnodes_enc
    have hnode_W_le : ∀ nd ∈ p.2, nd.1.length ≤ L := fun nd hnd ↦ by
      have h1 := (mnd_encList_mem_le encCwNode hnd).trans hnodes_enc
      have h2 : (encList encNat nd.1).length ≤ (encCwNode nd).length := by
        rw [length_encCwNode]; omega
      exact (length_le_length_encList encNat nd.1).trans (h2.trans h1)
    set tbl := (List.range i).foldl (cwDPStep p) []
    obtain ⟨hl, hall⟩ := cwDPStep_foldl_bounds p hP_le hnode_W_le i hi'
    have hprof_enc : ∀ prof : CwProfile, prof.length ≤ L + 1 → (∀ m ∈ prof, m.length = p.1.2.1) →
        (encCwProfile prof).length ≤ (L + 1) * (2 * (4 * L) + 2) := fun prof hpl hml ↦ by
      refine (mnd_encList_le_of_mem_le (encList encBool) (4 * L) prof fun m hm ↦ ?_).trans
        (Nat.mul_le_mul_right _ hpl)
      have hb := mnd_encList_le_of_mem_le encBool 1 m fun b _ ↦ by simp [encBool_apply]
      have hml' := hml m hm
      omega
    have htab_enc : ∀ tab ∈ tbl, (encList encCwProfile tab).length ≤
        L * (2 * ((L + 1) * (8 * L + 2)) + 2) := fun tab htab ↦ by
      obtain ⟨htl, htp⟩ := hall tab htab
      refine (mnd_encList_le_of_mem_le encCwProfile ((L + 1) * (8 * L + 2)) tab
        fun prof hp ↦ ?_).trans (Nat.mul_le_mul_right _ htl)
      have h := hprof_enc prof (htp prof hp).1 (htp prof hp).2
      have h8 : 2 * (4 * L) + 2 = 8 * L + 2 := by ring
      rw [h8] at h; exact h
    have htbl_enc : (encTbl tbl).length ≤
        L * (2 * (L * (2 * ((L + 1) * (8 * L + 2)) + 2)) + 2) :=
      (mnd_encList_le_of_mem_le (encList encCwProfile) _ tbl htab_enc).trans
        (Nat.mul_le_mul_right _ (hl.le.trans (hi'.trans hnodes_len)))
    have hpoly : L * (2 * (L * (2 * ((L + 1) * (8 * L + 2)) + 2)) + 2) ≤ 128 * (L + 1) ^ 4 := by
      have hdiff : L * (2 * (L * (2 * ((L + 1) * (8 * L + 2)) + 2)) + 2) +
          (96 * L ^ 4 + 472 * L ^ 3 + 756 * L ^ 2 + 510 * L + 128) = 128 * (L + 1) ^ 4 := by ring
      omega
    exact htbl_enc.trans hpoly
  have hlen_nodes : ComputableInPolyTime (fun p : CwDPPar ↦ p.2.length) encCwDPPar encUnary :=
    ((ComputableInPolyTime.length_list encCwNode).comp hP_nodes).of_enc_eq fun _ ↦ rfl
  have hroot : ComputableInPolyTime
      (fun p : CwDPPar ↦ ((List.range p.2.length).foldl (cwDPStep p) []).getD (p.2.length - 1) [])
      encCwDPPar (encList encCwProfile) :=
    (ComputableInPolyTime.listGetDWithInput hfold
      ((ComputableInPolyTime.unary_sub' hlen_nodes (ComputableInPolyTime.const 1)).of_enc_eq
        fun _ ↦ rfl) ([] : List CwProfile)).of_enc_eq fun _ ↦ rfl
  have hV_empty : ComputableInPolyTime (fun p : CwDPPar ↦ p.1.1.2.isEmpty) encCwDPPar encBool :=
    ((ComputableInPolyTime.listIsEmpty' encNat).comp hP_V).of_enc_eq fun _ ↦ rfl
  have hroot_ne : ComputableInPolyTime
      (fun p : CwDPPar ↦
        !(((List.range p.2.length).foldl (cwDPStep p) []).getD (p.2.length - 1) []).isEmpty)
      encCwDPPar encBool :=
    (ComputableInPolyTime.bool_not.comp
      (((ComputableInPolyTime.listIsEmpty' encCwProfile).comp hroot).of_enc_eq
        fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.ite' hV_empty (ComputableInPolyTime.const true) hroot_ne).of_enc_eq
    fun _ ↦ rfl

end Papers.arxiv_2604_15274
