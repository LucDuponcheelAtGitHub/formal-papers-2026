module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xuandi Ren, Shaoxuan
   Tang, "Strong Inapproximability for a Promise Rank Problem", arXiv:2605.11545,
   https://arxiv.org/abs/2605.11545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
public import Papers.arxiv_2605_11545.MomentMatrix
public import Papers.arxiv_2605_11545.QuadEqHardness
public import Papers.arxiv_2605_11545.SubsetEnum

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Pseudo-Moment Reduction Over Any Finite Field (Theorem 4.2)

This module connects the algebraic pseudo-moment subspace of `MomentMatrix.lean` and the NP-hardness
of Boolean `QuadEq` (`QuadEqHardness.lean`) to explicit computable `MatrixSubspaceInstance K`
reductions over any finite field `K`:

* `Papers.arxiv_2605_11545.normalizeQuadSystem`: polynomial-time variable reindexing into
  `0, ..., n - 1` with `n ≤ |enc F|`.
* `Papers.arxiv_2605_11545.buildMomentInstance`: explicit sparse `MatrixSubspaceInstance K`
  realizing `momentSubspace` zero-padded to dimension `max 32 |V_{n, d}|`.
* `Papers.arxiv_2605_11545.buildMomentInstance_completeness`,
  `Papers.arxiv_2605_11545.buildMomentInstance_soundness`: exact completeness (`minRank = 1`) and
  soundness (`minRank > d`) matching Theorem 4.2.
* `Papers.arxiv_2605_11545.computableInPolyTime_buildMomentInstance`: polynomial-time certificate
  in `(F, d, B)` with `d, B` in unary.
* `Papers.arxiv_2605_11545.momentReduction_polyTime` and
  `Papers.arxiv_2605_11545.momentReduction_computableInO`: constant-`d` polynomial-time reduction
  and general `2 ^ O(d log M)` timed reduction (Theorem 4.2).
-/

public section

namespace Papers.arxiv_2605_11545

open Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Variable normalization for `BoolQuadSystem K` -/

/-- All variable occurrences in a `BoolQuadSystem K`. -/
@[expose] def quadVars {K : Type*} (F : BoolQuadSystem K) : List ℕ :=
  F.flatMap SquarefreeQuadPoly.vars

/-- Number of variable occurrences (upper bound on normalized variable indices). -/
@[expose] def normalizeQuadVarCount {K : Type*} (F : BoolQuadSystem K) : ℕ :=
  (quadVars F).length

/-- Reindex the variables of a `SquarefreeQuadPoly K` via `listIdx vs`. -/
@[expose] def reidxQuadPoly {K : Type*} (vs : List ℕ) (f : SquarefreeQuadPoly K) :
    SquarefreeQuadPoly K where
  constCoeff := f.constCoeff
  linTerms := f.linTerms.map fun p => (listIdx vs p.1, p.2)
  quadTerms := f.quadTerms.map fun t => (listIdx vs t.1, listIdx vs t.2.1, t.2.2)

/-- Normalize all variable indices of `F` into `{0, ..., normalizeQuadVarCount F - 1}`. -/
@[expose] def normalizeQuadSystem {K : Type*} (F : BoolQuadSystem K) : BoolQuadSystem K :=
  F.map (reidxQuadPoly (quadVars F))

/-- Boolean check whether every polynomial in `F` is squarefree (`t.1 ≠ t.2.1`). -/
@[expose] def isSquarefreeSystemB {K : Type*} (F : BoolQuadSystem K) : Bool :=
  F.all fun f => f.quadTerms.all fun t => !(t.1 == t.2.1)

theorem isSquarefreeSystemB_eq_true_iff {K : Type*} {F : BoolQuadSystem K} :
    isSquarefreeSystemB F = true ↔ ∀ f ∈ F, f.IsSquarefree := by
  simp only [isSquarefreeSystemB, List.all_eq_true, SquarefreeQuadPoly.isSquarefree_iff,
    Bool.not_eq_true', beq_eq_false_iff_ne]

theorem normalizeQuadSystem_vars_lt {K : Type*} (F : BoolQuadSystem K) :
    ∀ f ∈ normalizeQuadSystem F, ∀ v ∈ f.vars, v < normalizeQuadVarCount F := by
  intro f' hf' v hv
  rcases List.mem_map.1 hf' with ⟨f, hf, rfl⟩
  simp only [reidxQuadPoly, SquarefreeQuadPoly.vars_eq_append, List.mem_append, List.mem_map,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ⟨⟨u, c⟩, hu, rfl⟩ | ⟨⟨u, w, c⟩, ht, hvw⟩
  · rcases hu with ⟨p, hp, hpeq⟩
    have h1 : u = listIdx (quadVars F) p.1 := (Prod.mk.inj hpeq).1.symm
    rw [h1]
    exact listIdx_lt (List.mem_flatMap.2 ⟨f, hf,
      List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩)⟩)
  · rcases ht with ⟨t, htm, hteq⟩
    have h1 : u = listIdx (quadVars F) t.1 := (Prod.mk.inj hteq).1.symm
    have h2 : w = listIdx (quadVars F) t.2.1 := (Prod.mk.inj (Prod.mk.inj hteq).2).1.symm
    rcases hvw with rfl | rfl
    · rw [h1]
      exact listIdx_lt (List.mem_flatMap.2 ⟨f, hf,
        List.mem_append_right _ (List.mem_flatMap.2 ⟨t, htm, by simp⟩)⟩)
    · rw [h2]
      exact listIdx_lt (List.mem_flatMap.2 ⟨f, hf,
        List.mem_append_right _ (List.mem_flatMap.2 ⟨t, htm, by simp⟩)⟩)

private theorem reidxQuadPoly_eval {K : Type*} [Semiring K] (vs : List ℕ)
    (f : SquarefreeQuadPoly K) (a : ℕ → K) :
    (reidxQuadPoly vs f).eval a = f.eval (fun v => a (listIdx vs v)) := by
  simp only [SquarefreeQuadPoly.eval_eq_sum, reidxQuadPoly, List.map_map]
  rfl

theorem normalizeQuadSystem_holds_iff {K : Type*} [Semiring K] (F : BoolQuadSystem K) :
    (∃ a : ℕ → K, (normalizeQuadSystem F).Holds a) ↔ (∃ a : ℕ → K, F.Holds a) := by
  constructor
  · rintro ⟨a, haBool, haEq⟩
    refine ⟨fun v => a (listIdx (quadVars F) v), fun v => haBool _, fun f hf => ?_⟩
    have h := haEq (reidxQuadPoly (quadVars F) f) (List.mem_map.2 ⟨f, hf, rfl⟩)
    rwa [reidxQuadPoly_eval] at h
  · rintro ⟨a, haBool, haEq⟩
    let a' : ℕ → K := fun i => a ((quadVars F).getD i 0)
    refine ⟨a', fun i => haBool _, fun f' hf' => ?_⟩
    rcases List.mem_map.1 hf' with ⟨f, hf, rfl⟩
    rw [reidxQuadPoly_eval]
    have hlin : (f.linTerms.map fun p => p.2 * a' (listIdx (quadVars F) p.1)) =
        f.linTerms.map fun p => p.2 * a p.1 := by
      refine List.map_congr_left fun p hp => ?_
      have hmem : p.1 ∈ quadVars F := List.mem_flatMap.2 ⟨f, hf,
        List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩)⟩
      dsimp only [a']
      rw [getD_listIdx hmem]
    have hquad : (f.quadTerms.map fun t =>
        t.2.2 * a' (listIdx (quadVars F) t.1) * a' (listIdx (quadVars F) t.2.1)) =
        f.quadTerms.map fun t => t.2.2 * a t.1 * a t.2.1 := by
      refine List.map_congr_left fun t ht => ?_
      have hmem1 : t.1 ∈ quadVars F := List.mem_flatMap.2 ⟨f, hf,
        List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩)⟩
      have hmem2 : t.2.1 ∈ quadVars F := List.mem_flatMap.2 ⟨f, hf,
        List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩)⟩
      dsimp only [a']
      rw [getD_listIdx hmem1, getD_listIdx hmem2]
    simpa [SquarefreeQuadPoly.eval_eq_sum, hlin, hquad] using haEq f hf

theorem normalizeQuadVarCount_le_enc {K : Type} [Fintype K] (F : BoolQuadSystem K) :
    normalizeQuadVarCount F ≤ (encBoolQuadSystem (encFinField K) F).length := by
  let encK := encFinField K
  have hpoly : ∀ f : SquarefreeQuadPoly K,
      f.vars.length ≤ (encSquarefreeQuadPoly encK f).length := by
    intro f
    have hlin : f.linTerms.length ≤ (encList (encPair encNat encK) f.linTerms).length :=
      length_le_length_encList _ _
    have hquad : 2 * f.quadTerms.length ≤
        (encList (encPair encNat (encPair encNat encK)) f.quadTerms).length := by
      induction f.quadTerms with
      | nil => simp
      | cons t ts ih =>
        rw [length_encList, List.map_cons, List.sum_cons, ← length_encList, List.length_cons]
        have hlen : 1 ≤ (encPair encNat (encPair encNat encK) t).length := by
          rw [length_encPair]; omega
        omega
    have hvars : f.vars.length = f.linTerms.length + 2 * f.quadTerms.length := by
      simp only [SquarefreeQuadPoly.vars_eq_append, List.length_append, List.length_map]
      congr 1
      induction f.quadTerms with
      | nil => simp
      | cons t ts ih => simp [List.flatMap_cons, ih]; omega
    rw [hvars]
    change f.linTerms.length + 2 * f.quadTerms.length ≤
      (encPair encK (encPair (encList (encPair encNat encK))
        (encList (encPair encNat (encPair encNat encK))))
        (f.constCoeff, (f.linTerms, f.quadTerms))).length
    simp only [length_encPair]
    omega
  dsimp only [normalizeQuadVarCount, quadVars]
  rw [encBoolQuadSystem_eq_encList]
  induction F with
  | nil => simp
  | cons f fs ih =>
    rw [List.flatMap_cons, List.length_append, length_encList, List.map_cons, List.sum_cons,
      ← length_encList]
    have hf := hpoly f
    dsimp only [encK] at hf
    omega

/-! ### 2. Polynomial-time computability of normalization and squarefreeness -/

private theorem computableInPolyTime_quadPolyVars (K : Type) [Fintype K] :
    ComputableInPolyTime (SquarefreeQuadPoly.vars (K := K))
      (encSquarefreeQuadPoly (encFinField K)) (encList encNat) := by
  let encK := encFinField K
  let encP := encSquarefreeQuadPoly encK
  let encLT := encList (encPair encNat encK)
  let encQT := encList (encPair encNat (encPair encNat encK))
  have hbody : ComputableInPolyTime
      (fun f : SquarefreeQuadPoly K => (f.constCoeff, (f.linTerms, f.quadTerms)))
      encP (encPair encK (encPair encLT encQT)) :=
    (ComputableInPolyTime.id' (encIn := encP)).of_enc_eq fun _ => rfl
  have hlt := (ComputableInPolyTime.fst encLT encQT).comp
    ((ComputableInPolyTime.snd encK (encPair encLT encQT)).comp hbody)
  have hqt := (ComputableInPolyTime.snd encLT encQT).comp
    ((ComputableInPolyTime.snd encK (encPair encLT encQT)).comp hbody)
  have h1 : ComputableInPolyTime (fun f : SquarefreeQuadPoly K => f.linTerms.map Prod.fst)
      encP (encList encNat) :=
    ComputableInPolyTime.mapWithInput hlt
      ((ComputableInPolyTime.fst encNat encK).comp
        (ComputableInPolyTime.snd encP (encPair encNat encK)))
  have h2 : ComputableInPolyTime
      (fun f : SquarefreeQuadPoly K => f.quadTerms.flatMap fun t => [t.1, t.2.1])
      encP (encList encNat) := by
    have ht1 : ComputableInPolyTime (fun q : SquarefreeQuadPoly K × (ℕ × ℕ × K) => q.2.1)
        (encPair encP (encPair encNat (encPair encNat encK))) encNat :=
      (ComputableInPolyTime.fst encNat (encPair encNat encK)).comp (ComputableInPolyTime.snd _ _)
    have ht2 : ComputableInPolyTime (fun q : SquarefreeQuadPoly K × (ℕ × ℕ × K) => q.2.2.1)
        (encPair encP (encPair encNat (encPair encNat encK))) encNat :=
      (ComputableInPolyTime.fst encNat encK).comp
        ((ComputableInPolyTime.snd encNat (encPair encNat encK)).comp
          (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.flatMapWithInput hqt
      (ComputableInPolyTime.cons' ht1 (ComputableInPolyTime.cons' ht2 (.const [])))
  exact (ComputableInPolyTime.listAppend encNat).comp (h1.prod h2)

theorem computableInPolyTime_quadVars (K : Type) [Fintype K] :
    ComputableInPolyTime (quadVars (K := K))
      (encBoolQuadSystem (encFinField K)) (encList encNat) :=
  ComputableInPolyTime.flatMapWithInput .id'
    ((computableInPolyTime_quadPolyVars K).comp (ComputableInPolyTime.snd _ _))

theorem computableInPolyTime_normalizeQuadVarCount (K : Type) [Fintype K] :
    ComputableInPolyTime (normalizeQuadVarCount (K := K))
      (encBoolQuadSystem (encFinField K)) encUnary :=
  (ComputableInPolyTime.length encNat).comp (computableInPolyTime_quadVars K)

theorem computableInPolyTime_isSquarefreeSystemB (K : Type) [Fintype K] :
    ComputableInPolyTime (isSquarefreeSystemB (K := K))
      (encBoolQuadSystem (encFinField K)) encBool := by
  let encK := encFinField K
  let encP := encSquarefreeQuadPoly encK
  let encLT := encList (encPair encNat encK)
  let encQT := encList (encPair encNat (encPair encNat encK))
  have hbody : ComputableInPolyTime
      (fun f : SquarefreeQuadPoly K => (f.constCoeff, (f.linTerms, f.quadTerms)))
      encP (encPair encK (encPair encLT encQT)) :=
    (ComputableInPolyTime.id' (encIn := encP)).of_enc_eq fun _ => rfl
  have hqt := (ComputableInPolyTime.snd encLT encQT).comp
    ((ComputableInPolyTime.snd encK (encPair encLT encQT)).comp hbody)
  have hneq : ComputableInPolyTime
      (fun p : Unit × (ℕ × ℕ × K) => !(p.2.1 == p.2.2.1))
      (encPair encUnit (encPair encNat (encPair encNat encK))) encBool := by
    have h1 := (ComputableInPolyTime.fst encNat (encPair encNat encK)).comp
      (ComputableInPolyTime.snd encUnit _)
    have h2 := (ComputableInPolyTime.fst encNat encK).comp
      ((ComputableInPolyTime.snd encNat (encPair encNat encK)).comp
        (ComputableInPolyTime.snd encUnit _))
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq h1 h2)
  have hpoly : ComputableInPolyTime
      (fun f : SquarefreeQuadPoly K => f.quadTerms.all fun t => !(t.1 == t.2.1)) encP encBool :=
    ComputableInPolyTime.allWith hneq (.const ()) hqt
  exact ComputableInPolyTime.allWith (hpoly.comp (ComputableInPolyTime.snd encUnit encP))
    (.const ()) .id'

/-- Unary-encoded normalized `SquarefreeQuadPoly K` (used internally for fast subset indexing). -/
@[expose] def encUnaryQuadPoly {K : Type} (encK : K ↪ List Bool) :
    SquarefreeQuadPoly K ↪ List Bool :=
  let encBody := encPair encK
    (encPair (encList (encPair encUnary encK))
      (encList (encPair encUnary (encPair encUnary encK))))
  ⟨fun f => encBody (f.constCoeff, (f.linTerms, f.quadTerms)), fun f g h => by
    have hp := encBody.injective h
    exact SquarefreeQuadPoly.ext (congrArg Prod.fst hp)
      (congrArg (fun x => x.2.1) hp) (congrArg (fun x => x.2.2) hp)⟩

theorem computableInPolyTime_normalizeQuadSystem_unary (K : Type) [Fintype K] :
    ComputableInPolyTime (normalizeQuadSystem (K := K))
      (encBoolQuadSystem (encFinField K)) (encList (encUnaryQuadPoly (encFinField K))) := by
  let encK := encFinField K
  let encP := encSquarefreeQuadPoly encK
  let encPU := encUnaryQuadPoly encK
  let encLT := encList (encPair encNat encK)
  let encQT := encList (encPair encNat (encPair encNat encK))
  let encLTU := encList (encPair encUnary encK)
  let encQTU := encList (encPair encUnary (encPair encUnary encK))
  let encF := encBoolQuadSystem encK
  let encPairIn := encPair (encList encNat) encP
  have hbody : ComputableInPolyTime
      (fun q : List ℕ × SquarefreeQuadPoly K => (q.2.constCoeff, (q.2.linTerms, q.2.quadTerms)))
      encPairIn (encPair encK (encPair encLT encQT)) :=
    (ComputableInPolyTime.snd (encList encNat) encP).of_enc_eq fun _ => rfl
  have hcc := (ComputableInPolyTime.fst _ _).comp hbody
  have hlt := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hbody)
  have hqt := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hbody)
  have hreidx_lin : ComputableInPolyTime
      (fun q : List ℕ × SquarefreeQuadPoly K =>
        q.2.linTerms.map fun p => (listIdx q.1 p.1, p.2)) encPairIn encLTU := by
    have hvs := (ComputableInPolyTime.fst (encList encNat) encP).comp
      (ComputableInPolyTime.fst encPairIn (encPair encNat encK))
    have hv := (ComputableInPolyTime.fst encNat encK).comp
      (ComputableInPolyTime.snd encPairIn (encPair encNat encK))
    have hc := (ComputableInPolyTime.snd encNat encK).comp
      (ComputableInPolyTime.snd encPairIn (encPair encNat encK))
    exact ComputableInPolyTime.mapWithInput hlt
      ((computableInPolyTime_listIdx hvs hv).prod hc)
  have hreidx_quad : ComputableInPolyTime
      (fun q : List ℕ × SquarefreeQuadPoly K =>
        q.2.quadTerms.map fun t => (listIdx q.1 t.1, listIdx q.1 t.2.1, t.2.2))
      encPairIn encQTU := by
    have hvs := (ComputableInPolyTime.fst (encList encNat) encP).comp
      (ComputableInPolyTime.fst encPairIn (encPair encNat (encPair encNat encK)))
    have ht := ComputableInPolyTime.snd encPairIn (encPair encNat (encPair encNat encK))
    have hu := (ComputableInPolyTime.fst encNat (encPair encNat encK)).comp ht
    have hw := (ComputableInPolyTime.fst encNat encK).comp
      ((ComputableInPolyTime.snd encNat (encPair encNat encK)).comp ht)
    have hc := (ComputableInPolyTime.snd encNat encK).comp
      ((ComputableInPolyTime.snd encNat (encPair encNat encK)).comp ht)
    exact ComputableInPolyTime.mapWithInput hqt
      ((computableInPolyTime_listIdx hvs hu).prod
        ((computableInPolyTime_listIdx hvs hw).prod hc))
  have hreidx : ComputableInPolyTime
      (fun q : List ℕ × SquarefreeQuadPoly K => reidxQuadPoly q.1 q.2) encPairIn encPU :=
    (hcc.prod (hreidx_lin.prod hreidx_quad)).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.mapWith hreidx (computableInPolyTime_quadVars K) .id'

/-! ### 3. Sparse `MatrixSubspaceInstance K` realizing `momentSubspace` -/

/-- Equal-union constraints for `L = enumSubsetsLE n d B`: `A_{i, j} - A_{i₀, j₀} = 0` where
`i₀, j₀` are the indices of `(s ∪ t).take d` and `(s ∪ t).drop d`. -/
def momentEqUnionConstraints (K : Type*) [Ring K] (d : ℕ) (L : List (List ℕ)) :
    List (List (ℕ × ℕ × K)) :=
  L.zipIdx.flatMap fun p =>
    L.zipIdx.map fun q =>
      let r := sortedUnion p.1 q.1
      [(p.2, q.2, (1 : K)), (listIdx L (r.take d), listIdx L (r.drop d), (-1 : K))]

/-- Localizing constraints for `(F', d, L, L₂)`: for each `f ∈ F'` and `w ∈ L₂`, encode
`∑ U, f.coeff U * extractMoment A (U ∪ W) = 0`. -/
def momentLocalizingConstraints (K : Type*) (d : ℕ) (L L₂ : List (List ℕ))
    (F' : BoolQuadSystem K) : List (List (ℕ × ℕ × K)) :=
  F'.flatMap fun f =>
    L₂.map fun w =>
      (listIdx L (w.take d), listIdx L (w.drop d), f.constCoeff) ::
        (f.linTerms.map fun p =>
          let r := sortedInsert p.1 w
          (listIdx L (r.take d), listIdx L (r.drop d), p.2)) ++
        (f.quadTerms.map fun t =>
          let r := sortedInsert t.1 (sortedInsert t.2.1 w)
          (listIdx L (r.take d), listIdx L (r.drop d), t.2.2))

/-- Explicit computable pseudo-moment `MatrixSubspaceInstance K` for `(F, d, B)`, zero-padded to
dimension `max 32 |V_{n, d}|`. Invalid (non-squarefree or `d = 0`) inputs map to the trivial `{0}`
subspace of dimension `32` (which has `minRank = ⊤`). -/
def buildMomentInstance (K : Type*) [Ring K] (F : BoolQuadSystem K) (d B : ℕ) :
    MatrixSubspaceInstance K :=
  if isSquarefreeSystemB F && decide (1 ≤ d) then
    let n := normalizeQuadVarCount F
    let F' := normalizeQuadSystem F
    let L := enumSubsetsLE n d B
    let L₂ := enumSubsetsLE n (2 * d - 2) B
    let N₀ := L.length
    let N := max 32 N₀
    ⟨N, padConstraints K N₀ N ++ momentEqUnionConstraints K d L ++
      momentLocalizingConstraints K d L L₂ F'⟩
  else
    ⟨32, padConstraints K 0 32⟩

theorem dim_buildMomentInstance_ge (K : Type*) [Ring K] (F : BoolQuadSystem K) (d B : ℕ) :
    32 ≤ (buildMomentInstance K F d B).dim := by
  dsimp only [buildMomentInstance]
  split_ifs
  · exact le_max_left 32 _
  · exact le_rfl

theorem dim_buildMomentInstance_le (K : Type*) [Ring K] (F : BoolQuadSystem K) {d B : ℕ}
    (hB : (normalizeQuadVarCount F + 1) ^ (2 * d) ≤ B) :
    (buildMomentInstance K F d B).dim ≤ max 32 (subsetsLE (normalizeQuadVarCount F) d).card := by
  dsimp only [buildMomentInstance]
  split_ifs
  · have hBd : (normalizeQuadVarCount F + 1) ^ d ≤ B :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans hB
    have hcard : (enumSubsetsLE (normalizeQuadVarCount F) d B).length =
        (subsetsLE (normalizeQuadVarCount F) d).card := by
      have he := Fintype.card_congr (enumSubsetsLEEquiv hBd)
      simpa using he
    rw [hcard]
  · exact le_max_left 32 _

private theorem finsetFinToList_splitLeft {m : ℕ} (d : ℕ) (R : Finset (Fin m)) :
    (finsetFinToList R).take d = finsetFinToList (splitLeft d R) := by
  refine pairwise_eq_of_mem_iff ((pairwise_finsetFinToList R).sublist (List.take_sublist d _))
    (pairwise_finsetFinToList (splitLeft d R)) fun x => ?_
  simp only [finsetFinToList_eq_map, ← List.map_take, List.mem_map, Finset.mem_sort,
    splitLeft_eq_toFinset,
    List.mem_toFinset]

private theorem finsetFinToList_splitRight {m : ℕ} (d : ℕ) (R : Finset (Fin m)) :
    (finsetFinToList R).drop d = finsetFinToList (splitRight d R) := by
  refine pairwise_eq_of_mem_iff ((pairwise_finsetFinToList R).sublist (List.drop_sublist d _))
    (pairwise_finsetFinToList (splitRight d R)) fun x => ?_
  simp only [finsetFinToList_eq_map, ← List.map_drop, List.mem_map, Finset.mem_sort,
    splitRight_eq_toFinset,
    List.mem_toFinset]

private theorem finsetFinToList_insert {m : ℕ} (i : Fin m) (S : Finset (Fin m)) :
    sortedInsert i.val (finsetFinToList S) = finsetFinToList (insert i S) := by
  refine pairwise_eq_of_mem_iff (pairwise_sortedInsert (pairwise_finsetFinToList S))
    (pairwise_finsetFinToList (insert i S)) fun x => ?_
  simp only [mem_sortedInsert, mem_finsetFinToList, Finset.mem_insert]
  constructor
  · rintro (rfl | ⟨h, hS⟩)
    · exact ⟨i.isLt, Or.inl rfl⟩
    · exact ⟨h, Or.inr hS⟩
  · rintro ⟨h, hEq | hS⟩
    · exact Or.inl (congrArg Fin.val hEq)
    · exact Or.inr ⟨h, hS⟩

private theorem sum_coeff_mul_any {K : Type*} [CommSemiring K] (f : SquarefreeQuadPoly K)
    {n : ℕ} (hn : ∀ v ∈ f.vars, v < n) (W : Finset (Fin n)) (y : Finset (Fin n) → K) :
    ∑ U ∈ subsetsLE n 2, f.coeff (U.map ⟨Fin.val, Fin.val_injective⟩) * y (U ∪ W) =
      f.constCoeff * y W +
      (f.linTerms.map fun p =>
        if h : p.1 < n then p.2 * y (insert ⟨p.1, h⟩ W) else 0).sum +
      (f.quadTerms.map fun t =>
        if h : t.1 < n ∧ t.2.1 < n then t.2.2 * y (insert ⟨t.1, h.1⟩ (insert ⟨t.2.1, h.2⟩ W))
        else 0).sum := by
  classical
  let emb : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hsum_single : ∀ (S : Finset (Fin n)) (c : K), S ∈ subsetsLE n 2 →
      ∑ U ∈ subsetsLE n 2, (if S.map emb = U.map emb then c else 0) * y (U ∪ W) =
      c * y (S ∪ W) := by
    intro S c hS
    rw [Finset.sum_eq_single S]
    · simp
    · intro U _ hUS
      have hne : S.map emb ≠ U.map emb := fun h => hUS (Finset.map_injective emb h).symm
      simp [hne]
    · intro hnot; exact False.elim (hnot hS)
  have hconst : ∑ U ∈ subsetsLE n 2, (if U.map emb = ∅ then f.constCoeff else 0) * y (U ∪ W) =
      f.constCoeff * y W := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp
    · intro U _ hU0
      have hne : U.map emb ≠ ∅ := by simpa using hU0
      simp [hne]
    · intro hnot; exact False.elim (hnot (empty_mem_subsetsLE n 2))
  have hlin : ∀ l : List (ℕ × K), (∀ p ∈ l, p.1 < n) →
      ∑ U ∈ subsetsLE n 2,
        (l.map fun p => if ({p.1} : Finset ℕ) = U.map emb then p.2 else 0).sum * y (U ∪ W) =
      (l.map fun p => if h : p.1 < n then p.2 * y (insert ⟨p.1, h⟩ W) else 0).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      rw [ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
      congr 1
      have hp : p.1 < n := hl p (List.mem_cons_self ..)
      let S : Finset (Fin n) := {⟨p.1, hp⟩}
      have hSm : S.map emb = {p.1} := by simp [S, emb]
      have hSmem : S ∈ subsetsLE n 2 := by simp [subsetsLE_eq_filter, S]
      simpa [hSm, S, dite_eq_left hp] using hsum_single S p.2 hSmem
  have hquad : ∀ l : List (ℕ × ℕ × K), (∀ t ∈ l, t.1 < n ∧ t.2.1 < n) →
      ∑ U ∈ subsetsLE n 2,
        (l.map fun t => if ({t.1, t.2.1} : Finset ℕ) = U.map emb then t.2.2 else 0).sum *
          y (U ∪ W) =
      (l.map fun t =>
        if h : t.1 < n ∧ t.2.1 < n then t.2.2 * y (insert ⟨t.1, h.1⟩ (insert ⟨t.2.1, h.2⟩ W))
        else 0).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      rw [ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
      congr 1
      obtain ⟨h1, h2⟩ := hl t (List.mem_cons_self ..)
      let S : Finset (Fin n) := {⟨t.1, h1⟩, ⟨t.2.1, h2⟩}
      have hSm : S.map emb = {t.1, t.2.1} := by simp [S, emb]
      have hSmem : S ∈ subsetsLE n 2 := by rw [mem_subsetsLE]; exact Finset.card_le_two
      have hUW : S ∪ W = insert ⟨t.1, h1⟩ (insert ⟨t.2.1, h2⟩ W) := by
        ext x; simp [S]
      simpa [hSm, hUW, dite_eq_left (And.intro h1 h2)] using hsum_single S t.2.2 hSmem
  have hlin_b : ∀ p ∈ f.linTerms, p.1 < n := fun p hp =>
    hn p.1 (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩))
  have hquad_b : ∀ t ∈ f.quadTerms, t.1 < n ∧ t.2.1 < n := fun t ht =>
    ⟨hn t.1 (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩)),
     hn t.2.1 (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩))⟩
  have hsplit : ∀ U ∈ subsetsLE n 2,
      f.coeff (U.map emb) * y (U ∪ W) =
      (if U.map emb = ∅ then f.constCoeff else 0) * y (U ∪ W) +
      ((f.linTerms.map fun p => if ({p.1} : Finset ℕ) = U.map emb then p.2 else 0).sum * y (U ∪ W) +
       (f.quadTerms.map fun t => if ({t.1, t.2.1} : Finset ℕ) = U.map emb then t.2.2 else 0).sum *
          y (U ∪ W)) := by
    intro U _
    by_cases hU0 : U.map emb = ∅
    · simp [hU0, SquarefreeQuadPoly.coeff_empty]
    · rw [SquarefreeQuadPoly.coeff_of_ne_empty f hU0]
      simp only [ite_eq_right hU0, zero_mul, zero_add, add_mul]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hconst, hlin f.linTerms hlin_b, hquad f.quadTerms hquad_b, add_assoc]

/-- Exact subspace correspondence between `buildMomentInstance` (on valid squarefree `F` with
`1 ≤ d` and sufficient budget) and `momentSubspace`. -/
theorem buildMomentInstance_mem_subspace_iff {K : Type*} [Field K] {F : BoolQuadSystem K}
    (hsq : ∀ f ∈ F, f.IsSquarefree) {d B : ℕ} (hd : 1 ≤ d)
    (hB : (normalizeQuadVarCount F + 1) ^ (2 * d) ≤ B)
    (hBd : (normalizeQuadVarCount F + 1) ^ d ≤ B)
    (hle : (enumSubsetsLE (normalizeQuadVarCount F) d B).length ≤
      (buildMomentInstance K F d B).dim)
    (A : Matrix (Fin (buildMomentInstance K F d B).dim)
      (Fin (buildMomentInstance K F d B).dim) K) :
    A ∈ (buildMomentInstance K F d B).subspace ↔
      (∀ i j : Fin (buildMomentInstance K F d B).dim,
        ((enumSubsetsLE (normalizeQuadVarCount F) d B).length ≤ i.val ∨
          (enumSubsetsLE (normalizeQuadVarCount F) d B).length ≤ j.val) → A i j = 0) ∧
      Matrix.reindex (enumSubsetsLEEquiv hBd) (enumSubsetsLEEquiv hBd) (unpadMatrix hle A) ∈
        momentSubspace (normalizeQuadVarCount F) d (normalizeQuadSystem F) := by
  let n := normalizeQuadVarCount F
  let N₀ := (enumSubsetsLE n d B).length
  have hg : (isSquarefreeSystemB F && decide (1 ≤ d)) = true := by
    simp [isSquarefreeSystemB_eq_true_iff.2 hsq, hd]
  let L := enumSubsetsLE n d B
  let L₂ := enumSubsetsLE n (2 * d - 2) B
  let hB2 : (n + 1) ^ (2 * d - 2) ≤ B :=
    (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)).trans hB
  let e := enumSubsetsLEEquiv hBd
  let M : Matrix (subsetsLE n d) (subsetsLE n d) K :=
    Matrix.reindex e e (unpadMatrix hle A)
  have hM_apply : ∀ S T : subsetsLE n d,
      M S T = A (Fin.castLE hle (e.symm S)) (Fin.castLE hle (e.symm T)) := fun S T => rfl
  have hM_idx : ∀ (i j : Fin N₀) (hi : i.val < (buildMomentInstance K F d B).dim)
      (hj : j.val < (buildMomentInstance K F d B).dim),
      A ⟨i.val, hi⟩ ⟨j.val, hj⟩ = M (e i) (e j) := by
    intro i j _ _
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      unpadMatrix_apply]
    rfl
  have he_symm_val : ∀ S : subsetsLE n d, (e.symm S).val = listIdx L (finsetFinToList S.1) :=
    enumSubsetsLEEquiv_symm_val hBd
  have he_val : ∀ i : Fin N₀, finsetFinToList (e i).1 = L[i.val]'i.isLt := by
    intro i
    have hs := (mem_enumSubsetsLE_iff hBd).1 (List.getElem_mem i.isLt)
    rw [enumSubsetsLEEquiv_apply_val]
    exact finsetFinToList_listToFinsetFin hs.1 hs.2.2
  have hL_split : ∀ (R : Finset (Fin n)) (hR : R.card ≤ 2 * d),
      let iL : Fin N₀ := e.symm ⟨splitLeft d R, mem_subsetsLE.2 (splitLeft_card_le d R)⟩
      let iR : Fin N₀ := e.symm ⟨splitRight d R, mem_subsetsLE.2 (splitRight_card_le hR)⟩
      listIdx L ((finsetFinToList R).take d) = iL.val ∧
      listIdx L ((finsetFinToList R).drop d) = iR.val := by
    intro R hR
    exact ⟨by simp [he_symm_val, finsetFinToList_splitLeft],
      by simp [he_symm_val, finsetFinToList_splitRight]⟩
  have hsub_iff : A ∈ (buildMomentInstance K F d B).subspace ↔
      (∀ c ∈ padConstraints K N₀ (buildMomentInstance K F d B).dim,
        MatrixSubspaceInstance.evalConstraint _ c A = 0) ∧
      (∀ c ∈ momentEqUnionConstraints K d L,
        MatrixSubspaceInstance.evalConstraint _ c A = 0) ∧
      (∀ c ∈ momentLocalizingConstraints K d L L₂ (normalizeQuadSystem F),
        MatrixSubspaceInstance.evalConstraint _ c A = 0) := by
    rw [MatrixSubspaceInstance.mem_subspace]
    have hcon : (buildMomentInstance K F d B).constraints =
        padConstraints K N₀ (buildMomentInstance K F d B).dim ++
          momentEqUnionConstraints K d L ++
          momentLocalizingConstraints K d L L₂ (normalizeQuadSystem F) := by
      simp [buildMomentInstance, hg, n, L, L₂, N₀]
    rw [hcon]
    simp only [List.mem_append, or_imp, forall_and, and_assoc]
  rw [hsub_iff, evalConstraint_padConstraints_iff, mem_momentSubspace]
  -- Equivalence of equal-union constraints with `IsEqualUnion M`.
  have heq_iff : (∀ c ∈ momentEqUnionConstraints K d L,
      MatrixSubspaceInstance.evalConstraint _ c A = 0) ↔ IsEqualUnion M := by
    simp only [momentEqUnionConstraints, List.mem_flatMap, List.mem_map]
    constructor
    · intro h S T S' T' hST
      have hpair : ∀ U V : subsetsLE n d,
          M U V = extractMoment M (U.1 ∪ V.1) := by
        intro U V
        have hUV : (U.1 ∪ V.1).card ≤ 2 * d := by
          have := Finset.card_union_le U.1 V.1
          have h1 := mem_subsetsLE.1 U.2
          have h2 := mem_subsetsLE.1 V.2
          omega
        let iU : Fin N₀ := e.symm U
        let iV : Fin N₀ := e.symm V
        have hiU_mem : (finsetFinToList U.1, iU.val) ∈ L.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem iU.isLt]
          congr 1; rw [← he_val iU, e.apply_symm_apply]
        have hiV_mem : (finsetFinToList V.1, iV.val) ∈ L.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem iV.isLt]
          congr 1; rw [← he_val iV, e.apply_symm_apply]
        have hc := h _ ⟨(finsetFinToList U.1, iU.val), hiU_mem,
          (finsetFinToList V.1, iV.val), hiV_mem, rfl⟩
        rw [finsetFinToList_union] at hc
        obtain ⟨hidxL, hidxR⟩ := hL_split (U.1 ∪ V.1) hUV
        let iL : Fin N₀ := e.symm ⟨splitLeft d (U.1 ∪ V.1), mem_subsetsLE.2 (splitLeft_card_le d _)⟩
        let iR : Fin N₀ :=
          e.symm ⟨splitRight d (U.1 ∪ V.1), mem_subsetsLE.2 (splitRight_card_le hUV)⟩
        have hlt1 : iU.val < (buildMomentInstance K F d B).dim := lt_of_lt_of_le iU.isLt hle
        have hlt2 : iV.val < (buildMomentInstance K F d B).dim := lt_of_lt_of_le iV.isLt hle
        have hlt3 : iL.val < (buildMomentInstance K F d B).dim := lt_of_lt_of_le iL.isLt hle
        have hlt4 : iR.val < (buildMomentInstance K F d B).dim := lt_of_lt_of_le iR.isLt hle
        simp only [MatrixSubspaceInstance.evalConstraint_eq_sum, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, hidxL, hidxR] at hc
        change (if h : iU.val < _ ∧ iV.val < _ then
            (1 : K) * A ⟨iU.val, h.1⟩ ⟨iV.val, h.2⟩ else 0) +
          (if h : iL.val < _ ∧ iR.val < _ then
            (-1 : K) * A ⟨iL.val, h.1⟩ ⟨iR.val, h.2⟩ else 0) = 0 at hc
        rw [dite_eq_left (And.intro hlt1 hlt2), dite_eq_left (And.intro hlt3 hlt4),
          one_mul, neg_one_mul] at hc
        have hA1 : A ⟨iU.val, hlt1⟩ ⟨iV.val, hlt2⟩ = M U V := by
          rw [hM_idx iU iV hlt1 hlt2]; simp [iU, iV]
        have hA2 : A ⟨iL.val, hlt3⟩ ⟨iR.val, hlt4⟩ = extractMoment M (U.1 ∪ V.1) := by
          simp only [extractMoment_apply, dite_eq_left hUV]
          rw [hM_idx iL iR hlt3 hlt4]; simp [iL, iR]
        rw [hA1, hA2] at hc
        exact sub_eq_zero.1 (by linear_combination hc)
      rw [hpair S T, hpair S' T', hST]
    · rintro hEq c ⟨⟨s, i⟩, hsi, ⟨t, j⟩, htj, rfl⟩
      have hsi' : L[i]? = some s := List.mem_zipIdx_iff_getElem?.1 hsi
      have htj' : L[j]? = some t := List.mem_zipIdx_iff_getElem?.1 htj
      obtain ⟨hi, hsi_eq⟩ := List.getElem?_eq_some_iff.1 hsi'
      obtain ⟨hj, htj_eq⟩ := List.getElem?_eq_some_iff.1 htj'
      let iF : Fin N₀ := ⟨i, hi⟩
      let jF : Fin N₀ := ⟨j, hj⟩
      have hs_eq : s = finsetFinToList (e iF).1 := by rw [he_val iF, hsi_eq]
      have ht_eq : t = finsetFinToList (e jF).1 := by rw [he_val jF, htj_eq]
      have hUV : ((e iF).1 ∪ (e jF).1).card ≤ 2 * d := by
        have := Finset.card_union_le (e iF).1 (e jF).1
        have h1 := mem_subsetsLE.1 (e iF).2
        have h2 := mem_subsetsLE.1 (e jF).2
        omega
      obtain ⟨hidxL, hidxR⟩ := hL_split ((e iF).1 ∪ (e jF).1) hUV
      let iL : Fin N₀ :=
        e.symm ⟨splitLeft d ((e iF).1 ∪ (e jF).1), mem_subsetsLE.2 (splitLeft_card_le d _)⟩
      let iR : Fin N₀ :=
        e.symm ⟨splitRight d ((e iF).1 ∪ (e jF).1), mem_subsetsLE.2 (splitRight_card_le hUV)⟩
      have hlt1 : i < (buildMomentInstance K F d B).dim := lt_of_lt_of_le hi hle
      have hlt2 : j < (buildMomentInstance K F d B).dim := lt_of_lt_of_le hj hle
      have hlt3 : iL.val < (buildMomentInstance K F d B).dim := lt_of_lt_of_le iL.isLt hle
      have hlt4 : iR.val < (buildMomentInstance K F d B).dim := lt_of_lt_of_le iR.isLt hle
      simp only [hs_eq, ht_eq, finsetFinToList_union, MatrixSubspaceInstance.evalConstraint_eq_sum,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hidxL, hidxR]
      change (if h : i < _ ∧ j < _ then (1 : K) * A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) +
        (if h : iL.val < _ ∧ iR.val < _ then (-1 : K) * A ⟨iL.val, h.1⟩ ⟨iR.val, h.2⟩ else 0) = 0
      rw [dite_eq_left (And.intro hlt1 hlt2), dite_eq_left (And.intro hlt3 hlt4),
        one_mul, neg_one_mul]
      have hA1 : A ⟨i, hlt1⟩ ⟨j, hlt2⟩ = M (e iF) (e jF) := hM_idx iF jF hlt1 hlt2
      have hA2 : A ⟨iL.val, hlt3⟩ ⟨iR.val, hlt4⟩ =
          M ⟨splitLeft d ((e iF).1 ∪ (e jF).1), mem_subsetsLE.2 (splitLeft_card_le d _)⟩
            ⟨splitRight d ((e iF).1 ∪ (e jF).1), mem_subsetsLE.2 (splitRight_card_le hUV)⟩ := by
        rw [hM_idx iL iR hlt3 hlt4]; simp [iL, iR]
      rw [hA1, hA2, hEq (e iF) (e jF)
        ⟨splitLeft d ((e iF).1 ∪ (e jF).1), mem_subsetsLE.2 (splitLeft_card_le d _)⟩
        ⟨splitRight d ((e iF).1 ∪ (e jF).1), mem_subsetsLE.2 (splitRight_card_le hUV)⟩
        (splitLeft_union_splitRight d _).symm]
      ring
  -- Equivalence of localizing constraints with `SatisfiesLocalizing n d F' (extractMoment M)`.
  have hloc_iff : (∀ c ∈ momentLocalizingConstraints K d L L₂ (normalizeQuadSystem F),
      MatrixSubspaceInstance.evalConstraint _ c A = 0) ↔
      SatisfiesLocalizing n d (normalizeQuadSystem F) (extractMoment M) := by
    have hvars' := normalizeQuadSystem_vars_lt F
    have hterm_eval : ∀ (R : Finset (Fin n)) (hR : R.card ≤ 2 * d) (coeff : K),
        (if h : listIdx L ((finsetFinToList R).take d) < (buildMomentInstance K F d B).dim ∧
            listIdx L ((finsetFinToList R).drop d) < (buildMomentInstance K F d B).dim then
          coeff * A ⟨listIdx L ((finsetFinToList R).take d), h.1⟩
            ⟨listIdx L ((finsetFinToList R).drop d), h.2⟩
        else 0) = coeff * extractMoment M R := by
      intro R hR coeff
      obtain ⟨hidxL, hidxR⟩ := hL_split R hR
      let iL : Fin N₀ := e.symm ⟨splitLeft d R, mem_subsetsLE.2 (splitLeft_card_le d R)⟩
      let iR : Fin N₀ := e.symm ⟨splitRight d R, mem_subsetsLE.2 (splitRight_card_le hR)⟩
      have hltL : iL.val < (buildMomentInstance K F d B).dim := lt_of_lt_of_le iL.isLt hle
      have hltR : iR.val < (buildMomentInstance K F d B).dim := lt_of_lt_of_le iR.isLt hle
      simp only [hidxL, hidxR, extractMoment_apply, dite_eq_left hR]
      change (if h : iL.val < _ ∧ iR.val < _ then coeff * A ⟨iL.val, h.1⟩ ⟨iR.val, h.2⟩ else 0) = _
      rw [dite_eq_left (And.intro hltL hltR)]
      congr 1
    have heval_eq : ∀ f ∈ normalizeQuadSystem F, ∀ W ∈ subsetsLE n (2 * d - 2),
        let w := finsetFinToList W
        MatrixSubspaceInstance.evalConstraint (buildMomentInstance K F d B).dim
          ((listIdx L (w.take d), listIdx L (w.drop d), f.constCoeff) ::
            (f.linTerms.map fun p =>
              let r := sortedInsert p.1 w
              (listIdx L (r.take d), listIdx L (r.drop d), p.2)) ++
            (f.quadTerms.map fun t =>
              let r := sortedInsert t.1 (sortedInsert t.2.1 w)
              (listIdx L (r.take d), listIdx L (r.drop d), t.2.2))) A =
        ∑ U ∈ subsetsLE n 2, f.coeff (U.map ⟨Fin.val, Fin.val_injective⟩) *
          extractMoment M (U ∪ W) := by
      intro f hf W hW
      have hWle : W.card ≤ 2 * d - 2 := mem_subsetsLE.1 hW
      have hW2d : W.card ≤ 2 * d := by omega
      rw [sum_coeff_mul_any f (hvars' f hf) W (extractMoment M)]
      simp only [MatrixSubspaceInstance.evalConstraint_eq_sum, List.map_cons, List.map_append,
        List.sum_cons, List.sum_append, List.map_map]
      rw [hterm_eval W hW2d f.constCoeff]
      congr 1
      · congr 1
        congr 1
        refine List.map_congr_left fun p hp => ?_
        have hp_lt : p.1 < n := hvars' f hf p.1
          (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩))
        have hR : (insert ⟨p.1, hp_lt⟩ W).card ≤ 2 * d :=
          (Finset.card_insert_le _ _).trans (by omega)
        simp only [Function.comp_apply]
        dsimp only [n] at hp_lt
        rw [dite_eq_left hp_lt]
        have hins := finsetFinToList_insert ⟨p.1, hp_lt⟩ W
        simpa [hins] using hterm_eval (insert ⟨p.1, hp_lt⟩ W) hR p.2
      · congr 1
        refine List.map_congr_left fun t ht => ?_
        have h1 : t.1 < n := hvars' f hf t.1
          (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩))
        have h2 : t.2.1 < n := hvars' f hf t.2.1
          (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩))
        have hR : (insert ⟨t.1, h1⟩ (insert ⟨t.2.1, h2⟩ W)).card ≤ 2 * d :=
          (Finset.card_insert_le _ _).trans
            ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans (by omega))
        simp only [Function.comp_apply]
        dsimp only [n] at h1 h2
        rw [dite_eq_left (And.intro h1 h2)]
        have hins1 := finsetFinToList_insert ⟨t.2.1, h2⟩ W
        have hins2 := finsetFinToList_insert ⟨t.1, h1⟩ (insert ⟨t.2.1, h2⟩ W)
        simpa [hins1, hins2] using hterm_eval (insert ⟨t.1, h1⟩ (insert ⟨t.2.1, h2⟩ W)) hR t.2.2
    simp only [momentLocalizingConstraints, List.mem_flatMap, List.mem_map, satisfiesLocalizing_iff]
    constructor
    · intro h f hf W hW
      have hw_mem : finsetFinToList W ∈ L₂ :=
        (mem_enumSubsetsLE_iff hB2).2 ⟨pairwise_finsetFinToList W,
          by rw [length_finsetFinToList]; exact mem_subsetsLE.1 hW,
          fun _ hx => finsetFinToList_lt W hx⟩
      rw [← heval_eq f hf W hW]
      exact h _ ⟨f, hf, finsetFinToList W, hw_mem, rfl⟩
    · rintro h c ⟨f, hf, w, hw, rfl⟩
      have hws := (mem_enumSubsetsLE_iff hB2).1 hw
      let W : Finset (Fin n) := listToFinsetFin n w
      have hWeq : finsetFinToList W = w := finsetFinToList_listToFinsetFin hws.1 hws.2.2
      have hWmem : W ∈ subsetsLE n (2 * d - 2) := by
        rw [mem_subsetsLE, ← length_finsetFinToList, hWeq]; exact hws.2.1
      rw [← hWeq, heval_eq f hf W hWmem]
      exact h f hf W hWmem
  rw [heq_iff, hloc_iff]

/-- **Theorem 4.2 (Completeness of `buildMomentInstance`)**: if `F ∈ BoolQuadEq K`, `1 ≤ d`,
and `(n + 1) ^ (2 * d) ≤ B`, then `minRank (buildMomentInstance K F d B).subspace = 1`. -/
theorem buildMomentInstance_completeness {K : Type*} [Field K] {F : BoolQuadSystem K}
    (hF : F ∈ BoolQuadEq K) {d B : ℕ} (hd : 1 ≤ d)
    (hB : (normalizeQuadVarCount F + 1) ^ (2 * d) ≤ B) :
    minRank (buildMomentInstance K F d B).subspace = 1 := by
  obtain ⟨hsq, a, ha⟩ := hF
  obtain ⟨a', ha'⟩ := (normalizeQuadSystem_holds_iff F).2 ⟨a, ha⟩
  obtain ⟨M, hM, hM0, hMrank⟩ :=
    momentSubspace_completeness hd (normalizeQuadSystem_vars_lt F) ha'
  let n := normalizeQuadVarCount F
  have hBd : (n + 1) ^ d ≤ B := (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)).trans hB
  let e := enumSubsetsLEEquiv hBd
  let N₀ := (enumSubsetsLE n d B).length
  have hle : N₀ ≤ (buildMomentInstance K F d B).dim := by
    have hg : (isSquarefreeSystemB F && decide (1 ≤ d)) = true := by
      simp [isSquarefreeSystemB_eq_true_iff.2 hsq, hd]
    simp [buildMomentInstance, hg, N₀, n]
  let Bmat : Matrix (Fin N₀) (Fin N₀) K := Matrix.reindex e.symm e.symm M
  let A := padMatrix hle Bmat
  have hA_mem : A ∈ (buildMomentInstance K F d B).subspace := by
    rw [buildMomentInstance_mem_subspace_iff hsq hd hB hBd hle A]
    refine ⟨fun i j hij => ?_, ?_⟩
    · dsimp only [A]
      rw [padMatrix_apply]
      rcases hij with hi | hj
      · rw [dite_eq_right (Nat.not_lt.2 hi)]
      · by_cases hi : i.val < N₀
        · rw [dite_eq_left hi, dite_eq_right (Nat.not_lt.2 hj)]
        · rw [dite_eq_right hi]
    · have hMeq : Matrix.reindex e e (unpadMatrix hle A) = M := by
        rw [unpadMatrix_padMatrix]
        ext S T
        simp [Bmat]
      rw [hMeq]
      exact hM
  have hBmat_rank : Bmat.rank = 1 := by
    rw [← hMrank]
    exact rank_reindex_eq e.symm M
  have hA_rank : A.rank = 1 := by rw [rank_padMatrix, hBmat_rank]
  have hA0 : A ≠ 0 := by
    intro h0; rw [h0, Matrix.rank_zero] at hA_rank; exact absurd hA_rank (by decide)
  exact minRank_eq_one_iff.2 ⟨A, hA_mem, hA0, hA_rank⟩

/-- **Theorem 4.2 (Soundness of `buildMomentInstance`)**: if `F ∉ BoolQuadEq K`, `1 ≤ d`,
and `(n + 1) ^ (2 * d) ≤ B`, then every nonzero matrix in `(buildMomentInstance K F d B).subspace`
has rank strictly greater than `d`. -/
theorem buildMomentInstance_soundness {K : Type*} [Field K] {F : BoolQuadSystem K}
    (hF : F ∉ BoolQuadEq K) {d B : ℕ} (hd : 1 ≤ d)
    (hB : (normalizeQuadVarCount F + 1) ^ (2 * d) ≤ B) :
    ∀ A ∈ (buildMomentInstance K F d B).subspace, A ≠ 0 → d < A.rank := by
  by_cases hsq : ∀ f ∈ F, f.IsSquarefree
  · intro A hA hA0
    let n := normalizeQuadVarCount F
    have hBd : (n + 1) ^ d ≤ B := (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)).trans hB
    let e := enumSubsetsLEEquiv hBd
    let N₀ := (enumSubsetsLE n d B).length
    have hle : N₀ ≤ (buildMomentInstance K F d B).dim := by
      have hg : (isSquarefreeSystemB F && decide (1 ≤ d)) = true := by
        simp [isSquarefreeSystemB_eq_true_iff.2 hsq, hd]
      simp [buildMomentInstance, hg, N₀, n]
    rw [buildMomentInstance_mem_subspace_iff hsq hd hB hBd hle A] at hA
    obtain ⟨hzero, hM⟩ := hA
    let M := Matrix.reindex e e (unpadMatrix hle A)
    have hM0 : M ≠ 0 := by
      intro h0
      apply hA0
      rw [← padMatrix_unpadMatrix hle hzero]
      have hu0 : unpadMatrix hle A = 0 := by
        ext i j
        have h := congrFun (congrFun h0 (e i)) (e j)
        simpa [M] using h
      rw [hu0]
      exact (padMatrix_eq_zero_iff hle 0).2 rfl
    have hMrank : M.rank = A.rank := by
      have h1 : M.rank = (unpadMatrix hle A).rank := rank_reindex_eq e (unpadMatrix hle A)
      rw [h1, ← rank_padMatrix hle, padMatrix_unpadMatrix hle hzero]
    by_contra hle_rk
    push Not at hle_rk
    rw [← hMrank] at hle_rk
    obtain ⟨a', ha'⟩ := momentSubspace_soundness (normalizeQuadSystem_vars_lt F) hM hM0 hle_rk
    obtain ⟨a, ha⟩ := (normalizeQuadSystem_holds_iff F).1 ⟨a', ha'⟩
    exact hF ⟨hsq, a, ha⟩
  · -- Non-squarefree input: `buildMomentInstance` emits `{0}` subspace, so no `A ≠ 0` exists!
    intro A hA hA0
    have hsq_b : isSquarefreeSystemB F = false := by
      cases h : isSquarefreeSystemB F
      · rfl
      · exact False.elim (hsq (isSquarefreeSystemB_eq_true_iff.1 h))
    have hI : buildMomentInstance K F d B = ⟨32, padConstraints K 0 32⟩ := by
      simp [buildMomentInstance, hsq_b]
    exfalso
    apply hA0
    ext i j
    have hc : ∀ c ∈ padConstraints K 0 (buildMomentInstance K F d B).dim,
        MatrixSubspaceInstance.evalConstraint _ c A = 0 := by
      have hcon : (buildMomentInstance K F d B).constraints =
          padConstraints K 0 (buildMomentInstance K F d B).dim := by
        simp [buildMomentInstance, hsq_b]
      rw [← hcon]
      exact MatrixSubspaceInstance.mem_subspace.1 hA
    exact (evalConstraint_padConstraints_iff A).1 hc i j (Or.inl (Nat.zero_le _))

/-! ### 4. Polynomial-time computability of `buildMomentInstance` and Theorem 4.2 -/

theorem computableInPolyTime_buildMomentInstance (K : Type) [Field K] [Fintype K] :
    ComputableInPolyTime
      (fun p : BoolQuadSystem K × ℕ × ℕ => buildMomentInstance K p.1 p.2.1 p.2.2)
      (encPair (encBoolQuadSystem (encFinField K)) (encPair encUnary encUnary))
      (encMatrixSubspaceInstance (encFinField K)) := by
  let encK := encFinField K
  let encF := encBoolQuadSystem encK
  let encIn := encPair encF (encPair encUnary encUnary)
  let encS := encList encUnary
  let encLS := encList encS
  let encE := encPair encNat (encPair encNat encK)
  let encC := encList encE
  let encLC := encList encC
  let encPU := encUnaryQuadPoly encK
  have hF : ComputableInPolyTime (fun p : BoolQuadSystem K × ℕ × ℕ => p.1) encIn encF :=
    ComputableInPolyTime.fst encF (encPair encUnary encUnary)
  have hd : ComputableInPolyTime (fun p : BoolQuadSystem K × ℕ × ℕ => p.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
  have hB : ComputableInPolyTime (fun p : BoolQuadSystem K × ℕ × ℕ => p.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
  have hn : ComputableInPolyTime (fun p : BoolQuadSystem K × ℕ × ℕ => normalizeQuadVarCount p.1)
      encIn encUnary :=
    (computableInPolyTime_normalizeQuadVarCount K).comp hF
  have hF' : ComputableInPolyTime (fun p : BoolQuadSystem K × ℕ × ℕ => normalizeQuadSystem p.1)
      encIn (encList encPU) :=
    (computableInPolyTime_normalizeQuadSystem_unary K).comp hF
  have hL : ComputableInPolyTime
      (fun p : BoolQuadSystem K × ℕ × ℕ => enumSubsetsLE (normalizeQuadVarCount p.1) p.2.1 p.2.2)
      encIn encLS :=
    computableInPolyTime_enumSubsetsLE.comp ((hn.prod hd).prod hB)
  have h2d2 : ComputableInPolyTime (fun p : BoolQuadSystem K × ℕ × ℕ => 2 * p.2.1 - 2)
      encIn encUnary := by
    have h2 := ComputableInPolyTime.unary_add' hd hd
    simpa [two_mul] using ComputableInPolyTime.unary_sub' h2 (.const 2)
  have hL2 : ComputableInPolyTime
      (fun p : BoolQuadSystem K × ℕ × ℕ =>
        enumSubsetsLE (normalizeQuadVarCount p.1) (2 * p.2.1 - 2) p.2.2) encIn encLS :=
    computableInPolyTime_enumSubsetsLE.comp ((hn.prod h2d2).prod hB)
  have hN0 : ComputableInPolyTime
      (fun p : BoolQuadSystem K × ℕ × ℕ =>
        (enumSubsetsLE (normalizeQuadVarCount p.1) p.2.1 p.2.2).length) encIn encUnary :=
    (ComputableInPolyTime.length encS).comp hL
  have hN : ComputableInPolyTime
      (fun p : BoolQuadSystem K × ℕ × ℕ =>
        max 32 (enumSubsetsLE (normalizeQuadVarCount p.1) p.2.1 p.2.2).length) encIn encUnary :=
    ComputableInPolyTime.unary_max.comp ((ComputableInPolyTime.const 32).prod hN0)
  -- 1. Pad constraints
  have hPad : ComputableInPolyTime
      (fun p : BoolQuadSystem K × ℕ × ℕ =>
        padConstraints K (enumSubsetsLE (normalizeQuadVarCount p.1) p.2.1 p.2.2).length
          (max 32 (enumSubsetsLE (normalizeQuadVarCount p.1) p.2.1 p.2.2).length)) encIn encLC :=
    (computableInPolyTime_padConstraints K).comp (hN0.prod hN)
  -- 2. Equal-union constraints
  have hEqU : ComputableInPolyTime
      (fun q : ℕ × List (List ℕ) => momentEqUnionConstraints K q.1 q.2)
      (encPair encUnary encLS) encLC := by
    let encQ := encPair encUnary encLS
    let encIdxS := encPair encS encUnary
    have hzip : ComputableInPolyTime (fun q : ℕ × List (List ℕ) => q.2.zipIdx)
        encQ (encList encIdxS) :=
      (ComputableInPolyTime.zipIdx encS).comp (ComputableInPolyTime.snd _ _)
    let encQ1 := encPair encQ encIdxS
    let encQ2 := encPair encQ1 encIdxS
    have hinner : ComputableInPolyTime
        (fun z : ((ℕ × List (List ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ) =>
          let r := sortedUnion z.1.2.1 z.2.1
          [(z.1.2.2, z.2.2, (1 : K)),
            (listIdx z.1.1.2 (r.take z.1.1.1), listIdx z.1.1.2 (r.drop z.1.1.1), (-1 : K))])
        encQ2 encC := by
      have hzQ : ComputableInPolyTime
          (fun z : ((ℕ × List (List ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ) => z.1.1) encQ2 encQ :=
        (ComputableInPolyTime.fst encQ encIdxS).comp (ComputableInPolyTime.fst encQ1 encIdxS)
      have hzD := (ComputableInPolyTime.fst encUnary encLS).comp hzQ
      have hzL := (ComputableInPolyTime.snd encUnary encLS).comp hzQ
      have hzp := (ComputableInPolyTime.snd encQ encIdxS).comp
        (ComputableInPolyTime.fst encQ1 encIdxS)
      have hzq := ComputableInPolyTime.snd encQ1 encIdxS
      have hpi := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encS encUnary).comp hzp)
      have hqi := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encS encUnary).comp hzq)
      have hr : ComputableInPolyTime
          (fun z : ((ℕ × List (List ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ) =>
            sortedUnion z.1.2.1 z.2.1) encQ2 encS :=
        computableInPolyTime_sortedUnion.comp
          (((ComputableInPolyTime.fst encS encUnary).comp hzp).prod
            ((ComputableInPolyTime.fst encS encUnary).comp hzq))
      have hi0 := ComputableInPolyTime.unary_to_binary.comp
        (computableInPolyTime_listIdx hzL (ComputableInPolyTime.listTakeWithInput hr hzD))
      have hj0 := ComputableInPolyTime.unary_to_binary.comp
        (computableInPolyTime_listIdx hzL (ComputableInPolyTime.listDropWithInput hr hzD))
      exact ComputableInPolyTime.cons' (hpi.prod (hqi.prod (.const (1 : K))))
        (ComputableInPolyTime.cons' (hi0.prod (hj0.prod (.const (-1 : K)))) (.const []))
    have hrow : ComputableInPolyTime
        (fun z : (ℕ × List (List ℕ)) × (List ℕ × ℕ) =>
          z.1.2.zipIdx.map fun q =>
            let r := sortedUnion z.2.1 q.1
            [(z.2.2, q.2, (1 : K)),
              (listIdx z.1.2 (r.take z.1.1), listIdx z.1.2 (r.drop z.1.1), (-1 : K))])
        encQ1 encLC :=
      ComputableInPolyTime.mapWithInput
        (hzip.comp (ComputableInPolyTime.fst encQ encIdxS)) hinner
    exact ComputableInPolyTime.flatMapWithInput hzip hrow
  have hEqU_in := hEqU.comp (hd.prod hL)
  -- 3. Localizing constraints
  have hLoc : ComputableInPolyTime
      (fun q : ((ℕ × List (List ℕ)) × List (List ℕ)) × BoolQuadSystem K =>
        momentLocalizingConstraints K q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encLS) encLS) (encList encPU)) encLC := by
    let encP1 := encPair (encPair (encPair encUnary encLS) encLS) (encList encPU)
    let encP2 := encPair encP1 encPU
    let encP3 := encPair encP2 encS
    let encLTU := encList (encPair encUnary encK)
    let encQTU := encList (encPair encUnary (encPair encUnary encK))
    have hmkPair : ∀ {γ : Type} {encG : γ ↪ List Bool}
        {dFn : γ → ℕ} {LFn : γ → List (List ℕ)} {rFn : γ → List ℕ} {cFn : γ → K},
        ComputableInPolyTime dFn encG encUnary →
        ComputableInPolyTime LFn encG encLS →
        ComputableInPolyTime rFn encG encS →
        ComputableInPolyTime cFn encG encK →
        ComputableInPolyTime
          (fun g => (listIdx (LFn g) ((rFn g).take (dFn g)),
            listIdx (LFn g) ((rFn g).drop (dFn g)), cFn g)) encG encE :=
      fun hd' hL' hr' hc' =>
        (ComputableInPolyTime.unary_to_binary.comp
          (computableInPolyTime_listIdx hL' (ComputableInPolyTime.listTakeWithInput hr' hd'))).prod
          ((ComputableInPolyTime.unary_to_binary.comp
            (computableInPolyTime_listIdx hL'
              (ComputableInPolyTime.listDropWithInput hr' hd'))).prod hc')
    have hP3_d : ComputableInPolyTime
        (fun z : ((((ℕ × List (List ℕ)) × List (List ℕ)) × BoolQuadSystem K) ×
          SquarefreeQuadPoly K) × List ℕ => z.1.1.1.1.1) encP3 encUnary :=
      (ComputableInPolyTime.fst encUnary encLS).comp
        ((ComputableInPolyTime.fst _ encLS).comp
          ((ComputableInPolyTime.fst _ (encList encPU)).comp
            ((ComputableInPolyTime.fst encP1 encPU).comp (ComputableInPolyTime.fst encP2 encS))))
    have hP3_L : ComputableInPolyTime
        (fun z : ((((ℕ × List (List ℕ)) × List (List ℕ)) × BoolQuadSystem K) ×
          SquarefreeQuadPoly K) × List ℕ => z.1.1.1.1.2) encP3 encLS :=
      (ComputableInPolyTime.snd encUnary encLS).comp
        ((ComputableInPolyTime.fst _ encLS).comp
          ((ComputableInPolyTime.fst _ (encList encPU)).comp
            ((ComputableInPolyTime.fst encP1 encPU).comp (ComputableInPolyTime.fst encP2 encS))))
    have hP3_f : ComputableInPolyTime
        (fun z : ((((ℕ × List (List ℕ)) × List (List ℕ)) × BoolQuadSystem K) ×
          SquarefreeQuadPoly K) × List ℕ =>
          (z.1.2.constCoeff, (z.1.2.linTerms, z.1.2.quadTerms)))
        encP3 (encPair encK (encPair encLTU encQTU)) :=
      ((ComputableInPolyTime.snd encP1 encPU).comp
        (ComputableInPolyTime.fst encP2 encS)).of_enc_eq fun _ => rfl
    have hP3_w : ComputableInPolyTime
        (fun z : ((((ℕ × List (List ℕ)) × List (List ℕ)) × BoolQuadSystem K) ×
          SquarefreeQuadPoly K) × List ℕ => z.2) encP3 encS :=
      ComputableInPolyTime.snd encP2 encS
    have hP3_cc := (ComputableInPolyTime.fst _ _).comp hP3_f
    have hP3_lt := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hP3_f)
    have hP3_qt := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hP3_f)
    have hHead := hmkPair hP3_d hP3_L hP3_w hP3_cc
    have hLin : ComputableInPolyTime
        (fun z : ((((ℕ × List (List ℕ)) × List (List ℕ)) × BoolQuadSystem K) ×
          SquarefreeQuadPoly K) × List ℕ =>
          z.1.2.linTerms.map fun p =>
            let r := sortedInsert p.1 z.2
            (listIdx z.1.1.1.1.2 (r.take z.1.1.1.1.1),
              listIdx z.1.1.1.1.2 (r.drop z.1.1.1.1.1), p.2)) encP3 encC := by
      have hf1 := ComputableInPolyTime.fst encP3 (encPair encUnary encK)
      have hs1 := ComputableInPolyTime.snd encP3 (encPair encUnary encK)
      have hr := computableInPolyTime_sortedInsert.comp
        (((ComputableInPolyTime.fst encUnary encK).comp hs1).prod (hP3_w.comp hf1))
      exact ComputableInPolyTime.mapWithInput hP3_lt
        (hmkPair (hP3_d.comp hf1) (hP3_L.comp hf1) hr
          ((ComputableInPolyTime.snd encUnary encK).comp hs1))
    have hQuad : ComputableInPolyTime
        (fun z : ((((ℕ × List (List ℕ)) × List (List ℕ)) × BoolQuadSystem K) ×
          SquarefreeQuadPoly K) × List ℕ =>
          z.1.2.quadTerms.map fun t =>
            let r := sortedInsert t.1 (sortedInsert t.2.1 z.2)
            (listIdx z.1.1.1.1.2 (r.take z.1.1.1.1.1),
              listIdx z.1.1.1.1.2 (r.drop z.1.1.1.1.1), t.2.2)) encP3 encC := by
      have hf1 := ComputableInPolyTime.fst encP3 (encPair encUnary (encPair encUnary encK))
      have hs1 := ComputableInPolyTime.snd encP3 (encPair encUnary (encPair encUnary encK))
      have hu := (ComputableInPolyTime.fst encUnary (encPair encUnary encK)).comp hs1
      have hw := (ComputableInPolyTime.fst encUnary encK).comp
        ((ComputableInPolyTime.snd encUnary (encPair encUnary encK)).comp hs1)
      have hc := (ComputableInPolyTime.snd encUnary encK).comp
        ((ComputableInPolyTime.snd encUnary (encPair encUnary encK)).comp hs1)
      have hr1 := computableInPolyTime_sortedInsert.comp (hw.prod (hP3_w.comp hf1))
      have hr2 := computableInPolyTime_sortedInsert.comp (hu.prod hr1)
      exact ComputableInPolyTime.mapWithInput hP3_qt
        (hmkPair (hP3_d.comp hf1) (hP3_L.comp hf1) hr2 hc)
    have hOneRow := ComputableInPolyTime.cons' hHead
      ((ComputableInPolyTime.listAppend encE).comp (hLin.prod hQuad))
    have hP2_L2 : ComputableInPolyTime
        (fun z : ((((ℕ × List (List ℕ)) × List (List ℕ)) × BoolQuadSystem K) ×
          SquarefreeQuadPoly K) => z.1.1.2) encP2 encLS :=
      (ComputableInPolyTime.snd _ encLS).comp
        ((ComputableInPolyTime.fst _ (encList encPU)).comp (ComputableInPolyTime.fst encP1 encPU))
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.snd _ (encList encPU))
      (ComputableInPolyTime.mapWithInput hP2_L2 hOneRow)
  have hLoc_in := hLoc.comp (((hd.prod hL).prod hL2).prod hF')
  -- Combine guard + both branches
  have hGuard : ComputableInPolyTime
      (fun p : BoolQuadSystem K × ℕ × ℕ => isSquarefreeSystemB p.1 && decide (1 ≤ p.2.1))
      encIn encBool :=
    ComputableInPolyTime.bool_and.comp
      (((computableInPolyTime_isSquarefreeSystemB K).comp hF).prod
        (ComputableInPolyTime.unary_le' (.const 1) hd))
  have hAllC : ComputableInPolyTime
      (fun p : BoolQuadSystem K × ℕ × ℕ =>
        padConstraints K (enumSubsetsLE (normalizeQuadVarCount p.1) p.2.1 p.2.2).length
          (max 32 (enumSubsetsLE (normalizeQuadVarCount p.1) p.2.1 p.2.2).length) ++
        momentEqUnionConstraints K p.2.1
          (enumSubsetsLE (normalizeQuadVarCount p.1) p.2.1 p.2.2) ++
        momentLocalizingConstraints K p.2.1
          (enumSubsetsLE (normalizeQuadVarCount p.1) p.2.1 p.2.2)
          (enumSubsetsLE (normalizeQuadVarCount p.1) (2 * p.2.1 - 2) p.2.2)
          (normalizeQuadSystem p.1)) encIn encLC :=
    (ComputableInPolyTime.listAppend encC).comp
      (((ComputableInPolyTime.listAppend encC).comp (hPad.prod hEqU_in)).prod hLoc_in)
  have hYesBranch : ComputableInPolyTime
      (fun p : BoolQuadSystem K × ℕ × ℕ =>
        (⟨max 32 (enumSubsetsLE (normalizeQuadVarCount p.1) p.2.1 p.2.2).length,
          padConstraints K (enumSubsetsLE (normalizeQuadVarCount p.1) p.2.1 p.2.2).length
            (max 32 (enumSubsetsLE (normalizeQuadVarCount p.1) p.2.1 p.2.2).length) ++
          momentEqUnionConstraints K p.2.1
            (enumSubsetsLE (normalizeQuadVarCount p.1) p.2.1 p.2.2) ++
          momentLocalizingConstraints K p.2.1
            (enumSubsetsLE (normalizeQuadVarCount p.1) p.2.1 p.2.2)
            (enumSubsetsLE (normalizeQuadVarCount p.1) (2 * p.2.1 - 2) p.2.2)
            (normalizeQuadSystem p.1)⟩ : MatrixSubspaceInstance K))
      encIn (encMatrixSubspaceInstance encK) :=
    ((ComputableInPolyTime.unary_to_binary.comp hN).prod hAllC).of_enc_eq fun _ => rfl
  exact hGuard.ite' hYesBranch
    (ComputableInPolyTime.const (⟨32, padConstraints K 0 32⟩ : MatrixSubspaceInstance K))

/-- **Theorem 4.2 (Constant-`d` polynomial-time reduction over any finite field `K`)**:
for every fixed `d ≥ 1`, `BoolQuadEq K` reduces in deterministic polynomial time to
`gapMinRank K (fun _ => (d : ℝ))`. -/
theorem momentReduction_polyTime (K : Type) [Field K] [Fintype K] {d : ℕ} (hd : 1 ≤ d) :
    PromiseProblem.PolyTimeReducible (encBoolQuadSystem (encFinField K))
      (encMatrixSubspaceInstance (encFinField K))
      (PromiseProblem.ofSet (BoolQuadEq K)) (gapMinRank K (fun _ => (d : ℝ))) := by
  let g : BoolQuadSystem K → MatrixSubspaceInstance K := fun F =>
    buildMomentInstance K F d ((normalizeQuadVarCount F + 1) ^ (2 * d))
  have hg : ComputableInPolyTime g (encBoolQuadSystem (encFinField K))
      (encMatrixSubspaceInstance (encFinField K)) := by
    let encF := encBoolQuadSystem (encFinField K)
    have hB : ComputableInPolyTime
        (fun F : BoolQuadSystem K => (normalizeQuadVarCount F + 1) ^ (2 * d))
        encF encUnary :=
      (ComputableInPolyTime.unary_pow (2 * d)).comp
        (ComputableInPolyTime.unary_add' (computableInPolyTime_normalizeQuadVarCount K)
          (ComputableInPolyTime.const 1))
    have harg : ComputableInPolyTime
        (fun F : BoolQuadSystem K => (F, (d, (normalizeQuadVarCount F + 1) ^ (2 * d))))
        encF (encPair encF (encPair encUnary encUnary)) :=
      (ComputableInPolyTime.id' (encIn := encF)).prod ((ComputableInPolyTime.const d).prod hB)
    have hcomp := (computableInPolyTime_buildMomentInstance K).comp harg
    exact hcomp.of_enc_eq fun _ => rfl
  refine ⟨g, hg, fun F hF => ?_, fun F hF => ?_⟩
  · exact buildMomentInstance_completeness hF hd le_rfl
  · refine ⟨by dsimp only; exact_mod_cast hd, fun A hA hA0 => ?_⟩
    dsimp only
    exact_mod_cast buildMomentInstance_soundness hF hd le_rfl A hA hA0

/-- Sufficient bit-length exponent `ν(F) = 2 * d(F) * (Nat.log 2 (n + 1) + 1)` so that
`(n + 1) ^ (2 * d(F)) ≤ 2 ^ ν(F)`. -/
@[expose] def momentPadExp {K : Type*} (dFn : BoolQuadSystem K → ℕ) (F : BoolQuadSystem K) : ℕ :=
  2 * dFn F * (Nat.log 2 (normalizeQuadVarCount F + 1) + 1)

theorem momentPadExp_eq_mul {K : Type*} (dFn : BoolQuadSystem K → ℕ) (F : BoolQuadSystem K) :
    momentPadExp dFn F = 2 * dFn F * (Nat.log 2 (normalizeQuadVarCount F + 1) + 1) :=
  rfl

theorem pow_le_two_pow_momentPadExp {K : Type*} (dFn : BoolQuadSystem K → ℕ)
    (F : BoolQuadSystem K) :
    (normalizeQuadVarCount F + 1) ^ (2 * dFn F) ≤ 2 ^ momentPadExp dFn F := by
  have h1 : normalizeQuadVarCount F + 1 ≤ 2 ^ (Nat.log 2 (normalizeQuadVarCount F + 1) + 1) :=
    (Nat.lt_pow_succ_log_self (by omega : 1 < 2) _).le
  calc (normalizeQuadVarCount F + 1) ^ (2 * dFn F)
      ≤ (2 ^ (Nat.log 2 (normalizeQuadVarCount F + 1) + 1)) ^ (2 * dFn F) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((Nat.log 2 (normalizeQuadVarCount F + 1) + 1) * (2 * dFn F)) := (pow_mul _ _ _).symm
    _ = 2 ^ momentPadExp dFn F := by rw [mul_comm]; rfl

/-- **Theorem 4.2 (General `2 ^ O(d log M)` timed reduction over any finite field `K`)**:
given any polynomial-time unary degree schedule `dFn : BoolQuadSystem K → ℕ`, the reduction
`F ↦ buildMomentInstance K F (dFn F) (2 ^ momentPadExp dFn F)` is computable in deterministic time
and space `C * 2 ^ (D * momentPadExp dFn F) * (|enc F| + 1) ^ D`. -/
theorem momentReduction_computableInO (K : Type) [Field K] [Fintype K]
    (dFn : BoolQuadSystem K → ℕ)
    (hdFn : ComputableInPolyTime dFn (encBoolQuadSystem (encFinField K)) encUnary) :
    ∃ C D : ℕ,
      ComputableInO
        (fun F : BoolQuadSystem K => buildMomentInstance K F (dFn F) (2 ^ momentPadExp dFn F))
        (encBoolQuadSystem (encFinField K)) (encMatrixSubspaceInstance (encFinField K))
        (fun F => C * 2 ^ (D * momentPadExp dFn F) *
          ((encBoolQuadSystem (encFinField K) F).length + 1) ^ D)
        (fun F => C * 2 ^ (D * momentPadExp dFn F) *
          ((encBoolQuadSystem (encFinField K) F).length + 1) ^ D) := by
  let encF := encBoolQuadSystem (encFinField K)
  have harg : ComputableInPolyTime
      (fun p : BoolQuadSystem K × ℕ => (p.1, (dFn p.1, p.2)))
      (encPair encF encUnary) (encPair encF (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.fst encF encUnary).prod
      ((hdFn.comp (ComputableInPolyTime.fst encF encUnary)).prod
        (ComputableInPolyTime.snd encF encUnary))
  have hf : ComputableInPolyTime
      (fun p : BoolQuadSystem K × ℕ => buildMomentInstance K p.1 (dFn p.1) p.2)
      (encPair encF encUnary) (encMatrixSubspaceInstance (encFinField K)) :=
    ((computableInPolyTime_buildMomentInstance K).comp harg).of_enc_eq fun _ => rfl
  have hν : ComputableInPolyTime (momentPadExp dFn) encF encUnary := by
    have h2d := ComputableInPolyTime.unary_add' hdFn hdFn
    have hlog := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_log_two.comp
        (ComputableInPolyTime.unary_add' (computableInPolyTime_normalizeQuadVarCount K)
          (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.const 1)
    exact (ComputableInPolyTime.unary_mul' h2d hlog).of_enc_eq fun F => by
      simp [momentPadExp, two_mul]
  exact hf.exists_computableInO_pad hν

end Papers.arxiv_2605_11545
